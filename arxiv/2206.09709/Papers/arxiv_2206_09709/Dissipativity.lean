module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lukang Sun, Peter Richtárik, "A Note on the Convergence of Mirrored Stein Variational Gradient
Descent under (L_0,L_1)-Smoothness Condition", arXiv:2206.09709 (v1),
https://arxiv.org/abs/2206.09709v1. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2206_09709.SteinIdentity

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.Morse.Linearization

/-!
# Distant Dissipativity, Inverse Multiquadratic Kernels, and Simplex Boundary Blow-Up

Formalization of Remark 1 of Lukang Sun and Peter Richtárik (`arXiv:2206.09709v1`, lines 636–647):

1. **Distant dissipativity (`Remark 1(1)`)**: separation-`r` profile `distantDissipativityProfile`,
   guarded predicate `IsDistantDissipative` with `EReal` `Filter.liminf` and division-free pairwise
   characterizations, Hessian coercivity criteria outside balls and compact sets (plus global
   strong convexity without `C²`), and the paper's example `V(x) = ‖x‖ ^ (2 + δ)` for `δ ≥ 0`.
2. **Inverse multiquadratic (IMQ) kernel & simplex blow-up (`Remark 1(2)`)**: dual `imqKernel`,
   primal pullback `imqPullbackKernel`, uniform diagonal and mixed partial bounds on `ℝ^d` and
   under bounded mirror Hessian `‖∇²Ψ(θ)‖_op ≤ M`, and a genuine-carrier counterexample on
   `probabilitySimplexSub 1` showing `∂_{θ_0} ∂_{θ'_0} k(θ, θ')|_{θ' = θ}` blows up as `θ_0 → 0⁺`.

## Main declarations

* Distant dissipativity (`Remark 1(1)`): `distantDissipativityProfile`, `IsDistantDissipative`,
  `isDistantDissipative_iff_liminf_pos`, `isDistantDissipative_iff_pairwise`,
  `isDistantDissipative_of_hessian_coercive_outside_ball`,
  `isDistantDissipative_of_hessian_coercive_compl_compact`,
  `isDistantDissipative_of_strongConvexOn_univ`, `hasGradientAt_norm_rpow_two_add`,
  `gradient_norm_rpow_two_add`, `isDistantDissipative_norm_rpow_two_add`.
* Inverse multiquadratic kernel & simplex counterexample (`Remark 1(2)`): `imqKernel`,
  `imqPullbackKernel`, `imqPullbackKernel_gradient_psiStar`, `imqPullbackKernel_halfNormSq_eq`,
  `imqKernel_diag_eq`, `imqPullbackKernel_diag_eq`, `imqPullbackKernel_mixed_partial_eq`,
  `imqKernel_mixed_partial_eq`, `imqKernel_mixed_partial_le`,
  `imqPullbackKernel_mixed_partial_le_of_hessian_bounded`,
  `imqPullbackKernel_mixed_partial_simplex_dim_one`,
  `not_bounded_imqPullbackKernel_simplex_dim_one`.

## Source correspondence

* Remark 1(1), lines 640–644 (`arxiv.tex`):
  `distantDissipativityProfile`, `IsDistantDissipative`, `isDistantDissipative_iff_liminf_pos`,
  `isDistantDissipative_iff_pairwise`, `isDistantDissipative_of_hessian_coercive_outside_ball`,
  `isDistantDissipative_of_hessian_coercive_compl_compact`,
  `isDistantDissipative_of_strongConvexOn_univ`, `isDistantDissipative_norm_rpow_two_add`.
* Remark 1(2), lines 645–646 (`arxiv.tex`):
  `imqKernel`, `imqPullbackKernel`, `imqPullbackKernel_gradient_psiStar`, `imqKernel_diag_eq`,
  `imqPullbackKernel_mixed_partial_eq`, `imqKernel_mixed_partial_eq`, `imqKernel_mixed_partial_le`,
  `imqPullbackKernel_mixed_partial_le_of_hessian_bounded`,
  `imqPullbackKernel_mixed_partial_simplex_dim_one`,
  `not_bounded_imqPullbackKernel_simplex_dim_one`.

## Formalization Notes

* Remark 1(2) (lines 645–646 of `arxiv.tex`) states that when
  `k(∇Ψ*(x), ∇Ψ*(y)) = (c² + ‖x - y‖²)^β` with `c > 0` and `β ∈ (-1, 0)`, Assumption
  `\label{Al-ker-bound}` (`k(θ, θ) ≤ B₁²` and `∂_{θ_i} ∂_{θ'_j} k(θ, θ')|_{θ' = θ} ≤ B₂²` on `Ω`)
  holds. This holds in dual coordinates (`imqKernel_mixed_partial_le`) and whenever `‖∇²Ψ(θ)‖_op`
  is bounded on `interior Ω` (`imqPullbackKernel_mixed_partial_le_of_hessian_bounded`), whereas
  under `IsMirrorMap` alone on `probabilitySimplexSub 1` with `simplexNegEntropy 1` the diagonal
  mixed partial equals `-2 β (c²)^(β - 1) (θ_0 (1 - θ_0))⁻²`, which is unbounded on `interior Ω`
  (`not_bounded_imqPullbackKernel_simplex_dim_one`).
-/

public section

noncomputable section

namespace Papers.arxiv_2206_09709

open Filter Set Topology InnerProductSpace
open scoped Gradient BigOperators

/-! ## Section 1: Distant Dissipativity and Polynomial Potential Witnesses -/

section DistantDissipativity

variable {d : ℕ}

/-- The distant-dissipativity profile of a potential `V : ℝ^d → ℝ` at separation `r : ℝ`,
`κ(r) = inf { 2 * ⟪∇V(x) - ∇V(y), x - y⟫ / ‖x - y‖² : ‖x - y‖ = r }`. -/
def distantDissipativityProfile (V : EuclideanSpace ℝ (Fin d) → ℝ) (r : ℝ) : ℝ :=
  sInf ((fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
    2 * ⟪gradient V p.1 - gradient V p.2, p.1 - p.2⟫_ℝ / ‖p.1 - p.2‖ ^ 2) ''
      {p | ‖p.1 - p.2‖ = r})

theorem distantDissipativityProfile_def (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    distantDissipativityProfile V = fun r ↦
      sInf ((fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        2 * ⟪gradient V p.1 - gradient V p.2, p.1 - p.2⟫_ℝ / ‖p.1 - p.2‖ ^ 2) ''
          {p | ‖p.1 - p.2‖ = r}) := by rfl

@[simp, grind =]
theorem distantDissipativityProfile_apply (V : EuclideanSpace ℝ (Fin d) → ℝ) (r : ℝ) :
    distantDissipativityProfile V r =
      sInf ((fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        2 * ⟪gradient V p.1 - gradient V p.2, p.1 - p.2⟫_ℝ / ‖p.1 - p.2‖ ^ 2) ''
          {p | ‖p.1 - p.2‖ = r}) := by rfl

/-- Distant dissipativity of a potential `V : ℝ^d → ℝ`: there exists `κ₀ > 0` such that
eventually as `r → +∞`, pairs at separation `r` exist, the Rayleigh-type quotients at separation
`r` are bounded below, and `κ₀ ≤ distantDissipativityProfile V r`. -/
def IsDistantDissipative (V : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∃ κ₀ > 0, ∀ᶠ r in Filter.atTop,
    (∃ x y : EuclideanSpace ℝ (Fin d), ‖x - y‖ = r) ∧
    BddBelow ((fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      2 * ⟪gradient V p.1 - gradient V p.2, p.1 - p.2⟫_ℝ / ‖p.1 - p.2‖ ^ 2) ''
        {p | ‖p.1 - p.2‖ = r}) ∧
    κ₀ ≤ distantDissipativityProfile V r

theorem isDistantDissipative_def (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsDistantDissipative V =
      (∃ κ₀ > 0, ∀ᶠ r in Filter.atTop,
        (∃ x y : EuclideanSpace ℝ (Fin d), ‖x - y‖ = r) ∧
        BddBelow ((fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          2 * ⟪gradient V p.1 - gradient V p.2, p.1 - p.2⟫_ℝ / ‖p.1 - p.2‖ ^ 2) ''
            {p | ‖p.1 - p.2‖ = r}) ∧
        κ₀ ≤ distantDissipativityProfile V r) := by rfl

@[simp, grind =]
theorem isDistantDissipative_iff (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsDistantDissipative V ↔
      ∃ κ₀ > 0, ∀ᶠ r in Filter.atTop,
        (∃ x y : EuclideanSpace ℝ (Fin d), ‖x - y‖ = r) ∧
        BddBelow ((fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          2 * ⟪gradient V p.1 - gradient V p.2, p.1 - p.2⟫_ℝ / ‖p.1 - p.2‖ ^ 2) ''
            {p | ‖p.1 - p.2‖ = r}) ∧
        κ₀ ≤ distantDissipativityProfile V r := by rfl

private theorem exists_norm_sub_eq_of_pos (hd : 0 < d) {r : ℝ} (hr : 0 ≤ r) :
    ∃ x y : EuclideanSpace ℝ (Fin d), ‖x - y‖ = r :=
  ⟨r • EuclideanSpace.basisFun (Fin d) ℝ ⟨0, hd⟩, 0, by
    rw [sub_zero, norm_smul, (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.1 ⟨0, hd⟩, mul_one,
      Real.norm_of_nonneg hr]⟩

private theorem pos_dim_of_exists_norm_sub_eq {r : ℝ} (hr : 0 < r)
    (h : ∃ x y : EuclideanSpace ℝ (Fin d), ‖x - y‖ = r) : 0 < d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · obtain ⟨x, y, hxy⟩ := h
    rw [Subsingleton.elim x y, sub_self, norm_zero] at hxy; linarith
  · exact hd

/-- Characterization of `IsDistantDissipative` via `Filter.liminf` in `EReal`: `V` is distant
dissipative if and only if `0 < d`, the separation-`r` quotient set is eventually bounded below,
and `(0 : EReal) < Filter.liminf (fun r ↦ (distantDissipativityProfile V r : EReal))
Filter.atTop` (working in `EReal` avoids the real `sSup univ = 0` totalization when
`distantDissipativityProfile V r → +∞`). -/
theorem isDistantDissipative_iff_liminf_pos (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsDistantDissipative V ↔
      0 < d ∧
      (∀ᶠ r in Filter.atTop,
        BddBelow ((fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          2 * ⟪gradient V p.1 - gradient V p.2, p.1 - p.2⟫_ℝ / ‖p.1 - p.2‖ ^ 2) ''
            {p | ‖p.1 - p.2‖ = r})) ∧
      (0 : EReal) <
        Filter.liminf (fun r ↦ (distantDissipativityProfile V r : EReal)) Filter.atTop := by
  constructor
  · rintro ⟨κ₀, hκ₀, hev⟩
    obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp hev
    refine ⟨pos_dim_of_exists_norm_sub_eq (lt_max_of_lt_right zero_lt_one)
      (hR₀ (max R₀ 1) (le_max_left _ _)).1, hev.mono fun _ h ↦ h.2.1, ?_⟩
    rw [Filter.liminf_eq]
    exact (EReal.coe_pos.mpr hκ₀).trans_le
      (le_sSup (hev.mono fun _ h ↦ EReal.coe_le_coe_iff.mpr h.2.2))
  · rintro ⟨hd, hbdd, hlim⟩
    rw [Filter.liminf_eq, lt_sSup_iff] at hlim
    obtain ⟨a, ha_ev, ha_pos⟩ := hlim
    induction a using EReal.rec with
    | bot => exact absurd ha_pos not_lt_bot
    | coe κ₀ =>
      refine ⟨κ₀, EReal.coe_pos.mp ha_pos, ?_⟩
      filter_upwards [Filter.Ici_mem_atTop (0 : ℝ), hbdd, ha_ev] with r hr hbr hκr
      exact ⟨exists_norm_sub_eq_of_pos hd hr, hbr, EReal.coe_le_coe_iff.mp hκr⟩
    | top =>
      refine ⟨1, zero_lt_one, ?_⟩
      filter_upwards [Filter.Ici_mem_atTop (0 : ℝ), hbdd, ha_ev] with r hr hbr htop
      exact ⟨exists_norm_sub_eq_of_pos hd hr, hbr, EReal.coe_le_coe_iff.mp (le_top.trans htop)⟩

/-- Division-free pairwise characterization of `IsDistantDissipative`: `V` is distant dissipative
if and only if `0 < d` and there exist `κ₀ > 0` and `R > 0` such that
`κ₀ * ‖x - y‖ ^ 2 ≤ 2 * ⟪gradient V x - gradient V y, x - y⟫_ℝ` whenever `R ≤ ‖x - y‖`. -/
theorem isDistantDissipative_iff_pairwise (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsDistantDissipative V ↔
      0 < d ∧ ∃ κ₀ > 0, ∃ R > 0, ∀ x y : EuclideanSpace ℝ (Fin d),
        R ≤ ‖x - y‖ → κ₀ * ‖x - y‖ ^ 2 ≤ 2 * ⟪gradient V x - gradient V y, x - y⟫_ℝ := by
  constructor
  · rintro ⟨κ₀, hκ₀, hev⟩
    obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp hev
    let R := max R₀ 1
    have hR_pos : 0 < R := lt_max_of_lt_right zero_lt_one
    refine ⟨pos_dim_of_exists_norm_sub_eq hR_pos (hR₀ R (le_max_left _ _)).1,
      κ₀, hκ₀, R, hR_pos, fun x y hxy ↦ ?_⟩
    obtain ⟨_, hbdd, hle⟩ := hR₀ ‖x - y‖ ((le_max_left R₀ 1).trans hxy)
    have hq := hle.trans (csInf_le hbdd ⟨(x, y), rfl, rfl⟩)
    rwa [le_div_iff₀ (sq_pos_of_pos (hR_pos.trans_le hxy))] at hq
  · rintro ⟨hd, κ₀, hκ₀, R, hR, hpair⟩
    refine ⟨κ₀, hκ₀, ?_⟩
    filter_upwards [Filter.Ici_mem_atTop R] with r (hr : R ≤ r)
    have hr_pos : 0 < r := hR.trans_le hr
    obtain ⟨x₀, y₀, hx₀y₀⟩ := exists_norm_sub_eq_of_pos (d := d) hd hr_pos.le
    have hlb : ∀ z ∈ (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        2 * ⟪gradient V p.1 - gradient V p.2, p.1 - p.2⟫_ℝ / ‖p.1 - p.2‖ ^ 2) ''
          {p | ‖p.1 - p.2‖ = r}, κ₀ ≤ z := by
      rintro z ⟨⟨x, y⟩, (hxy : ‖x - y‖ = r), rfl⟩
      dsimp only; rw [le_div_iff₀ (hxy ▸ sq_pos_of_pos hr_pos)]; exact hpair x y (hxy ▸ hr)
    exact ⟨⟨x₀, y₀, hx₀y₀⟩, ⟨κ₀, hlb⟩, le_csInf ⟨_, ⟨(x₀, y₀), hx₀y₀, rfl⟩⟩ hlb⟩

/-- If `0 < d`, `V` is `C²`, and its Hessian is `m`-coercive (`0 < m`) outside
`Metric.ball 0 R₀`, then `V` is distant dissipative. -/
theorem isDistantDissipative_of_hessian_coercive_outside_ball
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {R₀ m : ℝ} (hd : 0 < d) (hV : ContDiff ℝ 2 V) (hm : 0 < m)
    (hcoerc : ∀ x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R₀,
      ∀ v : EuclideanSpace ℝ (Fin d), m * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (gradient V) x v, v⟫_ℝ) :
    IsDistantDissipative V := by
  let E := EuclideanSpace ℝ (Fin d)
  let R₁ : ℝ := max R₀ 1
  have hR₁_pos : 0 < R₁ := lt_max_of_lt_right zero_lt_one
  have hcoerc₁ : ∀ z : E, R₁ ≤ ‖z‖ → ∀ v : E, m * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (gradient V) z v, v⟫_ℝ :=
    fun z hz v ↦ hcoerc z (by rw [Metric.mem_ball, dist_zero_right, not_lt]; exact
      (le_max_left R₀ 1).trans hz) v
  have hC1 : ContDiff ℝ 1 (gradient V) := hV.gradient_right (m := 1) (by norm_num)
  have hfd_cont : Continuous (fderiv ℝ (gradient V)) := hC1.continuous_fderiv one_ne_zero
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : E) (4 * R₁)).exists_bound_of_continuousOn
    hfd_cont.norm.continuousOn
  let M : ℝ := max M₀ 0
  have hM_nonneg : 0 ≤ M := le_max_right M₀ 0
  have hlow_B₄ : ∀ z : E, ‖z‖ ≤ 4 * R₁ → ∀ v : E,
      -M * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (gradient V) z v, v⟫_ℝ := fun z hz v ↦ by
    have hop : ‖fderiv ℝ (gradient V) z‖ ≤ M := by
      have h1 := hM₀ z (by rwa [Metric.mem_closedBall, dist_zero_right])
      rw [Real.norm_of_nonneg (norm_nonneg _)] at h1; exact h1.trans (le_max_left M₀ 0)
    have hcs : |⟪fderiv ℝ (gradient V) z v, v⟫_ℝ| ≤ M * ‖v‖ ^ 2 :=
      (abs_real_inner_le_norm _ _).trans <|
        (mul_le_mul_of_nonneg_right (((fderiv ℝ (gradient V) z).le_opNorm v).trans
          (mul_le_mul_of_nonneg_right hop (norm_nonneg v))) (norm_nonneg v)).trans_eq (by ring)
    linarith [(abs_le.mp hcs).1]
  rw [isDistantDissipative_iff_pairwise]
  let R : ℝ := max 1 (12 * (m + M) * R₁ / m)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨hd, m, hm, R, hR_pos, fun x y hxy ↦ ?_⟩
  set v := x - y; set r := ‖v‖
  have hr_pos : 0 < r := hR_pos.trans_le hxy
  let γ : ℝ → E := fun t ↦ y + t • v
  let φ' : ℝ → ℝ := fun t ↦ ⟪fderiv ℝ (gradient V) (γ t) v, v⟫_ℝ
  have hφ_deriv : ∀ t : ℝ, HasDerivAt (fun t ↦ ⟪gradient V (γ t), v⟫_ℝ) (φ' t) t := fun t ↦ by
    have hγ_d : HasDerivAt γ v t := by
      simpa [γ, one_smul] using ((hasDerivAt_id t).smul_const v).const_add y
    simpa [φ'] using ((hC1.differentiable one_ne_zero (γ t)).hasFDerivAt.comp_hasDerivAt t
      hγ_d).inner ℝ (hasDerivAt_const t v)
  have hφ'_cont : Continuous φ' := by
    have hγ_cont : Continuous γ := by fun_prop
    exact Continuous.inner ((hfd_cont.comp hγ_cont).clm_apply continuous_const) continuous_const
  have hftc : ⟪gradient V x - gradient V y, x - y⟫_ℝ = ∫ t in (0 : ℝ)..1, φ' t := by
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hφ_deriv t)
      (hφ'_cont.intervalIntegrable 0 1)
    rw [h1, show γ 1 = x by simp [γ, v], show γ 0 = y by simp [γ], ← inner_sub_left]
  by_cases hhit : ∃ t₀ ∈ Set.Icc (0 : ℝ) 1, ‖γ t₀‖ ≤ R₁
  · obtain ⟨t₀, ht₀, hγt₀⟩ := hhit
    set δ : ℝ := 3 * R₁ / r
    have hδ_pos : 0 < δ := div_pos (by positivity) hr_pos
    set a : ℝ := max 0 (t₀ - δ); set b : ℝ := min 1 (t₀ + δ)
    have ha0 : 0 ≤ a := le_max_left _ _
    have hab : a ≤ b := (max_le ht₀.1 (by linarith)).trans (le_min ht₀.2 (by linarith))
    have hb1 : b ≤ 1 := min_le_left _ _
    have hba_le : b - a ≤ 6 * R₁ / r := by
      have h2δ : 2 * δ = 6 * R₁ / r := by dsimp [δ]; ring
      linarith [min_le_right 1 (t₀ + δ), le_max_right 0 (t₀ - δ)]
    have hpt_out : ∀ t : ℝ, δ ≤ |t - t₀| → m * r ^ 2 ≤ φ' t := fun t ht ↦ by
      have hdiff : 3 * R₁ ≤ ‖γ t - γ t₀‖ := by
        rw [show γ t - γ t₀ = (t - t₀) • v by simp [γ, sub_smul], norm_smul, Real.norm_eq_abs]
        calc 3 * R₁ = δ * r := by dsimp [δ]; field_simp [hr_pos.ne']
          _ ≤ |t - t₀| * r := mul_le_mul_of_nonneg_right ht hr_pos.le
      exact hcoerc₁ (γ t) (by linarith [norm_sub_le (γ t) (γ t₀)]) v
    have hint_left : m * r ^ 2 * a ≤ ∫ t in (0 : ℝ)..a, φ' t := by
      rcases eq_or_lt_of_le ha0 with ha_eq | ha_pos
      · rw [← ha_eq, mul_zero, intervalIntegral.integral_same]
      · have ha_val : a = t₀ - δ :=
          max_eq_right (le_of_not_ge fun hle ↦ ha_pos.ne' (max_eq_left hle))
        have hmono : ∫ _ in (0 : ℝ)..a, m * r ^ 2 ≤ ∫ t in (0 : ℝ)..a, φ' t :=
          intervalIntegral.integral_mono_on ha0 intervalIntegrable_const
            (hφ'_cont.intervalIntegrable 0 a) fun t ht ↦ hpt_out t (by
              rw [abs_sub_comm]; exact (by linarith [ht.2, ha_val] : δ ≤ t₀ - t).trans
                (le_abs_self _))
        simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono; linarith
    have hint_mid : -M * r ^ 2 * (b - a) ≤ ∫ t in a..b, φ' t := by
      have hmono : ∫ _ in a..b, -M * r ^ 2 ≤ ∫ t in a..b, φ' t :=
        intervalIntegral.integral_mono_on hab intervalIntegrable_const
          (hφ'_cont.intervalIntegrable a b) fun t ht ↦ by
            have habs : |t - t₀| ≤ δ := abs_sub_le_iff.mpr
              ⟨by linarith [ht.2, min_le_right 1 (t₀ + δ)],
                by linarith [ht.1, le_max_right 0 (t₀ - δ)]⟩
            have hnorm_le : ‖γ t‖ ≤ 4 * R₁ := by
              calc ‖γ t‖ ≤ ‖γ t₀‖ + ‖(t - t₀) • v‖ :=
                    (show γ t = γ t₀ + (t - t₀) • v by simp [γ, sub_smul]) ▸ norm_add_le _ _
                _ = ‖γ t₀‖ + |t - t₀| * r := by rw [norm_smul, Real.norm_eq_abs]
                _ ≤ R₁ + δ * r := add_le_add hγt₀ (mul_le_mul_of_nonneg_right habs hr_pos.le)
                _ = 4 * R₁ := by dsimp [δ]; field_simp [hr_pos.ne']; norm_num
            exact hlow_B₄ (γ t) hnorm_le v
      simp only [intervalIntegral.integral_const, smul_eq_mul] at hmono; linarith
    have hint_right : m * r ^ 2 * (1 - b) ≤ ∫ t in b..1, φ' t := by
      rcases eq_or_lt_of_le hb1 with hb_eq | hb_lt
      · rw [hb_eq, sub_self, mul_zero, intervalIntegral.integral_same]
      · have hb_val : b = t₀ + δ :=
          min_eq_right (le_of_not_ge fun hge ↦ hb_lt.ne (min_eq_left hge))
        have hmono : ∫ _ in b..1, m * r ^ 2 ≤ ∫ t in b..1, φ' t :=
          intervalIntegral.integral_mono_on hb1 intervalIntegrable_const
            (hφ'_cont.intervalIntegrable b 1) fun t ht ↦
              hpt_out t ((by linarith [ht.1, hb_val] : δ ≤ t - t₀).trans (le_abs_self _))
        simp only [intervalIntegral.integral_const, smul_eq_mul] at hmono; linarith
    have hsplit : ∫ t in (0 : ℝ)..1, φ' t =
        (∫ t in (0 : ℝ)..a, φ' t) + (∫ t in a..b, φ' t) + (∫ t in b..1, φ' t) := by
      rw [intervalIntegral.integral_add_adjacent_intervals (hφ'_cont.intervalIntegrable 0 a)
        (hφ'_cont.intervalIntegrable a b),
        intervalIntegral.integral_add_adjacent_intervals (hφ'_cont.intervalIntegrable 0 b)
          (hφ'_cont.intervalIntegrable b 1)]
    have hpen : (m + M) * r ^ 2 * (b - a) ≤ 6 * (m + M) * R₁ * r :=
      (mul_le_mul_of_nonneg_left hba_le (by positivity)).trans_eq (by field_simp [hr_pos.ne'])
    have h12 : 12 * (m + M) * R₁ ≤ r * m := (div_le_iff₀ hm).mp ((le_max_right 1 _).trans hxy)
    have h6_le : 6 * (m + M) * R₁ * r ≤ m / 2 * r ^ 2 := by nlinarith [hr_pos]
    rw [hftc, hsplit]; dsimp only [r, v] at *; nlinarith
  · have hmono : ∫ _ in (0 : ℝ)..1, m * r ^ 2 ≤ ∫ t in (0 : ℝ)..1, φ' t :=
      intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
        (hφ'_cont.intervalIntegrable 0 1) fun t ht ↦
          hcoerc₁ (γ t) (le_of_not_gt fun hlt ↦ hhit ⟨t, ht, hlt.le⟩) v
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at hmono
    rw [hftc]; dsimp only [r, v] at hmono ⊢; nlinarith [sq_nonneg ‖x - y‖]

/-- If `0 < d`, `V` is `C²`, and its Hessian is `m`-coercive (`0 < m`) outside a compact set
`K ⊆ ℝ^d`, then `V` is distant dissipative. -/
theorem isDistantDissipative_of_hessian_coercive_compl_compact
    {K : Set (EuclideanSpace ℝ (Fin d))} {V : EuclideanSpace ℝ (Fin d) → ℝ} {m : ℝ}
    (hd : 0 < d) (hK : IsCompact K) (hV : ContDiff ℝ 2 V) (hm : 0 < m)
    (hcoerc : ∀ x ∉ K, ∀ v : EuclideanSpace ℝ (Fin d),
      m * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (gradient V) x v, v⟫_ℝ) :
    IsDistantDissipative V := by
  obtain ⟨R₀, hsub⟩ := hK.isBounded.subset_ball (0 : EuclideanSpace ℝ (Fin d))
  exact isDistantDissipative_of_hessian_coercive_outside_ball hd hV hm
    fun x hx v ↦ hcoerc x (fun hxK ↦ hx (hsub hxK)) v

/-- Any differentiable globally `m`-strongly convex potential (`0 < m`) on `ℝ^d` (`0 < d`) is
distant dissipative, without requiring `C²` regularity. -/
theorem isDistantDissipative_of_strongConvexOn_univ
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {m : ℝ} (hd : 0 < d) (hm : 0 < m)
    (hdiff : Differentiable ℝ V)
    (hsc : StrongConvexOn (Set.univ : Set (EuclideanSpace ℝ (Fin d))) m V) :
    IsDistantDissipative V := by
  rw [isDistantDissipative_iff_pairwise]
  refine ⟨hd, 2 * m, by positivity, 1, zero_lt_one, fun x y _ ↦ ?_⟩
  have hle₁ := StrongConvexOn.add_add_le_of_hasFDerivWithinAt hsc (Set.mem_univ x)
    (Set.mem_univ y) (hdiff x).hasFDerivAt.hasFDerivWithinAt
  have hle₂ := StrongConvexOn.add_add_le_of_hasFDerivWithinAt hsc (Set.mem_univ y)
    (Set.mem_univ x) (hdiff y).hasFDerivAt.hasFDerivWithinAt
  rw [← toDual_gradient, toDual_apply_apply] at hle₁ hle₂
  rw [show y - x = -(x - y) by abel, inner_neg_right, norm_neg] at hle₁
  rw [inner_sub_left]; linarith

/-- For every `δ ≥ 0` and `x ∈ ℝ^d`, the potential `y ↦ ‖y‖ ^ (2 + δ)` has gradient
`((2 + δ) * ‖x‖ ^ δ) • x` at `x`. -/
theorem hasGradientAt_norm_rpow_two_add {δ : ℝ} (hδ : 0 ≤ δ)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ (2 + δ))
      (((2 + δ) * ‖x‖ ^ δ) • x) x := by
  let E := EuclideanSpace ℝ (Fin d)
  by_cases hx : x = 0
  · subst hx
    rw [smul_zero, hasGradientAt_iff_hasFDerivAt, map_zero, hasFDerivAt_iff_isLittleO_nhds_zero]
    have h0 : ‖(0 : E)‖ ^ (2 + δ) = 0 := by
      rw [norm_zero, Real.zero_rpow (by linarith : (2 : ℝ) + δ ≠ 0)]
    have hcont : Continuous (fun h : E ↦ ‖h‖ ^ (1 + δ)) :=
      (Real.continuous_rpow_const (by linarith : 0 ≤ 1 + δ)).comp continuous_norm
    have hlim : Tendsto (fun h : E ↦ ‖h‖ ^ (1 + δ)) (𝓝 0) (𝓝 0) := by
      simpa [Real.zero_rpow (by linarith : (1 : ℝ) + δ ≠ 0)] using hcont.tendsto 0
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [hlim.eventually (gt_mem_nhds hc)] with h hh
    simp only [zero_add, h0, sub_zero, zero_apply, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg h) _)]
    rcases eq_or_lt_of_le (norm_nonneg h) with hh0 | hh_pos
    · rw [← hh0, Real.zero_rpow (by linarith : (2 : ℝ) + δ ≠ 0), mul_zero]
    · rw [show (2 : ℝ) + δ = (1 + δ) + 1 by ring, Real.rpow_add hh_pos, Real.rpow_one]
      exact mul_le_mul_of_nonneg_right hh.le hh_pos.le
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hfun : (fun y : E ↦ ‖y‖ ^ (2 + δ)) =
        (fun u : ℝ ↦ u ^ ((2 + δ) / 2)) ∘ fun y : E ↦ ‖y‖ ^ 2 := by
      ext y; dsimp only [Function.comp_apply]
      rw [← Real.rpow_natCast ‖y‖ 2, ← Real.rpow_mul (norm_nonneg y)]; congr 1; ring
    have hd_sq : HasFDerivAt (fun y : E ↦ ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
      simpa [two_nsmul, two_smul] using (hasStrictFDerivAt_norm_sq x).hasFDerivAt
    have hd_rpow := Real.hasDerivAt_rpow_const (p := (2 + δ) / 2)
      (Or.inl (sq_pos_of_pos hx_pos).ne')
    have hcomp := hd_rpow.comp_hasFDerivAt x hd_sq
    rw [← hfun] at hcomp
    have hexp : (‖x‖ ^ 2) ^ ((2 + δ) / 2 - 1) = ‖x‖ ^ δ := by
      rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul hx_pos.le]; congr 1; ring
    have hclm : (((2 + δ) / 2) * (‖x‖ ^ 2) ^ ((2 + δ) / 2 - 1)) • ((2 : ℝ) • innerSL ℝ x) =
        InnerProductSpace.toDual ℝ E (((2 + δ) * ‖x‖ ^ δ) • x) := by
      rw [hexp]; ext v
      simp only [smul_apply, innerSL_apply_apply, InnerProductSpace.toDual_apply_apply,
        real_inner_smul_left, smul_eq_mul]; ring
    rw [hclm] at hcomp; dsimp only [E] at hcomp
    simpa [LinearIsometryEquiv.symm_apply_apply] using hcomp.hasGradientAt

/-- Gradient formula `∇(‖·‖ ^ (2 + δ))(x) = ((2 + δ) * ‖x‖ ^ δ) • x` for `δ ≥ 0`. -/
theorem gradient_norm_rpow_two_add {δ : ℝ} (hδ : 0 ≤ δ) (x : EuclideanSpace ℝ (Fin d)) :
    gradient (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ (2 + δ)) x =
      ((2 + δ) * ‖x‖ ^ δ) • x :=
  (hasGradientAt_norm_rpow_two_add hδ x).gradient

/-- For `0 < d` and `0 ≤ δ`, the superquadratic radial potential `x ↦ ‖x‖ ^ (2 + δ)` on `ℝ^d` is
distant dissipative. -/
theorem isDistantDissipative_norm_rpow_two_add {δ : ℝ} (hd : 0 < d) (hδ : 0 ≤ δ) :
    IsDistantDissipative (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ (2 + δ)) := by
  rw [isDistantDissipative_iff_pairwise]
  refine ⟨hd, 2 + δ, by linarith, 2, by norm_num, fun x y hxy ↦ ?_⟩
  rw [gradient_norm_rpow_two_add hδ x, gradient_norm_rpow_two_add hδ y]
  have hid : ⟪((2 + δ) * ‖x‖ ^ δ) • x - ((2 + δ) * ‖y‖ ^ δ) • y, x - y⟫_ℝ =
      (2 + δ) * (((‖x‖ ^ δ + ‖y‖ ^ δ) / 2) * ‖x - y‖ ^ 2 +
        (‖x‖ ^ δ - ‖y‖ ^ δ) * (‖x‖ ^ 2 - ‖y‖ ^ 2) / 2) := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, norm_sub_sq_real, real_inner_comm y x]; ring
  have hmono_term : 0 ≤ (‖x‖ ^ δ - ‖y‖ ^ δ) * (‖x‖ ^ 2 - ‖y‖ ^ 2) := by
    rcases le_total ‖y‖ ‖x‖ with hyx | hxy_norm
    · exact mul_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow (norm_nonneg y) hyx hδ))
        (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg y) hyx 2))
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (Real.rpow_le_rpow (norm_nonneg x) hxy_norm hδ))
        (sub_nonpos.mpr (pow_le_pow_left₀ (norm_nonneg x) hxy_norm 2))
  have hsum_ge_one : 1 ≤ ‖x‖ ^ δ + ‖y‖ ^ δ := by
    have htri : 2 ≤ ‖x‖ + ‖y‖ := hxy.trans (norm_sub_le x y)
    rcases le_or_gt 1 ‖x‖ with hx1 | hx1
    · linarith [Real.one_le_rpow hx1 hδ, Real.rpow_nonneg (norm_nonneg y) δ]
    · linarith [Real.one_le_rpow (by linarith : 1 ≤ ‖y‖) hδ, Real.rpow_nonneg (norm_nonneg x) δ]
  have hhalf_le : ‖x - y‖ ^ 2 / 2 ≤ ((‖x‖ ^ δ + ‖y‖ ^ δ) / 2) * ‖x - y‖ ^ 2 +
      (‖x‖ ^ δ - ‖y‖ ^ δ) * (‖x‖ ^ 2 - ‖y‖ ^ 2) / 2 := by nlinarith [sq_nonneg ‖x - y‖]
  rw [hid]; linarith [mul_le_mul_of_nonneg_left hhalf_le (by linarith : 0 ≤ 2 + δ)]

end DistantDissipativity

/-! ## Section 2: Inverse Multiquadratic Kernel, Primal Pullback, and Simplex Blow-Up -/

section IMQKernel

variable {d : ℕ}

/-- The inverse multiquadratic (IMQ) kernel `k(x, y) = (c² + ‖x - y‖²) ^ β` on `ℝ^d`. -/
def imqKernel (c β : ℝ) (x y : EuclideanSpace ℝ (Fin d)) : ℝ := (c ^ 2 + ‖x - y‖ ^ 2) ^ β

theorem imqKernel_def (c β : ℝ) :
    imqKernel (d := d) c β = fun x y ↦ (c ^ 2 + ‖x - y‖ ^ 2) ^ β := by rfl

@[simp, grind =]
theorem imqKernel_apply (c β : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    imqKernel c β x y = (c ^ 2 + ‖x - y‖ ^ 2) ^ β := by rfl

/-- Primal pullback of the IMQ kernel along a mirror gradient `∇Ψ`,
`k(θ, θ') = (c² + ‖∇Ψ(θ) - ∇Ψ(θ')‖²) ^ β`. -/
def imqPullbackKernel (Ψ : EuclideanSpace ℝ (Fin d) → ℝ) (c β : ℝ)
    (θ θ' : EuclideanSpace ℝ (Fin d)) : ℝ :=
  imqKernel c β (gradient Ψ θ) (gradient Ψ θ')

theorem imqPullbackKernel_def (Ψ : EuclideanSpace ℝ (Fin d) → ℝ) (c β : ℝ) :
    imqPullbackKernel Ψ c β = fun θ θ' ↦ imqKernel c β (gradient Ψ θ) (gradient Ψ θ') := by rfl

@[simp, grind =]
theorem imqPullbackKernel_apply (Ψ : EuclideanSpace ℝ (Fin d) → ℝ) (c β : ℝ)
    (θ θ' : EuclideanSpace ℝ (Fin d)) :
    imqPullbackKernel Ψ c β θ θ' = (c ^ 2 + ‖gradient Ψ θ - gradient Ψ θ'‖ ^ 2) ^ β := by rfl

/-- Under `IsMirrorMap Ω Ψ ΨStar K`, composing `imqPullbackKernel Ψ c β` with `(∇Ψ*, ∇Ψ*)` recovers
`imqKernel c β` everywhere on `ℝ^d × ℝ^d`: `k(∇Ψ*(x), ∇Ψ*(y)) = (c² + ‖x - y‖²) ^ β`. -/
theorem imqPullbackKernel_gradient_psiStar
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {Ψ ΨStar : EuclideanSpace ℝ (Fin d) → ℝ} {K : ℝ}
    (hΨ : IsMirrorMap Ω Ψ ΨStar K) (c β : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    imqPullbackKernel Ψ c β (gradient ΨStar x) (gradient ΨStar y) = imqKernel c β x y := by
  simp [hΨ.gradient_psi_gradient_psiStar]

/-- For the Euclidean quadratic mirror potential `Ψ(θ) = ‖θ‖² / 2`, `imqPullbackKernel` coincides
with `imqKernel`. -/
theorem imqPullbackKernel_halfNormSq_eq (c β : ℝ) :
    imqPullbackKernel (fun θ : EuclideanSpace ℝ (Fin d) ↦ ‖θ‖ ^ 2 / 2) c β = imqKernel c β := by
  have hgrad : ∀ θ : EuclideanSpace ℝ (Fin d),
      gradient (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2 / 2) θ = θ := fun θ ↦ by
    have h := TauCeti.hasGradientAt_mul_norm_sq_add 1 0 θ
    have hfun : (fun y : EuclideanSpace ℝ (Fin d) ↦ 1 / 2 * ‖y‖ ^ 2 + 0) =
        fun y ↦ ‖y‖ ^ 2 / 2 := by ext y; ring
    rw [hfun, one_smul] at h; exact h.gradient
  ext θ θ'; simp [hgrad]

/-- Diagonal value of the IMQ kernel: `imqKernel c β x x = (c ^ 2) ^ β`. -/
theorem imqKernel_diag_eq (c β : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    imqKernel c β x x = (c ^ 2) ^ β := by simp

/-- Diagonal value of the primal pullback IMQ kernel:
`imqPullbackKernel Ψ c β θ θ = (c ^ 2) ^ β`. -/
theorem imqPullbackKernel_diag_eq (Ψ : EuclideanSpace ℝ (Fin d) → ℝ) (c β : ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) : imqPullbackKernel Ψ c β θ θ = (c ^ 2) ^ β := by simp

private theorem hasFDerivAt_const_add_norm_sub_sq_right (c : ℝ)
    (u y : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun v : EuclideanSpace ℝ (Fin d) ↦ c ^ 2 + ‖u - v‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ (y - u)) y := by
  have hsub := (hasFDerivAt_const (𝕜 := ℝ) u y).fun_sub (hasFDerivAt_id (𝕜 := ℝ) y)
  have hsq : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) ↦ c ^ 2 + ‖w‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ (u - y)) (u - y) := by
    simpa [two_nsmul, two_smul] using
      (hasStrictFDerivAt_norm_sq (u - y)).hasFDerivAt.const_add (c ^ 2)
  have hclm : ((2 : ℝ) • innerSL ℝ (u - y)).comp
      (0 - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) =
      (2 : ℝ) • innerSL ℝ (y - u) := by
    ext w; simp only [ContinuousLinearMap.comp_apply, zero_sub, neg_apply,
      ContinuousLinearMap.id_apply, smul_apply, innerSL_apply_apply, inner_neg_right,
      inner_sub_left, smul_eq_mul]; ring
  exact hclm ▸ (hsq.comp y hsub)

private theorem hasFDerivAt_const_add_norm_sub_sq_left (c : ℝ)
    (x u : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ c ^ 2 + ‖z - x‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ (u - x)) u := by
  have hsub := (hasFDerivAt_id (𝕜 := ℝ) u).fun_sub (hasFDerivAt_const (𝕜 := ℝ) x u)
  have hsq : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) ↦ c ^ 2 + ‖w‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ (u - x)) (u - x) := by
    simpa [two_nsmul, two_smul] using
      (hasStrictFDerivAt_norm_sq (u - x)).hasFDerivAt.const_add (c ^ 2)
  have hcomp := hsq.comp u hsub
  change HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ c ^ 2 + ‖z - x‖ ^ 2) _ u at hcomp
  have hclm : ((2 : ℝ) • innerSL ℝ (u - x)).comp
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - 0) =
      (2 : ℝ) • innerSL ℝ (u - x) := by ext w; simp
  rwa [hclm] at hcomp

private theorem hasFDerivAt_imqKernel_right {c : ℝ} (hc : 0 < c) (β : ℝ)
    (u y : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun v : EuclideanSpace ℝ (Fin d) ↦ imqKernel c β u v)
      ((2 * β * (c ^ 2 + ‖u - y‖ ^ 2) ^ (β - 1)) • innerSL ℝ (y - u)) y := by
  have hpos : 0 < c ^ 2 + ‖u - y‖ ^ 2 := by positivity
  have hrpow := Real.hasDerivAt_rpow_const (p := β) (Or.inl hpos.ne')
  have hcomp := hrpow.comp_hasFDerivAt y (hasFDerivAt_const_add_norm_sub_sq_right c u y)
  change HasFDerivAt (fun v : EuclideanSpace ℝ (Fin d) ↦ imqKernel c β u v) _ y at hcomp
  have hclm : (β * (c ^ 2 + ‖u - y‖ ^ 2) ^ (β - 1)) • ((2 : ℝ) • innerSL ℝ (y - u)) =
      (2 * β * (c ^ 2 + ‖u - y‖ ^ 2) ^ (β - 1)) • innerSL ℝ (y - u) := by
    ext w; simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]; ring
  rwa [hclm] at hcomp

/-- Exact diagonal mixed partial derivative formula for `imqPullbackKernel Ψ c β` at any interior
point `θ ∈ interior Ω` under `IsMirrorMap Ω Ψ ΨStar K` and `0 < c`:
`∂_u ∂_v k(u, v)|_{u = v = θ} (w₁, w₂) = -2 * β * (c ^ 2) ^ (β - 1) * ⟪∇²Ψ(θ) w₁, ∇²Ψ(θ) w₂⟫`. -/
theorem imqPullbackKernel_mixed_partial_eq
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {Ψ ΨStar : EuclideanSpace ℝ (Fin d) → ℝ} {K c : ℝ}
    (hΨ : IsMirrorMap Ω Ψ ΨStar K) (hc : 0 < c) (β : ℝ)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ interior Ω)
    (w₁ w₂ : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun u ↦ fderiv ℝ (fun v ↦ imqPullbackKernel Ψ c β u v) θ w₂) θ w₁ =
      -2 * β * (c ^ 2) ^ (β - 1) *
        ⟪fderiv ℝ (gradient Ψ) θ w₁, fderiv ℝ (gradient Ψ) θ w₂⟫_ℝ := by
  let E := EuclideanSpace ℝ (Fin d)
  have hgrad_fd : HasFDerivAt (gradient Ψ) (fderiv ℝ (gradient Ψ) θ) θ := by
    have h' := (hΨ.contDiffAt_psi hθ).hasFDerivAt_gradient; rwa [← TauCeti.fderiv_gradient] at h'
  let z₂ := fderiv ℝ (gradient Ψ) θ w₂
  have h1 : (fun u : E ↦ fderiv ℝ (fun v ↦ imqPullbackKernel Ψ c β u v) θ w₂) =
      fun u ↦ (2 * β * (c ^ 2 + ‖gradient Ψ u - gradient Ψ θ‖ ^ 2) ^ (β - 1)) *
        ⟪gradient Ψ θ - gradient Ψ u, z₂⟫_ℝ := by
    ext u
    have hcomp : HasFDerivAt (fun v ↦ imqPullbackKernel Ψ c β u v) _ θ :=
      (hasFDerivAt_imqKernel_right hc β (gradient Ψ u) (gradient Ψ θ)).comp θ hgrad_fd
    rw [hcomp.fderiv]
    simp only [ContinuousLinearMap.comp_apply, smul_apply, innerSL_apply_apply, smul_eq_mul, z₂]
  have hpos : 0 < c ^ 2 + ‖gradient Ψ θ - gradient Ψ θ‖ ^ 2 := by positivity
  have hg₁ : DifferentiableAt ℝ
      (fun u : E ↦ 2 * β * (c ^ 2 + ‖gradient Ψ u - gradient Ψ θ‖ ^ 2) ^ (β - 1)) θ :=
    (((Real.hasDerivAt_rpow_const (p := β - 1) (Or.inl hpos.ne')).comp_hasFDerivAt θ
      ((hasFDerivAt_const_add_norm_sub_sq_left c (gradient Ψ θ) (gradient Ψ θ)).comp θ
        hgrad_fd)).const_mul (2 * β)).differentiableAt
  have hg₂ : HasFDerivAt (fun u : E ↦ ⟪gradient Ψ θ - gradient Ψ u, z₂⟫_ℝ)
      ((innerSL ℝ z₂).comp (0 - fderiv ℝ (gradient Ψ) θ)) θ := by
    have hfun : (fun u : E ↦ ⟪gradient Ψ θ - gradient Ψ u, z₂⟫_ℝ) =
        (innerSL ℝ z₂) ∘ fun u ↦ gradient Ψ θ - gradient Ψ u := by ext u; simp [real_inner_comm]
    rw [hfun]
    exact (innerSL ℝ z₂).hasFDerivAt.comp θ ((hasFDerivAt_const (gradient Ψ θ) θ).fun_sub hgrad_fd)
  rw [h1, (hg₁.hasFDerivAt.fun_mul hg₂).fderiv]
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
    inner_zero_left, zero_smul, smul_apply, ContinuousLinearMap.comp_apply,
    zero_sub, neg_apply, innerSL_apply_apply, map_neg, smul_eq_mul, z₂]
  rw [real_inner_comm]; ring

/-- Exact diagonal mixed partial derivative formula for `imqKernel`: for `0 < c`, `β : ℝ`,
`x ∈ ℝ^d`, and `i, j : Fin d`, `∂_{u_i} ∂_{v_j} imqKernel c β u v |_{u = v = x}` equals
`-2 * β * (c ^ 2) ^ (β - 1)` if `i = j` and `0` otherwise. -/
theorem imqKernel_mixed_partial_eq {c : ℝ} (hc : 0 < c) (β : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    fderiv ℝ (fun u ↦ fderiv ℝ (fun v ↦ imqKernel c β u v) x
      (EuclideanSpace.basisFun (Fin d) ℝ j)) x
      (EuclideanSpace.basisFun (Fin d) ℝ i) =
      if i = j then -2 * β * (c ^ 2) ^ (β - 1) else 0 := by
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  rw [← imqPullbackKernel_halfNormSq_eq (d := d) c β,
    imqPullbackKernel_mixed_partial_eq (isMirrorMap_halfNormSq d) hc β
      (by simp [interior_univ]) (e i) (e j),
    fderiv_gradient_halfNormSq]
  simp only [ContinuousLinearMap.id_apply]
  split_ifs with hij
  · subst hij; rw [real_inner_self_eq_norm_sq, e.orthonormal.1 i]; ring
  · rw [e.orthonormal.2 hij, mul_zero]

/-- Uniform positive bound on the diagonal mixed partial derivatives of `imqKernel` on `ℝ^d` for
`0 < c` and `β ∈ (-1, 0)`: `-2 * β * (c ^ 2) ^ (β - 1) > 0` and every `(i, j)` diagonal mixed
partial derivative is bounded above by `-2 * β * (c ^ 2) ^ (β - 1)`. -/
theorem imqKernel_mixed_partial_le {c β : ℝ} (hc : 0 < c) (hβ : β ∈ Set.Ioo (-1 : ℝ) 0)
    (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    0 < -2 * β * (c ^ 2) ^ (β - 1) ∧
    fderiv ℝ (fun u ↦ fderiv ℝ (fun v ↦ imqKernel c β u v) x
      (EuclideanSpace.basisFun (Fin d) ℝ j)) x
      (EuclideanSpace.basisFun (Fin d) ℝ i) ≤ -2 * β * (c ^ 2) ^ (β - 1) := by
  have hpos : 0 < -2 * β * (c ^ 2) ^ (β - 1) :=
    mul_pos (by linarith [hβ.2]) (Real.rpow_pos_of_pos (sq_pos_of_pos hc) (β - 1))
  refine ⟨hpos, ?_⟩
  rw [imqKernel_mixed_partial_eq hc β x i j]; split_ifs; exacts [le_rfl, hpos.le]

/-- Primal boundedness of `imqPullbackKernel` under bounded mirror Hessian: if
`IsMirrorMap Ω Ψ ΨStar K` holds and `‖∇²Ψ(θ)‖_op ≤ M` for all `θ ∈ interior Ω`, then for `0 < c`
and `β ∈ (-1, 0)`, `imqPullbackKernel Ψ c β θ θ ≤ ((c ^ 2) ^ (β / 2)) ^ 2` and every diagonal
mixed partial derivative is bounded above by `-2 * β * (c ^ 2) ^ (β - 1) * M ^ 2`. -/
theorem imqPullbackKernel_mixed_partial_le_of_hessian_bounded
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {Ψ ΨStar : EuclideanSpace ℝ (Fin d) → ℝ}
    {K c β M : ℝ} (hΨ : IsMirrorMap Ω Ψ ΨStar K) (hc : 0 < c) (hβ : β ∈ Set.Ioo (-1 : ℝ) 0)
    (hM : ∀ θ ∈ interior Ω, ‖fderiv ℝ (gradient Ψ) θ‖ ≤ M)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ interior Ω) (i j : Fin d) :
    imqPullbackKernel Ψ c β θ θ ≤ ((c ^ 2) ^ (β / 2)) ^ 2 ∧
    fderiv ℝ (fun u ↦ fderiv ℝ (fun v ↦ imqPullbackKernel Ψ c β u v) θ
      (EuclideanSpace.basisFun (Fin d) ℝ j)) θ
      (EuclideanSpace.basisFun (Fin d) ℝ i) ≤ -2 * β * (c ^ 2) ^ (β - 1) * M ^ 2 := by
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  have hdiag : imqPullbackKernel Ψ c β θ θ = ((c ^ 2) ^ (β / 2)) ^ 2 := by
    rw [imqPullbackKernel_diag_eq, ← Real.rpow_natCast ((c ^ 2) ^ (β / 2)) 2,
      ← Real.rpow_mul (sq_nonneg c)]; congr 1; ring
  refine ⟨hdiag.le, ?_⟩
  rw [imqPullbackKernel_mixed_partial_eq hΨ hc β hθ (e i) (e j)]
  have hcoeff_pos : 0 < -2 * β * (c ^ 2) ^ (β - 1) :=
    mul_pos (by linarith [hβ.2]) (Real.rpow_pos_of_pos (sq_pos_of_pos hc) (β - 1))
  have hop := hM θ hθ
  have hn : ∀ k : Fin d, ‖fderiv ℝ (gradient Ψ) θ (e k)‖ ≤ M := fun k ↦
    ((fderiv ℝ (gradient Ψ) θ).le_opNorm (e k)).trans
      (by rw [e.orthonormal.1 k, mul_one]; exact hop)
  have hinner_le : ⟪fderiv ℝ (gradient Ψ) θ (e i), fderiv ℝ (gradient Ψ) θ (e j)⟫_ℝ ≤ M ^ 2 :=
    (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
      ((mul_le_mul (hn i) (hn j) (norm_nonneg _) ((norm_nonneg _).trans hop)).trans_eq
        (sq M).symm))
  exact mul_le_mul_of_nonneg_left hinner_le hcoeff_pos.le

/-- On `interior (probabilitySimplexSub 1)`, the diagonal mixed partial derivative of
`imqPullbackKernel (simplexNegEntropy 1) c β` equals
`-2 * β * (c ^ 2) ^ (β - 1) * ((θ 0 * (1 - θ 0))⁻¹) ^ 2`. -/
theorem imqPullbackKernel_mixed_partial_simplex_dim_one
    {c : ℝ} (hc : 0 < c) (β : ℝ) {θ : EuclideanSpace ℝ (Fin 1)}
    (hθ : θ ∈ interior (probabilitySimplexSub 1)) :
    fderiv ℝ (fun u ↦ fderiv ℝ
      (fun v ↦ imqPullbackKernel (simplexNegEntropy 1) c β u v) θ
      (EuclideanSpace.basisFun (Fin 1) ℝ 0)) θ
      (EuclideanSpace.basisFun (Fin 1) ℝ 0) =
      -2 * β * (c ^ 2) ^ (β - 1) * ((θ 0 * (1 - θ 0))⁻¹) ^ 2 := by
  let e := EuclideanSpace.basisFun (Fin 1) ℝ
  have hΨ := isMirrorMap_simplexNegEntropy 1
  rw [imqPullbackKernel_mixed_partial_eq hΨ hc β hθ (e 0) (e 0)]
  let A := fderiv ℝ (gradient (simplexNegEntropy 1)) θ
  let B := fderiv ℝ (gradient (simplexLogSumExp 1)) (gradient (simplexNegEntropy 1) θ)
  have hBe0 : B (e 0) 0 = θ 0 * (1 - θ 0) := by
    simpa only [jacobianMatrix_apply] using jacobianMatrix_simplexInvHessian_dim_one hθ
  have hAe0_vec : A (e 0) = (A (e 0) 0) • e 0 := by
    ext i; fin_cases i; simp [e, EuclideanSpace.basisFun_apply, EuclideanSpace.single]
  have hmul_one : (A (e 0) 0) * (θ 0 * (1 - θ 0)) = 1 := by
    have hid := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0)
      (congrArg (fun L : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) ↦ L (e 0))
        (hΨ.hessianStar_comp_hessian hθ))
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hid
    rw [hAe0_vec, map_smul, PiLp.smul_apply, smul_eq_mul, hBe0] at hid
    have he00 : (e 0) 0 = 1 := by simp [e, EuclideanSpace.basisFun_apply, EuclideanSpace.single]
    linarith
  rw [hAe0_vec, eq_inv_of_mul_eq_one_left hmul_one, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, e.orthonormal.1 0, one_pow, mul_one]; ring

/-- On `probabilitySimplexSub 1` with mirror map `(simplexNegEntropy 1, simplexLogSumExp 1)`, for
every `c > 0`, `β ∈ (-1, 0)`, and `B₂ : ℝ`, the pullback kernel satisfies
`k(∇Ψ*(x), ∇Ψ*(y)) = (c² + ‖x - y‖²) ^ β` while its diagonal mixed partial derivative exceeds
`B₂ ^ 2` at an explicit interior point `θ ∈ interior (probabilitySimplexSub 1)`. -/
theorem not_bounded_imqPullbackKernel_simplex_dim_one
    {c β : ℝ} (hc : 0 < c) (hβ : β ∈ Set.Ioo (-1 : ℝ) 0) (B₂ : ℝ) :
    IsMirrorMap (probabilitySimplexSub 1) (simplexNegEntropy 1) (simplexLogSumExp 1) 1 ∧
    (∀ x y : EuclideanSpace ℝ (Fin 1),
      imqPullbackKernel (simplexNegEntropy 1) c β
        (gradient (simplexLogSumExp 1) x) (gradient (simplexLogSumExp 1) y) =
        imqKernel c β x y) ∧
    ∃ θ ∈ interior (probabilitySimplexSub 1),
      B₂ ^ 2 <
        fderiv ℝ (fun u ↦ fderiv ℝ
          (fun v ↦ imqPullbackKernel (simplexNegEntropy 1) c β u v) θ
          (EuclideanSpace.basisFun (Fin 1) ℝ 0)) θ
          (EuclideanSpace.basisFun (Fin 1) ℝ 0) := by
  have hΨ := isMirrorMap_simplexNegEntropy 1
  refine ⟨hΨ, imqPullbackKernel_gradient_psiStar hΨ c β, ?_⟩
  set C₀ : ℝ := -2 * β * (c ^ 2) ^ (β - 1)
  have hC₀_pos : 0 < C₀ :=
    mul_pos (by linarith [hβ.2]) (Real.rpow_pos_of_pos (sq_pos_of_pos hc) (β - 1))
  have hsqrt_pos : 0 < Real.sqrt C₀ := Real.sqrt_pos.mpr hC₀_pos
  set M : ℝ := max (|B₂| / Real.sqrt C₀ + 1) 2
  have hM_ge2 : 2 ≤ M := le_max_right _ _
  have hM_pos : 0 < M := by linarith
  set t : ℝ := M⁻¹
  have ht_pos : 0 < t := inv_pos.mpr hM_pos
  have ht_lt1 : t < 1 := by linarith [(inv_le_inv₀ hM_pos zero_lt_two).mpr hM_ge2]
  let θ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ t)
  have hθ_mem : θ ∈ interior (probabilitySimplexSub 1) := by
    rw [interior_probabilitySimplexSub 1]; exact ⟨fun _ ↦ ht_pos, by simpa [θ] using ht_lt1⟩
  refine ⟨θ, hθ_mem, ?_⟩
  rw [imqPullbackKernel_mixed_partial_simplex_dim_one hc β hθ_mem, show θ 0 = t from rfl]
  have hprod_pos : 0 < t * (1 - t) := mul_pos ht_pos (sub_pos.mpr ht_lt1)
  have hinv_gt_M : M < (t * (1 - t))⁻¹ := by
    simpa only [t, inv_inv] using
      (inv_lt_inv₀ ht_pos hprod_pos).mpr (by nlinarith : t * (1 - t) < t)
  have hB_lt_inv : |B₂| / Real.sqrt C₀ < (t * (1 - t))⁻¹ :=
    ((lt_add_one _).trans_le (le_max_left _ _)).trans hinv_gt_M
  have hsq_lt : (|B₂| / Real.sqrt C₀) ^ 2 < ((t * (1 - t))⁻¹) ^ 2 :=
    pow_lt_pow_left₀ hB_lt_inv (div_nonneg (abs_nonneg B₂) hsqrt_pos.le) two_ne_zero
  calc B₂ ^ 2 = C₀ * (|B₂| / Real.sqrt C₀) ^ 2 := by
          rw [div_pow, sq_abs, Real.sq_sqrt hC₀_pos.le]; field_simp [hC₀_pos.ne']
    _ < C₀ * ((t * (1 - t))⁻¹) ^ 2 := mul_lt_mul_of_pos_left hsq_lt hC₀_pos

/-- Arbitrary-dimension counterexample (`0 < d`): on `probabilitySimplexSub d` with mirror map
`(simplexNegEntropy d, simplexLogSumExp d)`, for every `c > 0`, `β ∈ (-1, 0)`, and `B₂ : ℝ`, the
pullback kernel satisfies `k(∇Ψ*(x), ∇Ψ*(y)) = (c² + ‖x - y‖²) ^ β` while its `(0, 0)` diagonal
mixed partial exceeds `B₂ ^ 2` at an interior point `θ ∈ interior (probabilitySimplexSub d)`. -/
theorem not_bounded_imqPullbackKernel_simplex
    (hd : 0 < d) {c β : ℝ} (hc : 0 < c) (hβ : β ∈ Set.Ioo (-1 : ℝ) 0) (B₂ : ℝ) :
    let i₀ : Fin d := ⟨0, hd⟩
    IsMirrorMap (probabilitySimplexSub d) (simplexNegEntropy d) (simplexLogSumExp d) 1 ∧
    (∀ x y : EuclideanSpace ℝ (Fin d),
      imqPullbackKernel (simplexNegEntropy d) c β
        (gradient (simplexLogSumExp d) x) (gradient (simplexLogSumExp d) y) =
        imqKernel c β x y) ∧
    ∃ θ ∈ interior (probabilitySimplexSub d),
      B₂ ^ 2 <
        fderiv ℝ (fun u ↦ fderiv ℝ
          (fun v ↦ imqPullbackKernel (simplexNegEntropy d) c β u v) θ
          (EuclideanSpace.basisFun (Fin d) ℝ i₀)) θ
          (EuclideanSpace.basisFun (Fin d) ℝ i₀) := by
  intro i₀
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  have hΨ := isMirrorMap_simplexNegEntropy d
  refine ⟨hΨ, imqPullbackKernel_gradient_psiStar hΨ c β, ?_⟩
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  set C₀ : ℝ := -2 * β * (c ^ 2) ^ (β - 1)
  have hC₀_pos : 0 < C₀ :=
    mul_pos (by linarith [hβ.2]) (Real.rpow_pos_of_pos (sq_pos_of_pos hc) (β - 1))
  have hsqrt_pos : 0 < Real.sqrt C₀ := Real.sqrt_pos.mpr hC₀_pos
  set M : ℝ := max (|B₂| / Real.sqrt C₀ + 1) 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set t : ℝ := min (2 * M)⁻¹ (2 * (d : ℝ))⁻¹
  have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
  have ht_le_M : t ≤ (2 * M)⁻¹ := min_le_left _ _
  have ht_le_d : t ≤ (2 * (d : ℝ))⁻¹ := min_le_right _ _
  have hdt_le : (d : ℝ) * t ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left ht_le_d hd_pos.le).trans_eq (by field_simp [hd_pos.ne'])
  let θ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ ↦ t)
  have hθ_mem : θ ∈ interior (probabilitySimplexSub d) := by
    rw [interior_probabilitySimplexSub d]
    refine ⟨fun _ ↦ ht_pos, ?_⟩
    have hsum : ∑ _i : Fin d, t = (d : ℝ) * t := by simp
    dsimp [θ]; linarith
  refine ⟨θ, hθ_mem, ?_⟩
  rw [imqPullbackKernel_mixed_partial_eq hΨ hc β hθ_mem (e i₀) (e i₀)]
  let A := fderiv ℝ (gradient (simplexNegEntropy d)) θ
  let B := fderiv ℝ (gradient (simplexLogSumExp d)) (gradient (simplexNegEntropy d) θ)
  let w := A (e i₀)
  have hBw_eq : (B w) i₀ = 1 := by
    have hid := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i₀)
      (congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) ↦ L (e i₀))
        (hΨ.hessianStar_comp_hessian hθ_mem))
    simpa [B, w, e, EuclideanSpace.basisFun_apply, EuclideanSpace.single] using hid
  have hBw_inner : (B w) i₀ = t * ⟪e i₀ - θ, w⟫_ℝ := by
    have hw_sum : w = ∑ k : Fin d, w k • e k := by
      ext k; simp [e, EuclideanSpace.basisFun_apply, Pi.single_apply]
    have happ : (B w) i₀ = ∑ k : Fin d,
        jacobianMatrix (gradient (simplexLogSumExp d)) (gradient (simplexNegEntropy d) θ) i₀ k *
          w k := by
      conv_lhs => rw [hw_sum]
      simp only [map_sum, map_smul, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, jacobianMatrix_apply, B, e, mul_comm]
    rw [happ, PiLp.inner_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [jacobianMatrix_gradient_simplexLogSumExp_comp hθ_mem i₀ k]
    have hei₀ : (e i₀) k = if i₀ = k then 1 else 0 := by
      simp [e, EuclideanSpace.basisFun_apply, EuclideanSpace.single, PiLp.single_apply, eq_comm]
    simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply, hei₀, θ]; split_ifs <;> ring
  have hθ_norm_le : ‖θ‖ ≤ 1 := by
    have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
    have hsq : ‖θ‖ ^ 2 ≤ 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; dsimp [θ]
      have hs : ∑ _i : Fin d, |t| ^ 2 = (d : ℝ) * t ^ 2 := by simp [abs_of_pos ht_pos]
      rw [hs]
      have hdt2 : (d : ℝ) * t ^ 2 ≤ ((d : ℝ) * t) ^ 2 := by nlinarith [sq_nonneg t]
      nlinarith
    nlinarith [norm_nonneg θ]
  have hv_norm : ‖e i₀ - θ‖ ≤ 2 :=
    (norm_sub_le (e i₀) θ).trans (by linarith [e.orthonormal.1 i₀])
  have h1_le : 1 ≤ 2 * t * ‖w‖ := by
    have hcs := abs_real_inner_le_norm (e i₀ - θ) w
    have hle1 : ⟪e i₀ - θ, w⟫_ℝ ≤ 2 * ‖w‖ :=
      (le_abs_self _).trans (hcs.trans (mul_le_mul_of_nonneg_right hv_norm (norm_nonneg w)))
    have hle2 := mul_le_mul_of_nonneg_left hle1 ht_pos.le
    linarith [hBw_eq.symm.trans hBw_inner]
  have hM_le_w : M ≤ ‖w‖ := by
    have h2t : 2 * t ≤ M⁻¹ := by
      have h := mul_le_mul_of_nonneg_left ht_le_M zero_le_two
      rwa [show 2 * (2 * M)⁻¹ = M⁻¹ by field_simp [hM_pos.ne']] at h
    have h1_le_Mw : 1 ≤ M⁻¹ * ‖w‖ := h1_le.trans (mul_le_mul_of_nonneg_right h2t (norm_nonneg w))
    have hmul := mul_le_mul_of_nonneg_left h1_le_Mw hM_pos.le
    rwa [mul_one, ← mul_assoc, mul_inv_cancel₀ hM_pos.ne', one_mul] at hmul
  have hB_lt_w : |B₂| / Real.sqrt C₀ < ‖w‖ :=
    ((lt_add_one _).trans_le (le_max_left _ _)).trans_le hM_le_w
  have hsq_lt : (|B₂| / Real.sqrt C₀) ^ 2 < ‖w‖ ^ 2 :=
    pow_lt_pow_left₀ hB_lt_w (div_nonneg (abs_nonneg B₂) hsqrt_pos.le) two_ne_zero
  rw [real_inner_self_eq_norm_sq]
  calc B₂ ^ 2 = C₀ * (|B₂| / Real.sqrt C₀) ^ 2 := by
          rw [div_pow, sq_abs, Real.sq_sqrt hC₀_pos.le]; field_simp [hC₀_pos.ne']
    _ < C₀ * ‖w‖ ^ 2 := mul_lt_mul_of_pos_left hsq_lt hC₀_pos

end IMQKernel

end Papers.arxiv_2206_09709

end
