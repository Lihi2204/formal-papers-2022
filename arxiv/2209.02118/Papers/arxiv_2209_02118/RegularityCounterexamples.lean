module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gulcin Dinc Yalcin and Refail Kasimbeyli,
   "On radially epidifferentiable functions and regularity conditions in nonconvex optimization",
   arXiv:2209.02118 (v1, 2022-09-05), https://arxiv.org/abs/2209.02118. Original paper copyright
   (c) 2022 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4 (licensed
   under Apache-2.0); no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.RadialEpiderivative
public import PaperLib.Optimization.VariationalAnalysis.Subderivative
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.lpSpace

import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Sharpness Counterexamples for Nonconvex Regularity Characterizations

Formalization of the two sharpness counterexamples accompanying Section 4 of
Gulcin Dinc Yalcin and Refail Kasimbeyli, *On radially epidifferentiable functions and regularity
conditions in nonconvex optimization* (`arXiv:2209.02118v1`,
`gdy_rk_radial_epiderivatives_05_09_2022.tex`), proved under
standard Lean axioms:

- **Planar cusp counterexample (`cuspFun`, `disproof_radepidereqdirder_dim_two`)**: On
  `EuclideanSpace ℝ (Fin 2)`, the nonnegative axis-supported cusp `cuspFun p = |p 1|` when
  `p 0 = 0` and `0` otherwise has finite directional derivatives `dirDeriv cuspFun 0 h = cuspFun h`,
  vanishing Rockafellar subderivatives and radial epiderivatives in every direction at `0`, and
  satisfies `dirDeriv cuspFun 0 (x - 0) ≤ cuspFun x - cuspFun 0` for all `x`, yet fails
  lower semicontinuity of `dirDeriv cuspFun 0` and satisfies
  `rockafellarSubderiv ... 0 (0, 1) = 0 ≠ 1 = dirDeriv cuspFun 0 (0, 1)`.
- **Infinite-dimensional Hilbert-space counterexample
  (`max_zero_discontinuous_linear_counterexample`, `disproof_radepidereqclarkeder_infiniteDim`)**:
  For any discontinuous linear functional `L` on a real seminormed space — instantiated concretely
  on the separable Hilbert space `lp (fun _ : ℕ ↦ ℝ) 2` — the convex function `x ↦ max 0 (L x)` has
  finite directional, Clarke directional, Rockafellar, and radial derivatives in every direction at
  `0` and satisfies `clarkeDirDeriv f 0 (x - 0) ≤ f x - f 0` everywhere, yet fails local Lipschitz
  continuity at `0` and satisfies `rockafellarSubderiv ... 0 e₀ = 0 < 1 = dirDeriv f 0 e₀`.

## Main declarations

- `Papers.arxiv_2209_02118.cuspFun`, `Papers.arxiv_2209_02118.cuspFun_def`,
  `Papers.arxiv_2209_02118.cuspFun_apply`.
- `Papers.arxiv_2209_02118.hasDirDerivAt_cuspFun_zero`,
  `Papers.arxiv_2209_02118.dirDeriv_cuspFun_zero`,
  `Papers.arxiv_2209_02118.rockafellarSubderiv_cuspFun_zero`,
  `Papers.arxiv_2209_02118.radialEpideriv_cuspFun_zero`,
  `Papers.arxiv_2209_02118.isRadiallyEpidifferentiableAt_cuspFun_zero`,
  `Papers.arxiv_2209_02118.not_lowerSemicontinuous_dirDeriv_cuspFun_zero`.
- `Papers.arxiv_2209_02118.disproof_radepidereqdirder_dim_two`.
- `Papers.arxiv_2209_02118.max_zero_discontinuous_linear_counterexample`,
  `Papers.arxiv_2209_02118.disproof_radepidereqclarkeder_infiniteDim`.

## Source correspondence

Anchored to `gdy_rk_radial_epiderivatives_05_09_2022.tex`
(`arXiv:2209.02118v1`, Section 4 , Theorem  on
lines 741–776 with equations `\eqref{radekclarkederdir}` and `\eqref{maindircondeqthm}`, and
Corollary  on lines 786–809 with equations `\eqref{radekdirder}` and
`\eqref{condradepidereqdirder}`).

## Formalization Notes

Documents the genuine-carrier counterexamples recorded in `Papers/arxiv_2209_02118/README.md`
(`## Formalization Notes`: infinite-dimensional failure of Theorem
without local Lipschitz continuity or finite dimensionality, and two-dimensional failure of
Corollary  without lower semicontinuity of the directional derivative).
-/

public section

open Filter Set VariationalAnalysis
open scoped Topology NNReal

namespace Papers.arxiv_2209_02118

/-! ### Planar Cusp Counterexample to Unconditional Directional-Derivative Regularity -/

section PlanarCuspCounterexample

/-- Planar axis-supported cusp function on `EuclideanSpace ℝ (Fin 2)` equal to `|p 1|` along the
vertical axis `p 0 = 0` and `0` everywhere off that axis. -/
noncomputable def cuspFun (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if p 0 = 0 then |p 1| else 0

/-- Unapplied definitional equation for `cuspFun`. -/
theorem cuspFun_def :
    cuspFun = fun p : EuclideanSpace ℝ (Fin 2) ↦ if p 0 = 0 then |p 1| else 0 := by
  rfl

/-- Pointwise evaluation formula for `cuspFun`. -/
@[simp]
theorem cuspFun_apply (p : EuclideanSpace ℝ (Fin 2)) :
    cuspFun p = if p 0 = 0 then |p 1| else 0 := by
  rfl

/-- Nonnegativity of `cuspFun` at every point of `EuclideanSpace ℝ (Fin 2)`. -/
theorem cuspFun_nonneg (p : EuclideanSpace ℝ (Fin 2)) : 0 ≤ cuspFun p := by
  rw [cuspFun_apply]
  split_ifs
  · exact abs_nonneg _
  · exact le_rfl

/-- Evaluation of `cuspFun` at the origin. -/
theorem cuspFun_zero : cuspFun 0 = 0 := by
  simp [cuspFun_apply]

/-- At the origin, `cuspFun` is positively homogeneous along rays and therefore has one-sided
directional derivative equal to `cuspFun h` in every direction `h`. -/
theorem hasDirDerivAt_cuspFun_zero (h : EuclideanSpace ℝ (Fin 2)) :
    HasDirDerivAt cuspFun (cuspFun h) 0 h := by
  rw [hasDirDerivAt_iff]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t (ht : 0 < t)
  by_cases h0 : h 0 = 0
  · simp [cuspFun_apply, h0, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos ht]
    field_simp [ht.ne']
  · have ht0 : t * h 0 ≠ 0 := mul_ne_zero ht.ne' h0
    simp [cuspFun_apply, h0, ht0, PiLp.smul_apply, smul_eq_mul]

/-- Explicit value of the one-sided directional derivative `dirDeriv cuspFun 0 h`. -/
theorem dirDeriv_cuspFun_zero (h : EuclideanSpace ℝ (Fin 2)) :
    dirDeriv cuspFun 0 h = cuspFun h :=
  (hasDirDerivAt_cuspFun_zero h).dirDeriv_eq

/-- In every direction `h`, the Rockafellar subderivative of `cuspFun` at `0` vanishes because
arbitrarily small horizontal perturbations move off the axis `p 0 = 0` where `cuspFun` is `0`. -/
theorem rockafellarSubderiv_cuspFun_zero (h : EuclideanSpace ℝ (Fin 2)) :
    rockafellarSubderiv (fun z ↦ (cuspFun z : EReal)) 0 h = 0 := by
  have hge : (0 : EReal) ≤ rockafellarSubderiv (fun z ↦ (cuspFun z : EReal)) 0 h := by
    rw [rockafellarSubderiv_coe]
    refine le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [prod_mem_prod univ_mem (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))] with p hp
    exact EReal.coe_nonneg.mpr
      (div_nonneg (by rw [cuspFun_zero, sub_zero]; exact cuspFun_nonneg _) hp.2.le)
  have hle : rockafellarSubderiv (fun z ↦ (cuspFun z : EReal)) 0 h ≤ 0 := by
    rw [← EReal.le_of_forall_lt_iff_le]
    intro ε hε
    rw [rockafellarSubderiv_coe]
    refine liminf_le_of_frequently_le' ?_
    rw [Filter.frequently_iff]
    intro S hS
    rw [Filter.mem_prod_iff] at hS
    rcases hS with ⟨U, hU, Q, hQ, hUQ⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hU
    obtain ⟨η, hη, hIoo⟩ := (nhdsGT_basis (0 : ℝ)).mem_iff.mp hQ
    let t : ℝ := η / 2
    have ht_pos : 0 < t := half_pos hη
    have htQ : t ∈ Q := hIoo ⟨ht_pos, half_lt_self hη⟩
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let s : ℝ := if h 0 = 0 then δ / 2 else 0
    let u : EuclideanSpace ℝ (Fin 2) := h + s • e₀
    have hu_mem : u ∈ U := hball <| by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg]
      · have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
        rw [he₀, mul_one]
        by_cases hh0 : h 0 = 0
        · simp [s, hh0, half_lt_self hδ]
        · simp [s, hh0, hδ]
      · by_cases hh0 : h 0 = 0
        · simp only [s, hh0, ↓reduceIte]
          exact (half_pos hδ).le
        · simp only [s, hh0, ↓reduceIte]
          exact le_rfl
    have hu0 : u 0 ≠ 0 := by
      by_cases hh0 : h 0 = 0
      · simp [u, s, e₀, hh0, hδ.ne']
      · simp [u, s, e₀, hh0]
    have htu0 : (0 + t • u) 0 ≠ 0 := by
      simpa [PiLp.smul_apply, smul_eq_mul] using mul_ne_zero ht_pos.ne' hu0
    refine ⟨(u, t), hUQ ⟨hu_mem, htQ⟩, ?_⟩
    rw [cuspFun_zero, cuspFun_apply, ite_eq_right_iff.mpr fun hcon ↦ absurd hcon htu0,
      sub_zero, zero_div, EReal.coe_zero]
    exact hε.le
  exact le_antisymm hle hge

/-- The radial epiderivative of `cuspFun` at `0` vanishes identically across all directions `h`. -/
theorem radialEpideriv_cuspFun_zero (h : EuclideanSpace ℝ (Fin 2)) :
    radialEpideriv (fun z ↦ (cuspFun z : EReal)) 0 h = 0 := by
  have hmin : IsMinOn (fun z : EuclideanSpace ℝ (Fin 2) ↦ (cuspFun z : EReal)) univ 0 := by
    intro x _
    change ((cuspFun 0 : ℝ) : EReal) ≤ (cuspFun x : EReal)
    rw [cuspFun_zero, EReal.coe_zero]
    exact EReal.coe_nonneg.mpr (cuspFun_nonneg x)
  have hge : 0 ≤ radialEpideriv (fun z ↦ (cuspFun z : EReal)) 0 h :=
    (isMinOn_univ_iff_forall_nonneg_radialEpideriv (f := fun z ↦ (cuspFun z : EReal))
      (EReal.coe_ne_bot _) (EReal.coe_ne_top _)).mp hmin h
  have hle : radialEpideriv (fun z ↦ (cuspFun z : EReal)) 0 h ≤ ((0 : ℝ) : EReal) := by
    rw [radialEpideriv_le_iff (f := fun z ↦ (cuspFun z : EReal))
      (EReal.coe_ne_bot _) (EReal.coe_ne_top _), EReal.toReal_coe, cuspFun_zero,
      mem_closedRadialCone_iff_exists_seq]
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let u : ℕ → EuclideanSpace ℝ (Fin 2) := fun n ↦
      if h 0 = 0 then h + (1 / ((n : ℝ) + 1)) • e₀ else h
    let t : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
    refine ⟨fun n ↦ (n : ℝ) + 1, fun n ↦ (t n • u n, 0), fun n ↦ by positivity, fun n ↦ ?_, ?_⟩
    · rw [mem_epigraph_iff]
      have htu0 : (t n • u n) 0 ≠ 0 := by
        have ht_pos : 0 < t n := by dsimp [t]; positivity
        have hu0 : u n 0 ≠ 0 := by
          by_cases hh0 : h 0 = 0
          · have hn_ne : (n : ℝ) + 1 ≠ 0 := by positivity
            simp [u, e₀, hh0, hn_ne]
          · simp [u, hh0]
        simpa [PiLp.smul_apply, smul_eq_mul] using mul_ne_zero ht_pos.ne' hu0
      rw [cuspFun_apply, ite_eq_right_iff.mpr fun hcon ↦ absurd hcon htu0]
    · have hu_tendsto : Tendsto u atTop (𝓝 h) := by
        by_cases hh0 : h 0 = 0
        · have hinv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
            tendsto_one_div_add_atTop_nhds_zero_nat
          have hsmul : Tendsto (fun n : ℕ ↦ h + (1 / ((n : ℝ) + 1)) • e₀) atTop
              (𝓝 (h + (0 : ℝ) • e₀)) :=
            tendsto_const_nhds.add (hinv.smul_const e₀)
          rw [zero_smul, add_zero] at hsmul
          exact hsmul.congr fun n ↦ by simp [u, hh0]
        · exact tendsto_const_nhds.congr fun n ↦ by simp [u, hh0]
      have hfst : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) • (t n • u n - 0)) atTop (𝓝 h) := by
        refine hu_tendsto.congr fun n ↦ ?_
        have hn_ne : (n : ℝ) + 1 ≠ 0 := by positivity
        rw [sub_zero, smul_smul]
        have hmul : ((n : ℝ) + 1) * t n = 1 := by dsimp [t]; field_simp [hn_ne]
        rw [hmul, one_smul]
      have hsnd : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * ((0 : ℝ) - 0)) atTop (𝓝 (0 : ℝ)) := by
        simp
      exact (hfst.prodMk_nhds hsnd).congr fun _ ↦ rfl
  exact le_antisymm (by simpa using hle) hge

/-- `cuspFun` is radially epidifferentiable at the origin. -/
theorem isRadiallyEpidifferentiableAt_cuspFun_zero :
    IsRadiallyEpidifferentiableAt (fun z ↦ (cuspFun z : EReal)) 0 := by
  rw [isRadiallyEpidifferentiableAt_iff]
  refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun h ↦ ?_⟩
  rw [radialEpideriv_cuspFun_zero]
  exact ⟨EReal.zero_ne_bot, EReal.zero_ne_top⟩

/-- The directional derivative `h ↦ dirDeriv cuspFun 0 h` is not lower semicontinuous on
`EuclideanSpace ℝ (Fin 2)` because `(1 / (n + 1), 1) → (0, 1)` with zero values while the value
at `(0, 1)` is `1`. -/
theorem not_lowerSemicontinuous_dirDeriv_cuspFun_zero :
    ¬ LowerSemicontinuous (dirDeriv cuspFun 0) := by
  intro hlsc
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have he₁_val : dirDeriv cuspFun 0 e₁ = 1 := by
    rw [dirDeriv_cuspFun_zero]
    simp [cuspFun_apply, e₁]
  have hopen : IsOpen (dirDeriv cuspFun 0 ⁻¹' Ioi (1 / 2 : ℝ)) :=
    hlsc.isOpen_preimage (1 / 2 : ℝ)
  have hmem : e₁ ∈ dirDeriv cuspFun 0 ⁻¹' Ioi (1 / 2 : ℝ) := by
    simp [he₁_val]
    norm_num
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen e₁ hmem
  let u : EuclideanSpace ℝ (Fin 2) := e₁ + (δ / 2) • e₀
  have hu_ball : u ∈ Metric.ball e₁ δ := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (half_pos hδ).le]
    have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
    rw [he₀, mul_one]
    exact half_lt_self hδ
  have hu_gt : (1 / 2 : ℝ) < dirDeriv cuspFun 0 u := hball hu_ball
  have hu0 : u 0 ≠ 0 := by
    simp [u, e₀, e₁, hδ.ne']
  rw [dirDeriv_cuspFun_zero, cuspFun_apply, ite_eq_right_iff.mpr fun hcon ↦ absurd hcon hu0]
    at hu_gt
  linarith

/-- Planar sharpness counterexample in dimension two: at `x₀ = 0`, `cuspFun` is radially
epidifferentiable, has finite directional derivatives `dirDeriv cuspFun 0 h = cuspFun h` and finite
Rockafellar subderivatives `0` in every direction `h`, and satisfies
`dirDeriv cuspFun 0 (x - 0) ≤ cuspFun x - cuspFun 0` for all `x`, yet along `e₁ = (0, 1)` we have
`rockafellarSubderiv ... 0 e₁ = 0 ≠ 1 = dirDeriv cuspFun 0 e₁`. -/
theorem disproof_radepidereqdirder_dim_two :
    IsRadiallyEpidifferentiableAt (fun z ↦ (cuspFun z : EReal)) 0 ∧
      (∀ h : EuclideanSpace ℝ (Fin 2), HasDirDerivAt cuspFun (cuspFun h) 0 h) ∧
      (∀ h : EuclideanSpace ℝ (Fin 2),
        rockafellarSubderiv (fun z ↦ (cuspFun z : EReal)) 0 h ≠ ⊥ ∧
          rockafellarSubderiv (fun z ↦ (cuspFun z : EReal)) 0 h ≠ ⊤) ∧
      (∀ x : EuclideanSpace ℝ (Fin 2),
        dirDeriv cuspFun 0 (x - 0) ≤ cuspFun x - cuspFun 0) ∧
      rockafellarSubderiv (fun z ↦ (cuspFun z : EReal)) 0 (EuclideanSpace.single 1 1) = 0 ∧
      dirDeriv cuspFun 0 (EuclideanSpace.single 1 1) = 1 ∧
      ¬ (∀ x : EuclideanSpace ℝ (Fin 2),
        rockafellarSubderiv (fun z ↦ (cuspFun z : EReal)) 0 (x - 0) =
          (dirDeriv cuspFun 0 (x - 0) : EReal)) := by
  have he₁ : dirDeriv cuspFun 0 (EuclideanSpace.single 1 1) = 1 := by
    rw [dirDeriv_cuspFun_zero]
    simp [cuspFun_apply]
  refine ⟨isRadiallyEpidifferentiableAt_cuspFun_zero, hasDirDerivAt_cuspFun_zero,
    fun h ↦ ?_, fun x ↦ ?_, rockafellarSubderiv_cuspFun_zero _, he₁, fun hbad ↦ ?_⟩
  · rw [rockafellarSubderiv_cuspFun_zero]
    exact ⟨EReal.zero_ne_bot, EReal.zero_ne_top⟩
  · rw [sub_zero, dirDeriv_cuspFun_zero, cuspFun_zero, sub_zero]
  · have hcon := hbad (EuclideanSpace.single 1 1)
    rw [sub_zero, rockafellarSubderiv_cuspFun_zero, he₁, EReal.coe_one] at hcon
    exact zero_ne_one hcon

end PlanarCuspCounterexample

/-! ### Infinite-Dimensional Hilbert Counterexample to Unconditional Clarke Regularity -/

section InfiniteDimHilbertCounterexample

private lemma exists_norm_le_one_lt_of_not_continuous {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {L : E →ₗ[ℝ] ℝ} (hL : ¬ Continuous L) (M : ℝ) :
    ∃ v : E, ‖v‖ ≤ 1 ∧ M < L v := by
  by_contra! hbd
  apply hL
  by_cases hzero : ∃ v : E, ‖v‖ = 0 ∧ L v ≠ 0
  · obtain ⟨v, hv_norm, hv_ne⟩ := hzero
    let t : ℝ := (M + 1) / L v
    have htv_norm : ‖t • v‖ ≤ 1 := by
      rw [norm_smul, hv_norm, mul_zero]
      exact zero_le_one
    have htv_val : L (t • v) = M + 1 := by
      rw [map_smul, smul_eq_mul]
      dsimp [t]
      field_simp [hv_ne]
    linarith [hbd (t • v) htv_norm]
  · push Not at hzero
    let B : ℝ := max M 0
    have hB_nn : 0 ≤ B := le_max_right M 0
    have hbound : ∀ x : E, ‖L x‖ ≤ B * ‖x‖ := fun x ↦ by
      rcases eq_or_lt_of_le (norm_nonneg x) with hx | hx
      · rw [← hx, hzero x hx.symm, norm_zero, mul_zero]
      · let u : E := (‖x‖⁻¹) • x
        have hu_norm : ‖u‖ = 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx.le), inv_mul_cancel₀ hx.ne']
        have hpos : L u ≤ B := (hbd u hu_norm.le).trans (le_max_left M 0)
        have hneg : -L u ≤ B := by
          have hnu : ‖-u‖ ≤ 1 := by rw [norm_neg, hu_norm]
          have h1 : L (-u) ≤ B := (hbd (-u) hnu).trans (le_max_left M 0)
          rwa [map_neg] at h1
        have habs : |L u| ≤ B := abs_le.mpr ⟨by linarith, hpos⟩
        have hx_eq : x = ‖x‖ • u := by
          dsimp [u]
          rw [smul_smul, mul_inv_cancel₀ hx.ne', one_smul]
        calc ‖L x‖
            = |L (‖x‖ • u)| := by rw [← hx_eq, Real.norm_eq_abs]
          _ = ‖x‖ * |L u| := by
              rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos hx]
          _ ≤ B * ‖x‖ := by
              rw [mul_comm]
              exact mul_le_mul_of_nonneg_right habs hx.le
    exact (L.mkContinuous B hbound).continuous

private lemma convexOn_max_zero_linear {E : Type*} [AddCommGroup E] [Module ℝ E]
    (L : E →ₗ[ℝ] ℝ) : ConvexOn ℝ Set.univ (fun x ↦ max 0 (L x)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  dsimp only
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, max_le_iff]
  exact ⟨by positivity, by
    nlinarith [mul_le_mul_of_nonneg_left (le_max_right 0 (L x)) ha,
      mul_le_mul_of_nonneg_left (le_max_right 0 (L y)) hb]⟩

private lemma hasDirDerivAt_max_zero_linear {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (L : E →ₗ[ℝ] ℝ) (h : E) :
    HasDirDerivAt (fun x ↦ max 0 (L x)) (max 0 (L h)) 0 h := by
  rw [hasDirDerivAt_iff]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t (ht : 0 < t)
  rw [zero_add, map_zero, max_self, sub_zero, map_smul, smul_eq_mul]
  have hmax : max 0 (t * L h) = t * max 0 (L h) := by
    rcases le_total (L h) 0 with hL | hL
    · rw [max_eq_left hL, mul_zero, max_eq_left (mul_nonpos_of_nonneg_of_nonpos ht.le hL)]
    · rw [max_eq_right hL, max_eq_right (mul_nonneg ht.le hL)]
  rw [hmax, mul_div_cancel_left₀ _ ht.ne']

private lemma clarkeDirDeriv_max_zero_linear {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (L : E →ₗ[ℝ] ℝ) (h : E) :
    clarkeDirDeriv (fun x ↦ max 0 (L x)) 0 h = ((max 0 (L h) : ℝ) : EReal) := by
  refine le_antisymm ?_ (hasDirDerivAt_max_zero_linear L h).le_clarkeDirDeriv
  rw [clarkeDirDeriv_def]
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [prod_mem_prod univ_mem (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))] with p hp
  rw [EReal.coe_le_coe_iff, div_le_iff₀ hp.2, map_add, map_smul, smul_eq_mul]
  have h1 : max 0 (L p.1 + p.2 * L h) ≤ max 0 (L p.1) + p.2 * max 0 (L h) := by
    rw [max_le_iff]
    exact ⟨add_nonneg (le_max_left _ _) (mul_nonneg hp.2.le (le_max_left _ _)),
      add_le_add (le_max_right _ _) (mul_le_mul_of_nonneg_left (le_max_right _ _) hp.2.le)⟩
  linarith

private lemma rockafellarSubderiv_max_zero_of_not_continuous {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {L : E →ₗ[ℝ] ℝ} (hL : ¬ Continuous L) (h : E) :
    rockafellarSubderiv (fun z ↦ ((max 0 (L z) : ℝ) : EReal)) 0 h = 0 := by
  have hge : (0 : EReal) ≤ rockafellarSubderiv (fun z ↦ ((max 0 (L z) : ℝ) : EReal)) 0 h := by
    rw [rockafellarSubderiv_coe]
    refine le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [prod_mem_prod univ_mem (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))] with p hp
    rw [map_zero, max_self, sub_zero]
    exact EReal.coe_nonneg.mpr (div_nonneg (le_max_left _ _) hp.2.le)
  have hle : rockafellarSubderiv (fun z ↦ ((max 0 (L z) : ℝ) : EReal)) 0 h ≤ 0 := by
    rw [← EReal.le_of_forall_lt_iff_le]
    intro ε hε
    rw [rockafellarSubderiv_coe]
    refine liminf_le_of_frequently_le' ?_
    rw [Filter.frequently_iff]
    intro S hS
    rw [Filter.mem_prod_iff] at hS
    rcases hS with ⟨U, hU, Q, hQ, hUQ⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hU
    obtain ⟨η, hη, hIoo⟩ := (nhdsGT_basis (0 : ℝ)).mem_iff.mp hQ
    let t : ℝ := η / 2
    have ht_pos : 0 < t := half_pos hη
    obtain ⟨v, hv_norm, hv_gt⟩ :=
      exists_norm_le_one_lt_of_not_continuous hL ((|L h| + 1) / (δ / 2))
    have hv_pos : 0 < L v := lt_of_le_of_lt (by positivity) hv_gt
    let c : ℝ := (|L h| + 1) / L v
    have hc_pos : 0 < c := div_pos (by positivity) hv_pos
    have hc_lt : c < δ / 2 := (div_lt_iff₀ hv_pos).mpr <| by
      have hmul := (div_lt_iff₀ (half_pos hδ)).mp hv_gt
      linarith
    let u : E := h - c • v
    have hu_mem : u ∈ U := hball <| by
      rw [Metric.mem_ball, dist_eq_norm, show u - h = -(c • v) by simp [u],
        norm_neg, norm_smul, Real.norm_of_nonneg hc_pos.le]
      calc c * ‖v‖ ≤ c * 1 := mul_le_mul_of_nonneg_left hv_norm hc_pos.le
        _ = c := mul_one c
        _ < δ / 2 := hc_lt
        _ < δ := half_lt_self hδ
    have hLu : L u ≤ 0 := by
      dsimp only [u]
      rw [map_sub, map_smul, smul_eq_mul]
      have hmul : c * L v = |L h| + 1 := by dsimp [c]; field_simp [hv_pos.ne']
      linarith [le_abs_self (L h)]
    have hf_zero : max 0 (L (0 + t • u)) = 0 := by
      rw [zero_add, map_smul, smul_eq_mul]
      exact max_eq_left (mul_nonpos_of_nonneg_of_nonpos ht_pos.le hLu)
    refine ⟨(u, t), hUQ ⟨hu_mem, hIoo ⟨ht_pos, half_lt_self hη⟩⟩, ?_⟩
    rw [hf_zero, map_zero, max_self, sub_zero, zero_div, EReal.coe_zero]
    exact hε.le
  exact le_antisymm hle hge

private lemma radialEpideriv_max_zero_of_not_continuous {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {L : E →ₗ[ℝ] ℝ} (hL : ¬ Continuous L) (h : E) :
    radialEpideriv (fun z ↦ ((max 0 (L z) : ℝ) : EReal)) 0 h = 0 := by
  have hmin : IsMinOn (fun z : E ↦ ((max 0 (L z) : ℝ) : EReal)) univ 0 := by
    intro x _
    change ((max 0 (L 0) : ℝ) : EReal) ≤ ((max 0 (L x) : ℝ) : EReal)
    rw [map_zero, max_self, EReal.coe_zero]
    exact EReal.coe_nonneg.mpr (le_max_left 0 (L x))
  have hge : 0 ≤ radialEpideriv (fun z ↦ ((max 0 (L z) : ℝ) : EReal)) 0 h :=
    (isMinOn_univ_iff_forall_nonneg_radialEpideriv
      (f := fun z : E ↦ ((max 0 (L z) : ℝ) : EReal))
      (EReal.coe_ne_bot _) (EReal.coe_ne_top _)).mp hmin h
  have hle : radialEpideriv (fun z ↦ ((max 0 (L z) : ℝ) : EReal)) 0 h ≤ ((0 : ℝ) : EReal) := by
    rw [radialEpideriv_le_iff (f := fun z ↦ ((max 0 (L z) : ℝ) : EReal))
      (EReal.coe_ne_bot _) (EReal.coe_ne_top _), EReal.toReal_coe, map_zero, max_self,
      mem_closedRadialCone_iff_exists_seq]
    have hex : ∀ n : ℕ, ∃ v : E, ‖v‖ ≤ 1 ∧ (|L h| + 1) * ((n : ℝ) + 1) < L v := fun n ↦
      exists_norm_le_one_lt_of_not_continuous hL ((|L h| + 1) * ((n : ℝ) + 1))
    choose v hv_norm hv_gt using hex
    let c : ℕ → ℝ := fun n ↦ (|L h| + 1) / L (v n)
    let u : ℕ → E := fun n ↦ h - c n • v n
    let t : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
    refine ⟨fun n ↦ (n : ℝ) + 1, fun n ↦ (t n • u n, 0), fun n ↦ by positivity, fun n ↦ ?_, ?_⟩
    · rw [mem_epigraph_iff, map_smul, smul_eq_mul]
      have hv_pos : 0 < L (v n) := lt_of_le_of_lt (by positivity) (hv_gt n)
      have hLu : L (u n) ≤ 0 := by
        dsimp only [u]
        rw [map_sub, map_smul, smul_eq_mul]
        have hmul : c n * L (v n) = |L h| + 1 := by dsimp [c]; field_simp [hv_pos.ne']
        linarith [le_abs_self (L h)]
      have ht_nn : 0 ≤ t n := by dsimp [t]; positivity
      rw [max_eq_left (mul_nonpos_of_nonneg_of_nonpos ht_nn hLu)]
    · have hu_tendsto : Tendsto u atTop (𝓝 h) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
        refine ⟨N, fun n hn ↦ ?_⟩
        have hv_pos : 0 < L (v n) := lt_of_le_of_lt (by positivity) (hv_gt n)
        have hc_pos : 0 < c n := div_pos (by positivity) hv_pos
        have hc_lt : c n < 1 / ((n : ℝ) + 1) := by
          dsimp [c]
          rw [div_lt_div_iff₀ hv_pos (by positivity)]
          linarith [hv_gt n]
        have hn_lt : 1 / ((n : ℝ) + 1) < ε := by
          have h1 : 1 / ε < (n : ℝ) + 1 :=
            hN.trans_le (by exact_mod_cast Nat.le_succ_of_le hn)
          exact (div_lt_iff₀ (by positivity)).mpr
            ((div_lt_iff₀ hε).mp h1 |>.trans_eq (mul_comm _ _))
        rw [dist_eq_norm, show u n - h = -(c n • v n) by simp [u],
          norm_neg, norm_smul, Real.norm_of_nonneg hc_pos.le]
        calc c n * ‖v n‖ ≤ c n * 1 := mul_le_mul_of_nonneg_left (hv_norm n) hc_pos.le
          _ = c n := mul_one _
          _ < 1 / ((n : ℝ) + 1) := hc_lt
          _ < ε := hn_lt
      have hfst : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) • (t n • u n - 0)) atTop (𝓝 h) := by
        refine hu_tendsto.congr fun n ↦ ?_
        have hn_ne : (n : ℝ) + 1 ≠ 0 := by positivity
        rw [sub_zero, smul_smul]
        have hmul : ((n : ℝ) + 1) * t n = 1 := by dsimp [t]; field_simp [hn_ne]
        rw [hmul, one_smul]
      have hsnd : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * ((0 : ℝ) - 0)) atTop (𝓝 (0 : ℝ)) := by
        simp
      exact (hfst.prodMk_nhds hsnd).congr fun _ ↦ rfl
  exact le_antisymm (by simpa using hle) hge

private lemma not_isLocallyLipschitzAt_max_zero_of_not_continuous {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {L : E →ₗ[ℝ] ℝ} (hL : ¬ Continuous L) :
    ¬ IsLocallyLipschitzAt (fun x ↦ max 0 (L x)) 0 := by
  intro hlip
  obtain ⟨v, _, hv_pos⟩ := exists_norm_le_one_lt_of_not_continuous hL 0
  have hd : HasDirDerivAt (fun x ↦ max 0 (L x)) (max 0 (L v)) 0 v :=
    hasDirDerivAt_max_zero_linear L v
  have heq := rockafellarSubderiv_eq_dirDeriv_of_hasDirDerivAt_of_isLocallyLipschitzAt hlip hd
  rw [rockafellarSubderiv_max_zero_of_not_continuous hL v, hd.dirDeriv_eq,
    max_eq_right hv_pos.le] at heq
  have hzero : (0 : ℝ) = L v := EReal.coe_eq_coe_iff.mp heq
  linarith

/-- For any discontinuous linear functional `L : E →ₗ[ℝ] ℝ` on a real seminormed space, the convex
function `x ↦ max 0 (L x)` is radially epidifferentiable at `0`, fails local Lipschitz continuity
at `0`, satisfies finite directional, Clarke directional, and Rockafellar derivative hypotheses
together with global Clarke domination `clarkeDirDeriv f 0 (x - 0) ≤ f x - f 0`, yet has vanishing
Rockafellar subderivative and radial epiderivative while `dirDeriv f 0 v = L v > 0` whenever
`0 < L v`. -/
theorem max_zero_discontinuous_linear_counterexample {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {L : E →ₗ[ℝ] ℝ} (hL : ¬ Continuous L) :
    ConvexOn ℝ Set.univ (fun x ↦ max 0 (L x)) ∧
      ¬ IsLocallyLipschitzAt (fun x ↦ max 0 (L x)) 0 ∧
      IsRadiallyEpidifferentiableAt (fun z ↦ ((max 0 (L z) : ℝ) : EReal)) 0 ∧
      (∀ h : E, HasDirDerivAt (fun x ↦ max 0 (L x)) (max 0 (L h)) 0 h) ∧
      (∀ h : E, clarkeDirDeriv (fun x ↦ max 0 (L x)) 0 h = ((max 0 (L h) : ℝ) : EReal)) ∧
      (∀ h : E, radialEpideriv (fun z ↦ ((max 0 (L z) : ℝ) : EReal)) 0 h = 0 ∧
        rockafellarSubderiv (fun z ↦ ((max 0 (L z) : ℝ) : EReal)) 0 h = 0) ∧
      (∀ x : E,
        clarkeDirDeriv (fun z ↦ max 0 (L z)) 0 (x - 0) ≤
          ((max 0 (L x) - max 0 (L 0) : ℝ) : EReal)) := by
  refine ⟨convexOn_max_zero_linear L,
    not_isLocallyLipschitzAt_max_zero_of_not_continuous hL, ?_,
    hasDirDerivAt_max_zero_linear L, clarkeDirDeriv_max_zero_linear L,
    fun h ↦ ⟨radialEpideriv_max_zero_of_not_continuous hL h,
      rockafellarSubderiv_max_zero_of_not_continuous hL h⟩,
    fun x ↦ ?_⟩
  · rw [isRadiallyEpidifferentiableAt_iff]
    refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun h ↦ ?_⟩
    rw [radialEpideriv_max_zero_of_not_continuous hL h]
    exact ⟨EReal.zero_ne_bot, EReal.zero_ne_top⟩
  · rw [sub_zero, clarkeDirDeriv_max_zero_linear L x, map_zero, max_self, sub_zero]

private lemma linearIndependent_ellTwo_single :
    LinearIndependent ℝ (fun n : ℕ ↦ (lp.single 2 n (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2)) := by
  let E := lp (fun _ : ℕ ↦ ℝ) 2
  let e : ℕ → E := fun n ↦ lp.single 2 n (1 : ℝ)
  rw [linearIndependent_iff]
  intro l hl
  ext n
  rw [Finsupp.coe_zero, Pi.zero_apply]
  have hcoord := congrArg (fun x : E ↦ ⇑x n) hl
  change ⇑(l.linearCombination ℝ e) n = ⇑(0 : E) n at hcoord
  rw [Finsupp.linearCombination_apply, Finsupp.sum, lp.coeFn_sum, Finset.sum_apply] at hcoord
  have hterm : ∀ i ∈ l.support, ⇑(l i • e i) n = if i = n then l n else 0 := fun i _ ↦ by
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    dsimp only [e]
    rw [lp.coeFn_single]
    split_ifs with hin
    · subst hin
      rw [Pi.single_eq_same, mul_one]
    · rw [Pi.single_eq_of_ne (Ne.symm hin), mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at hcoord
  have hzero : ⇑(0 : E) n = 0 := rfl
  rw [hzero] at hcoord
  split_ifs at hcoord with hn
  · exact hcoord
  · exact Finsupp.notMem_support_iff.mp hn

private lemma exists_unbounded_linear_ellTwo :
    ∃ L : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] ℝ,
      ¬ Continuous L ∧ ∀ n : ℕ, L (lp.single 2 n (1 : ℝ)) = (n : ℝ) + 1 := by
  let E := lp (fun _ : ℕ ↦ ℝ) 2
  let e : ℕ → E := fun n ↦ lp.single 2 n (1 : ℝ)
  have he_indep : LinearIndependent ℝ e := linearIndependent_ellTwo_single
  let L₀ : Submodule.span ℝ (Set.range e) →ₗ[ℝ] ℝ :=
    (Module.Basis.span he_indep).constr ℝ (fun n : ℕ ↦ (n : ℝ) + 1)
  obtain ⟨L, hL_ext⟩ := LinearMap.exists_extend L₀
  have hLe : ∀ n : ℕ, L (e n) = (n : ℝ) + 1 := fun n ↦ by
    have hmem : e n ∈ Submodule.span ℝ (Set.range e) := Submodule.subset_span ⟨n, rfl⟩
    calc L (e n) = L₀ ⟨e n, hmem⟩ := LinearMap.congr_fun hL_ext ⟨e n, hmem⟩
      _ = L₀ (Module.Basis.span he_indep n) := by rw [← Module.Basis.span_apply he_indep n]
      _ = (n : ℝ) + 1 := Module.Basis.constr_basis _ _ _ _
  refine ⟨L, ?_, hLe⟩
  intro hcont
  let Lc : E →L[ℝ] ℝ := { L with cont := hcont }
  obtain ⟨N, hN⟩ := exists_nat_gt ‖Lc‖
  have heN_norm : ‖e N‖ = 1 := by
    dsimp only [e]
    rw [lp.norm_single (by norm_num)]
    simp
  have hbound : ‖Lc (e N)‖ ≤ ‖Lc‖ * ‖e N‖ := Lc.le_opNorm (e N)
  have hval : ‖Lc (e N)‖ = (N : ℝ) + 1 := by
    change ‖L (e N)‖ = (N : ℝ) + 1
    rw [hLe N, Real.norm_of_nonneg (by positivity)]
  rw [hval, heN_norm, mul_one] at hbound
  linarith

/-- Infinite-dimensional Hilbert-space sharpness counterexample on `lp (fun _ : ℕ ↦ ℝ) 2`: there
exists a discontinuous linear functional `L` such that the convex function `f x = max 0 (L x)` has
finite directional derivatives, finite Clarke directional derivatives, and finite Rockafellar
subderivatives in every direction at `0`, and satisfies
`clarkeDirDeriv f 0 (x - 0) ≤ f x - f 0` for all `x`, yet along `e₀ = lp.single 2 0 1` its
Rockafellar subderivative is `0` while its directional derivative is `1`, so
`rockafellarSubderiv ... 0 e₀ < dirDeriv f 0 e₀`. -/
theorem disproof_radepidereqclarkeder_infiniteDim :
    ∃ L : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] ℝ,
      ¬ Continuous L ∧
        ConvexOn ℝ Set.univ (fun x ↦ max 0 (L x)) ∧
        (∀ h : lp (fun _ : ℕ ↦ ℝ) 2,
          ∃ d : ℝ, HasDirDerivAt (fun x ↦ max 0 (L x)) d 0 h) ∧
        (∀ h : lp (fun _ : ℕ ↦ ℝ) 2,
          clarkeDirDeriv (fun x ↦ max 0 (L x)) 0 h ≠ ⊥ ∧
            clarkeDirDeriv (fun x ↦ max 0 (L x)) 0 h ≠ ⊤) ∧
        (∀ h : lp (fun _ : ℕ ↦ ℝ) 2,
          rockafellarSubderiv (fun z ↦ ((max 0 (L z) : ℝ) : EReal)) 0 h ≠ ⊥ ∧
            rockafellarSubderiv (fun z ↦ ((max 0 (L z) : ℝ) : EReal)) 0 h ≠ ⊤) ∧
        (∀ x : lp (fun _ : ℕ ↦ ℝ) 2,
          clarkeDirDeriv (fun z ↦ max 0 (L z)) 0 (x - 0) ≤
            ((max 0 (L x) - max 0 (L 0) : ℝ) : EReal)) ∧
        rockafellarSubderiv (fun z ↦ ((max 0 (L z) : ℝ) : EReal)) 0 (lp.single 2 0 1) = 0 ∧
        dirDeriv (fun z ↦ max 0 (L z)) 0 (lp.single 2 0 1) = 1 ∧
        rockafellarSubderiv (fun z ↦ ((max 0 (L z) : ℝ) : EReal)) 0 (lp.single 2 0 1) <
          (dirDeriv (fun z ↦ max 0 (L z)) 0 (lp.single 2 0 1) : EReal) := by
  obtain ⟨L, hL_disc, hLe⟩ := exists_unbounded_linear_ellTwo
  have hgen := max_zero_discontinuous_linear_counterexample hL_disc
  have he₀_dir : dirDeriv (fun z ↦ max 0 (L z)) 0 (lp.single 2 0 1) = 1 := by
    rw [(hasDirDerivAt_max_zero_linear L (lp.single 2 0 1)).dirDeriv_eq, hLe 0]
    norm_num
  have he₀_sub :
      rockafellarSubderiv (fun z ↦ ((max 0 (L z) : ℝ) : EReal)) 0 (lp.single 2 0 1) = 0 :=
    rockafellarSubderiv_max_zero_of_not_continuous hL_disc (lp.single 2 0 1)
  refine ⟨L, hL_disc, hgen.1,
    fun h ↦ ⟨max 0 (L h), hasDirDerivAt_max_zero_linear L h⟩,
    fun h ↦ ?_, fun h ↦ ?_, hgen.2.2.2.2.2.2, he₀_sub, he₀_dir, ?_⟩
  · rw [clarkeDirDeriv_max_zero_linear L h]
    exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩
  · rw [rockafellarSubderiv_max_zero_of_not_continuous hL_disc h]
    exact ⟨EReal.zero_ne_bot, EReal.zero_ne_top⟩
  · rw [he₀_sub, he₀_dir, ← EReal.coe_zero]
    exact EReal.coe_lt_coe_iff.mpr zero_lt_one

end InfiniteDimHilbertCounterexample

end Papers.arxiv_2209_02118
