module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vo Anh Khoa, Nguyen Dat Thuc, Ajith
   Gunaratne, "Analysis and simulation of a variational stabilization for the Helmholtz equation
   with noisy Cauchy data", arXiv:2206.11323 (v2), https://arxiv.org/abs/2206.11323, DOI:
   https://doi.org/10.1007/s10543-023-00978-8. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_11323.FourierBasis

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace

/-!
# Helmholtz Cauchy Problem, Split Counterexample, and Spectral Representations

Formalizes Sections 1--2 of `arXiv:2206.11323v2`: split superposition (`\eqref{UU}`--`\eqref{VV}`),
the nontrivial homogeneous `\eqref{UU}` solution at `k = √5 π / 2`, `\eqref{ODE}`, Theorem 1
(`\label{thm:instability}`, `\eqref{uuu}`, `\eqref{ux}`) with uniqueness, Theorem 2
(`\label{thm:relation}`, `\eqref{relation}`), Sobolev realization of `C²` classical solutions, and
explicit single-mode solutions in `A₁` and `A₃`. See `Papers/arxiv_2206_11323/README.md`.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_11323

open MeasureTheory Set Filter TopologicalSpace
open scoped RealInnerProductSpace Topology ContDiff

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

/-! ### Basic Sobolev Bridges, Split Superposition, and Auxiliary Counterexample -/

private lemma proj01_of_mem {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : proj01 x = ⟨x, hx⟩ :=
  Set.projIcc_of_mem zero_le_one hx

private lemma proj01_val_of_mem {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : (proj01 x).1 = x :=
  congrArg Subtype.val (proj01_of_mem hx)

private lemma hasDerivAt_mul_const (c t : ℝ) : HasDerivAt (fun s : ℝ ↦ c * s) c t := by
  simpa using (hasDerivAt_id t).const_mul c

/-- Compatibility of `h1ValL` and `h2ToH1L` with `h2ValL`. -/
theorem h1ValL_h2ToH1L (u : H2Unit) : h1ValL (h2ToH1L u) = h2ValL u := by
  rw [h1ValL_apply, h2ToH1L_apply, h2ValL_apply, TauCeti.Wkp.value_lowerOrder_one]

/-- Compatibility of `h1ValL` and `h01InclL` with `h01ValL`. -/
theorem h1ValL_h01InclL (u : H01Unit) : h1ValL (h01InclL u) = h01ValL u := by
  rw [h1ValL_apply, h01InclL_apply, h01ValL_apply]

/-- Injectivity of the value projection `h2ValL : H2Unit →L[ℝ] UnitIntervalL2`. -/
theorem h2ValL_injective : Function.Injective h2ValL := fun _ _ h ↦ by
  rw [h2ValL_apply, h2ValL_apply] at h; exact TauCeti.Wkp.ext 2 h

/-- Injectivity of the value projection `h1ValL : H1Unit →L[ℝ] UnitIntervalL2`. -/
theorem h1ValL_injective : Function.Injective h1ValL := fun _ _ h ↦ by
  rw [h1ValL_apply, h1ValL_apply] at h; exact TauCeti.W1p.ext_value h

private lemma isHelmholtzCauchySol_add {k : ℝ} {u0 u1 v0 v1 : H1Unit}
    {u v : C(Icc (0 : ℝ) 1, H2Unit)} {ux vx : C(Icc (0 : ℝ) 1, H1Unit)}
    (hu : IsHelmholtzCauchySol k u0 u1 u ux) (hv : IsHelmholtzCauchySol k v0 v1 v vx) :
    IsHelmholtzCauchySol k (u0 + v0) (u1 + v1) (u + v) (ux + vx) where
  dirichlet_y x := by
    rw [ContinuousMap.add_apply, map_add]
    exact Submodule.add_mem _ (hu.dirichlet_y x) (hv.dirichlet_y x)
  hasDeriv_u x hx := by
    convert (hu.hasDeriv_u x hx).add (hv.hasDeriv_u x hx) using 1 <;>
      simp [map_add, Pi.add_def]
  hasDeriv_ux x hx := by
    convert (hu.hasDeriv_ux x hx).add (hv.hasDeriv_ux x hx) using 1
    · ext t; simp [map_add]
    · simp only [ContinuousMap.add_apply, map_add, smul_add]; abel
  init_val := by rw [ContinuousMap.add_apply, map_add, hu.init_val, hv.init_val]
  init_deriv := by rw [ContinuousMap.add_apply, hu.init_deriv, hv.init_deriv]

/-- Superposition of `\eqref{UU}` and `\eqref{VV}` solves `\eqref{helmholtz}`--
`\eqref{boundary1}`. -/
theorem helmholtz_add_of_split {k : ℝ} {u0 u1 : H1Unit}
    {U V : C(Set.Icc (0 : ℝ) 1, H2Unit)} {Ux Vx : C(Set.Icc (0 : ℝ) 1, H1Unit)}
    (hU : IsAuxiliaryU k u1 U Ux) (hV : IsAuxiliaryV k u0 U V Vx) :
    IsHelmholtzCauchySol k u0 u1 (U + V) (Ux + Vx) := by
  rw [isAuxiliaryV_iff] at hV
  simpa only [add_sub_cancel, add_zero] using isHelmholtzCauchySol_add
    ⟨hU.dirichlet_y, hU.hasDeriv_u, hU.hasDeriv_ux, rfl, hU.init_deriv⟩ hV

private lemma isHelmholtzCauchySol_neg {k : ℝ} {u0 u1 : H1Unit}
    {u : C(Icc (0 : ℝ) 1, H2Unit)} {ux : C(Icc (0 : ℝ) 1, H1Unit)}
    (h : IsHelmholtzCauchySol k u0 u1 u ux) :
    IsHelmholtzCauchySol k (-u0) (-u1) (-u) (-ux) where
  dirichlet_y x := by
    rw [ContinuousMap.neg_apply, map_neg]; exact Submodule.neg_mem _ (h.dirichlet_y x)
  hasDeriv_u x hx := by
    convert (h.hasDeriv_u x hx).neg using 1 <;> simp [map_neg, Pi.neg_def]
  hasDeriv_ux x hx := by
    convert (h.hasDeriv_ux x hx).neg using 1
    · ext t; simp [map_neg]
    · simp only [ContinuousMap.neg_apply, map_neg, smul_neg]; abel
  init_val := by rw [ContinuousMap.neg_apply, map_neg, h.init_val]
  init_deriv := by rw [ContinuousMap.neg_apply, h.init_deriv]

private lemma mode_cauchy_derivs {k : ℝ} {j : ℕ} {a b b' : ℝ → ℝ}
    {u : C(Icc (0 : ℝ) 1, H2Unit)} {ux : C(Icc (0 : ℝ) 1, H1Unit)}
    (hu_eq : ∀ x, u x = a x.1 • dirichletSineH2 j)
    (hux_eq : ∀ x, ux x = b x.1 • (dirichletSineH01 j : H1Unit))
    (ha : ∀ t : ℝ, HasDerivAt a (b t) t) (hb : ∀ t : ℝ, HasDerivAt b (b' t) t)
    (h2 : ∀ x ∈ Icc (0 : ℝ) 1, b' x = (dirichletEigenvalue j - k ^ 2) * a x) :
    (∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun t ↦ h2ValL (u (proj01 t)))
      (h1ValL (ux (proj01 x))) (Icc 0 1) x) ∧
    (∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun t ↦ h1ValL (ux (proj01 t)))
      (-(h2SecondDerivL (u (proj01 x)) + k ^ 2 • h2ValL (u (proj01 x)))) (Icc 0 1) x) := by
  have hp : ∀ {f f' : ℝ → UnitIntervalL2}, (∀ t, HasDerivAt f (f' t) t) → ∀ x ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun t ↦ f (proj01 t).1) (f' x) (Icc 0 1) x := fun hf x hx ↦
    (hf x).hasDerivWithinAt.congr (fun _ ht ↦ congrArg _ (proj01_val_of_mem ht))
      (congrArg _ (proj01_val_of_mem hx))
  have huL2 : ∀ t, h2ValL (u (proj01 t)) = a (proj01 t).1 • dirichletSineL2 j :=
    fun t ↦ by rw [hu_eq, map_smul, h2ValL_dirichletSineH2]
  have huxL2 : ∀ t, h1ValL (ux (proj01 t)) = b (proj01 t).1 • dirichletSineL2 j :=
    fun t ↦ by rw [hux_eq, map_smul, ← h01InclL_apply, h1ValL_h01InclL, h01ValL_dirichletSineH01]
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · simpa only [huL2, huxL2, proj01_val_of_mem hx] using hp (fun t ↦ (ha t).smul_const _) x hx
  · rw [show (fun t ↦ h1ValL (ux (proj01 t))) = _ from funext huxL2,
      show -(h2SecondDerivL (u (proj01 x)) + k ^ 2 • h2ValL (u (proj01 x))) =
        b' x • dirichletSineL2 j by
      rw [hu_eq, map_smul, map_smul, h2SecondDerivL_dirichletSineH2, h2ValL_dirichletSineH2,
        proj01_val_of_mem hx, smul_smul, smul_smul, ← add_smul, ← neg_smul, h2 x hx]; congr 1; ring]
    exact hp (fun t ↦ (hb t).smul_const _) x hx

/-- Counterexample refuting unconditional well-posedness of `\eqref{UU}` (claimed at L150):
for `k = √5 π / 2 > 0` and `u₁ = 0`, `U(x, y) = sin((π / 2)(1 - x)) φ₁(y)` solves `\eqref{UU}`
with `U ≠ 0`. -/
theorem exists_nontrivial_homogeneous_auxiliaryU :
    0 < Real.sqrt 5 * Real.pi / 2 ∧
      ∃ (U : C(Set.Icc (0 : ℝ) 1, H2Unit)) (Ux : C(Set.Icc (0 : ℝ) 1, H1Unit)),
        IsAuxiliaryU (Real.sqrt 5 * Real.pi / 2) 0 U Ux ∧ U ≠ 0 := by
  let a := fun t ↦ Real.sin (Real.pi / 2 * (1 - t))
  let b := fun t ↦ -(Real.pi / 2) * Real.cos (Real.pi / 2 * (1 - t))
  let b' := fun t ↦ -((Real.pi / 2) ^ 2 * Real.sin (Real.pi / 2 * (1 - t)))
  let U : C(Icc (0 : ℝ) 1, H2Unit) := ⟨fun x ↦ a x.1 • dirichletSineH2 0, by fun_prop⟩
  let Ux : C(Icc (0 : ℝ) 1, H1Unit) := ⟨fun x ↦ b x.1 • (dirichletSineH01 0 : H1Unit), by fun_prop⟩
  have hlin : ∀ t, HasDerivAt (fun s : ℝ ↦ Real.pi / 2 * (1 - s)) (-(Real.pi / 2)) t := fun t ↦
    (((hasDerivAt_const t 1).sub (hasDerivAt_id t)).const_mul (Real.pi / 2)).congr_deriv (by ring)
  have ha : ∀ t : ℝ, HasDerivAt a (b t) t :=
    fun t ↦ (hlin t).sin.congr_deriv (by dsimp only [b]; ring)
  have hb : ∀ t : ℝ, HasDerivAt b (b' t) t :=
    fun t ↦ ((hlin t).cos.const_mul (-(Real.pi / 2))).congr_deriv (by dsimp only [b']; ring)
  have hk2 : (Real.sqrt 5 * Real.pi / 2) ^ 2 = 5 / 4 * Real.pi ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring
  obtain ⟨hdu, hdux⟩ := mode_cauchy_derivs (k := Real.sqrt 5 * Real.pi / 2) (j := 0)
    (u := U) (ux := Ux) (fun _ ↦ rfl) (fun _ ↦ rfl) ha hb
    (fun x _ ↦ by dsimp only [a, b']; rw [dirichletEigenvalue_def, hk2]; simp; ring)
  refine ⟨by positivity, U, Ux,
    { dirichlet_y := fun x ↦ by
        change h2ToH1L (a x.1 • dirichletSineH2 0) ∈ _
        rw [map_smul]; exact Submodule.smul_mem _ _ (dirichletSineH2_mem_w1p0Submodule 0)
      hasDeriv_u := hdu, hasDeriv_ux := hdux
      init_deriv := by dsimp only [Ux, ContinuousMap.coe_mk]; simp [b, Real.cos_pi_div_two]
      term_val := by dsimp only [U, ContinuousMap.coe_mk]; simp [a] }, fun hzero ↦ ?_⟩
  have hval : h2ValL (U ⟨0, left_mem_Icc.mpr zero_le_one⟩) = dirichletSineL2 0 := by
    simpa [U, a] using h2ValL_dirichletSineH2 0
  rw [hzero] at hval
  exact absurd (orthonormal_dirichletSineL2.norm_eq_one 0) (by simp [← hval])

/-! ### Fourier Coefficient ODE `\eqref{ODE}`, Theorem 1, Uniqueness, and Theorem 2 -/

private lemma ode_fourier_coeff_general {k : ℝ} {u0 u1 : H1Unit}
    {u : C(Icc (0 : ℝ) 1, H2Unit)} {ux : C(Icc (0 : ℝ) 1, H1Unit)}
    (hsol : IsHelmholtzCauchySol k u0 u1 u ux) (j : ℕ) :
    (∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun t ↦ ⟪h2ValL (u (proj01 t)), dirichletSineL2 j⟫)
      ⟪h1ValL (ux (proj01 x)), dirichletSineL2 j⟫ (Icc 0 1) x) ∧
    (∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun t ↦ ⟪h1ValL (ux (proj01 t)), dirichletSineL2 j⟫)
      (eigenFreq k j * ⟪h2ValL (u (proj01 x)), dirichletSineL2 j⟫) (Icc 0 1) x) ∧
    ⟪h2ValL (u ⟨0, left_mem_Icc.mpr zero_le_one⟩), dirichletSineL2 j⟫ =
      ⟪h1ValL u0, dirichletSineL2 j⟫ ∧
    ⟪h1ValL (ux ⟨0, left_mem_Icc.mpr zero_le_one⟩), dirichletSineL2 j⟫ =
      ⟪h1ValL u1, dirichletSineL2 j⟫ := by
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, by rw [← h1ValL_h2ToH1L, hsol.init_val],
    by rw [hsol.init_deriv]⟩
  · simpa only [inner_zero_right, zero_add] using
      (hsol.hasDeriv_u x hx).inner ℝ (hasDerivWithinAt_const x (Icc 0 1) (dirichletSineL2 j))
  · have h2 := (hsol.hasDeriv_ux x hx).inner ℝ
      (hasDerivWithinAt_const x (Icc 0 1) (dirichletSineL2 j))
    rw [inner_zero_right, zero_add, inner_neg_left, inner_add_left, inner_smul_left,
      inner_h2SecondDeriv_dirichletSineL2 (hsol.dirichlet_y (proj01 x)) j, conj_trivial] at h2
    convert h2 using 2; rw [eigenFreq_def]; ring

/-- Fourier-coefficient ODE `\eqref{ODE}` on `[0, 1]` for `IsHelmholtzCauchySol k u0 0 u ux`. -/
theorem ode_fourier_coeff {k : ℝ} {u0 : H1Unit}
    {u : C(Set.Icc (0 : ℝ) 1, H2Unit)} {ux : C(Set.Icc (0 : ℝ) 1, H1Unit)}
    (hsol : IsHelmholtzCauchySol k u0 0 u ux) (j : ℕ) :
    (∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt
      (fun t ↦ ⟪h2ValL (u (proj01 t)), dirichletSineL2 j⟫)
      ⟪h1ValL (ux (proj01 x)), dirichletSineL2 j⟫ (Set.Icc 0 1) x) ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt
      (fun t ↦ ⟪h1ValL (ux (proj01 t)), dirichletSineL2 j⟫)
      (eigenFreq k j * ⟪h2ValL (u (proj01 x)), dirichletSineL2 j⟫) (Set.Icc 0 1) x) ∧
    ⟪h2ValL (u ⟨0, left_mem_Icc.mpr zero_le_one⟩), dirichletSineL2 j⟫ =
      ⟪h1ValL u0, dirichletSineL2 j⟫ ∧
    ⟪h1ValL (ux ⟨0, left_mem_Icc.mpr zero_le_one⟩), dirichletSineL2 j⟫ = 0 :=
  let ⟨h1, h2, h3, h4⟩ := ode_fourier_coeff_general hsol j
  ⟨h1, h2, h3, by simpa only [map_zero, inner_zero_left] using h4⟩

private lemma second_order_ode_pos {y z : ℝ → ℝ} {r : ℝ}
    (hy : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt y (z t) (Icc 0 1) t)
    (hz : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt z (r ^ 2 * y t) (Icc 0 1) t)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Real.exp (-(r * t)) * (r * y t + z t) = r * y 0 + z 0 ∧
      Real.exp (r * t) * (r * y t - z t) = r * y 0 - z 0 := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have hp := isPreconnected_Icc.eq_of_hasDerivWithinAt_zero (fun s hs ↦ by
    have hexp : HasDerivWithinAt (fun τ ↦ Real.exp (-(r * τ))) (-r * Real.exp (-(r * s)))
        (Icc 0 1) s := ((hasDerivAt_mul_const r s).neg.exp.congr_deriv
      (by dsimp; ring)).hasDerivWithinAt
    exact (hexp.mul (((hy s hs).const_mul r).add (hz s hs))).congr_deriv
      (by dsimp; ring)) ht h0
  have hm := isPreconnected_Icc.eq_of_hasDerivWithinAt_zero (fun s hs ↦ by
    have hexp : HasDerivWithinAt (fun τ ↦ Real.exp (r * τ)) (r * Real.exp (r * s)) (Icc 0 1) s :=
      ((hasDerivAt_mul_const r s).exp.congr_deriv (by ring)).hasDerivWithinAt
    exact (hexp.mul (((hy s hs).const_mul r).sub (hz s hs))).congr_deriv
      (by dsimp; ring)) ht h0
  exact ⟨by simpa [mul_zero] using hp, by simpa [mul_zero] using hm⟩

private lemma second_order_ode_zero {y z : ℝ → ℝ}
    (hy : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt y (z t) (Icc 0 1) t)
    (hz : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt z 0 (Icc 0 1) t)
    (hz0 : z 0 = 0) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : y t = y 0 ∧ z t = 0 := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have hz_eq : ∀ s ∈ Icc (0 : ℝ) 1, z s = 0 := fun s hs ↦ by
    rw [isPreconnected_Icc.eq_of_hasDerivWithinAt_zero hz hs h0, hz0]
  exact ⟨isPreconnected_Icc.eq_of_hasDerivWithinAt_zero
    (fun s hs ↦ by have h := hy s hs; rwa [hz_eq s hs] at h) ht h0, hz_eq t ht⟩

private lemma second_order_ode_neg {y z : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hy : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt y (z t) (Icc 0 1) t)
    (hz : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt z (-(r ^ 2) * y t) (Icc 0 1) t)
    (hz0 : z 0 = 0) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    y t = Real.cos (r * t) * y 0 ∧ z t = -(r * Real.sin (r * t)) * y 0 := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have hc : ∀ s, HasDerivWithinAt (fun τ ↦ Real.cos (r * τ)) (-(r * Real.sin (r * s)))
      (Icc 0 1) s := fun s ↦ ((hasDerivAt_mul_const r s).cos.congr_deriv (by ring)).hasDerivWithinAt
  have hs' : ∀ s, HasDerivWithinAt (fun τ ↦ Real.sin (r * τ)) (r * Real.cos (r * s))
      (Icc 0 1) s := fun s ↦ ((hasDerivAt_mul_const r s).sin.congr_deriv (by ring)).hasDerivWithinAt
  have h1 := isPreconnected_Icc.eq_of_hasDerivWithinAt_zero (fun s hs ↦
    (((hc s).mul ((hy s hs).const_mul r)).sub ((hs' s).mul (hz s hs))).congr_deriv (by ring)) ht h0
  have h2 := isPreconnected_Icc.eq_of_hasDerivWithinAt_zero (fun s hs ↦
    (((hs' s).mul ((hy s hs).const_mul r)).add ((hc s).mul (hz s hs))).congr_deriv (by ring)) ht h0
  simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, mul_zero, Real.cos_zero, Real.sin_zero,
    one_mul, zero_mul, sub_zero, add_zero, hz0] at h1 h2
  have hsc := Real.sin_sq_add_cos_sq (r * t)
  exact ⟨mul_left_cancel₀ hr.ne' (by
    linear_combination Real.cos (r * t) * h1 + Real.sin (r * t) * h2 - r * y t * hsc),
    by linear_combination Real.cos (r * t) * h2 - Real.sin (r * t) * h1 - z t * hsc⟩

private lemma fourier_coeff_pos_pair {k : ℝ} {u0 : H1Unit}
    {u : C(Icc (0 : ℝ) 1, H2Unit)} {ux : C(Icc (0 : ℝ) 1, H1Unit)}
    (hsol : IsHelmholtzCauchySol k u0 0 u ux) {j : ℕ} (hj : j ∈ setA1 k) (x : Icc (0 : ℝ) 1) :
    ⟪h2ValL (u x), dirichletSineL2 j⟫ =
      Real.cosh (Real.sqrt (eigenFreq k j) * x.1) * ⟪h1ValL u0, dirichletSineL2 j⟫ ∧
    ⟪h1ValL (ux x), dirichletSineL2 j⟫ =
      Real.sqrt (eigenFreq k j) * Real.sinh (Real.sqrt (eigenFreq k j) * x.1) *
        ⟪h1ValL u0, dirichletSineL2 j⟫ := by
  have hlam : 0 < eigenFreq k j := (mem_setA1_iff k j).mp hj
  let r : ℝ := Real.sqrt (eigenFreq k j)
  rcases ode_fourier_coeff hsol j with ⟨hy, hz, hy0, hz0⟩
  obtain ⟨hp, hm⟩ := second_order_ode_pos (r := r) hy
    (fun t ht ↦ by have h := hz t ht; rwa [← Real.sq_sqrt hlam.le] at h) x.2
  rw [proj01_of_mem x.2, proj01_of_mem (left_mem_Icc.mpr zero_le_one), hy0, hz0] at hp hm
  have hp' := congrArg (Real.exp (r * x.1) * ·) hp
  have hm' := congrArg (Real.exp (-(r * x.1)) * ·) hm
  simp only [← mul_assoc, ← Real.exp_add, add_neg_cancel, neg_add_cancel, Real.exp_zero,
    one_mul, add_zero, sub_zero] at hp' hm'
  exact ⟨mul_left_cancel₀ (Real.sqrt_pos.mpr hlam).ne' (by rw [Real.cosh_eq]; linarith),
    by rw [Real.sinh_eq]; linarith⟩

/-- Theorem 1 (`\label{thm:instability}`, `\eqref{uuu}`): Fourier coefficient of `u` in `A₁`. -/
theorem fourier_coeff_eq_cosh_of_mem_A1 {k : ℝ} {u0 : H1Unit}
    {u : C(Set.Icc (0 : ℝ) 1, H2Unit)} {ux : C(Set.Icc (0 : ℝ) 1, H1Unit)}
    (hsol : IsHelmholtzCauchySol k u0 0 u ux) {j : ℕ} (hj : j ∈ setA1 k)
    (x : Set.Icc (0 : ℝ) 1) :
    ⟪h2ValL (u x), dirichletSineL2 j⟫ =
      Real.cosh (Real.sqrt (eigenFreq k j) * x.1) * ⟪h1ValL u0, dirichletSineL2 j⟫ :=
  (fourier_coeff_pos_pair hsol hj x).1

/-- Theorem 1 / `\eqref{ux}`: Fourier coefficient of `u_x` for modes `j ∈ setA1 k`. -/
theorem fourier_coeff_ux_eq_sinh_of_mem_A1 {k : ℝ} {u0 : H1Unit}
    {u : C(Set.Icc (0 : ℝ) 1, H2Unit)} {ux : C(Set.Icc (0 : ℝ) 1, H1Unit)}
    (hsol : IsHelmholtzCauchySol k u0 0 u ux) {j : ℕ} (hj : j ∈ setA1 k)
    (x : Set.Icc (0 : ℝ) 1) :
    ⟪h1ValL (ux x), dirichletSineL2 j⟫ =
      Real.sqrt (eigenFreq k j) * Real.sinh (Real.sqrt (eigenFreq k j) * x.1) *
        ⟪h1ValL u0, dirichletSineL2 j⟫ :=
  (fourier_coeff_pos_pair hsol hj x).2

/-- Divided form `\eqref{ux}`: `(√λ_{j,k})⁻¹ ⟪u_x(x), φ_j⟫ = sinh(√λ_{j,k} x) ⟪u₀, φ_j⟫`. -/
theorem inv_sqrt_mul_fourier_coeff_ux_eq_sinh_of_mem_A1 {k : ℝ} {u0 : H1Unit}
    {u : C(Set.Icc (0 : ℝ) 1, H2Unit)} {ux : C(Set.Icc (0 : ℝ) 1, H1Unit)}
    (hsol : IsHelmholtzCauchySol k u0 0 u ux) {j : ℕ} (hj : j ∈ setA1 k)
    (x : Set.Icc (0 : ℝ) 1) :
    (Real.sqrt (eigenFreq k j))⁻¹ * ⟪h1ValL (ux x), dirichletSineL2 j⟫ =
      Real.sinh (Real.sqrt (eigenFreq k j) * x.1) *
        ⟪h1ValL u0, dirichletSineL2 j⟫ := by
  rw [fourier_coeff_ux_eq_sinh_of_mem_A1 hsol hj x, ← mul_assoc, ← mul_assoc,
    inv_mul_cancel₀ (Real.sqrt_pos.mpr ((mem_setA1_iff k j).mp hj)).ne', one_mul]

private lemma fourier_coeff_zero_pair {k : ℝ} {u0 : H1Unit}
    {u : C(Icc (0 : ℝ) 1, H2Unit)} {ux : C(Icc (0 : ℝ) 1, H1Unit)}
    (hsol : IsHelmholtzCauchySol k u0 0 u ux) {j : ℕ} (hj : j ∈ setA2 k) (x : Icc (0 : ℝ) 1) :
    ⟪h2ValL (u x), dirichletSineL2 j⟫ = ⟪h1ValL u0, dirichletSineL2 j⟫ ∧
    ⟪h1ValL (ux x), dirichletSineL2 j⟫ = 0 := by
  rcases ode_fourier_coeff hsol j with ⟨hy, hz, hy0, hz0⟩
  have hres := second_order_ode_zero hy
    (fun t ht ↦ by have h := hz t ht; rwa [(mem_setA2_iff k j).mp hj, zero_mul] at h)
    (by rw [proj01_of_mem (left_mem_Icc.mpr zero_le_one), hz0]) x.2
  rwa [proj01_of_mem x.2, proj01_of_mem (left_mem_Icc.mpr zero_le_one), hy0] at hres

/-- Fourier coefficient of `u` for zero-eigenvalue modes `j ∈ setA2 k` (`λ_{j,k} = 0`). -/
theorem fourier_coeff_eq_of_mem_A2 {k : ℝ} {u0 : H1Unit}
    {u : C(Set.Icc (0 : ℝ) 1, H2Unit)} {ux : C(Set.Icc (0 : ℝ) 1, H1Unit)}
    (hsol : IsHelmholtzCauchySol k u0 0 u ux) {j : ℕ} (hj : j ∈ setA2 k)
    (x : Set.Icc (0 : ℝ) 1) :
    ⟪h2ValL (u x), dirichletSineL2 j⟫ =
      ⟪h1ValL u0, dirichletSineL2 j⟫ :=
  (fourier_coeff_zero_pair hsol hj x).1

/-- Fourier coefficient of `u_x` vanishes for zero-eigenvalue modes `j ∈ setA2 k`. -/
theorem fourier_coeff_ux_eq_zero_of_mem_A2 {k : ℝ} {u0 : H1Unit}
    {u : C(Set.Icc (0 : ℝ) 1, H2Unit)} {ux : C(Set.Icc (0 : ℝ) 1, H1Unit)}
    (hsol : IsHelmholtzCauchySol k u0 0 u ux) {j : ℕ} (hj : j ∈ setA2 k)
    (x : Set.Icc (0 : ℝ) 1) : ⟪h1ValL (ux x), dirichletSineL2 j⟫ = 0 :=
  (fourier_coeff_zero_pair hsol hj x).2

private lemma fourier_coeff_neg_pair {k : ℝ} {u0 : H1Unit}
    {u : C(Icc (0 : ℝ) 1, H2Unit)} {ux : C(Icc (0 : ℝ) 1, H1Unit)}
    (hsol : IsHelmholtzCauchySol k u0 0 u ux) {j : ℕ} (hj : j ∈ setA3 k) (x : Icc (0 : ℝ) 1) :
    ⟪h2ValL (u x), dirichletSineL2 j⟫ =
      Real.cos (Real.sqrt (-eigenFreq k j) * x.1) * ⟪h1ValL u0, dirichletSineL2 j⟫ ∧
    ⟪h1ValL (ux x), dirichletSineL2 j⟫ =
      -(Real.sqrt (-eigenFreq k j) * Real.sin (Real.sqrt (-eigenFreq k j) * x.1)) *
        ⟪h1ValL u0, dirichletSineL2 j⟫ := by
  have hlam : eigenFreq k j < 0 := (mem_setA3_iff k j).mp hj
  rcases ode_fourier_coeff hsol j with ⟨hy, hz, hy0, hz0⟩
  have hres := second_order_ode_neg (Real.sqrt_pos.mpr (neg_pos.mpr hlam)) hy
    (fun t ht ↦ by simpa [Real.sq_sqrt (neg_pos.mpr hlam).le] using hz t ht)
    (by rw [proj01_of_mem (left_mem_Icc.mpr zero_le_one), hz0]) x.2
  rwa [proj01_of_mem x.2, proj01_of_mem (left_mem_Icc.mpr zero_le_one), hy0] at hres

/-- Theorem 1 (`\label{thm:instability}`, `\eqref{uuu}`): Fourier coefficient of `u` in `A₃`. -/
theorem fourier_coeff_eq_cos_of_mem_A3 {k : ℝ} {u0 : H1Unit}
    {u : C(Set.Icc (0 : ℝ) 1, H2Unit)} {ux : C(Set.Icc (0 : ℝ) 1, H1Unit)}
    (hsol : IsHelmholtzCauchySol k u0 0 u ux) {j : ℕ} (hj : j ∈ setA3 k)
    (x : Set.Icc (0 : ℝ) 1) :
    ⟪h2ValL (u x), dirichletSineL2 j⟫ =
      Real.cos (Real.sqrt (-eigenFreq k j) * x.1) * ⟪h1ValL u0, dirichletSineL2 j⟫ :=
  (fourier_coeff_neg_pair hsol hj x).1

/-- Fourier coefficient of `u_x` for modes `j ∈ setA3 k`. -/
theorem fourier_coeff_ux_eq_neg_sin_of_mem_A3 {k : ℝ} {u0 : H1Unit}
    {u : C(Set.Icc (0 : ℝ) 1, H2Unit)} {ux : C(Set.Icc (0 : ℝ) 1, H1Unit)}
    (hsol : IsHelmholtzCauchySol k u0 0 u ux) {j : ℕ} (hj : j ∈ setA3 k)
    (x : Set.Icc (0 : ℝ) 1) :
    ⟪h1ValL (ux x), dirichletSineL2 j⟫ =
      -(Real.sqrt (-eigenFreq k j) * Real.sin (Real.sqrt (-eigenFreq k j) * x.1)) *
        ⟪h1ValL u0, dirichletSineL2 j⟫ :=
  (fourier_coeff_neg_pair hsol hj x).2

/-- Uniqueness of solutions to `\eqref{helmholtz}`--`\eqref{boundary1}` for arbitrary `k` and
`(u₀, u₁)`. -/
theorem unique_helmholtzCauchySol {k : ℝ} {u0 u1 : H1Unit}
    {u₁ u₂ : C(Set.Icc (0 : ℝ) 1, H2Unit)} {ux₁ ux₂ : C(Set.Icc (0 : ℝ) 1, H1Unit)}
    (h1 : IsHelmholtzCauchySol k u0 u1 u₁ ux₁) (h2 : IsHelmholtzCauchySol k u0 u1 u₂ ux₂) :
    u₁ = u₂ ∧ ux₁ = ux₂ := by
  have hsub : IsHelmholtzCauchySol k 0 0 (u₁ - u₂) (ux₁ - ux₂) := by
    simpa only [sub_eq_add_neg, add_neg_cancel] using
      isHelmholtzCauchySol_add h1 (isHelmholtzCauchySol_neg h2)
  have hz0 : ∀ j : ℕ, ⟪h1ValL (0 : H1Unit), dirichletSineL2 j⟫ = 0 :=
    fun j ↦ by rw [map_zero, inner_zero_left]
  have hzeroL2 : ∀ g : UnitIntervalL2, (∀ j : ℕ, ⟪g, dirichletSineL2 j⟫ = 0) → g = 0 :=
    fun g hg ↦ dirichletSineBasis.repr.injective <| lp.ext <| funext fun j ↦ by
      rw [dirichletSineBasis_repr_apply, real_inner_comm, hg j, map_zero]; rfl
  refine ⟨ContinuousMap.ext fun x ↦ sub_eq_zero.mp <| h2ValL_injective ?_,
    ContinuousMap.ext fun x ↦ sub_eq_zero.mp <| h1ValL_injective ?_⟩ <;>
    [rw [← ContinuousMap.sub_apply, map_zero]; rw [← ContinuousMap.sub_apply, map_zero]] <;>
    refine hzeroL2 _ fun j ↦ ?_ <;> rcases lt_trichotomy (eigenFreq k j) 0 with hn | hz | hp
  · rw [fourier_coeff_eq_cos_of_mem_A3 hsub ((mem_setA3_iff k j).mpr hn) x, hz0, mul_zero]
  · rw [fourier_coeff_eq_of_mem_A2 hsub ((mem_setA2_iff k j).mpr hz) x, hz0]
  · rw [fourier_coeff_eq_cosh_of_mem_A1 hsub ((mem_setA1_iff k j).mpr hp) x, hz0, mul_zero]
  · rw [fourier_coeff_ux_eq_neg_sin_of_mem_A3 hsub ((mem_setA3_iff k j).mpr hn) x, hz0, mul_zero]
  · exact fourier_coeff_ux_eq_zero_of_mem_A2 hsub ((mem_setA2_iff k j).mpr hz) x
  · rw [fourier_coeff_ux_eq_sinh_of_mem_A1 hsub ((mem_setA1_iff k j).mpr hp) x, hz0, mul_zero]

/-- Theorem 2 (`\label{thm:relation}`, `\eqref{relation}`): exponential identity relating
`(x, u(x))` and `(1, u(1))` for unstable modes `j ∈ setA1 k`. -/
theorem fourier_coeff_relation {k : ℝ} {u0 u1 : H1Unit}
    {u : C(Set.Icc (0 : ℝ) 1, H2Unit)} {ux : C(Set.Icc (0 : ℝ) 1, H1Unit)}
    (hsol : IsHelmholtzCauchySol k u0 u1 u ux) {j : ℕ} (hj : j ∈ setA1 k)
    (x : Set.Icc (0 : ℝ) 1) :
    eigenFreq k j * Real.exp ((1 - x.1) * Real.sqrt (eigenFreq k j)) *
        (⟪h2ValL (u x), dirichletSineL2 j⟫ +
          (Real.sqrt (eigenFreq k j))⁻¹ * ⟪h1ValL (ux x), dirichletSineL2 j⟫) =
      eigenFreq k j *
          ⟪h2ValL (u ⟨1, right_mem_Icc.mpr zero_le_one⟩), dirichletSineL2 j⟫ +
        Real.sqrt (eigenFreq k j) *
          ⟪h1ValL (ux ⟨1, right_mem_Icc.mpr zero_le_one⟩), dirichletSineL2 j⟫ := by
  have hlam : 0 < eigenFreq k j := (mem_setA1_iff k j).mp hj
  let r : ℝ := Real.sqrt (eigenFreq k j)
  have hr2 : r ^ 2 = eigenFreq k j := Real.sq_sqrt hlam.le
  rcases ode_fourier_coeff_general hsol j with ⟨hy, hz, _, _⟩
  have hz' : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun s ↦ ⟪h1ValL (ux (proj01 s)),
      dirichletSineL2 j⟫) (r ^ 2 * ⟪h2ValL (u (proj01 t)), dirichletSineL2 j⟫) (Icc 0 1) t :=
    fun t ht ↦ by have h := hz t ht; rwa [← hr2] at h
  have heq := (second_order_ode_pos hy hz' x.2).1.trans
    (second_order_ode_pos hy hz' (right_mem_Icc.mpr zero_le_one)).1.symm
  rw [proj01_of_mem x.2, proj01_of_mem (right_mem_Icc.mpr zero_le_one)] at heq
  let a1 := ⟪h2ValL (u ⟨1, right_mem_Icc.mpr zero_le_one⟩), dirichletSineL2 j⟫
  let b1 := ⟪h1ValL (ux ⟨1, right_mem_Icc.mpr zero_le_one⟩), dirichletSineL2 j⟫
  have hmul := congrArg (r * Real.exp r * ·) heq
  have hr1 : Real.exp r * Real.exp (-(r * 1)) = 1 := by rw [← Real.exp_add]; simp
  have hr2x : Real.exp r * Real.exp (-(r * x.1)) = Real.exp ((1 - x.1) * r) := by
    rw [← Real.exp_add]; congr 1; ring
  have hr_ne : r ≠ 0 := (Real.sqrt_pos.mpr hlam).ne'
  rw [show r * Real.exp r * (Real.exp (-(r * x.1)) * (r * ⟪h2ValL (u x), dirichletSineL2 j⟫ +
      ⟪h1ValL (ux x), dirichletSineL2 j⟫)) = eigenFreq k j * Real.exp ((1 - x.1) * r) *
      (⟪h2ValL (u x), dirichletSineL2 j⟫ + r⁻¹ * ⟪h1ValL (ux x), dirichletSineL2 j⟫) from by
    rw [← hr2x, ← hr2]; field_simp [hr_ne]] at hmul
  rw [hmul]; linear_combination (r * a1 + b1) * r * hr1 + a1 * hr2

/-! ### Realization of Classical `C²` Solutions on `H2Unit × H1Unit` -/

private lemma memLp_slice (F : ℝ × ℝ → ℝ) (hF : Continuous F) (x : ℝ) :
    MemLp (fun y ↦ F (x, y)) 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
  memLp_unitInterval_of_continuousOn
    (hF.comp (continuous_const.prodMk continuous_id)).continuousOn

private def sliceL2 (F : ℝ × ℝ → ℝ) (hF : Continuous F) (x : ℝ) : UnitIntervalL2 :=
  (memLp_slice F hF x).toLp (fun y ↦ F (x, y))

private lemma sliceL2_ae (F : ℝ × ℝ → ℝ) (hF : Continuous F) (x : ℝ) :
    (sliceL2 F hF x : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun y ↦ F (x, y) :=
  (memLp_slice F hF x).coeFn_toLp

private lemma lp_eq_sliceL2 {F : ℝ × ℝ → ℝ} (hF : Continuous F) {g : UnitIntervalL2}
    {f : ℝ → ℝ} {x : ℝ} (h1 : (g : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] f)
    (h2 : ∀ y, f y = F (x, y)) : g = sliceL2 F hF x :=
  Lp.ext (h1.trans ((EventuallyEq.of_eq (funext h2)).trans (sliceL2_ae F hF x).symm))

private lemma norm_unitIntervalL2_le_of_ae_abs_le {f : UnitIntervalL2} {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ᵐ y ∂volume.restrict (Ioo (0 : ℝ) 1), |(f : ℝ → ℝ) y| ≤ C) : ‖f‖ ≤ C := by
  have hsq : ‖f‖ ^ 2 ≤ C ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_unitIntervalL2_eq_integral,
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    have h1 : IntegrableOn (fun y ↦ (f : ℝ → ℝ) y * (f : ℝ → ℝ) y) (Ioo (0 : ℝ) 1) := by
      simpa only [IntegrableOn, sq] using (Lp.memLp f).integrable_sq
    have h2 : IntegrableOn (fun _ : ℝ ↦ C ^ 2) (Ioo (0 : ℝ) 1) := integrableOn_const (by simp)
    refine (integral_mono_ae h1 h2 ?_).trans_eq (by simp)
    filter_upwards [hb] with y hy; nlinarith [abs_nonneg ((f : ℝ → ℝ) y), sq_abs ((f : ℝ → ℝ) y)]
  exact (abs_le_of_sq_le_sq' hsq hC).2

private lemma continuous_sliceL2 (F : ℝ × ℝ → ℝ) (hF : Continuous F) :
    Continuous (fun x : Icc (0 : ℝ) 1 ↦ sliceL2 F hF x.1) := by
  rw [Metric.continuous_iff]; intro x₀ ε hε
  obtain ⟨δ, hδ, hdist⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hF.continuousOn)
    (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun x hx ↦ ?_⟩; rw [dist_eq_norm]
  refine (norm_unitIntervalL2_le_of_ae_abs_le (half_pos hε).le ?_).trans_lt (half_lt_self hε)
  filter_upwards [Lp.coeFn_sub (sliceL2 F hF x.1) (sliceL2 F hF x₀.1),
    sliceL2_ae F hF x.1, sliceL2_ae F hF x₀.1, ae_restrict_mem measurableSet_Ioo] with y hy h1 h2 hI
  simp only [hy, Pi.sub_apply, h1, h2]
  exact (hdist (x.1, y) ⟨x.2, Ioo_subset_Icc_self hI⟩ (x₀.1, y) ⟨x₀.2, Ioo_subset_Icc_self hI⟩
    (by simpa only [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Subtype.dist_eq] using hx)).le

private lemma tendsto_sliceL2_sub_sq {F : ℝ × ℝ → ℝ} (hF : Continuous F) (x₀ : Icc (0 : ℝ) 1) :
    Tendsto (fun x : Icc (0 : ℝ) 1 ↦ ‖sliceL2 F hF x.1 - sliceL2 F hF x₀.1‖ ^ 2) (𝓝 x₀) (𝓝 0) := by
  simpa using ((continuous_sliceL2 F hF).continuousAt (x := x₀).sub_const
    (sliceL2 F hF x₀.1)).norm.pow 2

private lemma hasDerivWithinAt_sliceL2 {F G : ℝ × ℝ → ℝ} (hF : Continuous F) (hG : Continuous G)
    (hder : ∀ t y : ℝ, HasDerivAt (fun s ↦ F (s, y)) (G (t, y)) t) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun t ↦ sliceL2 F hF (proj01 t).1) (sliceL2 G hG x) (Icc 0 1) x := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  obtain ⟨δ, hδ, hdist⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hG.continuousOn)
    (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun t ht htx ↦ ?_⟩
  have hsub_ne : t - x ≠ 0 := sub_ne_zero.mpr ht.2
  rw [slope_def_module, proj01_val_of_mem ht.1, proj01_val_of_mem hx, dist_eq_norm]
  refine (norm_unitIntervalL2_le_of_ae_abs_le (half_pos hε).le ?_).trans_lt (half_lt_self hε)
  filter_upwards [Lp.coeFn_sub ((t - x)⁻¹ • (sliceL2 F hF t - sliceL2 F hF x)) (sliceL2 G hG x),
    Lp.coeFn_smul (t - x)⁻¹ (sliceL2 F hF t - sliceL2 F hF x),
    Lp.coeFn_sub (sliceL2 F hF t) (sliceL2 F hF x), sliceL2_ae F hF t, sliceL2_ae F hF x,
    sliceL2_ae G hG x, ae_restrict_mem measurableSet_Ioo] with y hy1 hy2 hy3 hyt hyx hyg hyI
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le' (f := fun s ↦ F (s, y))
    (f' := fun s ↦ G (s, y)) (φ := G (x, y)) (C := ε / 2) (fun s _ ↦ (hder s y).hasDerivWithinAt)
    (fun s hs ↦ (hdist (s, y) ⟨uIcc_subset_Icc hx ht.1 hs, Ioo_subset_Icc_self hyI⟩
      (x, y) ⟨hx, Ioo_subset_Icc_self hyI⟩ <| by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]
        refine lt_of_le_of_lt ?_ (by simpa only [Real.dist_eq] using htx)
        rcases mem_uIcc.mp hs with h | h <;> rw [abs_le] <;> constructor <;>
          linarith [neg_abs_le (t - x), le_abs_self (t - x), h.1, h.2]).le)
    (convex_uIcc x t) left_mem_uIcc right_mem_uIcc
  rw [smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs] at hmv
  simp only [hy1, Pi.sub_apply, hy2, Pi.smul_apply, hy3, hyt, hyx, hyg, smul_eq_mul]
  rw [show (t - x)⁻¹ * (F (t, y) - F (x, y)) - G (x, y) =
      (t - x)⁻¹ * (F (t, y) - F (x, y) - (t - x) * G (x, y)) from by field_simp [hsub_ne],
    abs_mul, abs_inv]
  exact (mul_le_mul_of_nonneg_left hmv (inv_nonneg.mpr (abs_nonneg _))).trans_eq
    (by field_simp [abs_ne_zero.mpr hsub_ne])

private lemma continuous_of_sq_norm {α E : Type*} [TopologicalSpace α] [NormedAddCommGroup E]
    {f : α → E} {g : α → α → ℝ} (hnorm : ∀ x₀ x, ‖f x - f x₀‖ ^ 2 = g x₀ x)
    (hg : ∀ x₀, Tendsto (g x₀) (𝓝 x₀) (𝓝 0)) : Continuous f :=
  continuous_iff_continuousAt.mpr fun x₀ ↦ tendsto_iff_norm_sub_tendsto_zero.mpr <| by
    simpa only [← hnorm x₀, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using (hg x₀).sqrt

private lemma exists_h1Unit_of_contDiffOn {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Ioo (0 : ℝ) 1))
    (hm0 : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    (hm1 : MemLp (deriv f) 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    ∃ u : H1Unit, (h1ValL u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] f ∧
      (h1GradL u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] deriv f := by
  have hg : gradient f = deriv f := funext fun x ↦ by simp [gradient_eq_deriv]
  obtain ⟨v, h0, h1⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn
    (mu := volume) (Omega := unitIntervalOpen) (p := 2) hf hm0 (hg ▸ hm1)
  exact ⟨v, by simpa [h1ValL_apply] using h0, by rw [h1GradL_apply]; rwa [hg] at h1⟩

private def partialDeriv (d : ℝ × ℝ) (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := fderiv ℝ F p d

private lemma contDiff_partialDeriv {F : ℝ × ℝ → ℝ} {m n : ℕ∞ω} (hF : ContDiff ℝ n F)
    (hm : m + 1 ≤ n) (d : ℝ × ℝ) : ContDiff ℝ m (partialDeriv d F) :=
  (ContinuousLinearMap.apply ℝ ℝ d).contDiff.comp (hF.fderiv_right hm)

private lemma hasDerivAt_fst_cd {f : ℝ × ℝ → ℝ} {n : ℕ∞ω} (hf : ContDiff ℝ n f) (hn : n ≠ 0)
    (x y : ℝ) : HasDerivAt (fun t ↦ f (t, y)) (partialDeriv (1, 0) f (x, y)) x :=
  ((hf.differentiable hn) (x, y)).hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))

private lemma hasDerivAt_snd_cd {f : ℝ × ℝ → ℝ} {n : ℕ∞ω} (hf : ContDiff ℝ n f) (hn : n ≠ 0)
    (x y : ℝ) : HasDerivAt (fun s ↦ f (x, s)) (partialDeriv (0, 1) f (x, y)) y :=
  ((hf.differentiable hn) (x, y)).hasFDerivAt.comp_hasDerivAt y
    ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))

/-- Realization of a classical `C²` 2D Helmholtz Cauchy solution
`IsClassical2DHelmholtzSol k u0 u1 w` as a Sobolev Cauchy solution on `H2Unit × H1Unit`. -/
theorem IsClassical2DHelmholtzSol.toIsHelmholtzCauchySol
    {k : ℝ} {u0 u1 : ℝ → ℝ} {w : ℝ × ℝ → ℝ} (hw : IsClassical2DHelmholtzSol k u0 u1 w) :
    ∃ (u0H1 u1H1 : H1Unit) (u : C(Set.Icc (0 : ℝ) 1, H2Unit))
      (ux : C(Set.Icc (0 : ℝ) 1, H1Unit)),
      IsHelmholtzCauchySol k u0H1 u1H1 u ux ∧
      (∀ x : Set.Icc (0 : ℝ) 1,
        (h2ValL (u x) : ℝ → ℝ) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)]
          fun y ↦ w (x.1, y)) ∧
      (∀ x : Set.Icc (0 : ℝ) 1,
        (h1ValL (ux x) : ℝ → ℝ) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)]
          fun y ↦ deriv (fun t ↦ w (t, y)) x.1) ∧
      (h1ValL u0H1 : ℝ → ℝ) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)] u0 ∧
      (h1ValL u1H1 : ℝ → ℝ) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)] u1 := by
  let wy := partialDeriv (0, 1) w; let wyy := partialDeriv (0, 1) wy
  let wx := partialDeriv (1, 0) w; let wxy := partialDeriv (0, 1) wx
  let wxx := partialDeriv (1, 0) wx
  have hcw := hw.contDiff.continuous
  have hcwy_cd : ContDiff ℝ 1 wy := contDiff_partialDeriv hw.contDiff (by norm_num) (0, 1)
  have hcwx_cd : ContDiff ℝ 1 wx := contDiff_partialDeriv hw.contDiff (by norm_num) (1, 0)
  have hcwy := hcwy_cd.continuous; have hcwx := hcwx_cd.continuous
  have hcwyy := (contDiff_partialDeriv (m := 0) hcwy_cd le_rfl (0, 1)).continuous
  have hcwxy := (contDiff_partialDeriv (m := 0) hcwx_cd le_rfl (0, 1)).continuous
  have hcwxx := (contDiff_partialDeriv (m := 0) hcwx_cd le_rfl (1, 0)).continuous
  have hwy_eq : ∀ x y, deriv (fun s ↦ w (x, s)) y = wy (x, y) :=
    fun x y ↦ (hasDerivAt_snd_cd hw.contDiff (by norm_num) x y).deriv
  have hwyy_eq : ∀ x y, iteratedDeriv 2 (fun s ↦ w (x, s)) y = wyy (x, y) := fun x y ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, funext (hwy_eq x)]
    exact (hasDerivAt_snd_cd hcwy_cd one_ne_zero x y).deriv
  have hwx_eq : ∀ x y, deriv (fun t ↦ w (t, y)) x = wx (x, y) :=
    fun x y ↦ (hasDerivAt_fst_cd hw.contDiff (by norm_num) x y).deriv
  have hwxy_eq : ∀ x y, deriv (fun s ↦ wx (x, s)) y = wxy (x, y) :=
    fun x y ↦ (hasDerivAt_snd_cd hcwx_cd one_ne_zero x y).deriv
  have hExU : ∀ x : ℝ, ∃ u : H2Unit, h2ValL u = sliceL2 w hcw x ∧
      h1GradL (h2ToH1L u) = sliceL2 wy hcwy x ∧ h2SecondDerivL u = sliceL2 wyy hcwyy x := fun x ↦ by
    obtain ⟨u, hu0, hu1, hu2⟩ := exists_h2Unit_of_contDiffOn (f := fun y ↦ w (x, y))
      (hw.contDiff.comp (contDiff_const.prodMk contDiff_id)).contDiffOn (memLp_slice w hcw x)
      ((funext (hwy_eq x)).symm ▸ memLp_slice wy hcwy x)
      ((funext (hwyy_eq x)).symm ▸ memLp_slice wyy hcwyy x)
    exact ⟨u, lp_eq_sliceL2 hcw hu0 fun _ ↦ rfl,
      lp_eq_sliceL2 hcwy hu1 (hwy_eq x), lp_eq_sliceL2 hcwyy hu2 (hwyy_eq x)⟩
  have hExUx : ∀ x : ℝ, ∃ v : H1Unit,
      h1ValL v = sliceL2 wx hcwx x ∧ h1GradL v = sliceL2 wxy hcwxy x := fun x ↦ by
    obtain ⟨v, hv0, hv1⟩ := exists_h1Unit_of_contDiffOn (f := fun y ↦ wx (x, y))
      (hcwx_cd.comp (contDiff_const.prodMk contDiff_id)).contDiffOn (memLp_slice wx hcwx x)
      ((funext (hwxy_eq x)).symm ▸ memLp_slice wxy hcwxy x)
    exact ⟨v, lp_eq_sliceL2 hcwx hv0 fun _ ↦ rfl, lp_eq_sliceL2 hcwxy hv1 (hwxy_eq x)⟩
  let u : C(Icc (0 : ℝ) 1, H2Unit) := ⟨fun x ↦ (hExU x.1).choose, continuous_of_sq_norm
    (fun x₀ x ↦ by rw [norm_h2Unit_sq_eq, map_sub, map_sub, map_sub, map_sub,
      (hExU x.1).choose_spec.1, (hExU x₀.1).choose_spec.1, (hExU x.1).choose_spec.2.1,
      (hExU x₀.1).choose_spec.2.1, (hExU x.1).choose_spec.2.2, (hExU x₀.1).choose_spec.2.2])
    (fun x₀ ↦ by simpa only [add_zero] using ((tendsto_sliceL2_sub_sq hcw x₀).add
      (tendsto_sliceL2_sub_sq hcwy x₀)).add (tendsto_sliceL2_sub_sq hcwyy x₀))⟩
  let ux : C(Icc (0 : ℝ) 1, H1Unit) := ⟨fun x ↦ (hExUx x.1).choose, continuous_of_sq_norm
    (fun x₀ x ↦ by rw [norm_h1Unit_sq_eq, map_sub, map_sub, (hExUx x.1).choose_spec.1,
      (hExUx x₀.1).choose_spec.1, (hExUx x.1).choose_spec.2, (hExUx x₀.1).choose_spec.2])
    (fun x₀ ↦ by simpa only [add_zero] using
      (tendsto_sliceL2_sub_sq hcwx x₀).add (tendsto_sliceL2_sub_sq hcwxy x₀))⟩
  refine ⟨h2ToH1L (u ⟨0, left_mem_Icc.mpr zero_le_one⟩),
    ux ⟨0, left_mem_Icc.mpr zero_le_one⟩, u, ux,
    { dirichlet_y := fun x ↦ by
        rw [TauCeti.W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero (by norm_num) zero_lt_one,
          TauCeti.W1p.intervalTraceL_apply, show TauCeti.W1p.intervalRepresentativeL zero_lt_one
              (h2ToH1L (u x)) = ⟨fun y : Icc (0 : ℝ) 1 ↦ w (x.1, y.1),
              hcw.comp (continuous_const.prodMk continuous_subtype_val)⟩ from by
            rw [TauCeti.W1p.intervalRepresentativeL_eq_iff, ← h1ValL_apply, h1ValL_h2ToH1L]
            change (h2ValL (hExU x.1).choose : ℝ → ℝ) =ᵐ[_] _; rw [(hExU x.1).choose_spec.1]
            filter_upwards [sliceL2_ae w hcw x.1, ae_restrict_mem measurableSet_Ioo] with y hy hyI
            rw [hy]; simp [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hyI)]]
        exact Prod.ext (hw.bc_zero x.1 x.2) (hw.bc_one x.1 x.2)
      hasDeriv_u := fun x hx ↦ by
        rw [show (fun t ↦ h2ValL (u (proj01 t))) = fun t ↦ sliceL2 w hcw (proj01 t).1 from
            funext fun t ↦ (hExU (proj01 t).1).choose_spec.1,
          show h1ValL (ux (proj01 x)) = sliceL2 wx hcwx x by
            rw [proj01_of_mem hx]; exact (hExUx x).choose_spec.1]
        exact hasDerivWithinAt_sliceL2 hcw hcwx (hasDerivAt_fst_cd hw.contDiff (by norm_num)) hx
      hasDeriv_ux := fun x hx ↦ by
        have hrhs : -(h2SecondDerivL (u (proj01 x)) + k ^ 2 • h2ValL (u (proj01 x))) =
            sliceL2 wxx hcwxx x := by
          dsimp only [u, ContinuousMap.coe_mk]
          rw [(hExU _).choose_spec.2.2, (hExU _).choose_spec.1, proj01_val_of_mem hx]
          apply Lp.ext
          filter_upwards [Lp.coeFn_neg (sliceL2 wyy hcwyy x + k ^ 2 • sliceL2 w hcw x),
            Lp.coeFn_add (sliceL2 wyy hcwyy x) (k ^ 2 • sliceL2 w hcw x),
            Lp.coeFn_smul (k ^ 2) (sliceL2 w hcw x), sliceL2_ae wyy hcwyy x, sliceL2_ae w hcw x,
            sliceL2_ae wxx hcwxx x, ae_restrict_mem measurableSet_Ioo] with
            y hy1 hy2 hy3 hyy' hyw hyx' hyI
          rw [hy1, Pi.neg_apply, hy2, Pi.add_apply, hy3, Pi.smul_apply, smul_eq_mul,
            hyy', hyw, hyx']
          have hpde := hw.pde x hx y (Ioo_subset_Icc_self hyI)
          rw [iteratedDeriv_succ, iteratedDeriv_one, funext fun t ↦ hwx_eq t y,
            (hasDerivAt_fst_cd hcwx_cd one_ne_zero x y).deriv, hwyy_eq x y] at hpde; linarith
        rw [show (fun t ↦ h1ValL (ux (proj01 t))) = fun t ↦ sliceL2 wx hcwx (proj01 t).1 from
          funext fun t ↦ (hExUx (proj01 t).1).choose_spec.1, hrhs]
        exact hasDerivWithinAt_sliceL2 hcwx hcwxx (hasDerivAt_fst_cd hcwx_cd one_ne_zero) hx
      init_val := rfl, init_deriv := rfl },
    fun x ↦ (hExU x.1).choose_spec.1.symm ▸ sliceL2_ae w hcw x.1,
    fun x ↦ ((hExUx x.1).choose_spec.1.symm ▸ sliceL2_ae wx hcwx x.1).trans
      (EventuallyEq.of_eq (funext fun y ↦ (hwx_eq x.1 y).symm)),
    by rw [h1ValL_h2ToH1L]; change (h2ValL (hExU 0).choose : ℝ → ℝ) =ᵐ[_] _
       rw [(hExU 0).choose_spec.1]
       filter_upwards [sliceL2_ae w hcw 0, ae_restrict_mem measurableSet_Ioo] with y hy hyI
       exact hy.trans (hw.init_val y (Ioo_subset_Icc_self hyI)),
    by change (h1ValL (hExUx 0).choose : ℝ → ℝ) =ᵐ[_] _; rw [(hExUx 0).choose_spec.1]
       filter_upwards [sliceL2_ae wx hcwx 0, ae_restrict_mem measurableSet_Ioo] with y hy hyI
       exact hy.trans ((hwx_eq 0 y).symm.trans (hw.init_deriv y (Ioo_subset_Icc_self hyI)))⟩

/-! ### Explicit Single-Mode Cauchy Solutions in `A₃` and `A₁` -/

private lemma singleMode_isHelmholtzCauchySol {k : ℝ} {j : ℕ} {a b b' : ℝ → ℝ}
    (u : C(Icc (0 : ℝ) 1, H2Unit)) (ux : C(Icc (0 : ℝ) 1, H1Unit)) (c : ℝ)
    (hu_eq : ∀ x, u x = a x.1 • dirichletSineH2 j)
    (hux_eq : ∀ x, ux x = b x.1 • (dirichletSineH01 j : H1Unit))
    (ha : ∀ t : ℝ, HasDerivAt a (b t) t) (hb : ∀ t : ℝ, HasDerivAt b (b' t) t)
    (h2 : ∀ x ∈ Icc (0 : ℝ) 1, b' x = (dirichletEigenvalue j - k ^ 2) * a x)
    (ha0 : a 0 = c) (hb0 : b 0 = 0) :
    IsHelmholtzCauchySol k (c • h01InclL (dirichletSineH01 j)) 0 u ux := by
  obtain ⟨hdu, hdux⟩ := mode_cauchy_derivs hu_eq hux_eq ha hb h2
  exact { dirichlet_y := fun x ↦ by
            rw [hu_eq, map_smul]; exact Submodule.smul_mem _ _ (dirichletSineH2_mem_w1p0Submodule j)
          hasDeriv_u := hdu, hasDeriv_ux := hdux
          init_val := by rw [hu_eq, ha0, map_smul, h2ToH1L_dirichletSineH2]
          init_deriv := by rw [hux_eq, hb0, zero_smul] }

/-- Explicit oscillating single-mode `H²`-valued solution `u(x) = c cos(√(-λ_{j,k}) x) φ_j`. -/
def singleModeA3U (k : ℝ) (j : ℕ) (c : ℝ) : C(Set.Icc (0 : ℝ) 1, H2Unit) :=
  ⟨fun x ↦ (c * Real.cos (Real.sqrt (-eigenFreq k j) * x.1)) • dirichletSineH2 j, by fun_prop⟩

/-- Pointwise evaluation of `singleModeA3U`. -/
theorem singleModeA3U_apply (k : ℝ) (j : ℕ) (c : ℝ) (x : Set.Icc (0 : ℝ) 1) :
    singleModeA3U k j c x = (c * Real.cos (Real.sqrt (-eigenFreq k j) * x.1)) • dirichletSineH2 j :=
  by rw [singleModeA3U]; rfl

/-- Explicit `x`-derivative `u_x(x) = -c √(-λ_{j,k}) sin(√(-λ_{j,k}) x) φ_j` for `singleModeA3U`. -/
def singleModeA3Ux (k : ℝ) (j : ℕ) (c : ℝ) : C(Set.Icc (0 : ℝ) 1, H1Unit) :=
  ⟨fun x ↦ (-((c * Real.sqrt (-eigenFreq k j) *
      Real.sin (Real.sqrt (-eigenFreq k j) * x.1)) • (dirichletSineH01 j : H1Unit))), by fun_prop⟩

/-- Pointwise evaluation of `singleModeA3Ux`. -/
@[simp] theorem singleModeA3Ux_apply (k : ℝ) (j : ℕ) (c : ℝ) (x : Set.Icc (0 : ℝ) 1) :
    singleModeA3Ux k j c x = -((c * Real.sqrt (-eigenFreq k j) *
      Real.sin (Real.sqrt (-eigenFreq k j) * x.1)) • (dirichletSineH01 j : H1Unit)) := by
  rw [singleModeA3Ux]; rfl

/-- `(singleModeA3U k j c, singleModeA3Ux k j c)` solves the Cauchy problem for `j ∈ setA3 k`. -/
theorem singleModeA3CauchySol {k : ℝ} {j : ℕ} (hj : j ∈ setA3 k) (c : ℝ) :
    IsHelmholtzCauchySol k (c • h01InclL (dirichletSineH01 j)) 0
      (singleModeA3U k j c) (singleModeA3Ux k j c) := by
  let r := Real.sqrt (-eigenFreq k j)
  have hr2 : r ^ 2 = -eigenFreq k j := Real.sq_sqrt (neg_pos.mpr ((mem_setA3_iff k j).mp hj)).le
  let a := fun t ↦ c * Real.cos (r * t); let b := fun t ↦ -(c * r * Real.sin (r * t))
  have ha : ∀ t, HasDerivAt a (b t) t :=
    fun t ↦ ((hasDerivAt_mul_const r t).cos.const_mul c).congr_deriv (by dsimp only [b]; ring)
  have hb : ∀ t, HasDerivAt b (-(r ^ 2 * a t)) t := fun t ↦
    (((hasDerivAt_mul_const r t).sin.const_mul (c * r)).neg).congr_deriv (by dsimp only [a]; ring)
  exact singleMode_isHelmholtzCauchySol _ _ c (fun x ↦ by rw [singleModeA3U_apply])
    (fun x ↦ by rw [singleModeA3Ux_apply, ← neg_smul]) ha hb
    (fun x _ ↦ by rw [hr2, eigenFreq_def]; ring) (by simp [a]) (by simp [b])

/-- Explicit exponentially growing single-mode `H²`-valued solution `c cosh(√λ_{j,k} x) φ_j`. -/
def singleModeA1U (k : ℝ) (j : ℕ) (c : ℝ) : C(Set.Icc (0 : ℝ) 1, H2Unit) :=
  ⟨fun x ↦ (c * Real.cosh (Real.sqrt (eigenFreq k j) * x.1)) • dirichletSineH2 j, by fun_prop⟩

/-- Pointwise evaluation of `singleModeA1U`. -/
theorem singleModeA1U_apply (k : ℝ) (j : ℕ) (c : ℝ) (x : Set.Icc (0 : ℝ) 1) :
    singleModeA1U k j c x = (c * Real.cosh (Real.sqrt (eigenFreq k j) * x.1)) • dirichletSineH2 j :=
  by rw [singleModeA1U]; rfl

/-- Explicit `x`-derivative `u_x(x) = c √λ_{j,k} sinh(√λ_{j,k} x) φ_j` for `singleModeA1U`. -/
def singleModeA1Ux (k : ℝ) (j : ℕ) (c : ℝ) : C(Set.Icc (0 : ℝ) 1, H1Unit) :=
  ⟨fun x ↦ (c * Real.sqrt (eigenFreq k j) *
      Real.sinh (Real.sqrt (eigenFreq k j) * x.1)) • (dirichletSineH01 j : H1Unit), by fun_prop⟩

/-- Pointwise evaluation of `singleModeA1Ux`. -/
@[simp] theorem singleModeA1Ux_apply (k : ℝ) (j : ℕ) (c : ℝ) (x : Set.Icc (0 : ℝ) 1) :
    singleModeA1Ux k j c x = (c * Real.sqrt (eigenFreq k j) *
      Real.sinh (Real.sqrt (eigenFreq k j) * x.1)) • (dirichletSineH01 j : H1Unit) := by
  rw [singleModeA1Ux]; rfl

/-- `(singleModeA1U k j c, singleModeA1Ux k j c)` solves the Cauchy problem for `j ∈ setA1 k`. -/
theorem singleModeA1CauchySol {k : ℝ} {j : ℕ} (hj : j ∈ setA1 k) (c : ℝ) :
    IsHelmholtzCauchySol k (c • h01InclL (dirichletSineH01 j)) 0
      (singleModeA1U k j c) (singleModeA1Ux k j c) := by
  let r := Real.sqrt (eigenFreq k j)
  have hr2 : r ^ 2 = eigenFreq k j := Real.sq_sqrt ((mem_setA1_iff k j).mp hj).le
  let a := fun t ↦ c * Real.cosh (r * t); let b := fun t ↦ c * r * Real.sinh (r * t)
  have ha : ∀ t, HasDerivAt a (b t) t :=
    fun t ↦ ((hasDerivAt_mul_const r t).cosh.const_mul c).congr_deriv (by dsimp only [b]; ring)
  have hb : ∀ t, HasDerivAt b (r ^ 2 * a t) t := fun t ↦
    ((hasDerivAt_mul_const r t).sinh.const_mul (c * r)).congr_deriv (by dsimp only [a]; ring)
  exact singleMode_isHelmholtzCauchySol _ _ c (fun x ↦ by rw [singleModeA1U_apply])
    (fun x ↦ by rw [singleModeA1Ux_apply]) ha hb
    (fun x _ ↦ by rw [hr2, eigenFreq_def]) (by simp [a]) (by simp [b])

end Papers.arxiv_2206_11323
