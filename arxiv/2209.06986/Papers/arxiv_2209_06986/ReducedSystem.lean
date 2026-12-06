module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Álvaro Castañeda, Salomón Rebollo-Perdomo,
   "Discrete and continuous dynamics of real $3$-dimensional nilpotent polynomial vector
   fields", arXiv:2209.06986v1, https://arxiv.org/abs/2209.06986v1, DOI:
   https://doi.org/10.1007/s00013-024-02085-8. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2209_06986.CubicPotential
public import Papers.arxiv_2209_06986.Defs

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Reduced 3D System, Cylindrical Level Surfaces, and Exact Periodic Trajectories

This file studies the reduced $3$-dimensional differential system (13) from Section 4.1 (Case 3)
of Castañeda and Rebollo-Perdomo (`arXiv:2209.06986`):
$$x' = y - 1, \qquad y' = z, \qquad z' = y(y - 2).$$
We prove conservation of the polynomial first integral $H(x, y, z) = G(y, z) = U(y) + z^2/2$ along
maximal trajectories, establish an explicit homeomorphism $\mathbb{R} \times S^1 \simeq_t
\mathcal{S}_c$ onto each cylindrical level component $\mathcal{S}_c$ for $c \in (0, 4/3)$,
construct global solutions via the monotone angle-time relation $\tau(\theta) = \int_0^\theta
\omega(c, \varphi)^{-1}\,d\varphi$, and deduce that $\mathcal{S}_c$ is an isochronous periodic
surface of minimal period $T(c)$ when $L(c) = 0$ whereas every trajectory on $\mathcal{S}_c$
escapes to infinity in both forward and backward time when $L(c) \neq 0$.

All results in this file rely solely on standard Lean axioms.
-/

namespace Papers.arxiv_2209_06986

open Set Filter Topology Real MeasureTheory

public section

noncomputable section

/-! ### 1. The Reduced System (13) and its First Integral -/

/-- The reduced $3$-dimensional polynomial vector field of equation (13):
`Vred(x, y, z) = (y - 1, z, y(y - 2))`. -/
def Vred (q : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![q 1 - 1, q 2, q 1 * (q 1 - 2)]

/-- The polynomial first integral `H(x, y, z) = G(y, z) = U(y) + z²/2` of the reduced system. -/
def Hred (q : Fin 3 → ℝ) : ℝ := Gred (q 1) (q 2)

@[simp] theorem Vred_apply_zero (q : Fin 3 → ℝ) : Vred q 0 = q 1 - 1 := by unfold Vred; rfl
@[simp] theorem Vred_apply_one (q : Fin 3 → ℝ) : Vred q 1 = q 2 := by unfold Vred; rfl
@[simp] theorem Vred_apply_two (q : Fin 3 → ℝ) : Vred q 2 = q 1 * (q 1 - 2) := by unfold Vred; rfl
@[simp] theorem Hred_def (q : Fin 3 → ℝ) : Hred q = Gred (q 1) (q 2) := by unfold Hred; rfl

theorem contDiff_Vred {n : WithTop ℕ∞} : ContDiff ℝ n Vred := by
  refine contDiff_pi.mpr fun i => ?_
  fin_cases i
  · exact (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 1).sub contDiff_const
  · exact contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 2
  · exact (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 1).mul
      ((contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 1).sub contDiff_const)

/-- Along any integral curve of `Vred`, the first integral `Hred` has zero time derivative. -/
theorem hasDerivAt_Hred_comp {γ : ℝ → Fin 3 → ℝ} {t : ℝ}
    (hγ : HasDerivAt γ (Vred (γ t)) t) :
    HasDerivAt (fun s => Hred (γ s)) 0 t := by
  rw [hasDerivAt_pi] at hγ
  have h1 : HasDerivAt (fun s => γ s 1) (γ t 2) t := by simpa using hγ 1
  have h2 : HasDerivAt (fun s => γ s 2) (γ t 1 * (γ t 1 - 2)) t := by simpa using hγ 2
  have hU : HasDerivAt (fun s => U (γ s 1)) (γ t 1 * (2 - γ t 1) * γ t 2) t := by
    simpa [Function.comp_def] using (hasDerivAt_U (γ t 1)).comp t h1
  have hZ : HasDerivAt (fun s => (γ s 2) ^ 2 / 2)
      (2 * (γ t 2) ^ (2 - 1) * (γ t 1 * (γ t 1 - 2)) / 2) t := by
    simpa [Function.comp_def] using ((hasDerivAt_pow 2 (γ t 2)).comp t h2).div_const 2
  have hsum := hU.add hZ
  have hzero : γ t 1 * (2 - γ t 1) * γ t 2 +
      2 * (γ t 2) ^ (2 - 1) * (γ t 1 * (γ t 1 - 2)) / 2 = 0 := by ring
  rw [hzero] at hsum
  exact hsum.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s => by simp [Hred_def, Gred_def])

/-- Conservation of the first integral `Hred` along maximal trajectories of `Vred`. -/
theorem Hred_const_along_maxTrajectory (q : Fin 3 → ℝ) {t : ℝ} (ht : t ∈ maxInterval Vred q) :
    Hred (maxTrajectory Vred q t) = Hred q := by
  set f : ℝ → ℝ := fun s => Hred (maxTrajectory Vred q s)
  have h0 : (0 : ℝ) ∈ maxInterval Vred q := zero_mem_maxInterval contDiff_Vred q
  have hderiv : ∀ s ∈ maxInterval Vred q, HasDerivAt f 0 s := fun s hs =>
    hasDerivAt_Hred_comp (hasDerivAt_maxTrajectory contDiff_Vred q hs)
  have hf0 : f 0 = Hred q := by simp [f]
  rw [← hf0]
  rcases lt_trichotomy 0 t with hlt | rfl | hgt
  · have hsub : Icc (0 : ℝ) t ⊆ maxInterval Vred q := fun s hs =>
      (ordConnected_maxInterval Vred q).out h0 ht hs
    obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) hlt
      (fun s hs => (hderiv s (hsub hs)).continuousAt.continuousWithinAt)
      (fun s hs => hderiv s (hsub (Ioo_subset_Icc_self hs)))
    have hne : t - 0 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hlt)
    have : f t - f 0 = 0 := by
      have := (div_eq_iff hne).mp hslope.symm
      linarith
    linarith
  · rfl
  · have hsub : Icc t (0 : ℝ) ⊆ maxInterval Vred q := fun s hs =>
      (ordConnected_maxInterval Vred q).out ht h0 hs
    obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) hgt
      (fun s hs => (hderiv s (hsub hs)).continuousAt.continuousWithinAt)
      (fun s hs => hderiv s (hsub (Ioo_subset_Icc_self hs)))
    have hne : 0 - t ≠ 0 := sub_ne_zero.mpr (ne_of_gt hgt)
    have : f 0 - f t = 0 := by
      have := (div_eq_iff hne).mp hslope.symm
      linarith
    linarith

/-! ### 2. Period Annulus and Cylindrical Level Components `cylSurface c` -/

/-- The period annulus `𝒫 = {(y, z) ∈ ℝ² | 0 < G(y, z) < 4/3, y < 2}` surrounding the center
`(0, 0)` of the planar Hamiltonian system associated with `G`. -/
def periodAnnulus : Set (ℝ × ℝ) :=
  {p | Gred p.1 p.2 ∈ Ioo (0 : ℝ) (4 / 3) ∧ p.1 < 2}

/-- The cylindrical level component `𝒮_c = {(x, y, z) ∈ ℝ³ | G(y, z) = c, y < 2}` of `H⁻¹(c)`
for `c ∈ (0, 4/3)`. -/
def cylSurface (c : ℝ) : Set (Fin 3 → ℝ) :=
  {q | Gred (q 1) (q 2) = c ∧ q 1 < 2}

@[simp] theorem mem_periodAnnulus_iff (p : ℝ × ℝ) :
    p ∈ periodAnnulus ↔ Gred p.1 p.2 ∈ Ioo (0 : ℝ) (4 / 3) ∧ p.1 < 2 := by
  unfold periodAnnulus; rfl

@[simp] theorem mem_cylSurface_iff (c : ℝ) (q : Fin 3 → ℝ) :
    q ∈ cylSurface c ↔ Gred (q 1) (q 2) = c ∧ q 1 < 2 := by
  unfold cylSurface; rfl

theorem continuous_Gred : Continuous (fun p : ℝ × ℝ => Gred p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ => Gred p.1 p.2) = fun p => U p.1 + p.2 ^ 2 / 2 := by
    funext p; exact Gred_def p.1 p.2
  rw [heq]
  exact (continuous_U.comp continuous_fst).add ((continuous_snd.pow 2).div_const 2)

/-- For `c ∈ (0, 4/3)`, the cylindrical component `cylSurface c` is closed in `ℝ³`. -/
theorem isClosed_cylSurface {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (4 / 3)) : IsClosed (cylSurface c) := by
  have heq : cylSurface c =
      {q : Fin 3 → ℝ | Gred (q 1) (q 2) = c} ∩ {q : Fin 3 → ℝ | q 1 ≤ 2} := by
    ext q
    simp only [mem_cylSurface_iff, mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨hG, hy⟩
      exact ⟨hG, le_of_lt hy⟩
    · rintro ⟨hG, hy⟩
      refine ⟨hG, lt_of_le_of_ne hy ?_⟩
      intro hy2
      rw [hy2, Gred_def, U_two] at hG
      have hsq : 0 ≤ (q 2) ^ 2 / 2 := by positivity
      linarith [hc.2]
  rw [heq]
  refine IsClosed.inter ?_ (isClosed_le (continuous_apply 1) continuous_const)
  have hp : Continuous (fun q : Fin 3 → ℝ => (q 1, q 2)) :=
    (continuous_apply 1).prodMk (continuous_apply 2)
  have hcont : Continuous (fun q : Fin 3 → ℝ => Gred (q 1) (q 2)) :=
    continuous_Gred.comp hp
  exact isClosed_eq hcont continuous_const

/-- Every point `q ∈ cylSurface c` has `y`-coordinate confined to `[y_-(c), y_+(c)]`. -/
theorem y_mem_Icc_of_mem_cylSurface {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (4 / 3)) {q : Fin 3 → ℝ}
    (hq : q ∈ cylSurface c) : q 1 ∈ Icc (yMinus c) (yPlus c) := by
  rw [mem_cylSurface_iff] at hq
  have hUle : U (q 1) ≤ c := by
    rw [Gred_def] at hq
    have hsq : 0 ≤ (q 2) ^ 2 / 2 := by positivity
    linarith [hq.1]
  constructor
  · by_contra hlt
    push Not at hlt
    have hy0 : q 1 ≤ 0 := le_of_lt (lt_trans hlt (yMinus_mem_Ioo hc).2)
    have hgt := strictAntiOn_U_Iic_zero hy0 (le_of_lt (yMinus_mem_Ioo hc).2) hlt
    rw [U_yMinus hc] at hgt
    linarith
  · by_contra hlt
    push Not at hlt
    have hy0 : 0 ≤ q 1 := le_of_lt (lt_trans (yPlus_mem_Ioo hc).1 hlt)
    have hgt := strictMonoOn_U_Icc_zero_two
      ⟨le_of_lt (yPlus_mem_Ioo hc).1, le_of_lt (yPlus_mem_Ioo hc).2⟩
      ⟨hy0, le_of_lt hq.2⟩ hlt
    rw [U_yPlus hc] at hgt
    linarith

/-- Explicit cylinder parametrization `ℝ × S¹ → ℝ³` of the level component `cylSurface c`. -/
def cylParam (c : ℝ) (p : ℝ × Circle) : Fin 3 → ℝ :=
  ![p.1,
    yMid c + yRad c * (p.2 : ℂ).im,
    yRad c * (p.2 : ℂ).re *
      Real.sqrt ((2 / 3) * (yThree c - (yMid c + yRad c * (p.2 : ℂ).im)))]

@[simp] theorem cylParam_apply_zero (c : ℝ) (p : ℝ × Circle) : cylParam c p 0 = p.1 := by
  unfold cylParam; rfl

@[simp] theorem cylParam_apply_one (c : ℝ) (p : ℝ × Circle) :
    cylParam c p 1 = yMid c + yRad c * (p.2 : ℂ).im := by
  unfold cylParam; rfl

@[simp] theorem cylParam_apply_two (c : ℝ) (p : ℝ × Circle) :
    cylParam c p 2 = yRad c * (p.2 : ℂ).re *
      Real.sqrt ((2 / 3) * (yThree c - (yMid c + yRad c * (p.2 : ℂ).im))) := by
  unfold cylParam; rfl

private theorem circle_re_sq_add_im_sq (u : Circle) :
    (u : ℂ).re ^ 2 + (u : ℂ).im ^ 2 = 1 := by
  have hn : Complex.normSq (u : ℂ) = 1 := by
    rw [Complex.normSq_eq_norm_sq, Circle.norm_coe]
    norm_num
  simpa [Complex.normSq_apply, sq] using hn

private theorem circle_im_mem_Icc (u : Circle) : (u : ℂ).im ∈ Icc (-1 : ℝ) 1 := by
  have h := circle_re_sq_add_im_sq u
  have hsq : (u : ℂ).im ^ 2 ≤ 1 := by nlinarith [sq_nonneg (u : ℂ).re]
  exact ⟨by nlinarith, by nlinarith⟩

theorem cylParam_mem_cylSurface {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (4 / 3)) (p : ℝ × Circle) :
    cylParam c p ∈ cylSurface c := by
  rw [mem_cylSurface_iff, cylParam_apply_one, cylParam_apply_two]
  set u : ℂ := (p.2 : ℂ)
  set y : ℝ := yMid c + yRad c * u.im
  have him : u.im ∈ Icc (-1 : ℝ) 1 := circle_im_mem_Icc p.2
  have hr : 0 < yRad c := yRad_pos hc
  have hy_le : y ≤ yPlus c := by
    rw [yRad_def] at hr
    simp only [y, yMid_def, yRad_def]
    nlinarith [him.2, hr]
  have hy_lt2 : y < 2 := lt_of_le_of_lt hy_le (yPlus_mem_Ioo hc).2
  have hpos : 0 < (2 / 3 : ℝ) * (yThree c - y) := by
    have hlt : yPlus c < yThree c := lt_trans (yPlus_mem_Ioo hc).2 (yThree_mem_Ioo hc).1
    linarith
  have hre : u.re ^ 2 = 1 - u.im ^ 2 := by linarith [circle_re_sq_add_im_sq p.2]
  refine ⟨?_, hy_lt2⟩
  rw [Gred_def]
  have hzsq : (yRad c * u.re * Real.sqrt ((2 / 3) * (yThree c - y))) ^ 2 = 2 * (c - U y) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hpos), two_sub_U_eq_prod hc y, hre]
    simp only [y, yMid_def, yRad_def]
    ring
  linarith

private theorem cylParam_exp (c x θ : ℝ) :
    cylParam c (x, Circle.exp θ) = ![x, yTrig c θ, zTrig c θ] := by
  ext i
  fin_cases i
  · simp
  · simp [yTrig_def]
  · simp [zTrig_def, omega_def, omegaSq_def, yTrig_def]

private def cylParamInv {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (4 / 3)) (q : cylSurface c) :
    ℝ × Circle :=
  let y := q.1 1
  let z := q.1 2
  let s := Real.sqrt ((2 / 3) * (yThree c - y))
  let w : ℂ := ⟨z / (yRad c * s), (y - yMid c) / yRad c⟩
  (q.1 0, ⟨w, mem_sphere_zero_iff_norm.mpr (by
    have hyIcc := y_mem_Icc_of_mem_cylSurface hc q.2
    have hr_pos : 0 < yRad c := yRad_pos hc
    have hrad_ne : yRad c ≠ 0 := ne_of_gt hr_pos
    have hpos : 0 < (2 / 3 : ℝ) * (yThree c - y) := by
      have hlt : yPlus c < yThree c := lt_trans (yPlus_mem_Ioo hc).2 (yThree_mem_Ioo hc).1
      linarith [hyIcc.2]
    have hs_sq : s ^ 2 = (2 / 3) * (yThree c - y) := Real.sq_sqrt (le_of_lt hpos)
    have hzsq : z ^ 2 = 2 * (c - U y) := by
      have hG := q.2.1
      rw [Gred_def] at hG
      linarith
    have hnsq : Complex.normSq w = 1 := by
      simp only [w, Complex.normSq_apply, ← sq]
      rw [div_pow, div_pow, mul_pow, hs_sq, hzsq, two_sub_U_eq_prod hc y]
      have hy3_ne : yThree c - y ≠ 0 := by linarith
      field_simp [hrad_ne, hy3_ne]
      rw [yMid_def, yRad_def]
      ring
    rw [Complex.norm_def, hnsq, Real.sqrt_one])⟩)

/-- Explicit homeomorphism `(ℝ × Circle) ≃ₜ cylSurface c` for every `c ∈ (0, 4/3)`. -/
def cylSurfaceHomeomorph {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (4 / 3)) :
    (ℝ × Circle) ≃ₜ cylSurface c where
  toFun p := ⟨cylParam c p, cylParam_mem_cylSurface hc p⟩
  invFun q := cylParamInv hc q
  left_inv p := by
    rcases p with ⟨x, u⟩
    apply Prod.ext
    · simp [cylParamInv]
    · apply Subtype.ext
      apply Complex.ext
      · simp only [cylParamInv, cylParam_apply_one, cylParam_apply_two]
        have hr_ne : yRad c ≠ 0 := ne_of_gt (yRad_pos hc)
        have him := circle_im_mem_Icc u
        have hpos : 0 < (2 / 3 : ℝ) * (yThree c - (yMid c + yRad c * (u : ℂ).im)) := by
          have hr : 0 < yRad c := yRad_pos hc
          rw [yRad_def] at hr
          have hy_le : yMid c + yRad c * (u : ℂ).im ≤ yPlus c := by
            rw [yMid_def, yRad_def]
            nlinarith [him.2, hr]
          have hlt : yPlus c < yThree c := lt_trans (yPlus_mem_Ioo hc).2 (yThree_mem_Ioo hc).1
          linarith
        set s := Real.sqrt ((2 / 3) * (yThree c - (yMid c + yRad c * (u : ℂ).im)))
        have hs_ne : s ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
        field_simp [hr_ne, hs_ne]
      · simp only [cylParamInv, cylParam_apply_one]
        have hr_ne : yRad c ≠ 0 := ne_of_gt (yRad_pos hc)
        field_simp [hr_ne]
        ring
  right_inv q := by
    apply Subtype.ext
    ext i
    have hyIcc := y_mem_Icc_of_mem_cylSurface hc q.2
    have hr_ne : yRad c ≠ 0 := ne_of_gt (yRad_pos hc)
    have hpos : 0 < (2 / 3 : ℝ) * (yThree c - q.1 1) := by
      have hlt : yPlus c < yThree c := lt_trans (yPlus_mem_Ioo hc).2 (yThree_mem_Ioo hc).1
      linarith [hyIcc.2]
    set s := Real.sqrt ((2 / 3) * (yThree c - q.1 1))
    have hs_ne : s ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
    have hy_eq : yMid c + yRad c * ((q.1 1 - yMid c) / yRad c) = q.1 1 := by
      field_simp [hr_ne]
      ring
    fin_cases i
    · change cylParam c (cylParamInv hc q) 0 = q.1 0
      simp [cylParamInv]
    · change cylParam c (cylParamInv hc q) 1 = q.1 1
      simp only [cylParam_apply_one, cylParamInv]
      exact hy_eq
    · change cylParam c (cylParamInv hc q) 2 = q.1 2
      simp only [cylParam_apply_two, cylParamInv]
      rw [hy_eq]
      change yRad c * (q.1 2 / (yRad c * s)) * s = q.1 2
      field_simp [hr_ne, hs_ne]
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    have hre : Continuous (fun p : ℝ × Circle => ((p.2 : Circle) : ℂ).re) :=
      Complex.continuous_re.comp (continuous_subtype_val.comp continuous_snd)
    have him : Continuous (fun p : ℝ × Circle => ((p.2 : Circle) : ℂ).im) :=
      Complex.continuous_im.comp (continuous_subtype_val.comp continuous_snd)
    have hy : Continuous (fun p : ℝ × Circle => yMid c + yRad c * ((p.2 : Circle) : ℂ).im) :=
      continuous_const.add (continuous_const.mul him)
    fin_cases i
    · change Continuous (fun p : ℝ × Circle => cylParam c p 0)
      simp only [cylParam_apply_zero]
      exact continuous_fst
    · change Continuous (fun p : ℝ × Circle => cylParam c p 1)
      simp only [cylParam_apply_one]
      exact hy
    · change Continuous (fun p : ℝ × Circle => cylParam c p 2)
      simp only [cylParam_apply_two]
      have hsq : Continuous (fun p : ℝ × Circle =>
          Real.sqrt ((2 / 3) * (yThree c - (yMid c + yRad c * ((p.2 : Circle) : ℂ).im)))) :=
        Real.continuous_sqrt.comp (continuous_const.mul (continuous_const.sub hy))
      exact (continuous_const.mul hre).mul hsq
  continuous_invFun := by
    refine Continuous.prodMk ((continuous_apply 0).comp continuous_subtype_val) ?_
    refine Continuous.subtype_mk ?_ _
    have hy : Continuous (fun q : cylSurface c => q.1 1) :=
      (continuous_apply 1).comp continuous_subtype_val
    have hz : Continuous (fun q : cylSurface c => q.1 2) :=
      (continuous_apply 2).comp continuous_subtype_val
    have hs : Continuous (fun q : cylSurface c => Real.sqrt ((2 / 3) * (yThree c - q.1 1))) :=
      Real.continuous_sqrt.comp (continuous_const.mul (continuous_const.sub hy))
    have hre : Continuous (fun q : cylSurface c =>
        q.1 2 / (yRad c * Real.sqrt ((2 / 3) * (yThree c - q.1 1)))) := by
      refine hz.div (continuous_const.mul hs) fun q => ?_
      have hyIcc := y_mem_Icc_of_mem_cylSurface hc q.2
      have hpos : 0 < (2 / 3 : ℝ) * (yThree c - q.1 1) := by
        have hlt : yPlus c < yThree c := lt_trans (yPlus_mem_Ioo hc).2 (yThree_mem_Ioo hc).1
        linarith [hyIcc.2]
      exact ne_of_gt (mul_pos (yRad_pos hc) (Real.sqrt_pos.mpr hpos))
    have him : Continuous (fun q : cylSurface c => (q.1 1 - yMid c) / yRad c) :=
      (hy.sub continuous_const).div_const (yRad c)
    have hI : Continuous (fun _ : cylSurface c => Complex.I) := continuous_const
    refine ((Complex.continuous_ofReal.comp hre).add
      ((Complex.continuous_ofReal.comp him).mul hI)).congr fun q => ?_
    set r₁ : ℝ := q.1 2 / (yRad c * Real.sqrt ((2 / 3) * (yThree c - q.1 1)))
    set r₂ : ℝ := (q.1 1 - yMid c) / yRad c
    change ((r₁ : ℂ) + (r₂ : ℂ) * Complex.I) = ⟨r₁, r₂⟩
    apply Complex.ext <;> simp

@[simp] theorem cylSurfaceHomeomorph_apply_coe {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (4 / 3))
    (p : ℝ × Circle) :
    ((cylSurfaceHomeomorph hc p : cylSurface c) : Fin 3 → ℝ) = cylParam c p := by
  unfold cylSurfaceHomeomorph; rfl

/-- Every point `q ∈ cylSurface c` admits trigonometric coordinates `(q 0, θ₀)`. -/
theorem exists_trig_coords_of_mem_cylSurface {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (4 / 3))
    {q : Fin 3 → ℝ} (hq : q ∈ cylSurface c) :
    ∃ θ₀ : ℝ, q = ![q 0, yTrig c θ₀, zTrig c θ₀] := by
  set p := (cylSurfaceHomeomorph hc).symm ⟨q, hq⟩
  set θ₀ := Complex.arg (p.2 : ℂ)
  have hexp : Circle.exp θ₀ = p.2 := by
    apply Subtype.ext
    change Complex.exp (θ₀ * Complex.I) = (p.2 : ℂ)
    have hnorm := Complex.norm_mul_exp_arg_mul_I (p.2 : ℂ)
    rw [Circle.norm_coe, Complex.ofReal_one, one_mul] at hnorm
    exact hnorm
  have hp0 : p.1 = q 0 := rfl
  have happly : cylParam c p = q :=
    congrArg Subtype.val ((cylSurfaceHomeomorph hc).apply_symm_apply ⟨q, hq⟩)
  refine ⟨θ₀, ?_⟩
  rw [← cylParam_exp c (q 0) θ₀, ← hp0, hexp]
  exact happly.symm

/-! ### 3. Exact Global Periodic Solutions via `angleTime` and `thetaOfTime` -/

/-- Elapsed time `angleTime c θ = ∫_0^θ ω(c, φ)⁻¹ dφ` along the planar periodic orbit `γ_c`. -/
def angleTime (c θ : ℝ) : ℝ :=
  ∫ φ in (0 : ℝ)..θ, 1 / omega c φ

theorem angleTime_def (c θ : ℝ) : angleTime c θ = ∫ φ in (0 : ℝ)..θ, 1 / omega c φ := by
  unfold angleTime; rfl

@[simp] theorem angleTime_zero (c : ℝ) : angleTime c 0 = 0 := by
  rw [angleTime_def, intervalIntegral.integral_same]

theorem periodFun_pos {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (4 / 3)) : 0 < periodFun c := by
  rw [periodFun_def]
  linarith [Jint_zero_pos hc]

theorem hasDerivAt_angleTime {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (4 / 3)) (θ : ℝ) :
    HasDerivAt (angleTime c) (1 / omega c θ) θ := by
  have hcont : Continuous (fun φ => 1 / omega c φ) :=
    continuous_const.div (continuous_omega_theta c) fun φ => ne_of_gt (omega_pos hc φ)
  have h := intervalIntegral.integral_hasDerivAt_right
    (hcont.intervalIntegrable 0 θ)
    (hcont.stronglyMeasurable.stronglyMeasurableAtFilter)
    hcont.continuousAt
  have heq : angleTime c = fun u => ∫ φ in (0 : ℝ)..u, 1 / omega c φ := funext (angleTime_def c)
  rwa [← heq] at h

theorem continuous_angleTime {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (4 / 3)) :
    Continuous (angleTime c) :=
  continuous_iff_continuousAt.mpr fun θ => (hasDerivAt_angleTime hc θ).continuousAt

theorem strictMono_angleTime {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (4 / 3)) :
    StrictMono (angleTime c) := by
  apply strictMono_of_deriv_pos
  intro θ
  rw [(hasDerivAt_angleTime hc θ).deriv]
  exact div_pos zero_lt_one (omega_pos hc θ)

theorem yTrig_add_two_pi (c θ : ℝ) : yTrig c (θ + 2 * Real.pi) = yTrig c θ := by
  rw [yTrig_def, yTrig_def, Real.sin_add_two_pi]

theorem yTrig_pi_sub (c θ : ℝ) : yTrig c (Real.pi - θ) = yTrig c θ := by
  rw [yTrig_def, yTrig_def, Real.sin_pi_sub]

theorem omega_add_two_pi (c θ : ℝ) : omega c (θ + 2 * Real.pi) = omega c θ := by
  rw [omega_def, omega_def, omegaSq_def, omegaSq_def, yTrig_add_two_pi]

theorem omega_pi_sub (c θ : ℝ) : omega c (Real.pi - θ) = omega c θ := by
  rw [omega_def, omega_def, omegaSq_def, omegaSq_def, yTrig_pi_sub]

theorem zTrig_add_two_pi (c θ : ℝ) : zTrig c (θ + 2 * Real.pi) = zTrig c θ := by
  rw [zTrig_def, zTrig_def, Real.cos_add_two_pi, omega_add_two_pi]

private theorem integral_add_period_const {f : ℝ → ℝ} {T : ℝ} (hf : Continuous f)
    (hper : ∀ x, f (x + T) = f x) (a b : ℝ) :
    ∫ x in a..(a + T), f x = ∫ x in b..(b + T), f x := by
  set g : ℝ → ℝ := fun u => ∫ x in u..(u + T), f x
  have hg_eq : ∀ u, g u = (∫ x in (0 : ℝ)..(u + T), f x) - (∫ x in (0 : ℝ)..u, f x) := by
    intro u
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable (μ := volume) 0 u) (hf.intervalIntegrable (μ := volume) u (u + T))
    linarith
  have hg_deriv : ∀ u, HasDerivAt g 0 u := by
    intro u
    have h1 := (intervalIntegral.integral_hasDerivAt_right
      (hf.intervalIntegrable (μ := volume) 0 (u + T))
      (hf.stronglyMeasurable.stronglyMeasurableAtFilter)
      hf.continuousAt).comp u ((hasDerivAt_id u).add_const T)
    have h2 := intervalIntegral.integral_hasDerivAt_right
      (hf.intervalIntegrable (μ := volume) 0 u)
      (hf.stronglyMeasurable.stronglyMeasurableAtFilter)
      hf.continuousAt
    have hsub := h1.sub h2
    have hzero : f (u + T) * 1 - f u = 0 := by rw [mul_one, hper u, sub_self]
    rw [hzero] at hsub
    exact hsub.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun v => by simp [hg_eq v])
  exact is_const_of_deriv_eq_zero (fun u => (hg_deriv u).differentiableAt)
    (fun u => (hg_deriv u).deriv) a b

private theorem integral_add_two_pi_of_symm {f : ℝ → ℝ} (hf : Continuous f)
    (hper : ∀ φ, f (φ + 2 * Real.pi) = f φ) (hsym : ∀ φ, f (Real.pi - φ) = f φ) (θ : ℝ) :
    ∫ φ in θ..(θ + 2 * Real.pi), f φ = 2 * ∫ φ in (-Real.pi / 2)..(Real.pi / 2), f φ := by
  have hshift : ∫ φ in θ..(θ + 2 * Real.pi), f φ =
      ∫ φ in (-Real.pi / 2)..(-Real.pi / 2 + 2 * Real.pi), f φ :=
    integral_add_period_const hf hper θ (-Real.pi / 2)
  have h3 : -Real.pi / 2 + 2 * Real.pi = 3 * Real.pi / 2 := by ring
  rw [hshift, h3]
  have hsplit : ∫ φ in (-Real.pi / 2)..(3 * Real.pi / 2), f φ =
      (∫ φ in (-Real.pi / 2)..(Real.pi / 2), f φ) +
      (∫ φ in (Real.pi / 2)..(3 * Real.pi / 2), f φ) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)).symm
  rw [hsplit]
  have hsecond : ∫ φ in (Real.pi / 2)..(3 * Real.pi / 2), f φ =
      ∫ φ in (-Real.pi / 2)..(Real.pi / 2), f φ := by
    have hcomp := intervalIntegral.integral_comp_sub_left f Real.pi
      (a := -Real.pi / 2) (b := Real.pi / 2)
    have h1 : Real.pi - Real.pi / 2 = Real.pi / 2 := by ring
    have h2 : Real.pi - (-Real.pi / 2) = 3 * Real.pi / 2 := by ring
    rw [h1, h2] at hcomp
    rw [← hcomp]
    exact intervalIntegral.integral_congr fun φ _ => hsym φ
  rw [hsecond]
  ring

theorem angleTime_add_two_pi {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (4 / 3)) (θ : ℝ) :
    angleTime c (θ + 2 * Real.pi) = angleTime c θ + periodFun c := by
  have hcont : Continuous (fun φ => 1 / omega c φ) :=
    continuous_const.div (continuous_omega_theta c) fun φ => ne_of_gt (omega_pos hc φ)
  rw [angleTime_def, angleTime_def, periodFun_def, Jint_def]
  have hsplit : ∫ φ in (0 : ℝ)..(θ + 2 * Real.pi), 1 / omega c φ =
      (∫ φ in (0 : ℝ)..θ, 1 / omega c φ) + (∫ φ in θ..(θ + 2 * Real.pi), 1 / omega c φ) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
  rw [hsplit]
  congr 1
  have hper : ∀ φ, 1 / omega c (φ + 2 * Real.pi) = 1 / omega c φ := fun φ => by
    simp [omega_add_two_pi]
  have hsym : ∀ φ, 1 / omega c (Real.pi - φ) = 1 / omega c φ := fun φ => by
    simp [omega_pi_sub]
  have h := integral_add_two_pi_of_symm hcont hper hsym θ
  simpa using h

private theorem angleTime_nat_mul_two_pi {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (4 / 3)) (n : ℕ) :
    angleTime c ((n : ℝ) * (2 * Real.pi)) = (n : ℝ) * periodFun c := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) = (n : ℝ) * (2 * Real.pi) + 2 * Real.pi := by
      push_cast; ring
    rw [h, angleTime_add_two_pi hc, ih]
    push_cast; ring

private theorem angleTime_neg_nat_mul_two_pi {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (4 / 3)) (n : ℕ) :
    angleTime c (-((n : ℝ) * (2 * Real.pi))) = -((n : ℝ) * periodFun c) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : -(((n + 1 : ℕ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi =
        -((n : ℝ) * (2 * Real.pi)) := by
      push_cast; ring
    have hstep := angleTime_add_two_pi hc (-(((n + 1 : ℕ) : ℝ) * (2 * Real.pi)))
    rw [h, ih] at hstep
    push_cast at hstep ⊢
    linarith

theorem surjective_angleTime {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (4 / 3)) :
    Function.Surjective (angleTime c) := by
  intro τ
  have hT : 0 < periodFun c := periodFun_pos hc
  obtain ⟨n, hn⟩ := exists_nat_gt (|τ| / periodFun c)
  have hbound : |τ| < (n : ℝ) * periodFun c := (div_lt_iff₀ hT).mp hn
  have hle : -((n : ℝ) * (2 * Real.pi)) ≤ (n : ℝ) * (2 * Real.pi) := by
    have : 0 ≤ (n : ℝ) * (2 * Real.pi) := by positivity
    linarith
  have hmem : τ ∈ Icc (angleTime c (-((n : ℝ) * (2 * Real.pi))))
      (angleTime c ((n : ℝ) * (2 * Real.pi))) := by
    rw [angleTime_neg_nat_mul_two_pi hc, angleTime_nat_mul_two_pi hc]
    exact ⟨by linarith [(abs_le.mp (le_of_lt hbound)).1],
      by linarith [(abs_le.mp (le_of_lt hbound)).2]⟩
  obtain ⟨θ, _, hθ⟩ := intermediate_value_Icc hle (continuous_angleTime hc).continuousOn hmem
  exact ⟨θ, hθ⟩

/-- Inverse angle-time function `θ(τ)` satisfying `angleTime c (thetaOfTime c τ) = τ` for
`c ∈ (0, 4/3)`. -/
def thetaOfTime (c : ℝ) (τ : ℝ) : ℝ :=
  if h : c ∈ Ioo (0 : ℝ) (4 / 3) then Function.surjInv (surjective_angleTime h) τ else 0

theorem angleTime_thetaOfTime {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (4 / 3)) (τ : ℝ) :
    angleTime c (thetaOfTime c τ) = τ := by
  simp only [thetaOfTime, hc, ↓reduceDIte]
  exact Function.surjInv_eq (surjective_angleTime hc) τ

theorem thetaOfTime_angleTime {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (4 / 3)) (θ : ℝ) :
    thetaOfTime c (angleTime c θ) = θ :=
  (strictMono_angleTime hc).injective (angleTime_thetaOfTime hc (angleTime c θ))

theorem strictMono_thetaOfTime {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (4 / 3)) :
    StrictMono (thetaOfTime c) := by
  intro τ₁ τ₂ hlt
  by_contra hle
  push Not at hle
  have := (strictMono_angleTime hc).monotone hle
  rw [angleTime_thetaOfTime hc, angleTime_thetaOfTime hc] at this
  linarith

theorem continuous_thetaOfTime {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (4 / 3)) :
    Continuous (thetaOfTime c) := by
  let e : ℝ ≃ₜ ℝ :=
    (StrictMono.orderIsoOfSurjective (angleTime c) (strictMono_angleTime hc)
      (surjective_angleTime hc)).toHomeomorph
  have heq : thetaOfTime c = e.symm := by
    funext τ
    apply (strictMono_angleTime hc).injective
    rw [angleTime_thetaOfTime hc]
    exact (e.apply_symm_apply τ).symm
  rw [heq]
  exact e.symm.continuous

theorem hasDerivAt_thetaOfTime {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (4 / 3)) (τ : ℝ) :
    HasDerivAt (thetaOfTime c) (omega c (thetaOfTime c τ)) τ := by
  have hne : (1 / omega c (thetaOfTime c τ)) ≠ 0 :=
    ne_of_gt (div_pos zero_lt_one (omega_pos hc _))
  have h := (hasDerivAt_angleTime hc (thetaOfTime c τ)).of_local_left_inverse
    (continuous_thetaOfTime hc).continuousAt hne
    (Filter.Eventually.of_forall (angleTime_thetaOfTime hc))
  simpa [one_div] using h

theorem thetaOfTime_add_period {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (4 / 3)) (τ : ℝ) :
    thetaOfTime c (τ + periodFun c) = thetaOfTime c τ + 2 * Real.pi := by
  apply (strictMono_angleTime hc).injective
  rw [angleTime_thetaOfTime hc, angleTime_add_two_pi hc, angleTime_thetaOfTime hc]

/-- Explicit global trajectory of the reduced system (13) starting at
`![x₀, yTrig c θ₀, zTrig c θ₀]` at time `τ = 0`. -/
def redOrbit (c x₀ θ₀ τ : ℝ) : Fin 3 → ℝ :=
  ![x₀ + ∫ s in (0 : ℝ)..τ, (yTrig c (thetaOfTime c (s + angleTime c θ₀)) - 1),
    yTrig c (thetaOfTime c (τ + angleTime c θ₀)),
    zTrig c (thetaOfTime c (τ + angleTime c θ₀))]

@[simp] theorem redOrbit_apply_zero (c x₀ θ₀ τ : ℝ) :
    redOrbit c x₀ θ₀ τ 0 =
      x₀ + ∫ s in (0 : ℝ)..τ, (yTrig c (thetaOfTime c (s + angleTime c θ₀)) - 1) := by
  unfold redOrbit; rfl

@[simp] theorem redOrbit_apply_one (c x₀ θ₀ τ : ℝ) :
    redOrbit c x₀ θ₀ τ 1 = yTrig c (thetaOfTime c (τ + angleTime c θ₀)) := by
  unfold redOrbit; rfl

@[simp] theorem redOrbit_apply_two (c x₀ θ₀ τ : ℝ) :
    redOrbit c x₀ θ₀ τ 2 = zTrig c (thetaOfTime c (τ + angleTime c θ₀)) := by
  unfold redOrbit; rfl

theorem redOrbit_zero {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (4 / 3)) (x₀ θ₀ : ℝ) :
    redOrbit c x₀ θ₀ 0 = ![x₀, yTrig c θ₀, zTrig c θ₀] := by
  ext i
  fin_cases i
  · simp
  · simp [thetaOfTime_angleTime hc]
  · simp [thetaOfTime_angleTime hc]

theorem hasDerivAt_redOrbit {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (4 / 3)) (x₀ θ₀ τ : ℝ) :
    HasDerivAt (redOrbit c x₀ θ₀) (Vred (redOrbit c x₀ θ₀ τ)) τ := by
  rw [hasDerivAt_pi]
  set θ := thetaOfTime c (τ + angleTime c θ₀)
  have hθ : HasDerivAt (fun s => thetaOfTime c (s + angleTime c θ₀)) (omega c θ) τ := by
    have hshift : HasDerivAt (fun s : ℝ => s + angleTime c θ₀) 1 τ :=
      (hasDerivAt_id τ).add_const (angleTime c θ₀)
    simpa [Function.comp_def, θ] using
      (hasDerivAt_thetaOfTime hc (τ + angleTime c θ₀)).comp τ hshift
  intro i
  fin_cases i
  · change HasDerivAt (fun s => redOrbit c x₀ θ₀ s 0) (Vred (redOrbit c x₀ θ₀ τ) 0) τ
    have hcont : Continuous (fun s => yTrig c (thetaOfTime c (s + angleTime c θ₀)) - 1) :=
      ((continuous_yTrig_theta c).comp
        ((continuous_thetaOfTime hc).comp (continuous_id.add continuous_const))).sub
        continuous_const
    have hint := intervalIntegral.integral_hasDerivAt_right
      (hcont.intervalIntegrable 0 τ)
      (hcont.stronglyMeasurable.stronglyMeasurableAtFilter)
      hcont.continuousAt
    have h0 := (hasDerivAt_const τ x₀).add hint
    rw [zero_add] at h0
    rw [Vred_apply_zero, redOrbit_apply_one]
    exact h0.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => by simp [redOrbit_apply_zero])
  · change HasDerivAt (fun s => redOrbit c x₀ θ₀ s 1) (Vred (redOrbit c x₀ θ₀ τ) 1) τ
    have h1 := (hasDerivAt_yTrig_theta c θ).comp τ hθ
    have hfun : (fun s => redOrbit c x₀ θ₀ s 1) =
        fun s => yTrig c (thetaOfTime c (s + angleTime c θ₀)) :=
      funext fun s => redOrbit_apply_one c x₀ θ₀ s
    rw [hfun, Vred_apply_one, redOrbit_apply_two]
    simpa [Function.comp_def, zTrig_def, θ] using h1
  · change HasDerivAt (fun s => redOrbit c x₀ θ₀ s 2) (Vred (redOrbit c x₀ θ₀ τ) 2) τ
    have h2 := (hasDerivAt_zTrig_theta hc θ).comp τ hθ
    have hmul : yTrig c θ * (yTrig c θ - 2) / omega c θ * omega c θ =
        yTrig c θ * (yTrig c θ - 2) :=
      div_mul_cancel₀ _ (ne_of_gt (omega_pos hc θ))
    rw [hmul] at h2
    have hfun : (fun s => redOrbit c x₀ θ₀ s 2) =
        fun s => zTrig c (thetaOfTime c (s + angleTime c θ₀)) :=
      funext fun s => redOrbit_apply_two c x₀ θ₀ s
    rw [hfun, Vred_apply_two, redOrbit_apply_one]
    simpa [Function.comp_def, θ] using h2

theorem redOrbit_add_period {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (4 / 3)) (x₀ θ₀ τ : ℝ) :
    redOrbit c x₀ θ₀ (τ + periodFun c) =
      ![redOrbit c x₀ θ₀ τ 0 + dispFun c, redOrbit c x₀ θ₀ τ 1, redOrbit c x₀ θ₀ τ 2] := by
  have hshift_theta :
      thetaOfTime c (τ + periodFun c + angleTime c θ₀) =
        thetaOfTime c (τ + angleTime c θ₀) + 2 * Real.pi := by
    have : τ + periodFun c + angleTime c θ₀ = (τ + angleTime c θ₀) + periodFun c := by ring
    rw [this, thetaOfTime_add_period hc]
  ext i
  fin_cases i
  · change redOrbit c x₀ θ₀ (τ + periodFun c) 0 = redOrbit c x₀ θ₀ τ 0 + dispFun c
    simp only [redOrbit_apply_zero]
    have hcont : Continuous (fun s => yTrig c (thetaOfTime c (s + angleTime c θ₀)) - 1) :=
      ((continuous_yTrig_theta c).comp
        ((continuous_thetaOfTime hc).comp (continuous_id.add continuous_const))).sub
        continuous_const
    have hsplit :
        ∫ s in (0 : ℝ)..(τ + periodFun c), (yTrig c (thetaOfTime c (s + angleTime c θ₀)) - 1) =
          (∫ s in (0 : ℝ)..τ, (yTrig c (thetaOfTime c (s + angleTime c θ₀)) - 1)) +
          (∫ s in τ..(τ + periodFun c), (yTrig c (thetaOfTime c (s + angleTime c θ₀)) - 1)) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
    rw [hsplit, add_assoc]
    congr 1
    set θ₁ := thetaOfTime c (τ + angleTime c θ₀)
    have hshift :
        ∫ s in τ..(τ + periodFun c), (yTrig c (thetaOfTime c (s + angleTime c θ₀)) - 1) =
          ∫ u in (τ + angleTime c θ₀)..(τ + periodFun c + angleTime c θ₀),
            (yTrig c (thetaOfTime c u) - 1) :=
      intervalIntegral.integral_comp_add_right
        (fun u => yTrig c (thetaOfTime c u) - 1) (angleTime c θ₀)
    rw [hshift]
    have ha : angleTime c θ₁ = τ + angleTime c θ₀ := angleTime_thetaOfTime hc _
    have hb : angleTime c (θ₁ + 2 * Real.pi) = τ + periodFun c + angleTime c θ₀ := by
      rw [angleTime_add_two_pi hc, ha]; ring
    rw [← ha, ← hb]
    have hg_cont : Continuous (fun u => yTrig c (thetaOfTime c u) - 1) :=
      ((continuous_yTrig_theta c).comp (continuous_thetaOfTime hc)).sub continuous_const
    have hsub := intervalIntegral.integral_comp_mul_deriv'
      (a := θ₁) (b := θ₁ + 2 * Real.pi)
      (f := angleTime c) (f' := fun φ => 1 / omega c φ)
      (g := fun u => yTrig c (thetaOfTime c u) - 1)
      (fun φ _ => hasDerivAt_angleTime hc φ)
      ((continuous_const.div (continuous_omega_theta c) fun φ =>
        ne_of_gt (omega_pos hc φ)).continuousOn)
      hg_cont.continuousOn
    rw [← hsub]
    have hcongr :
        ∫ x in θ₁..(θ₁ + 2 * Real.pi),
            ((fun u => yTrig c (thetaOfTime c u) - 1) ∘ angleTime c) x * (1 / omega c x) =
          ∫ φ in θ₁..(θ₁ + 2 * Real.pi), (yTrig c φ - 1) / omega c φ := by
      refine intervalIntegral.integral_congr fun φ _ => ?_
      simp only [Function.comp_apply, thetaOfTime_angleTime hc φ]
      ring
    rw [hcongr]
    have hf_cont : Continuous (fun φ => (yTrig c φ - 1) / omega c φ) :=
      ((continuous_yTrig_theta c).sub continuous_const).div (continuous_omega_theta c)
        fun φ => ne_of_gt (omega_pos hc φ)
    have hper : ∀ φ, (yTrig c (φ + 2 * Real.pi) - 1) / omega c (φ + 2 * Real.pi) =
        (yTrig c φ - 1) / omega c φ :=
      fun φ => by simp [yTrig_add_two_pi, omega_add_two_pi]
    have hsym : ∀ φ, (yTrig c (Real.pi - φ) - 1) / omega c (Real.pi - φ) =
        (yTrig c φ - 1) / omega c φ :=
      fun φ => by simp [yTrig_pi_sub, omega_pi_sub]
    rw [integral_add_two_pi_of_symm hf_cont hper hsym θ₁, dispFun_def, Jint_def, Jint_def]
    have hsub_int :
        ∫ φ in (-Real.pi / 2)..(Real.pi / 2), (yTrig c φ - 1) / omega c φ =
          (∫ φ in (-Real.pi / 2)..(Real.pi / 2), yTrig c φ ^ 1 / omega c φ) -
          (∫ φ in (-Real.pi / 2)..(Real.pi / 2), yTrig c φ ^ 0 / omega c φ) := by
      have h1 : Continuous (fun φ => yTrig c φ ^ 1 / omega c φ) :=
        ((continuous_yTrig_theta c).pow 1).div (continuous_omega_theta c)
          fun φ => ne_of_gt (omega_pos hc φ)
      have h0 : Continuous (fun φ => yTrig c φ ^ 0 / omega c φ) :=
        ((continuous_yTrig_theta c).pow 0).div (continuous_omega_theta c)
          fun φ => ne_of_gt (omega_pos hc φ)
      rw [← intervalIntegral.integral_sub (h1.intervalIntegrable _ _) (h0.intervalIntegrable _ _)]
      refine intervalIntegral.integral_congr fun φ _ => ?_
      simp [sub_div]
    rw [hsub_int]
  · change redOrbit c x₀ θ₀ (τ + periodFun c) 1 = redOrbit c x₀ θ₀ τ 1
    simp only [redOrbit_apply_one, hshift_theta]
    exact yTrig_add_two_pi c _
  · change redOrbit c x₀ θ₀ (τ + periodFun c) 2 = redOrbit c x₀ θ₀ τ 2
    simp only [redOrbit_apply_two, hshift_theta]
    exact zTrig_add_two_pi c _

theorem redOrbit_mem_cylSurface {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (4 / 3)) (x₀ θ₀ τ : ℝ) :
    redOrbit c x₀ θ₀ τ ∈ cylSurface c := by
  rw [mem_cylSurface_iff, redOrbit_apply_one, redOrbit_apply_two]
  exact ⟨Gred_yTrig_zTrig hc _,
    lt_of_le_of_lt (yTrig_mem_Icc hc _).2 (yPlus_mem_Ioo hc).2⟩

/-! ### 4. Main Theorems on Cylindrical Surfaces of the Reduced System -/

/-- Every trajectory starting on `cylSurface c` (`c ∈ (0, 4/3)`) is globally defined. -/
theorem maxInterval_Vred_eq_univ {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (4 / 3))
    {q : Fin 3 → ℝ} (hq : q ∈ cylSurface c) :
    maxInterval Vred q = univ := by
  obtain ⟨θ₀, hqeq⟩ := exists_trig_coords_of_mem_cylSurface hc hq
  exact maxInterval_eq_univ_of_global (redOrbit_zero hc (q 0) θ₀ |>.trans hqeq.symm)
    (hasDerivAt_redOrbit hc (q 0) θ₀)

/-- Explicit formula identifying the maximal trajectory of `Vred` with `redOrbit`. -/
theorem maxTrajectory_Vred_eq_redOrbit {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (4 / 3)) (x₀ θ₀ τ : ℝ) :
    maxTrajectory Vred ![x₀, yTrig c θ₀, zTrig c θ₀] τ = redOrbit c x₀ θ₀ τ := by
  rw [← redOrbit_zero hc x₀ θ₀]
  exact maxTrajectory_eq_of_global contDiff_Vred (hasDerivAt_redOrbit hc x₀ θ₀) τ

/-- Flow-invariance of the cylindrical level surface `cylSurface c` for `c ∈ (0, 4/3)`. -/
theorem cylSurface_invariant {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (4 / 3))
    {q : Fin 3 → ℝ} (hq : q ∈ cylSurface c) (t : ℝ) :
    maxTrajectory Vred q t ∈ cylSurface c := by
  obtain ⟨θ₀, hqeq⟩ := exists_trig_coords_of_mem_cylSurface hc hq
  have htr : maxTrajectory Vred q t = redOrbit c (q 0) θ₀ t := by
    conv_lhs => rw [hqeq]
    exact maxTrajectory_Vred_eq_redOrbit hc (q 0) θ₀ t
  rw [htr]
  exact redOrbit_mem_cylSurface hc (q 0) θ₀ t

private theorem cos_ne_one_of_mem_Ioo_zero_two_pi {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) (2 * Real.pi)) : Real.cos u ≠ 1 := by
  rcases le_or_gt u Real.pi with hle | hgt
  · have hlt : Real.cos u < Real.cos 0 :=
      Real.strictAntiOn_cos ⟨le_refl 0, le_of_lt Real.pi_pos⟩ ⟨le_of_lt hu.1, hle⟩ hu.1
    rw [Real.cos_zero] at hlt
    exact ne_of_lt hlt
  · have hv : 2 * Real.pi - u ∈ Ioo (0 : ℝ) Real.pi := ⟨by linarith [hu.2], by linarith⟩
    have hlt : Real.cos (2 * Real.pi - u) < Real.cos 0 :=
      Real.strictAntiOn_cos ⟨le_refl 0, le_of_lt Real.pi_pos⟩
        ⟨le_of_lt hv.1, le_of_lt hv.2⟩ hv.1
    rw [Real.cos_two_pi_sub, Real.cos_zero] at hlt
    exact ne_of_lt hlt

/-- When the displacement function vanishes (`L(c) = 0`), the cylindrical level surface
`cylSurface c` is an isochronous periodic surface of `Vred` with common minimal period `T(c)`. -/
theorem isIsochronousPeriodicSurface_cylSurface {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (4 / 3))
    (hL : dispFun c = 0) :
    IsIsochronousPeriodicSurface Vred (cylSurface c) (periodFun c) := by
  rw [isIsochronousPeriodicSurface_iff]
  refine ⟨⟨cylSurfaceHomeomorph hc⟩, isClosed_cylSurface hc,
    fun q hq t => cylSurface_invariant hc hq t, fun q hq => ?_⟩
  obtain ⟨θ₀, hqeq⟩ := exists_trig_coords_of_mem_cylSurface hc hq
  rw [isPeriodicOrbitWithPeriod_iff]
  refine ⟨periodFun_pos hc, maxInterval_Vred_eq_univ hc hq, ?_, ?_⟩
  · intro t
    conv_lhs => rw [hqeq]
    conv_rhs => rw [hqeq]
    rw [maxTrajectory_Vred_eq_redOrbit hc, maxTrajectory_Vred_eq_redOrbit hc,
      redOrbit_add_period hc, hL, add_zero]
    ext i
    fin_cases i <;> rfl
  · intro t ht0 htT hper
    conv_lhs at hper => rw [hqeq]
    conv_rhs at hper => rw [hqeq]
    rw [maxTrajectory_Vred_eq_redOrbit hc] at hper
    set θ₁ := thetaOfTime c (t + angleTime c θ₀)
    have hlt1 : θ₀ < θ₁ := by
      have := strictMono_thetaOfTime hc (by linarith : angleTime c θ₀ < t + angleTime c θ₀)
      rwa [thetaOfTime_angleTime hc] at this
    have hlt2 : θ₁ < θ₀ + 2 * Real.pi := by
      have := strictMono_thetaOfTime hc
        (by linarith : t + angleTime c θ₀ < angleTime c θ₀ + periodFun c)
      rwa [← angleTime_add_two_pi hc, thetaOfTime_angleTime hc] at this
    have h1 : yTrig c θ₁ = yTrig c θ₀ := by
      have := congrFun hper 1
      simpa [redOrbit_apply_one, θ₁] using this
    have h2 : zTrig c θ₁ = zTrig c θ₀ := by
      have := congrFun hper 2
      simpa [redOrbit_apply_two, θ₁] using this
    have hr_ne : yRad c ≠ 0 := ne_of_gt (yRad_pos hc)
    have hsin : Real.sin θ₁ = Real.sin θ₀ := by
      rw [yTrig_def, yTrig_def] at h1
      exact mul_left_cancel₀ hr_ne (by linarith)
    have hom : omega c θ₁ = omega c θ₀ := by
      rw [omega_def, omega_def, omegaSq_def, omegaSq_def, h1]
    have hom_ne : omega c θ₀ ≠ 0 := ne_of_gt (omega_pos hc θ₀)
    have hcos : Real.cos θ₁ = Real.cos θ₀ := by
      rw [zTrig_def, zTrig_def, hom] at h2
      have hmul := mul_right_cancel₀ hom_ne h2
      exact mul_left_cancel₀ hr_ne hmul
    have hcos_sub : Real.cos (θ₁ - θ₀) = 1 := by
      rw [Real.cos_sub, hcos, hsin]
      linarith [Real.sin_sq_add_cos_sq θ₀]
    exact cos_ne_one_of_mem_Ioo_zero_two_pi ⟨by linarith, by linarith⟩ hcos_sub

private theorem redOrbit_add_int_mul_period_zero {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (4 / 3))
    (x₀ θ₀ τ : ℝ) (n : ℤ) :
    redOrbit c x₀ θ₀ (τ + (n : ℝ) * periodFun c) 0 =
      redOrbit c x₀ θ₀ τ 0 + (n : ℝ) * dispFun c := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    push_cast at ih ⊢
    have h1 : τ + ((k : ℝ) + 1) * periodFun c = (τ + (k : ℝ) * periodFun c) + periodFun c := by
      ring
    rw [h1, congrFun (redOrbit_add_period hc x₀ θ₀ (τ + (k : ℝ) * periodFun c)) 0]
    simp only [Matrix.cons_val_zero]
    rw [ih]
    ring
  | pred k ih =>
    push_cast at ih ⊢
    have h1 : (τ + (-(k : ℝ) - 1) * periodFun c) + periodFun c =
        τ + (-(k : ℝ)) * periodFun c := by ring
    have hstep := congrFun
      (redOrbit_add_period hc x₀ θ₀ (τ + (-(k : ℝ) - 1) * periodFun c)) 0
    simp only [Matrix.cons_val_zero] at hstep
    rw [h1, ih] at hstep
    linarith

private theorem continuous_redOrbit_zero {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (4 / 3)) (x₀ θ₀ : ℝ) :
    Continuous (fun τ => redOrbit c x₀ θ₀ τ 0) :=
  continuous_iff_continuousAt.mpr fun τ =>
    ((hasDerivAt_pi.mp (hasDerivAt_redOrbit hc x₀ θ₀ τ)) 0).continuousAt

/-- When the displacement function is nonzero (`L(c) ≠ 0`), every trajectory on `cylSurface c`
escapes to infinity in both forward and backward time. -/
theorem escapesToInfinityBoth_Vred_of_dispFun_ne_zero {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (4 / 3))
    (hL : dispFun c ≠ 0) {q : Fin 3 → ℝ} (hq : q ∈ cylSurface c) :
    EscapesToInfinityBoth Vred q := by
  obtain ⟨θ₀, hqeq⟩ := exists_trig_coords_of_mem_cylSurface hc hq
  have hI : maxInterval Vred q = univ := maxInterval_Vred_eq_univ hc hq
  have htraj : ∀ t, maxTrajectory Vred q t = redOrbit c (q 0) θ₀ t := fun t => by
    conv_lhs => rw [hqeq]
    rw [maxTrajectory_Vred_eq_redOrbit hc]
  set T := periodFun c
  have hT : 0 < T := periodFun_pos hc
  have hLpos : 0 < |dispFun c| := abs_pos.mpr hL
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuous_redOrbit_zero hc (q 0) θ₀).continuousOn (s := Icc 0 T))
  have hbound : ∀ t : ℝ, |(⌊t / T⌋ : ℝ)| * |dispFun c| - M ≤ ‖maxTrajectory Vred q t‖ := by
    intro t
    set n : ℤ := ⌊t / T⌋
    set r : ℝ := t - (n : ℝ) * T
    have hr0 : 0 ≤ r := by
      have := Int.floor_le (t / T)
      have := (le_div_iff₀ hT).mp this
      linarith
    have hrT : r ≤ T := by
      have := Int.lt_floor_add_one (t / T)
      have := (div_lt_iff₀ hT).mp this
      linarith
    have hr_bound : |redOrbit c (q 0) θ₀ r 0| ≤ M := by
      simpa [Real.norm_eq_abs] using hM r ⟨hr0, hrT⟩
    have ht_eq : t = r + (n : ℝ) * T := by ring
    have h0 : maxTrajectory Vred q t 0 = redOrbit c (q 0) θ₀ r 0 + (n : ℝ) * dispFun c := by
      rw [htraj t, ht_eq]
      exact redOrbit_add_int_mul_period_zero hc (q 0) θ₀ r n
    have hnorm : |maxTrajectory Vred q t 0| ≤ ‖maxTrajectory Vred q t‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (maxTrajectory Vred q t) 0
    have htri : |(n : ℝ) * dispFun c| - |redOrbit c (q 0) θ₀ r 0| ≤
        |redOrbit c (q 0) θ₀ r 0 + (n : ℝ) * dispFun c| := by
      have := abs_sub_abs_le_abs_sub ((n : ℝ) * dispFun c) (-(redOrbit c (q 0) θ₀ r 0))
      rw [abs_neg, sub_neg_eq_add, add_comm] at this
      exact this
    rw [abs_mul] at htri
    rw [h0] at hnorm
    linarith
  rw [escapesToInfinityBoth_iff, escapesToInfinityForward_iff, escapesToInfinityBackward_iff]
  constructor
  · intro R
    obtain ⟨N, hN⟩ := exists_nat_gt ((max R 0 + M) / |dispFun c|)
    have hNR : R + M ≤ (N : ℝ) * |dispFun c| := by
      have := (div_lt_iff₀ hLpos).mp hN
      linarith [le_max_left R 0]
    refine ⟨(N : ℝ) * T, hI ▸ mem_univ _, fun t _ ht => ?_⟩
    have hdiv : (N : ℝ) ≤ t / T := (le_div_iff₀ hT).mpr ht
    have hfl : (N : ℝ) ≤ (⌊t / T⌋ : ℝ) := by exact_mod_cast Int.le_floor.mpr hdiv
    have habs : (N : ℝ) ≤ |(⌊t / T⌋ : ℝ)| := le_trans hfl (le_abs_self _)
    have hmul : (N : ℝ) * |dispFun c| ≤ |(⌊t / T⌋ : ℝ)| * |dispFun c| :=
      mul_le_mul_of_nonneg_right habs (le_of_lt hLpos)
    linarith [hbound t]
  · intro R
    obtain ⟨N, hN⟩ := exists_nat_gt ((max R 0 + M) / |dispFun c|)
    have hNR : R + M ≤ (N : ℝ) * |dispFun c| := by
      have := (div_lt_iff₀ hLpos).mp hN
      linarith [le_max_left R 0]
    refine ⟨-((N : ℝ) * T), hI ▸ mem_univ _, fun t _ ht => ?_⟩
    have hdiv : t / T ≤ -(N : ℝ) := (div_le_iff₀ hT).mpr (by linarith)
    have hfl : (⌊t / T⌋ : ℝ) ≤ -(N : ℝ) := le_trans (Int.floor_le (t / T)) hdiv
    have habs : (N : ℝ) ≤ |(⌊t / T⌋ : ℝ)| := by
      rw [abs_of_nonpos (by linarith : (⌊t / T⌋ : ℝ) ≤ 0)]
      linarith
    have hmul : (N : ℝ) * |dispFun c| ≤ |(⌊t / T⌋ : ℝ)| * |dispFun c| :=
      mul_le_mul_of_nonneg_right habs (le_of_lt hLpos)
    linarith [hbound t]

end

end

end Papers.arxiv_2209_06986
