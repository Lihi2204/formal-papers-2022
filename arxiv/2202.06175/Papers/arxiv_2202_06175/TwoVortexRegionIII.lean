module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nataliya A. Balabanova, "A Hamiltonian approach for point vortices on non-orientable surfaces II:
the Klein bottle", arXiv:2202.06175v1, https://arxiv.org/abs/2202.06175.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
author is implied. See README.md. -/

public import Mathlib.NumberTheory.Real.Irrational
public import Papers.arxiv_2202_06175.TwoVortexDynamics

/-!
# Region III Vertical Dynamics, Sign Alternation, and Non-Closure (Section 5)

Formalization of the core Region III trajectory theorems in Section 5 of
`main.tex` (`arXiv:2202.06175v1`, Theorem 5.3, lines 1027–1044):

- `kleinFundamentalY`: vertical coordinate representative modulo $\pi$ in $[-\pi/2, \pi/2)$ along
  the induced trajectory on the square Klein bottle fundamental domain, preserving
  `coordToTorus` and `kleinDoubleCover`, with sign lemmas on $(n\pi, n\pi + \pi/2)$ and
  $(n\pi - \pi/2, n\pi)$.
- `singleVortexVerticalFlowKernel_strip_pos_bound` and
  `singleVortexVerticalFlowKernel_strip_neg_bound`: uniform positive and negative bounds on the
  vertical flow kernel $Y_1(\xi, y_1, y_2)$ across compact horizontal sub-strips $[a, b] \subset
  (0, \pi)$ and $[a, b] \subset (-\pi, 0)$ uniformly in $y_1, y_2 \in \mathbb{R}$.
- `twoVortex_regionIII_ode_dynamics`: every `TwoVortexODESolution` with $\Gamma_1, \Gamma_2 \neq 0$
  staying in $[a, b] \subset (0, \pi)$ or $(-\pi, 0)$ has strictly monotone $y_1$ and $y_2$,
  $|y_1(t)| \to +\infty$, $|y_2(t)| \to +\infty$, and infinite sign alternation of
  `kleinFundamentalY (S.y₁ t)` as $t \to +\infty$.
- `twoVortex_regionIII_not_closed_kleinBottle`: when $\Gamma_1 / \Gamma_2$ is irrational and
  $|y_1(t)| \to +\infty$, the Klein-bottle trajectory
  $t \mapsto (\pi_K(z_1(t)), \pi_K(z_2(t))) \in K \times K$ is never periodic of any period
  $T > 0$ (`TauCeti.KleinBottle`).

Global forward Region III energy-barrier witnesses follow in `TwoVortexRegionIIIGlobal.lean` and
`TwoVortexRegionIIIIrrational.lean`.

## Main declarations

- `kleinFundamentalY`, `kleinFundamentalY_mem_Ico`,
  `kleinDoubleCover_coordToTorus_kleinFundamentalY`
- `singleVortexVerticalFlowKernel_strip_pos_bound`,
  `singleVortexVerticalFlowKernel_strip_neg_bound`
- `twoVortex_regionIII_ode_dynamics`, `twoVortex_regionIII_not_closed_kleinBottle`

## Source correspondence

- `main.tex` (`arXiv:2202.06175v1`), Section 5, Theorem 5.3
  (lines 1027–1044).

## Source discrepancies

None beyond those documented in `TwoVortexClassification.lean` and `README.md`.
-/

public section

noncomputable section

open Complex Filter Real Topology
open scoped ComplexConjugate Real UpperHalfPlane

namespace Papers.arxiv_2202_06175

/-! ### 1. Fundamental Domain Representative `kleinFundamentalY` -/

/-- Canonical vertical representative modulo $\pi$ lying in $[-\pi/2, \pi/2)$ on the square model
of the Klein bottle (Section 5, line 1043). -/
@[expose] def kleinFundamentalY (y : ℝ) : ℝ :=
  y - (⌊y / π + 1 / 2⌋ : ℝ) * π

/-- Definitional unfolding of `kleinFundamentalY`. -/
theorem kleinFundamentalY_def (y : ℝ) :
    kleinFundamentalY y = y - (⌊y / π + 1 / 2⌋ : ℝ) * π := rfl

/-- `kleinFundamentalY y` always lies in $[-\pi/2, \pi/2)$. -/
theorem kleinFundamentalY_mem_Ico (y : ℝ) :
    -(π / 2) ≤ kleinFundamentalY y ∧ kleinFundamentalY y < π / 2 := by
  have hpi : 0 < π := Real.pi_pos
  have hle : (⌊y / π + 1 / 2⌋ : ℝ) ≤ y / π + 1 / 2 := Int.floor_le _
  have hlt : y / π + 1 / 2 < (⌊y / π + 1 / 2⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have h1 : (⌊y / π + 1 / 2⌋ : ℝ) * π ≤ (y / π + 1 / 2) * π :=
    mul_le_mul_of_nonneg_right hle hpi.le
  have h2 : (y / π + 1 / 2) * π < ((⌊y / π + 1 / 2⌋ : ℝ) + 1) * π :=
    mul_lt_mul_of_pos_right hlt hpi
  have hdiv : (y / π + 1 / 2) * π = y + π / 2 := by field_simp [hpi.ne']
  rw [hdiv] at h1 h2
  rw [kleinFundamentalY_def]
  exact ⟨by linarith, by linarith⟩

/-- Reduction modulo $\pi$ to $[-\pi/2, \pi/2)$ leaves `coordToTorus` invariant. -/
theorem coordToTorus_kleinFundamentalY (x y : ℝ) :
    coordToTorus ((x : ℂ) + Complex.I * y) =
      coordToTorus ((x : ℂ) + Complex.I * kleinFundamentalY y) := by
  rw [coordToTorus_eq_iff]
  refine ⟨0, ⌊y / π + 1 / 2⌋, ?_⟩
  apply Complex.ext
  · simp
  · simp [kleinFundamentalY_def]; ring

/-- Reduction modulo $\pi$ to $[-\pi/2, \pi/2)$ leaves the Klein-bottle projection
`kleinDoubleCover ∘ coordToTorus` invariant. -/
theorem kleinDoubleCover_coordToTorus_kleinFundamentalY (x y : ℝ) :
    kleinDoubleCover (coordToTorus ((x : ℂ) + Complex.I * y)) =
      kleinDoubleCover (coordToTorus ((x : ℂ) + Complex.I * kleinFundamentalY y)) := by
  rw [coordToTorus_kleinFundamentalY]

/-- `kleinFundamentalY y > 0` whenever $y \in (n\pi, n\pi + \pi/2)$. -/
theorem kleinFundamentalY_pos_of_mem_Ioo (n : ℤ) {y : ℝ}
    (hy0 : (n : ℝ) * π < y) (hy1 : y < (n : ℝ) * π + π / 2) :
    0 < kleinFundamentalY y := by
  have hpi : 0 < π := Real.pi_pos
  have hfl : ⌊y / π + 1 / 2⌋ = n := by
    rw [Int.floor_eq_iff]
    constructor
    · have : (n : ℝ) ≤ y / π := (le_div_iff₀ hpi).mpr hy0.le
      linarith
    · have : y / π < (n : ℝ) + 1 / 2 := (div_lt_iff₀ hpi).mpr (by linarith)
      linarith
  rw [kleinFundamentalY_def, hfl]
  linarith

/-- `kleinFundamentalY y < 0` whenever $y \in (n\pi - \pi/2, n\pi)$. -/
theorem kleinFundamentalY_neg_of_mem_Ioo (n : ℤ) {y : ℝ}
    (hy0 : (n : ℝ) * π - π / 2 < y) (hy1 : y < (n : ℝ) * π) :
    kleinFundamentalY y < 0 := by
  have hpi : 0 < π := Real.pi_pos
  have hfl : ⌊y / π + 1 / 2⌋ = n := by
    rw [Int.floor_eq_iff]
    constructor
    · have : (n : ℝ) - 1 / 2 < y / π := (lt_div_iff₀ hpi).mpr (by linarith)
      linarith
    · have : y / π < (n : ℝ) := (div_lt_iff₀ hpi).mpr hy1
      linarith
  rw [kleinFundamentalY_def, hfl]
  linarith

/-! ### 2. Uniform Strip Bounds on the Vertical Flow Kernel (Theorem 5.3) -/

private lemma int_shift_add_const (f : ℝ → ℝ) (c : ℝ) (hstep : ∀ u : ℝ, f (u + c) = f u)
    (v : ℝ) (m : ℤ) : f (v + (m : ℝ) * c) = f v := by
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [show v + ((k + 1 : ℤ) : ℝ) * c = (v + (k : ℕ) * c) + c by push_cast; ring, hstep]
    simpa using ih
  | pred k ih =>
    have hs := hstep (v + ((-(k : ℤ) - 1 : ℤ) : ℝ) * c)
    rw [show v + ((-(k : ℤ) - 1 : ℤ) : ℝ) * c + c = v + ((-(k : ℤ) : ℤ) : ℝ) * c by
      push_cast; ring] at hs
    rw [← hs, ih]

private lemma mod_period_mem_Icc (v c : ℝ) (hc : 0 < c) :
    v - (⌊v / c⌋ : ℝ) * c ∈ Set.Icc 0 c := by
  have hle : (⌊v / c⌋ : ℝ) * c ≤ v := (le_div_iff₀ hc).mp (Int.floor_le (v / c))
  have hlt : v < ((⌊v / c⌋ : ℝ) + 1) * c := (div_lt_iff₀ hc).mp (Int.lt_floor_add_one (v / c))
  exact ⟨by linarith, by linarith⟩

private lemma re_logDeriv_thetaOne_add_I_mul_half_pi {u : ℝ} (hu0 : 0 < u) (huπ : u < π)
    (v : ℝ) :
    (logDeriv tauHalf.thetaOne ((u : ℂ) + Complex.I * ((v + π / 2 : ℝ) : ℂ))).re =
      (logDeriv tauHalf.thetaOne ((u : ℂ) + Complex.I * (v : ℂ))).re := by
  have hhalf : UpperHalfPlane.imagAxis (1 / 2) (by norm_num) = tauHalf := rfl
  have hne : tauHalf.thetaOne ((u : ℂ) + Complex.I * (v : ℂ)) ≠ 0 := by
    rw [← hhalf]
    exact UpperHalfPlane.thetaOne_imagAxis_ne_zero_of_mem_Ioo (by norm_num) hu0 huπ
  have harg : (u : ℂ) + Complex.I * ((v + π / 2 : ℝ) : ℂ) =
      ((u : ℂ) + Complex.I * (v : ℂ)) + (π : ℂ) * (tauHalf : ℂ) := by
    rw [coe_tauHalf]; push_cast; ring
  rw [harg, UpperHalfPlane.logDeriv_thetaOne_add_pi_mul_tau tauHalf hne, Complex.add_re]
  simp

private lemma re_logDeriv_thetaOne_add_I_mul_int_half_pi {u : ℝ} (hu0 : 0 < u) (huπ : u < π)
    (v : ℝ) (k : ℤ) :
    (logDeriv tauHalf.thetaOne
        ((u : ℂ) + Complex.I * ((v + (k : ℝ) * (π / 2) : ℝ) : ℂ))).re =
      (logDeriv tauHalf.thetaOne ((u : ℂ) + Complex.I * (v : ℂ))).re :=
  int_shift_add_const
    (fun r ↦ (logDeriv tauHalf.thetaOne ((u : ℂ) + Complex.I * (r : ℂ))).re)
    (π / 2) (re_logDeriv_thetaOne_add_I_mul_half_pi hu0 huπ) v k

private lemma continuousOn_logDeriv_thetaOne_strip {a' b' : ℝ} (ha' : 0 < a') (hb' : b' < π) :
    ContinuousOn (fun p : ℝ × ℝ ↦
        (logDeriv tauHalf.thetaOne ((p.1 : ℂ) + Complex.I * (p.2 : ℂ))).re)
      (Set.Icc a' b' ×ˢ Set.Icc (0 : ℝ) (π / 2)) := by
  have hhalf : UpperHalfPlane.imagAxis (1 / 2) (by norm_num) = tauHalf := rfl
  have hmap : Continuous (fun p : ℝ × ℝ ↦ (p.1 : ℂ) + Complex.I * (p.2 : ℂ)) :=
    (Complex.continuous_ofReal.comp continuous_fst).add
      (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))
  have hd : Continuous (deriv tauHalf.thetaOne) :=
    continuous_iff_continuousAt.mpr fun z ↦
      ((UpperHalfPlane.differentiable_thetaOne tauHalf).analyticAt z).deriv.continuousAt
  have hld : ContinuousOn (fun p : ℝ × ℝ ↦
      logDeriv tauHalf.thetaOne ((p.1 : ℂ) + Complex.I * (p.2 : ℂ)))
      (Set.Icc a' b' ×ˢ Set.Icc (0 : ℝ) (π / 2)) := by
    have hfun : (fun p : ℝ × ℝ ↦
        logDeriv tauHalf.thetaOne ((p.1 : ℂ) + Complex.I * (p.2 : ℂ))) =
        fun p : ℝ × ℝ ↦ deriv tauHalf.thetaOne ((p.1 : ℂ) + Complex.I * (p.2 : ℂ)) /
          tauHalf.thetaOne ((p.1 : ℂ) + Complex.I * (p.2 : ℂ)) :=
      funext fun p ↦ logDeriv_apply _ _
    rw [hfun]
    refine ((hd.comp hmap).continuousOn.div
      ((UpperHalfPlane.differentiable_thetaOne tauHalf).continuous.comp hmap).continuousOn ?_)
    intro p hp
    rw [← hhalf]
    exact UpperHalfPlane.thetaOne_imagAxis_ne_zero_of_mem_Ioo (by norm_num)
      (lt_of_lt_of_le ha' hp.1.1) (lt_of_le_of_lt hp.1.2 hb')
  exact Complex.continuous_re.comp_continuousOn hld

private lemma re_logDeriv_thetaOne_strip_pos_bound {a' b' : ℝ} (ha' : 0 < a') (hab : a' ≤ b')
    (hb' : b' < π / 2) :
    ∃ c > 0, ∀ u ∈ Set.Icc a' b', ∀ v : ℝ,
      c ≤ (logDeriv tauHalf.thetaOne ((u : ℂ) + Complex.I * (v : ℂ))).re := by
  let K : Set (ℝ × ℝ) := Set.Icc a' b' ×ˢ Set.Icc (0 : ℝ) (π / 2)
  have hK_compact : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_ne : K.Nonempty := ⟨(a', 0), ⟨le_rfl, hab⟩, ⟨le_rfl, by positivity⟩⟩
  have hcont := continuousOn_logDeriv_thetaOne_strip ha' (lt_trans hb' (half_lt_self Real.pi_pos))
  obtain ⟨p₀, hp₀_mem, hp₀_min⟩ := hK_compact.exists_isMinOn hK_ne hcont
  have hhalf : UpperHalfPlane.imagAxis (1 / 2) (by norm_num) = tauHalf := rfl
  have hc_pos : 0 < (logDeriv tauHalf.thetaOne ((p₀.1 : ℂ) + Complex.I * (p₀.2 : ℂ))).re := by
    rw [← hhalf]
    exact UpperHalfPlane.re_logDeriv_thetaOne_pos (by norm_num)
      (lt_of_lt_of_le ha' hp₀_mem.1.1) (lt_of_le_of_lt hp₀_mem.1.2 hb')
  refine ⟨_, hc_pos, fun u hu v ↦ ?_⟩
  let k : ℤ := ⌊v / (π / 2)⌋
  let v₀ : ℝ := v - (k : ℝ) * (π / 2)
  have hpi2 : 0 < π / 2 := by positivity
  have hv₀_mem : v₀ ∈ Set.Icc (0 : ℝ) (π / 2) := mod_period_mem_Icc v (π / 2) hpi2
  have heq : (logDeriv tauHalf.thetaOne ((u : ℂ) + Complex.I * (v : ℂ))).re =
      (logDeriv tauHalf.thetaOne ((u : ℂ) + Complex.I * (v₀ : ℂ))).re := by
    have hv : v = v₀ + (k : ℝ) * (π / 2) := by dsimp only [v₀]; ring
    rw [hv]
    exact re_logDeriv_thetaOne_add_I_mul_int_half_pi
      (lt_of_lt_of_le ha' hu.1) (lt_trans (lt_of_le_of_lt hu.2 hb') (half_lt_self Real.pi_pos))
      v₀ k
  rw [heq]
  exact hp₀_min (show (u, v₀) ∈ K from ⟨hu, hv₀_mem⟩)

private lemma re_logDeriv_thetaTwo_eq_neg_thetaOne (u v : ℝ) :
    (logDeriv tauHalf.thetaTwo ((u : ℂ) + Complex.I * (v : ℂ))).re =
      -(logDeriv tauHalf.thetaOne
          (((π / 2 - u : ℝ) : ℂ) + Complex.I * ((-v : ℝ) : ℂ))).re := by
  have hshift : logDeriv tauHalf.thetaOne
      (((u : ℂ) + Complex.I * (v : ℂ)) + (π : ℂ) / 2) =
      logDeriv tauHalf.thetaTwo ((u : ℂ) + Complex.I * (v : ℂ)) := by
    have hfun : (tauHalf.thetaOne ∘ fun z : ℂ ↦ z + (π : ℂ) / 2) = tauHalf.thetaTwo :=
      funext fun z ↦ (UpperHalfPlane.thetaTwo_def tauHalf z).symm
    have hcomp :=
      (UpperHalfPlane.differentiable_thetaOne tauHalf
        (((u : ℂ) + Complex.I * (v : ℂ)) + π / 2)).hasDerivAt.scomp
        ((u : ℂ) + Complex.I * (v : ℂ)) ((hasDerivAt_id' _).add_const ((π : ℂ) / 2))
    rw [hfun, one_smul] at hcomp
    have hderiv := hcomp.unique (UpperHalfPlane.differentiable_thetaTwo tauHalf _).hasDerivAt
    rw [logDeriv_apply, logDeriv_apply, hderiv, UpperHalfPlane.thetaTwo_def]
  have hpi : logDeriv tauHalf.thetaOne
      (-(((π / 2 - u : ℝ) : ℂ) + Complex.I * ((-v : ℝ) : ℂ)) + (π : ℂ)) =
      logDeriv tauHalf.thetaOne
        (-(((π / 2 - u : ℝ) : ℂ) + Complex.I * ((-v : ℝ) : ℂ))) :=
    UpperHalfPlane.logDeriv_thetaOne_add_pi tauHalf _
  have harg : ((u : ℂ) + Complex.I * (v : ℂ)) + (π : ℂ) / 2 =
      -(((π / 2 - u : ℝ) : ℂ) + Complex.I * ((-v : ℝ) : ℂ)) + (π : ℂ) := by
    push_cast; ring
  rw [← hshift, harg, hpi, UpperHalfPlane.logDeriv_thetaOne_neg, Complex.neg_re]

/-- Uniform positive lower bound for `singleVortexVerticalFlowKernel ξ y₁ y₂` on any compact
vertical strip $\xi \in [a, b] \subset (0, \pi)$, independent of $(y_1, y_2) \in \mathbb{R}^2$. -/
theorem singleVortexVerticalFlowKernel_strip_pos_bound {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hb : b < π) :
    ∃ c > 0, ∀ ξ ∈ Set.Icc a b, ∀ y₁ y₂ : ℝ, c ≤ singleVortexVerticalFlowKernel ξ y₁ y₂ := by
  obtain ⟨c₁, hc₁, hbd1⟩ := re_logDeriv_thetaOne_strip_pos_bound
    (half_pos ha) (div_le_div_of_nonneg_right hab (by norm_num)) (by linarith)
  obtain ⟨c₂, hc₂, hbd2⟩ := re_logDeriv_thetaOne_strip_pos_bound
    (a' := π / 2 - b / 2) (b' := π / 2 - a / 2) (by linarith) (by linarith) (by linarith)
  refine ⟨c₁ + c₂, add_pos hc₁ hc₂, fun ξ hξ y₁ y₂ ↦ ?_⟩
  rw [singleVortexVerticalFlowKernel_def]
  have h1 : (((ξ : ℂ) + Complex.I * ((y₁ : ℂ) - (y₂ : ℂ))) / 2) =
      (((ξ / 2 : ℝ) : ℂ) + Complex.I * (((y₁ - y₂) / 2 : ℝ) : ℂ)) := by
    push_cast; ring
  have h2 : (((ξ : ℂ) + Complex.I * ((y₁ : ℂ) + (y₂ : ℂ))) / 2) =
      (((ξ / 2 : ℝ) : ℂ) + Complex.I * (((y₁ + y₂) / 2 : ℝ) : ℂ)) := by
    push_cast; ring
  rw [h1, h2, re_logDeriv_thetaTwo_eq_neg_thetaOne]
  have hb1 := hbd1 (ξ / 2) ⟨by linarith [hξ.1], by linarith [hξ.2]⟩ ((y₁ - y₂) / 2)
  have hb2 := hbd2 (π / 2 - ξ / 2) ⟨by linarith [hξ.2], by linarith [hξ.1]⟩ (-((y₁ + y₂) / 2))
  linarith

/-- Uniform negative upper bound for `singleVortexVerticalFlowKernel ξ y₁ y₂` on any compact
vertical strip $\xi \in [a, b] \subset (-\pi, 0)$, independent of $(y_1, y_2) \in \mathbb{R}^2$. -/
theorem singleVortexVerticalFlowKernel_strip_neg_bound {a b : ℝ} (ha : -π < a) (hab : a ≤ b)
    (hb : b < 0) :
    ∃ c > 0, ∀ ξ ∈ Set.Icc a b, ∀ y₁ y₂ : ℝ, singleVortexVerticalFlowKernel ξ y₁ y₂ ≤ -c := by
  obtain ⟨c, hc, hbd⟩ := singleVortexVerticalFlowKernel_strip_pos_bound
    (a := -b) (b := -a) (neg_pos.mpr hb) (neg_le_neg hab) (by linarith)
  refine ⟨c, hc, fun ξ hξ y₁ y₂ ↦ ?_⟩
  have hodd : singleVortexVerticalFlowKernel (-ξ) (-y₁) (-y₂) =
      -singleVortexVerticalFlowKernel ξ y₁ y₂ := by
    rw [singleVortexVerticalFlowKernel_def, singleVortexVerticalFlowKernel_def]
    have h1 : ((((-ξ : ℝ) : ℂ) + Complex.I * (((-y₁ : ℝ) : ℂ) - ((-y₂ : ℝ) : ℂ))) / 2) =
        -((((ξ : ℂ) + Complex.I * ((y₁ : ℂ) - (y₂ : ℂ))) / 2)) := by
      push_cast; ring
    have h2 : ((((-ξ : ℝ) : ℂ) + Complex.I * (((-y₁ : ℝ) : ℂ) + ((-y₂ : ℝ) : ℂ))) / 2) =
        -((((ξ : ℂ) + Complex.I * ((y₁ : ℂ) + (y₂ : ℂ))) / 2)) := by
      push_cast; ring
    rw [h1, h2, UpperHalfPlane.logDeriv_thetaOne_neg, logDeriv_thetaTwo_odd,
      Complex.neg_re, Complex.neg_re]
    ring
  have hpos := hbd (-ξ) ⟨neg_le_neg hξ.2, neg_le_neg hξ.1⟩ (-y₁) (-y₂)
  linarith

/-! ### 3. Region III ODE Dynamics and Klein Bottle Non-Closure (Theorem 5.3) -/

theorem twoVortexVelY₁_eq_kernel_general (Γ₂ x₁ y₁ x₂ y₂ : ℝ) :
    twoVortexVelY₁ Γ₂ ((x₁ : ℂ) + Complex.I * y₁) ((x₂ : ℂ) + Complex.I * y₂) =
      (1 / (4 * π)) * Γ₂ * singleVortexVerticalFlowKernel (x₁ - x₂) y₁ y₂ := by
  have h1 : (((x₁ : ℂ) + Complex.I * (y₁ : ℂ)) - ((x₂ : ℂ) + Complex.I * (y₂ : ℂ))) / 2 =
      ((((x₁ - x₂ : ℝ) : ℂ) + Complex.I * ((y₁ - y₂ : ℝ) : ℂ)) / 2) := by
    push_cast; ring
  have h2 : (((x₁ : ℂ) + Complex.I * (y₁ : ℂ)) - star ((x₂ : ℂ) + Complex.I * (y₂ : ℂ))) / 2 =
      ((((x₁ - x₂ : ℝ) : ℂ) + Complex.I * ((y₁ + y₂ : ℝ) : ℂ)) / 2) := by
    simp only [Complex.star_def, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast; ring
  simp only [twoVortexVelY₁_def, singleVortexVerticalFlowKernel_def, h1, h2]
  push_cast
  rfl

private lemma regionIII_strictMono_tendsto_and_alt {y : ℝ → ℝ} {m : ℝ} (hm : 0 < m)
    (hd : ∀ t ∈ Set.Ici (0 : ℝ), ∃ d, HasDerivAt y d t ∧ m ≤ d) :
    StrictMonoOn y (Set.Ici 0) ∧
      Filter.Tendsto (fun t ↦ |y t|) Filter.atTop Filter.atTop ∧
      (∀ T₀ : ℝ, ∃ t_pos ≥ T₀, ∃ t_neg ≥ T₀,
        0 < kleinFundamentalY (y t_pos) ∧
        -(π / 2) < kleinFundamentalY (y t_neg) ∧ kleinFundamentalY (y t_neg) < 0) := by
  have hmono : StrictMonoOn y (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · obtain ⟨d, hdt, _⟩ := hd t ht
      exact hdt.continuousAt.continuousWithinAt
    · rw [interior_Ici] at ht
      obtain ⟨d, hdt, hmd⟩ := hd t ht.le
      rw [hdt.deriv]
      linarith
  have hgrow : ∀ t ∈ Set.Ici (0 : ℝ), y 0 + m * t ≤ y t := fun t ht ↦ by
    have hcont : ContinuousOn y (Set.Icc 0 t) := fun s hs ↦ by
      obtain ⟨d, hds, _⟩ := hd s hs.1
      exact hds.continuousAt.continuousWithinAt
    have hdiff_in : ∀ s ∈ interior (Set.Icc 0 t),
        DifferentiableWithinAt ℝ y (interior (Set.Icc 0 t)) s := fun s hs ↦ by
      rw [interior_Icc] at hs
      obtain ⟨d, hds, _⟩ := hd s hs.1.le
      exact hds.differentiableAt.differentiableWithinAt
    have hd_sub : ∀ s ∈ interior (Set.Icc 0 t), m ≤ deriv y s := fun s hs ↦ by
      rw [interior_Icc] at hs
      obtain ⟨d, hds, hmd⟩ := hd s hs.1.le
      rwa [hds.deriv]
    have hmv := Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc 0 t) hcont hdiff_in
      hd_sub 0 ⟨le_rfl, ht⟩ t ⟨ht, le_rfl⟩ ht
    linarith
  have htend_top : Filter.Tendsto y Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro M
    refine ⟨max 0 ((M - y 0) / m), fun t ht ↦ ?_⟩
    have h0 : 0 ≤ t := (le_max_left _ _).trans ht
    have h1 : (M - y 0) / m ≤ t := (le_max_right _ _).trans ht
    have hm1 : M - y 0 ≤ m * t := (div_le_iff₀' hm).mp h1
    linarith [hgrow t h0]
  have htend_abs : Filter.Tendsto (fun t ↦ |y t|) Filter.atTop Filter.atTop :=
    (tendsto_abs_atTop_atTop).comp htend_top
  refine ⟨hmono, htend_abs, fun T₀ ↦ ?_⟩
  let A : ℝ := max T₀ 0
  have hy_cont : ContinuousOn y (Set.Ici 0) := fun t ht ↦ by
    obtain ⟨d, hdt, _⟩ := hd t ht
    exact hdt.continuousAt.continuousWithinAt
  obtain ⟨k, hk⟩ := exists_nat_gt ((max (y A) 0) / π + 1)
  have hpi : 0 < π := Real.pi_pos
  have hk_cast : ((k : ℤ) : ℝ) = (k : ℝ) := Int.cast_natCast k
  have hyA_lt : y A < ((k : ℤ) : ℝ) * π - π / 2 := by
    have h1 : (max (y A) 0 + π) / π < (k : ℝ) := by
      rw [add_div, div_self hpi.ne']
      exact hk
    have h2 : max (y A) 0 + π < (k : ℝ) * π := (div_lt_iff₀ hpi).mp h1
    have h3 : y A ≤ max (y A) 0 := le_max_left _ _
    rw [hk_cast]
    linarith
  obtain ⟨B₀, hB₀⟩ := Filter.tendsto_atTop_atTop.mp htend_top (((k : ℤ) : ℝ) * π + π / 2)
  let B : ℝ := max A B₀
  have hBA : A ≤ B := le_max_left _ _
  have hB_gt : ((k : ℤ) : ℝ) * π + π / 2 ≤ y B := hB₀ B (le_max_right _ _)
  have hIcc : Set.Icc A B ⊆ Set.Ici 0 := fun s hs ↦ le_trans (le_max_right T₀ 0) hs.1
  obtain ⟨t_pos, ht_pos_mem, ht_pos_eq⟩ := intermediate_value_Icc hBA (hy_cont.mono hIcc)
    (⟨by linarith, by linarith⟩ : ((k : ℤ) : ℝ) * π + π / 4 ∈ Set.Icc (y A) (y B))
  obtain ⟨t_neg, ht_neg_mem, ht_neg_eq⟩ := intermediate_value_Icc hBA (hy_cont.mono hIcc)
    (⟨by linarith, by linarith⟩ : ((k : ℤ) : ℝ) * π - π / 4 ∈ Set.Icc (y A) (y B))
  refine ⟨t_pos, le_trans (le_max_left T₀ 0) ht_pos_mem.1,
    t_neg, le_trans (le_max_left T₀ 0) ht_neg_mem.1, ?_, ?_, ?_⟩
  · rw [ht_pos_eq]
    exact kleinFundamentalY_pos_of_mem_Ioo k (by linarith) (by linarith)
  · have hfl : ⌊y t_neg / π + 1 / 2⌋ = k := by
      rw [Int.floor_eq_iff, ht_neg_eq]
      have hdiv : (((k : ℤ) : ℝ) * π - π / 4) / π + 1 / 2 = (k : ℝ) + 1 / 4 := by
        rw [hk_cast]; field_simp [hpi.ne']; ring
      rw [hdiv, hk_cast]; constructor <;> linarith
    rw [kleinFundamentalY_def, hfl, ht_neg_eq]
    linarith
  · rw [ht_neg_eq]
    exact kleinFundamentalY_neg_of_mem_Ioo k (by linarith) (by linarith)

/-- Region III vertical ODE dynamics (Theorem 5.3, lines 1038–1044): if a two-vortex solution
`S` with $\Gamma_1, \Gamma_2 \neq 0$ remains in a compact horizontal strip
$[a, b] \subset (0, \pi)$ or $[a, b] \subset (-\pi, 0)$ for all $t \ge 0$, then:
1. $y_1$ and $y_2$ are strictly monotone (monotone or antitone) on $[0, \infty)$,
2. $|y_1(t)| \to +\infty$ and $|y_2(t)| \to +\infty$ as $t \to +\infty$, and
3. the Klein-bottle vertical representative `kleinFundamentalY (S.y₁ t)` changes sign infinitely
   often as $t \to +\infty$. -/
theorem twoVortex_regionIII_ode_dynamics {Γ₁ Γ₂ a b : ℝ} (hΓ₁ : Γ₁ ≠ 0) (hΓ₂ : Γ₂ ≠ 0)
    (hab : (0 < a ∧ a ≤ b ∧ b < π) ∨ (-π < a ∧ a ≤ b ∧ b < 0))
    (S : TwoVortexODESolution Γ₁ Γ₂ (Set.Ici 0))
    (hstrip : ∀ t ∈ Set.Ici (0 : ℝ), S.xi t ∈ Set.Icc a b) :
    (StrictMonoOn S.y₁ (Set.Ici 0) ∨ StrictAntiOn S.y₁ (Set.Ici 0)) ∧
    (StrictMonoOn S.y₂ (Set.Ici 0) ∨ StrictAntiOn S.y₂ (Set.Ici 0)) ∧
    Filter.Tendsto (fun t ↦ |S.y₁ t|) Filter.atTop Filter.atTop ∧
    Filter.Tendsto (fun t ↦ |S.y₂ t|) Filter.atTop Filter.atTop ∧
    (∀ T₀ : ℝ, ∃ t_pos ≥ T₀, ∃ t_neg ≥ T₀,
      0 < kleinFundamentalY (S.y₁ t_pos) ∧ kleinFundamentalY (S.y₁ t_neg) < 0) := by
  have hy1_kern : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt S.y₁
      ((1 / (4 * π)) * Γ₂ * singleVortexVerticalFlowKernel (S.xi t) (S.y₁ t) (S.y₂ t)) t := by
    intro t ht
    have hd := S.hasDerivAt_y₁ t ht
    rw [twoVortexVelY₁_eq_kernel_general, ← S.xi_def] at hd
    exact hd
  obtain ⟨s_y₁, hs_sign, m, hm, hbd⟩ :
      ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∃ m > 0, ∀ t ∈ Set.Ici (0 : ℝ),
        m ≤ s * ((1 / (4 * π)) * Γ₂ *
          singleVortexVerticalFlowKernel (S.xi t) (S.y₁ t) (S.y₂ t)) := by
    rcases hab with ⟨ha, hab', hb⟩ | ⟨ha, hab', hb⟩
    · obtain ⟨c, hc, hker⟩ := singleVortexVerticalFlowKernel_strip_pos_bound ha hab' hb
      rcases lt_or_gt_of_ne hΓ₂ with hΓ₂_neg | hΓ₂_pos
      · have hneg : 0 < -Γ₂ := neg_pos.mpr hΓ₂_neg
        refine ⟨-1, Or.inr rfl, (1 / (4 * π)) * (-Γ₂) * c, by positivity, fun t ht ↦ ?_⟩
        have hk := hker (S.xi t) (hstrip t ht) (S.y₁ t) (S.y₂ t)
        have hm1 : (-Γ₂) * c ≤ (-Γ₂) * singleVortexVerticalFlowKernel (S.xi t) (S.y₁ t) (S.y₂ t) :=
          mul_le_mul_of_nonneg_left hk hneg.le
        nlinarith [show (0 : ℝ) < 1 / (4 * π) by positivity]
      · refine ⟨1, Or.inl rfl, (1 / (4 * π)) * Γ₂ * c, by positivity, fun t ht ↦ ?_⟩
        have hk := hker (S.xi t) (hstrip t ht) (S.y₁ t) (S.y₂ t)
        have hm1 : Γ₂ * c ≤ Γ₂ * singleVortexVerticalFlowKernel (S.xi t) (S.y₁ t) (S.y₂ t) :=
          mul_le_mul_of_nonneg_left hk hΓ₂_pos.le
        nlinarith [show (0 : ℝ) < 1 / (4 * π) by positivity]
    · obtain ⟨c, hc, hker⟩ := singleVortexVerticalFlowKernel_strip_neg_bound ha hab' hb
      rcases lt_or_gt_of_ne hΓ₂ with hΓ₂_neg | hΓ₂_pos
      · have hneg : 0 < -Γ₂ := neg_pos.mpr hΓ₂_neg
        refine ⟨1, Or.inl rfl, (1 / (4 * π)) * (-Γ₂) * c, by positivity, fun t ht ↦ ?_⟩
        have hk := hker (S.xi t) (hstrip t ht) (S.y₁ t) (S.y₂ t)
        have hm1 : (-Γ₂) * c ≤ Γ₂ * singleVortexVerticalFlowKernel (S.xi t) (S.y₁ t) (S.y₂ t) := by
          nlinarith
        nlinarith [show (0 : ℝ) < 1 / (4 * π) by positivity]
      · refine ⟨-1, Or.inr rfl, (1 / (4 * π)) * Γ₂ * c, by positivity, fun t ht ↦ ?_⟩
        have hk := hker (S.xi t) (hstrip t ht) (S.y₁ t) (S.y₂ t)
        have hm1 : Γ₂ * c ≤ (-Γ₂) * singleVortexVerticalFlowKernel (S.xi t) (S.y₁ t) (S.y₂ t) := by
          nlinarith
        nlinarith [show (0 : ℝ) < 1 / (4 * π) by positivity]
  have hmain := regionIII_strictMono_tendsto_and_alt (y := fun t ↦ s_y₁ * S.y₁ t) hm
    fun t ht ↦ ⟨_, (hy1_kern t ht).const_mul s_y₁, hbd t ht⟩
  have hy₁_mono : StrictMonoOn S.y₁ (Set.Ici 0) ∨ StrictAntiOn S.y₁ (Set.Ici 0) := by
    rcases hs_sign with rfl | rfl
    · left; simpa using hmain.1
    · right
      intro a ha b hb hlt
      have h := hmain.1 ha hb hlt
      linarith
  have hy₁_abs : Filter.Tendsto (fun t ↦ |S.y₁ t|) Filter.atTop Filter.atTop := by
    have heq : (fun t ↦ |s_y₁ * S.y₁ t|) = fun t ↦ |S.y₁ t| := by
      ext t
      rw [abs_mul]
      rcases hs_sign with rfl | rfl <;> simp
    rw [← heq]
    exact hmain.2.1
  have halt : ∀ T₀ : ℝ, ∃ t_pos ≥ T₀, ∃ t_neg ≥ T₀,
      0 < kleinFundamentalY (S.y₁ t_pos) ∧ kleinFundamentalY (S.y₁ t_neg) < 0 := by
    rcases hs_sign with rfl | rfl
    · intro T₀
      obtain ⟨tp, htp, tn, htn, hpk, _, hnk⟩ := hmain.2.2 T₀
      exact ⟨tp, htp, tn, htn, by simpa using hpk, by simpa using hnk⟩
    · intro T₀
      obtain ⟨t_neg, ht_neg, t_pos, ht_pos, hneg_k, hpos_gt, hpos_k⟩ := hmain.2.2 T₀
      simp only [neg_one_mul] at hneg_k hpos_gt hpos_k
      have hneg_even : ∀ y : ℝ, (∀ k : ℤ, y ≠ (k : ℝ) * π + π / 2) →
          kleinFundamentalY (-y) = -kleinFundamentalY y := fun y hne ↦ by
        let n : ℤ := ⌊y / π + 1 / 2⌋
        have hpi : 0 < π := Real.pi_pos
        have hlo : (n : ℝ) ≤ y / π + 1 / 2 := Int.floor_le _
        have hhi : y / π + 1 / 2 < (n : ℝ) + 1 := Int.lt_floor_add_one _
        have hlt_left : (n : ℝ) - 1 / 2 < y / π := by
          rcases eq_or_lt_of_le hlo with heq | hlt
          · exfalso
            apply hne (n - 1)
            have hmul : ((n : ℝ) - 1 / 2) * π = y := (eq_div_iff hpi.ne').mp (by linarith)
            push_cast; linarith
          · linarith
        have hfl_neg : ⌊(-y) / π + 1 / 2⌋ = -n := by
          rw [Int.floor_eq_iff]
          push_cast
          exact ⟨by linarith [show (-y) / π = -(y / π) by ring],
            by linarith [show (-y) / π = -(y / π) by ring]⟩
        rw [kleinFundamentalY_def, kleinFundamentalY_def, hfl_neg]
        push_cast; ring
      have hhalf_ne : ∀ y : ℝ, kleinFundamentalY y ≠ -(π / 2) →
          ∀ k : ℤ, y ≠ (k : ℝ) * π + π / 2 := fun y hy k hk ↦ by
        apply hy
        have hfl : ⌊y / π + 1 / 2⌋ = k + 1 := by
          rw [Int.floor_eq_iff, hk]
          have : (k : ℝ) * π + π / 2 = ((k : ℝ) + 1 / 2) * π := by ring
          rw [this, mul_div_cancel_right₀ _ Real.pi_ne_zero]
          push_cast; constructor <;> linarith
        rw [kleinFundamentalY_def, hfl, hk]
        push_cast; ring
      have hmem1 := kleinFundamentalY_mem_Ico (-S.y₁ t_neg)
      have hmem2 := kleinFundamentalY_mem_Ico (-S.y₁ t_pos)
      have heq1 : kleinFundamentalY (S.y₁ t_neg) = -kleinFundamentalY (-S.y₁ t_neg) := by
        have h := hneg_even (-S.y₁ t_neg) (hhalf_ne _ (by linarith))
        simpa [neg_neg] using h
      have heq2 : kleinFundamentalY (S.y₁ t_pos) = -kleinFundamentalY (-S.y₁ t_pos) := by
        have h := hneg_even (-S.y₁ t_pos) (hhalf_ne _ (by linarith))
        simpa [neg_neg] using h
      exact ⟨t_pos, ht_pos, t_neg, ht_neg, by linarith, by linarith⟩
  let C₀ : ℝ := Γ₁ * S.y₁ 0 + Γ₂ * S.y₂ 0
  have hy₂_eq : ∀ t ∈ Set.Ici (0 : ℝ), S.y₂ t = (C₀ - Γ₁ * S.y₁ t) / Γ₂ := fun t ht ↦ by
    have hC := S.kleinMomentum_const (convex_Ici 0) le_rfl ht
    dsimp only [C₀] at hC ⊢
    field_simp [hΓ₂]; linarith
  have hy₂_mono : StrictMonoOn S.y₂ (Set.Ici 0) ∨ StrictAntiOn S.y₂ (Set.Ici 0) := by
    have hlin : ∀ {a' b' : ℝ}, a' ∈ Set.Ici (0 : ℝ) → b' ∈ Set.Ici (0 : ℝ) →
        S.y₂ b' - S.y₂ a' = -(Γ₁ / Γ₂) * (S.y₁ b' - S.y₁ a') := by
      intro a' b' ha' hb'
      rw [hy₂_eq a' ha', hy₂_eq b' hb']; field_simp [hΓ₂]; ring
    rcases lt_or_gt_of_ne (div_ne_zero hΓ₁ hΓ₂) with hratio | hratio
    · rcases hy₁_mono with hm1 | ha1
      · left; intro a' ha' b' hb' hab'
        have h1 := hm1 ha' hb' hab'
        have h2 := hlin ha' hb'
        nlinarith
      · right; intro a' ha' b' hb' hab'
        have h1 := ha1 ha' hb' hab'
        have h2 := hlin ha' hb'
        nlinarith
    · rcases hy₁_mono with hm1 | ha1
      · right; intro a' ha' b' hb' hab'
        have h1 := hm1 ha' hb' hab'
        have h2 := hlin ha' hb'
        nlinarith
      · left; intro a' ha' b' hb' hab'
        have h1 := ha1 ha' hb' hab'
        have h2 := hlin ha' hb'
        nlinarith
  have hy₂_abs : Filter.Tendsto (fun t ↦ |S.y₂ t|) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop] at hy₁_abs ⊢
    intro M
    have hq_pos : 0 < |Γ₁ / Γ₂| := abs_pos.mpr (div_ne_zero hΓ₁ hΓ₂)
    obtain ⟨T₁, hT₁⟩ := hy₁_abs ((M + |C₀ / Γ₂|) / |Γ₁ / Γ₂|)
    refine ⟨max 0 T₁, fun t ht ↦ ?_⟩
    have h0 : 0 ≤ t := (le_max_left _ _).trans ht
    have h1 : (M + |C₀ / Γ₂|) / |Γ₁ / Γ₂| ≤ |S.y₁ t| := hT₁ t ((le_max_right _ _).trans ht)
    have hmul : M + |C₀ / Γ₂| ≤ |Γ₁ / Γ₂| * |S.y₁ t| := by
      have := (div_le_iff₀' hq_pos).mp h1
      linarith
    have hdiff : S.y₂ t = C₀ / Γ₂ - (Γ₁ / Γ₂) * S.y₁ t := by
      rw [hy₂_eq t h0]; ring
    rw [hdiff]
    have htri : |Γ₁ / Γ₂| * |S.y₁ t| - |C₀ / Γ₂| ≤ |C₀ / Γ₂ - (Γ₁ / Γ₂) * S.y₁ t| := by
      rw [← abs_mul]
      linarith [abs_sub_abs_le_abs_sub ((Γ₁ / Γ₂) * S.y₁ t) (C₀ / Γ₂),
        abs_sub_comm (C₀ / Γ₂) ((Γ₁ / Γ₂) * S.y₁ t)]
    linarith
  exact ⟨hy₁_mono, hy₂_mono, hy₁_abs, hy₂_abs, halt⟩

private lemma int_valued_continuousOn_Ici_const {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Ici 0))
    (hf_int : ∀ t ∈ Set.Ici (0 : ℝ), ∃ n : ℤ, f t = n) :
    ∃ n : ℤ, ∀ t ∈ Set.Ici (0 : ℝ), f t = n := by
  obtain ⟨n₀, hn₀⟩ := hf_int 0 le_rfl
  refine ⟨n₀, fun t ht ↦ ?_⟩
  by_contra hne
  obtain ⟨nt, hnt⟩ := hf_int t ht
  have hIcc : Set.Icc 0 t ⊆ Set.Ici (0 : ℝ) := fun s hs ↦ hs.1
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hhalf : (n₀ : ℝ) - 1 / 2 ∈ Set.Icc (f t) (f 0) := by
      have hnt_le : nt ≤ n₀ - 1 := by
        have hlt_int : nt < n₀ := by exact_mod_cast (by linarith : (nt : ℝ) < n₀)
        omega
      have : (nt : ℝ) ≤ (n₀ : ℝ) - 1 := by exact_mod_cast hnt_le
      exact ⟨by linarith, by linarith⟩
    obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc' ht (hf_cont.mono hIcc) hhalf
    obtain ⟨ns, hns⟩ := hf_int s hs.1
    have h2 : 2 * ns = 2 * n₀ - 1 := by
      exact_mod_cast (by linarith : 2 * (ns : ℝ) = 2 * n₀ - 1)
    omega
  · have hhalf : (n₀ : ℝ) + 1 / 2 ∈ Set.Icc (f 0) (f t) := by
      have hnt_ge : n₀ + 1 ≤ nt := by
        have hlt_int : n₀ < nt := by exact_mod_cast (by linarith : (n₀ : ℝ) < nt)
        omega
      have : (n₀ : ℝ) + 1 ≤ (nt : ℝ) := by exact_mod_cast hnt_ge
      exact ⟨by linarith, by linarith⟩
    obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc ht (hf_cont.mono hIcc) hhalf
    obtain ⟨ns, hns⟩ := hf_int s hs.1
    have h2 : 2 * ns = 2 * n₀ + 1 := by
      exact_mod_cast (by linarith : 2 * (ns : ℝ) = 2 * n₀ + 1)
    omega

/-- Non-closure on `TauCeti.KleinBottle × TauCeti.KleinBottle` (Theorem 5.3, line 1038): if a
`TwoVortexODESolution` with $\Gamma_1, \Gamma_2 \neq 0$ has irrational circulation ratio
$\Gamma_1 / \Gamma_2 \notin \mathbb{Q}$ and unbounded vertical excursion $|y_1(t)| \to +\infty$,
then its induced trajectory
$$t \mapsto \bigl(\pi_K(z_1(t)),\, \pi_K(z_2(t))\bigr) \in K \times K$$
on `TauCeti.KleinBottle` is never periodic of any period $T > 0$. -/
theorem twoVortex_regionIII_not_closed_kleinBottle {Γ₁ Γ₂ : ℝ} (hΓ₁ : Γ₁ ≠ 0) (hΓ₂ : Γ₂ ≠ 0)
    (hirr : Irrational (Γ₁ / Γ₂)) (S : TwoVortexODESolution Γ₁ Γ₂ (Set.Ici 0))
    (hy₁ : Filter.Tendsto (fun t ↦ |S.y₁ t|) Filter.atTop Filter.atTop) :
    ¬ ∃ T > 0, ∀ t ∈ Set.Ici (0 : ℝ),
      kleinDoubleCover (coordToTorus (S.z₁ (t + T))) =
        kleinDoubleCover (coordToTorus (S.z₁ t)) ∧
      kleinDoubleCover (coordToTorus (S.z₂ (t + T))) =
        kleinDoubleCover (coordToTorus (S.z₂ t)) := by
  rintro ⟨T, hT, hper⟩
  have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  have hx1_cont : ContinuousOn S.x₁ (Set.Ici 0) := fun t ht ↦
    (S.hasDerivAt_x₁ t ht).continuousAt.continuousWithinAt
  have hx2_cont : ContinuousOn S.x₂ (Set.Ici 0) := fun t ht ↦
    (S.hasDerivAt_x₂ t ht).continuousAt.continuousWithinAt
  have hy1_cont : ContinuousOn S.y₁ (Set.Ici 0) := fun t ht ↦
    (S.hasDerivAt_y₁ t ht).continuousAt.continuousWithinAt
  have hy2_cont : ContinuousOn S.y₂ (Set.Ici 0) := fun t ht ↦
    (S.hasDerivAt_y₂ t ht).continuousAt.continuousWithinAt
  have hshift_cont : ∀ {f : ℝ → ℝ}, ContinuousOn f (Set.Ici 0) →
      ContinuousOn (fun t ↦ f (t + T)) (Set.Ici 0) := fun hf ↦
    hf.comp (continuous_id.add continuous_const).continuousOn
      fun t ht ↦ add_nonneg ht hT.le
  have hcover_dichot : ∀ (z' z : ℂ),
      kleinDoubleCover (coordToTorus z') = kleinDoubleCover (coordToTorus z) →
      (∃ m n : ℤ, (z'.re - z.re) / π = (2 * m : ℤ) ∧ (z'.im - z.im) / π = (n : ℤ)) ∨
      (∃ m n : ℤ, (z'.re - z.re) / π = (2 * m + 1 : ℤ) ∧
        (z'.im + z.im) / π = (n : ℤ)) := by
    intro z' z heq
    rw [kleinDoubleCover_eq_iff, muTorus_coordToTorus, coordToTorus_eq_iff, coordToTorus_eq_iff]
      at heq
    rcases heq with ⟨m, n, hmn⟩ | ⟨m, n, hmn⟩
    · left
      refine ⟨m, n, ?_, ?_⟩
      · have hre : z'.re - z.re = 2 * π * m := by simpa using congrArg Complex.re hmn
        rw [hre]; push_cast; field_simp [hpi]
      · have him : z'.im - z.im = π * n := by simpa using congrArg Complex.im hmn
        rw [him]; field_simp [hpi]
    · right
      refine ⟨m, n, ?_, ?_⟩
      · have hre : z'.re - (z.re + π) = 2 * π * m := by
          simpa [muComplex_re] using congrArg Complex.re hmn
        have hre2 : z'.re - z.re = (2 * (m : ℝ) + 1) * π := by linarith
        rw [hre2]; push_cast; field_simp [hpi]
      · have him : z'.im - (-z.im) = π * n := by
          simpa [muComplex_im] using congrArg Complex.im hmn
        have him2 : z'.im + z.im = π * n := by linarith
        rw [him2]; field_simp [hpi]
  have hx1_const : ∃ k₁ : ℤ, ∀ t ∈ Set.Ici (0 : ℝ), (S.x₁ (t + T) - S.x₁ t) / π = k₁ := by
    refine int_valued_continuousOn_Ici_const
      (((hshift_cont hx1_cont).sub hx1_cont).div_const π) fun t ht ↦ ?_
    rcases hcover_dichot _ _ (hper t ht).1 with ⟨m, _, hm, _⟩ | ⟨m, _, hm, _⟩
    · exact ⟨2 * m, by simpa [S.z₁_re] using hm⟩
    · exact ⟨2 * m + 1, by simpa [S.z₁_re] using hm⟩
  have hx2_const : ∃ k₂ : ℤ, ∀ t ∈ Set.Ici (0 : ℝ), (S.x₂ (t + T) - S.x₂ t) / π = k₂ := by
    refine int_valued_continuousOn_Ici_const
      (((hshift_cont hx2_cont).sub hx2_cont).div_const π) fun t ht ↦ ?_
    rcases hcover_dichot _ _ (hper t ht).2 with ⟨m, _, hm, _⟩ | ⟨m, _, hm, _⟩
    · exact ⟨2 * m, by simpa [S.z₂_re] using hm⟩
    · exact ⟨2 * m + 1, by simpa [S.z₂_re] using hm⟩
  obtain ⟨k₁, hk₁⟩ := hx1_const
  obtain ⟨k₂, hk₂⟩ := hx2_const
  have hbounded_contradict : ∀ {y : ℝ → ℝ} (T' : ℝ), 0 < T' →
      ContinuousOn y (Set.Ici 0) → (∀ t ∈ Set.Ici (0 : ℝ), y (t + T') = y t) →
      Filter.Tendsto (fun t ↦ |y t|) Filter.atTop Filter.atTop → False := by
    intro y T' hT' hy_cont hy_per hy_tend
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := 0) (b := T')).exists_bound_of_continuousOn
      (hy_cont.mono fun s hs ↦ hs.1)
    have hbd : ∀ t ∈ Set.Ici (0 : ℝ), |y t| ≤ B := fun t ht ↦ by
      let m : ℕ := ⌊t / T'⌋.toNat
      have hfl_nn : 0 ≤ ⌊t / T'⌋ := Int.floor_nonneg.mpr (div_nonneg ht hT'.le)
      have hm_cast : (m : ℝ) = (⌊t / T'⌋ : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hfl_nn
      have hm_le : (m : ℝ) ≤ t / T' := hm_cast ▸ Int.floor_le (t / T')
      have hm_lt : t / T' < (m : ℝ) + 1 := hm_cast ▸ Int.lt_floor_add_one (t / T')
      let r : ℝ := t - (m : ℝ) * T'
      have hr_mem : r ∈ Set.Icc 0 T' :=
        ⟨by linarith [(le_div_iff₀ hT').mp hm_le], by linarith [(div_lt_iff₀ hT').mp hm_lt]⟩
      have hshift : ∀ q : ℕ, y (r + (q : ℝ) * T') = y r := fun q ↦ by
        induction q with
        | zero => simp
        | succ q ih =>
          rw [show r + ((q + 1 : ℕ) : ℝ) * T' = (r + (q : ℝ) * T') + T' by push_cast; ring,
            hy_per _ (add_nonneg hr_mem.1 (by positivity)), ih]
      have ht_eq : t = r + (m : ℝ) * T' := by dsimp only [r]; ring
      rw [ht_eq, hshift m]
      simpa [Real.norm_eq_abs] using hB r hr_mem
    obtain ⟨T₀, hT₀⟩ := Filter.tendsto_atTop_atTop.mp hy_tend (B + 1)
    have h0 : 0 ≤ max T₀ 0 := le_max_right _ _
    have h1 := hT₀ (max T₀ 0) (le_max_left _ _)
    have h2 := hbd (max T₀ 0) h0
    linarith
  have hy2_tend : Filter.Tendsto (fun t ↦ |S.y₂ t|) Filter.atTop Filter.atTop := by
    let C₀ : ℝ := Γ₁ * S.y₁ 0 + Γ₂ * S.y₂ 0
    rw [Filter.tendsto_atTop_atTop] at hy₁ ⊢
    intro M
    have hq_pos : 0 < |Γ₁ / Γ₂| := abs_pos.mpr (div_ne_zero hΓ₁ hΓ₂)
    obtain ⟨T₁, hT₁⟩ := hy₁ ((M + |C₀ / Γ₂|) / |Γ₁ / Γ₂|)
    refine ⟨max 0 T₁, fun t ht ↦ ?_⟩
    have h0 : 0 ≤ t := (le_max_left _ _).trans ht
    have hC := S.kleinMomentum_const (convex_Ici 0) le_rfl h0
    have hdiff : S.y₂ t = C₀ / Γ₂ - (Γ₁ / Γ₂) * S.y₁ t := by
      dsimp only [C₀] at hC ⊢; field_simp [hΓ₂]; linarith
    have hmul : M + |C₀ / Γ₂| ≤ |Γ₁ / Γ₂| * |S.y₁ t| := by
      have := (div_le_iff₀' hq_pos).mp (hT₁ t ((le_max_right _ _).trans ht))
      linarith
    rw [hdiff]
    have htri : |Γ₁ / Γ₂| * |S.y₁ t| - |C₀ / Γ₂| ≤ |C₀ / Γ₂ - (Γ₁ / Γ₂) * S.y₁ t| := by
      rw [← abs_mul]
      linarith [abs_sub_abs_le_abs_sub ((Γ₁ / Γ₂) * S.y₁ t) (C₀ / Γ₂),
        abs_sub_comm (C₀ / Γ₂) ((Γ₁ / Γ₂) * S.y₁ t)]
    linarith
  have hodd_kills : ∀ {y : ℝ → ℝ}, ContinuousOn y (Set.Ici 0) →
      (∀ t ∈ Set.Ici (0 : ℝ), ∃ n : ℤ, (y (t + T) + y t) / π = n) →
      Filter.Tendsto (fun t ↦ |y t|) Filter.atTop Filter.atTop → False := by
    intro y hy_c hy_sum hy_t
    obtain ⟨n, hn⟩ := int_valued_continuousOn_Ici_const
      (((hshift_cont hy_c).add hy_c).div_const π) hy_sum
    have h2T : ∀ t ∈ Set.Ici (0 : ℝ), y (t + 2 * T) = y t := fun t ht ↦ by
      have h1 := hn (t + T) (add_nonneg ht hT.le)
      have h2 := hn t ht
      have heq1 : y ((t + T) + T) + y (t + T) = (n : ℝ) * π := (div_eq_iff hpi).mp h1
      have heq2 : y (t + T) + y t = (n : ℝ) * π := (div_eq_iff hpi).mp h2
      rw [show t + 2 * T = (t + T) + T by ring]; linarith
    exact hbounded_contradict (2 * T) (by positivity) hy_c h2T hy_t
  rcases Int.even_or_odd k₁ with ⟨m₁, rfl⟩ | ⟨m₁, rfl⟩
  · rcases Int.even_or_odd k₂ with ⟨m₂, rfl⟩ | ⟨m₂, rfl⟩
    · have hy1_shift : ∃ n₁ : ℤ, ∀ t ∈ Set.Ici (0 : ℝ), S.y₁ (t + T) - S.y₁ t = n₁ * π := by
        obtain ⟨n₁, hn₁⟩ := int_valued_continuousOn_Ici_const
          (((hshift_cont hy1_cont).sub hy1_cont).div_const π) fun t ht ↦ by
          rcases hcover_dichot _ _ (hper t ht).1 with ⟨_, n, _, hn⟩ | ⟨p, _, hp, _⟩
          · exact ⟨n, by simpa [S.z₁_im] using hn⟩
          · exfalso
            have h1 := hk₁ t ht
            rw [S.z₁_re, S.z₁_re] at hp
            have h2 : (2 * p + 1 : ℤ) = (m₁ + m₁ : ℤ) := by
              exact_mod_cast (by linarith : ((2 * p + 1 : ℤ) : ℝ) = ((m₁ + m₁ : ℤ) : ℝ))
            omega
        exact ⟨n₁, fun t ht ↦ (div_eq_iff hpi).mp (hn₁ t ht)⟩
      have hy2_shift : ∃ n₂ : ℤ, ∀ t ∈ Set.Ici (0 : ℝ), S.y₂ (t + T) - S.y₂ t = n₂ * π := by
        obtain ⟨n₂, hn₂⟩ := int_valued_continuousOn_Ici_const
          (((hshift_cont hy2_cont).sub hy2_cont).div_const π) fun t ht ↦ by
          rcases hcover_dichot _ _ (hper t ht).2 with ⟨_, n, _, hn⟩ | ⟨p, _, hp, _⟩
          · exact ⟨n, by simpa [S.z₂_im] using hn⟩
          · exfalso
            have h1 := hk₂ t ht
            rw [S.z₂_re, S.z₂_re] at hp
            have h2 : (2 * p + 1 : ℤ) = (m₂ + m₂ : ℤ) := by
              exact_mod_cast (by linarith : ((2 * p + 1 : ℤ) : ℝ) = ((m₂ + m₂ : ℤ) : ℝ))
            omega
        exact ⟨n₂, fun t ht ↦ (div_eq_iff hpi).mp (hn₂ t ht)⟩
      obtain ⟨n₁, hn₁⟩ := hy1_shift
      obtain ⟨n₂, hn₂⟩ := hy2_shift
      have hn1_ne : n₁ ≠ 0 := by
        intro h0; subst h0
        exact hbounded_contradict T hT hy1_cont
          (fun t ht ↦ by have h := hn₁ t ht; norm_num at h; linarith) hy₁
      have hC := S.kleinMomentum_const (convex_Ici 0) le_rfl hT.le
      have hy1_0 := hn₁ 0 le_rfl
      have hy2_0 := hn₂ 0 le_rfl
      simp only [zero_add] at hy1_0 hy2_0
      have hlin : (Γ₁ * (n₁ : ℝ) + Γ₂ * (n₂ : ℝ)) * π = 0 := by
        calc (Γ₁ * (n₁ : ℝ) + Γ₂ * (n₂ : ℝ)) * π
            = Γ₁ * (S.y₁ T - S.y₁ 0) + Γ₂ * (S.y₂ T - S.y₂ 0) := by rw [hy1_0, hy2_0]; ring
          _ = 0 := by linarith
      have hlin0 : Γ₁ * (n₁ : ℝ) + Γ₂ * (n₂ : ℝ) = 0 := (mul_eq_zero.mp hlin).resolve_right hpi
      have hrat : Γ₁ / Γ₂ = ((-n₂ : ℤ) : ℝ) / ((n₁ : ℤ) : ℝ) := by
        have hn1r : (n₁ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn1_ne
        push_cast; field_simp [hΓ₂, hn1r]; linarith
      exact hirr.ne_rat (-n₂ / n₁) (by simpa [Rat.cast_div, Rat.cast_neg, Rat.cast_intCast]
        using hrat)
    · refine hodd_kills hy2_cont (fun t ht ↦ ?_) hy2_tend
      rcases hcover_dichot _ _ (hper t ht).2 with ⟨p, _, hp, _⟩ | ⟨_, n, _, hn⟩
      · exfalso
        have h1 := hk₂ t ht
        rw [S.z₂_re, S.z₂_re] at hp
        have h2 : (2 * p : ℤ) = (2 * m₂ + 1 : ℤ) := by
          exact_mod_cast (by linarith : ((2 * p : ℤ) : ℝ) = ((2 * m₂ + 1 : ℤ) : ℝ))
        omega
      · exact ⟨n, by simpa [S.z₂_im] using hn⟩
  · refine hodd_kills hy1_cont (fun t ht ↦ ?_) hy₁
    rcases hcover_dichot _ _ (hper t ht).1 with ⟨p, _, hp, _⟩ | ⟨_, n, _, hn⟩
    · exfalso
      have h1 := hk₁ t ht
      rw [S.z₁_re, S.z₁_re] at hp
      have h2 : (2 * p : ℤ) = (2 * m₁ + 1 : ℤ) := by
        exact_mod_cast (by linarith : ((2 * p : ℤ) : ℝ) = ((2 * m₁ + 1 : ℤ) : ℝ))
      omega
    · exact ⟨n, by simpa [S.z₁_im] using hn⟩

end Papers.arxiv_2202_06175

end
