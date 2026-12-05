module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nataliya A. Balabanova, "A Hamiltonian approach for point vortices on non-orientable surfaces II:
the Klein bottle", arXiv:2202.06175v1, https://arxiv.org/abs/2202.06175.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
author is implied. See README.md. -/

public import Papers.arxiv_2202_06175.Hamiltonian

/-!
# Single-Vortex Dynamics, Robin Symmetries, and Stationary Lines (Section 3)

Formalization of Section 3 of `main.tex` (`arXiv:2202.06175`):

- `kleinOneVortexHamiltonian`: single-vortex Hamiltonian
  $\mathcal{H}_1(\Gamma, z) = \frac{\Gamma^2}{4\pi} R_{\mathrm{term}}(y)$, agreeing with the $N = 1$
  specialization of `kleinHamiltonian` (`kleinHamiltonian_finOne`).
- `kleinRobinTerm_even`, `kleinRobinTerm_periodic`, `kleinRobin_even`, `kleinRobin_periodic`,
  `kleinRobinTerm_pi_div_four_ne_zero` (strict monotonicity on `[0, π/4]` and
  non-$\pi/4$-periodicity), `deriv_kleinRobinTerm_not_quarter_reflect`,
  `kleinRobinTerm_not_quarter_reflect`, and `kleinRobin_not_quarter_reflect`: evenness and
  $\frac{\pi}{2}$-periodicity of the Robin function, together with failure of symmetry under
  reflection across the $x$-axis and translation by $\pi/4$ (Section 3, line 810).
- `hasDerivAt_kleinRobinTerm`, `hasDerivAt_kleinRobinTerm_thetaFour`, `oneVortexVelX`,
  `oneVortexVelY`, `oneVortexVelX_eq_tanh_tsum`, `oneVortexVelX_eq_thetaFour`,
  `oneVortexVelX_not_quarter_reflect`, `hasDerivAt_kleinOneVortexHamiltonian_x`,
  `hasDerivAt_kleinOneVortexHamiltonian_y`, `oneVortexTrajectory_hasDerivAt`, and
  `oneVortexVelX_eq_zero_iff_mem_Icc`: single-vortex velocity field, hyperbolic series,
  Hamilton's equations, horizontal trajectories, and the stationary lines
  $y \in \{0, \pm\frac{\pi}{4}, \pm\frac{\pi}{2}\}$ on $[-\pi/2, \pi/2]$.

## Main declarations

- `kleinOneVortexHamiltonian`, `kleinHamiltonian_finOne`
- `kleinRobinTerm_even`, `kleinRobinTerm_periodic`, `kleinRobinTerm_pi_div_four_ne_zero`
- `deriv_kleinRobinTerm_not_quarter_reflect`, `kleinRobinTerm_not_quarter_reflect`,
  `kleinRobin_not_quarter_reflect`
- `oneVortexVelX`, `oneVortexVelY`, `oneVortexVelX_eq_tanh_tsum`, `oneVortexVelX_eq_thetaFour`,
  `oneVortexVelX_not_quarter_reflect`
- `oneVortexTrajectory`, `oneVortexTrajectory_hasDerivAt`
- `oneVortexVelX_eq_zero_iff`, `oneVortexVelX_eq_zero_iff_mem_Icc`

## Source correspondence

- `main.tex` (`arXiv:2202.06175`), Section 3 (lines 780–820).
-/

@[expose] public section

noncomputable section

open Complex Filter Real Topology
open scoped ComplexConjugate Real UpperHalfPlane

namespace Papers.arxiv_2202_06175

/-- Single-vortex Hamiltonian $\mathcal{H}_1(\Gamma, z) = \frac{\Gamma^2}{4\pi}
\left(\log|\theta_1(iy - \pi/2, i/2)| - \frac{2y^2}{\pi}\right)$ (Section 3). -/
def kleinOneVortexHamiltonian (Γ : ℝ) (z : ℂ) : ℝ :=
  (Γ ^ 2 / (4 * π)) * kleinRobinTerm z.im

/-- Definitional unfolding of `kleinOneVortexHamiltonian`. -/
theorem kleinOneVortexHamiltonian_def (Γ : ℝ) (z : ℂ) :
    kleinOneVortexHamiltonian Γ z = (Γ ^ 2 / (4 * π)) * kleinRobinTerm z.im := rfl

/-- Specialization of `kleinHamiltonian` to $N = 1$ vortex coincides with
`kleinOneVortexHamiltonian`. -/
theorem kleinHamiltonian_finOne (Γ : ℝ) (z : ℂ) :
    kleinHamiltonian ![Γ] ![z] = kleinOneVortexHamiltonian Γ z := by
  rw [kleinHamiltonian_def, kleinOneVortexHamiltonian_def]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, lt_self_iff_false,
    ↓reduceIte, mul_zero, add_zero, sub_zero, Matrix.cons_val_zero]
  ring

/-- Evenness of `kleinRobinTerm`: $R_{\mathrm{term}}(-y) = R_{\mathrm{term}}(y)$ (Section 3). -/
theorem kleinRobinTerm_even (y : ℝ) : kleinRobinTerm (-y) = kleinRobinTerm y := by
  rw [kleinRobinTerm_def, kleinRobinTerm_def]
  have hth : ‖tauHalf.thetaOne (Complex.I * ((-y : ℝ) : ℂ) - (π : ℂ) / 2)‖ =
      ‖tauHalf.thetaOne (Complex.I * (y : ℂ) - (π : ℂ) / 2)‖ := by
    have harg : Complex.I * ((-y : ℝ) : ℂ) - (π : ℂ) / 2 =
        -(Complex.I * (y : ℂ) - (π : ℂ) / 2) - (π : ℂ) := by
      push_cast; ring
    rw [harg, sub_eq_add_neg, ← neg_add, UpperHalfPlane.thetaOne_neg, norm_neg,
      UpperHalfPlane.thetaOne_add_pi, norm_neg]
  rw [hth, neg_sq]

/-- Periodicity of `kleinRobinTerm` with period $\pi/2$:
$R_{\mathrm{term}}(y + \pi/2) = R_{\mathrm{term}}(y)$ (Section 3). -/
theorem kleinRobinTerm_periodic (y : ℝ) : kleinRobinTerm (y + π / 2) = kleinRobinTerm y := by
  rw [kleinRobinTerm_eq_thetaFour, kleinRobinTerm_eq_thetaFour]
  have harg : (2 : ℂ) * ((y + π / 2 : ℝ) : ℂ) = (2 : ℂ) * (y : ℂ) + (π : ℂ) := by
    push_cast; ring
  rw [harg, UpperHalfPlane.thetaFour_add_pi]

/-- Evenness of the regular Robin function `kleinRobin`. -/
theorem kleinRobin_even (y : ℝ) : kleinRobin (-y) = kleinRobin y := by
  rw [kleinRobin_def, kleinRobin_def, kleinRobinTerm_even]

/-- Periodicity of the regular Robin function `kleinRobin` with period $\pi/2$. -/
theorem kleinRobin_periodic (y : ℝ) : kleinRobin (y + π / 2) = kleinRobin y := by
  rw [kleinRobin_def, kleinRobin_def, kleinRobinTerm_periodic]

/-- Derivative of `kleinRobinTerm` via $\theta_1$ logarithmic derivative. -/
theorem hasDerivAt_kleinRobinTerm (y : ℝ) :
    HasDerivAt kleinRobinTerm
      ((Complex.I * logDeriv tauHalf.thetaOne (Complex.I * y - π / 2) - 4 * y / π).re) y := by
  have hfn : kleinRobinTerm =
      fun s : ℝ ↦ Real.log ‖tauHalf.thetaOne (Complex.I * s - π / 2)‖ - 2 * s ^ 2 / π :=
    funext kleinRobinTerm_def
  rw [hfn]
  have hγ : HasDerivAt (fun s : ℝ ↦ Complex.I * (s : ℂ) - (π : ℂ) / 2) Complex.I y := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := y)).const_mul Complex.I).sub_const
      ((π : ℂ) / 2)
  have hlog := hasDerivAt_log_norm_comp (f := tauHalf.thetaOne)
    (γ := fun s : ℝ ↦ Complex.I * (s : ℂ) - (π : ℂ) / 2)
    (UpperHalfPlane.differentiable_thetaOne tauHalf (Complex.I * (y : ℂ) - (π : ℂ) / 2))
    (UpperHalfPlane.thetaOne_imag_sub_pi_div_two_ne_zero re_tauHalf y) hγ
  have hquad : HasDerivAt (fun s : ℝ ↦ 2 * s ^ 2 / π) (4 * y / π) y := by
    convert (((hasDerivAt_id' y).pow 2).const_mul 2).div_const π using 1
    simp; ring
  refine (hlog.sub hquad).congr_deriv ?_
  rw [mul_comm (logDeriv tauHalf.thetaOne _) Complex.I, Complex.sub_re]
  congr 1
  rw [show (4 * (y : ℂ) / (π : ℂ)) = ((4 * y / π : ℝ) : ℂ) by push_cast; ring,
    Complex.ofReal_re]

/-- Derivative of `kleinRobinTerm` via $\theta_4$ logarithmic derivative. -/
theorem hasDerivAt_kleinRobinTerm_thetaFour (y : ℝ) :
    HasDerivAt kleinRobinTerm (2 * (logDeriv tauTwo.thetaFour (2 * y)).re) y := by
  have hfn : kleinRobinTerm =
      fun s : ℝ ↦ Real.log ‖tauTwo.thetaFour (2 * (s : ℂ))‖ + Real.log 2 / 2 :=
    funext kleinRobinTerm_eq_thetaFour
  rw [hfn]
  have hγ : HasDerivAt (fun s : ℝ ↦ (2 : ℂ) * (s : ℂ)) 2 y := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := y)).const_mul (2 : ℂ)
  have hne : tauTwo.thetaFour (2 * (y : ℂ)) ≠ 0 := by
    rw [show (2 : ℂ) * (y : ℂ) = ((2 * y : ℝ) : ℂ) by push_cast; ring]
    intro h0
    exact (UpperHalfPlane.thetaFour_real_pos (t := 2) (by norm_num) (2 * y)).1.ne' (by
      rw [show UpperHalfPlane.imagAxis 2 (by norm_num) = tauTwo from rfl, h0]; simp)
  have hlog := (hasDerivAt_log_norm_comp (f := tauTwo.thetaFour)
    (γ := fun s : ℝ ↦ (2 : ℂ) * (s : ℂ))
    (UpperHalfPlane.differentiable_thetaFour tauTwo (2 * (y : ℂ))) hne hγ).add_const
    (Real.log 2 / 2)
  refine hlog.congr_deriv ?_
  rw [show logDeriv tauTwo.thetaFour (2 * (y : ℂ)) * (2 : ℂ) =
      (2 : ℝ) • logDeriv tauTwo.thetaFour (2 * (y : ℂ)) by
    rw [Complex.real_smul]; push_cast; ring, Complex.smul_re, smul_eq_mul]

/-- The two derivative formulas for `kleinRobinTerm` coincide identically. -/
theorem deriv_kleinRobinTerm_eq_thetaFour (y : ℝ) :
    (Complex.I * logDeriv tauHalf.thetaOne (Complex.I * y - π / 2) - 4 * y / π).re =
      2 * (logDeriv tauTwo.thetaFour (2 * y)).re :=
  (hasDerivAt_kleinRobinTerm y).unique (hasDerivAt_kleinRobinTerm_thetaFour y)

/-- Strict monotonicity of `kleinRobinTerm` on `[0, π/4]` and non-$\pi/4$-periodicity:
`kleinRobinTerm (π / 4) ≠ kleinRobinTerm 0`. -/
theorem kleinRobinTerm_pi_div_four_ne_zero :
    kleinRobinTerm (π / 4) ≠ kleinRobinTerm 0 := by
  have hderiv_pos : ∀ y ∈ Set.Ioo (0 : ℝ) (π / 4), 0 < deriv kleinRobinTerm y := by
    intro y hy
    rw [(hasDerivAt_kleinRobinTerm_thetaFour y).deriv]
    obtain ⟨w, hw, heq⟩ :=
      UpperHalfPlane.logDeriv_thetaFour_imag_eq_sin_mul_pos (t := 2) (by norm_num) (2 * y)
    rw [show UpperHalfPlane.imagAxis 2 (by norm_num) = tauTwo from rfl] at heq
    rw [show (2 : ℂ) * (y : ℂ) = ((2 * y : ℝ) : ℂ) by push_cast; ring, heq, Complex.ofReal_re]
    have hsin : 0 < Real.sin (2 * (2 * y)) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hy.1]) (by linarith [hy.2])
    positivity
  have hmono : StrictMonoOn kleinRobinTerm (Set.Icc 0 (π / 4)) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 (π / 4))
      (fun y _ ↦ (hasDerivAt_kleinRobinTerm_thetaFour y).continuousAt.continuousWithinAt)
      (by rw [interior_Icc]; exact hderiv_pos)
  exact (hmono (Set.left_mem_Icc.mpr (by positivity))
    (Set.right_mem_Icc.mpr (by positivity)) (by positivity)).ne'

private lemma summable_thetaFour_logDeriv_term (c : ℝ) (hc : c ≤ 1) :
    Summable fun n : ℕ ↦ Real.exp (-((2 * (n : ℝ) + 1) * π * 2)) /
      (1 - 2 * Real.exp (-((2 * (n : ℝ) + 1) * π * 2)) * c +
        Real.exp (-2 * ((2 * (n : ℝ) + 1) * π * 2))) := by
  set r0 : ℝ := Real.exp (-2 * π)
  have hr0_lt : r0 < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  have hden0 : 0 < (1 - r0) ^ 2 := sq_pos_of_pos (sub_pos.mpr hr0_lt)
  set q : ℝ := Real.exp (-4 * π)
  have hgeom : Summable (fun n : ℕ ↦ (r0 / (1 - r0) ^ 2) * q ^ n) :=
    (summable_geometric_of_lt_one (Real.exp_nonneg _)
      (Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos]))).mul_left _
  refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_) hgeom
  · set rn : ℝ := Real.exp (-((2 * (n : ℝ) + 1) * π * 2))
    have hrn_pos : 0 < rn := Real.exp_pos _
    have hrn_le : rn ≤ r0 := Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
    have hexp2 : Real.exp (-2 * ((2 * (n : ℝ) + 1) * π * 2)) = rn ^ 2 := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have hd_ge : (1 - r0) ^ 2 ≤ 1 - 2 * rn * c + rn ^ 2 := by
      have h2 : 2 * rn * c ≤ 2 * rn := by nlinarith
      nlinarith
    rw [hexp2]
    exact div_nonneg hrn_pos.le (hden0.le.trans hd_ge)
  · set rn : ℝ := Real.exp (-((2 * (n : ℝ) + 1) * π * 2))
    have hrn_pos : 0 < rn := Real.exp_pos _
    have hrn_le : rn ≤ r0 := Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
    have hexp2 : Real.exp (-2 * ((2 * (n : ℝ) + 1) * π * 2)) = rn ^ 2 := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have hd_ge : (1 - r0) ^ 2 ≤ 1 - 2 * rn * c + rn ^ 2 := by
      have h2 : 2 * rn * c ≤ 2 * rn := by nlinarith
      nlinarith
    have hrn_eq : rn = r0 * q ^ n := by
      dsimp only [rn, r0, q]
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1; ring
    rw [hexp2]
    calc rn / (1 - 2 * rn * c + rn ^ 2)
        ≤ rn / (1 - r0) ^ 2 := div_le_div_of_nonneg_left hrn_pos.le hden0 hd_ge
      _ = (r0 / (1 - r0) ^ 2) * q ^ n := by rw [hrn_eq]; ring

/-- Failure of reflection symmetry across the $x$-axis and translation by $\pi/4$ for the
derivative of `kleinRobinTerm` (Section 3, line 810):
$\exists y \in \mathbb{R},\ R_{\mathrm{term}}'(y + \pi/4) \neq -R_{\mathrm{term}}'(y)$. -/
theorem deriv_kleinRobinTerm_not_quarter_reflect :
    ∃ y : ℝ, deriv kleinRobinTerm (y + π / 4) ≠ -deriv kleinRobinTerm y := by
  refine ⟨π / 16, ?_⟩
  have hderiv_eq : ∀ s : ℝ, deriv kleinRobinTerm s = 8 * Real.sin (4 * s) *
      ∑' n : ℕ, Real.exp (-((2 * (n : ℝ) + 1) * π * 2)) /
        (1 - 2 * Real.exp (-((2 * (n : ℝ) + 1) * π * 2)) * Real.cos (4 * s) +
          Real.exp (-2 * ((2 * (n : ℝ) + 1) * π * 2))) := fun s ↦ by
    rw [(hasDerivAt_kleinRobinTerm_thetaFour s).deriv]
    have hts := UpperHalfPlane.logDeriv_thetaFour_imag_eq_tsum (t := 2) (by norm_num) (2 * s)
    rw [show UpperHalfPlane.imagAxis 2 (by norm_num) = tauTwo from rfl] at hts
    rw [show (2 : ℂ) * (s : ℂ) = ((2 * s : ℝ) : ℂ) by push_cast; ring, hts, Complex.ofReal_re]
    rw [show 2 * (2 * s) = 4 * s by ring]
    ring
  set c : ℝ := Real.cos (π / 4)
  set sv : ℝ := Real.sin (π / 4)
  have hc_pos : 0 < c := by rw [show c = Real.sqrt 2 / 2 from Real.cos_pi_div_four]; positivity
  have hsv_pos : 0 < sv := by rw [show sv = Real.sqrt 2 / 2 from Real.sin_pi_div_four]; positivity
  let fp : ℕ → ℝ := fun n ↦ Real.exp (-((2 * (n : ℝ) + 1) * π * 2)) /
    (1 - 2 * Real.exp (-((2 * (n : ℝ) + 1) * π * 2)) * (-c) +
      Real.exp (-2 * ((2 * (n : ℝ) + 1) * π * 2)))
  let fm : ℕ → ℝ := fun n ↦ Real.exp (-((2 * (n : ℝ) + 1) * π * 2)) /
    (1 - 2 * Real.exp (-((2 * (n : ℝ) + 1) * π * 2)) * c +
      Real.exp (-2 * ((2 * (n : ℝ) + 1) * π * 2)))
  have hterm_lt : ∀ n : ℕ, fp n < fm n := fun n ↦ by
    dsimp only [fp, fm]
    set rn : ℝ := Real.exp (-((2 * (n : ℝ) + 1) * π * 2))
    have hrn_pos : 0 < rn := Real.exp_pos _
    have hexp2 : Real.exp (-2 * ((2 * (n : ℝ) + 1) * π * 2)) = rn ^ 2 := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have hrn_lt : rn < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
    have hc_le : c ≤ 1 := Real.cos_le_one _
    have hdm_pos : 0 < 1 - 2 * rn * c + rn ^ 2 := by
      have hsq : 0 < (1 - rn) ^ 2 := sq_pos_of_pos (sub_pos.mpr hrn_lt)
      have h2 : 2 * rn * c ≤ 2 * rn := by nlinarith
      linarith [show (1 - rn) ^ 2 = 1 - 2 * rn + rn ^ 2 by ring]
    have hd_lt : 1 - 2 * rn * c + rn ^ 2 < 1 - 2 * rn * (-c) + rn ^ 2 := by nlinarith
    rw [hexp2]
    exact div_lt_div_of_pos_left hrn_pos hdm_pos hd_lt
  have hsum_p : Summable fp :=
    summable_thetaFour_logDeriv_term (-c) (by linarith [Real.neg_one_le_cos (π / 4)])
  have hsum_m : Summable fm := summable_thetaFour_logDeriv_term c (Real.cos_le_one _)
  have htsum_lt : ∑' n : ℕ, fp n < ∑' n : ℕ, fm n :=
    Summable.tsum_lt_tsum (fun n ↦ (hterm_lt n).le) (hterm_lt 0) hsum_p hsum_m
  have hd1 : deriv kleinRobinTerm (π / 16) = 8 * sv * ∑' n : ℕ, fm n := by
    rw [hderiv_eq, show 4 * (π / 16) = π / 4 by ring]
  have hd2 : deriv kleinRobinTerm (π / 16 + π / 4) = -(8 * sv * ∑' n : ℕ, fp n) := by
    rw [hderiv_eq, show 4 * (π / 16 + π / 4) = π / 4 + π by ring,
      Real.sin_add_pi, Real.cos_add_pi]
    change 8 * (-sv) * ∑' n : ℕ, fp n = -(8 * sv * ∑' n : ℕ, fp n)
    ring
  rw [hd1, hd2]
  nlinarith

/-- Failure of symmetry of `kleinRobinTerm` under reflection across the $x$-axis and translation
by $\pi/4$ (Section 3, line 810): for every additive constant $c \in \mathbb{R}$,
$\exists y \in \mathbb{R},\ R_{\mathrm{term}}(y + \pi/4) \neq -R_{\mathrm{term}}(y) + c$. -/
theorem kleinRobinTerm_not_quarter_reflect :
    ∀ c : ℝ, ∃ y : ℝ, kleinRobinTerm (y + π / 4) ≠ -kleinRobinTerm y + c := by
  intro c
  by_contra hall
  push Not at hall
  obtain ⟨y, hy⟩ := deriv_kleinRobinTerm_not_quarter_reflect
  have hcomp :=
    (hasDerivAt_kleinRobinTerm_thetaFour (y + π / 4)).comp y ((hasDerivAt_id' y).add_const (π / 4))
  have hfun : (kleinRobinTerm ∘ fun s : ℝ ↦ s + π / 4) =
      fun s : ℝ ↦ -kleinRobinTerm s + c := funext hall
  rw [hfun, mul_one] at hcomp
  have hneg := (hasDerivAt_kleinRobinTerm_thetaFour y).neg.add_const c
  have heq := hcomp.unique hneg
  rw [(hasDerivAt_kleinRobinTerm_thetaFour (y + π / 4)).deriv,
    (hasDerivAt_kleinRobinTerm_thetaFour y).deriv] at hy
  exact hy heq

/-- Failure of symmetry of the regular Robin function `kleinRobin` under reflection across the
$x$-axis and translation by $\pi/4$ (Section 3, line 810): for every additive constant
$c \in \mathbb{R}$, $\exists y \in \mathbb{R},\ R_M(y + \pi/4) \neq -R_M(y) + c$. -/
theorem kleinRobin_not_quarter_reflect :
    ∀ c : ℝ, ∃ y : ℝ, kleinRobin (y + π / 4) ≠ -kleinRobin y + c := by
  intro c
  obtain ⟨y, hy⟩ := kleinRobinTerm_not_quarter_reflect (-(2 * π) * c)
  refine ⟨y, fun heq ↦ hy ?_⟩
  rw [kleinRobin_def, kleinRobin_def] at heq
  have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  have hmul := congrArg (-(2 * π) * ·) heq
  have hlhs : -(2 * π) * (-(1 / (2 * π)) * kleinRobinTerm (y + π / 4)) =
      kleinRobinTerm (y + π / 4) := by field_simp [hpi]
  have hrhs : -(2 * π) * (-(-(1 / (2 * π)) * kleinRobinTerm y) + c) =
      -kleinRobinTerm y + -(2 * π) * c := by field_simp [hpi]; ring
  rwa [hlhs, hrhs] at hmul

/-- Horizontal velocity $\dot{x}$ of a single vortex of strength $\Gamma$ at height $y$ on the
Klein bottle (Section 3, line 790):
$\dot{x} = \frac{\Gamma}{4\pi}\left(i\frac{\theta_1'(iy - \pi/2)}{\theta_1(iy - \pi/2)} -
\frac{4y}{\pi}\right)$. -/
def oneVortexVelX (Γ y : ℝ) : ℝ :=
  (Γ / (4 * π)) *
    (Complex.I * logDeriv tauHalf.thetaOne (Complex.I * y - π / 2) - 4 * y / π).re

/-- Definitional unfolding of `oneVortexVelX`. -/
theorem oneVortexVelX_def (Γ y : ℝ) :
    oneVortexVelX Γ y = (Γ / (4 * π)) *
      (Complex.I * logDeriv tauHalf.thetaOne (Complex.I * y - π / 2) - 4 * y / π).re := rfl

/-- Vertical velocity $\dot{y} = 0$ of a single vortex on the Klein bottle (Section 3, line 791). -/
def oneVortexVelY (_Γ _y : ℝ) : ℝ := 0

/-- Definitional unfolding of `oneVortexVelY`. -/
theorem oneVortexVelY_def (Γ y : ℝ) : oneVortexVelY Γ y = 0 := rfl

/-- Complex-valued form of the single-vortex horizontal velocity formula (Section 3, line 790),
using pure imaginarity of $\theta_1'(iy - \pi/2)/\theta_1(iy - \pi/2)$ (Remark L794). -/
theorem oneVortexVelX_ofReal_eq (Γ y : ℝ) :
    ((oneVortexVelX Γ y : ℝ) : ℂ) =
      ((Γ / (4 * π) : ℝ) : ℂ) *
        (Complex.I * logDeriv tauHalf.thetaOne (Complex.I * y - π / 2) - 4 * y / π) := by
  have hre0 := UpperHalfPlane.logDeriv_thetaOne_imag_pure_imag re_tauHalf y
  set w := logDeriv tauHalf.thetaOne (Complex.I * y - π / 2)
  have hw_im : w = Complex.I * (w.im : ℂ) := by
    apply Complex.ext
    · simp [hre0]
    · simp
  rw [oneVortexVelX_def, Complex.ofReal_mul]
  congr 1
  rw [show logDeriv tauHalf.thetaOne (Complex.I * y - π / 2) = Complex.I * (w.im : ℂ) from hw_im]
  have hcalc : Complex.I * (Complex.I * (w.im : ℂ)) - 4 * (y : ℂ) / (π : ℂ) =
      ((-w.im - 4 * y / π : ℝ) : ℂ) := by
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  have hre : (Complex.I * (Complex.I * (w.im : ℂ)) - 4 * (y : ℂ) / (π : ℂ)).re =
      -w.im - 4 * y / π := by
    rw [hcalc, Complex.ofReal_re]
  rw [hre, ← hcalc, ← hw_im]

/-- Hyperbolic series formula for `oneVortexVelX` (Remark L794 / line 804):
$\dot{x} = \frac{\Gamma}{4\pi}\left(\tanh y + 4 \sum_{n=1}^\infty
\frac{e^{-n\pi}\sinh(2y)}{e^{-2n\pi} + 2e^{-n\pi}\cosh(2y) + 1} - \frac{4y}{\pi}\right)$. -/
theorem oneVortexVelX_eq_tanh_tsum (Γ y : ℝ) :
    oneVortexVelX Γ y = (Γ / (4 * π)) * (Real.tanh y + 4 * ∑' n : ℕ,
      (Real.exp (-((n + 1 : ℕ) : ℝ) * π) * Real.sinh (2 * y)) /
        (Real.exp (-2 * ((n + 1 : ℕ) : ℝ) * π) +
          2 * Real.exp (-((n + 1 : ℕ) : ℝ) * π) * Real.cosh (2 * y) + 1) - 4 * y / π) := by
  have hseries :=
    UpperHalfPlane.logDeriv_thetaOne_imag_eq_neg_I_mul_tanh_add (t := 1 / 2) (by norm_num) y
  have hhalf : UpperHalfPlane.imagAxis (1 / 2) (by norm_num) = tauHalf := rfl
  rw [hhalf] at hseries
  rw [oneVortexVelX_def]
  congr 1
  rw [hseries, Complex.sub_re]
  have hI : Complex.I * (-Complex.I) = 1 := by rw [mul_neg, Complex.I_mul_I, neg_neg]
  rw [← mul_assoc, hI, one_mul, ← Complex.ofReal_tsum]
  have hreal_rhs :
      ((Real.tanh y : ℂ) + 4 * (((∑' n : ℕ,
        Real.exp (-2 * π * ((n : ℝ) + 1) * (1 / 2)) * Real.sinh (2 * y) /
          (Real.exp (-4 * π * ((n : ℝ) + 1) * (1 / 2)) +
            2 * Real.exp (-2 * π * ((n : ℝ) + 1) * (1 / 2)) * Real.cosh (2 * y) + 1)) : ℝ) :
            ℂ)).re =
      Real.tanh y + 4 * ∑' n : ℕ,
        (Real.exp (-((n + 1 : ℕ) : ℝ) * π) * Real.sinh (2 * y)) /
          (Real.exp (-2 * ((n + 1 : ℕ) : ℝ) * π) +
            2 * Real.exp (-((n + 1 : ℕ) : ℝ) * π) * Real.cosh (2 * y) + 1) := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_re]
    refine congrArg (fun f : ℕ → ℝ ↦ Real.tanh y + 4 * ∑' n : ℕ, f n) (funext fun n ↦ ?_)
    have he1 : -2 * π * ((n : ℝ) + 1) * (1 / 2) = -((n + 1 : ℕ) : ℝ) * π := by
      push_cast; ring
    have he2 : -4 * π * ((n : ℝ) + 1) * (1 / 2) = -2 * ((n + 1 : ℕ) : ℝ) * π := by
      push_cast; ring
    rw [he1, he2]
  rw [hreal_rhs,
    show (4 * (y : ℂ) / (π : ℂ)) = ((4 * y / π : ℝ) : ℂ) by push_cast; ring,
    Complex.ofReal_re]

/-- $\theta_4$ logarithmic-derivative representation of `oneVortexVelX`. -/
theorem oneVortexVelX_eq_thetaFour (Γ y : ℝ) :
    oneVortexVelX Γ y = (Γ / (2 * π)) * (logDeriv tauTwo.thetaFour (2 * y)).re := by
  rw [oneVortexVelX_def, deriv_kleinRobinTerm_eq_thetaFour]
  ring

/-- Oddness of the single-vortex velocity $v_1(\Gamma, -y) = -v_1(\Gamma, y)$
(Section 3, line 812). -/
theorem oneVortexVelX_odd (Γ y : ℝ) : oneVortexVelX Γ (-y) = -oneVortexVelX Γ y := by
  have hcomp : HasDerivAt (fun s : ℝ ↦ kleinRobinTerm (-s))
      ((Complex.I * logDeriv tauHalf.thetaOne (Complex.I * ↑(-y) - ↑π / 2) -
        4 * ↑(-y) / ↑π).re * -1) y :=
    (hasDerivAt_kleinRobinTerm (-y)).comp y (hasDerivAt_neg y)
  have hfun : (fun s : ℝ ↦ kleinRobinTerm (-s)) = kleinRobinTerm := funext kleinRobinTerm_even
  rw [hfun] at hcomp
  have heq := hcomp.unique (hasDerivAt_kleinRobinTerm y)
  rw [oneVortexVelX_def, oneVortexVelX_def]
  calc (Γ / (4 * π)) *
        (Complex.I * logDeriv tauHalf.thetaOne (Complex.I * ↑(-y) - ↑π / 2) -
          4 * ↑(-y) / ↑π).re
      = -(Γ / (4 * π)) *
          ((Complex.I * logDeriv tauHalf.thetaOne (Complex.I * ↑(-y) - ↑π / 2) -
            4 * ↑(-y) / ↑π).re * -1) := by ring
    _ = -((Γ / (4 * π)) *
          (Complex.I * logDeriv tauHalf.thetaOne (Complex.I * ↑y - ↑π / 2) -
            4 * ↑y / ↑π).re) := by rw [heq]; ring

/-- Periodicity of the single-vortex velocity with period $\pi/2$:
$v_1(\Gamma, y + \pi/2) = v_1(\Gamma, y)$ (Section 3, line 812). -/
theorem oneVortexVelX_periodic (Γ y : ℝ) :
    oneVortexVelX Γ (y + π / 2) = oneVortexVelX Γ y := by
  have hcomp :=
    (hasDerivAt_kleinRobinTerm (y + π / 2)).comp y ((hasDerivAt_id' y).add_const (π / 2))
  have hfun : (kleinRobinTerm ∘ fun s : ℝ ↦ s + π / 2) = kleinRobinTerm :=
    funext kleinRobinTerm_periodic
  rw [hfun, mul_one] at hcomp
  have heq := hcomp.unique (hasDerivAt_kleinRobinTerm y)
  rw [oneVortexVelX_def, oneVortexVelX_def, heq]

/-- Failure of reflection symmetry across the $x$-axis and translation by $\pi/4$ for the
single-vortex horizontal velocity `oneVortexVelX` ($\Gamma \neq 0$, Section 3, line 810):
$\exists y \in \mathbb{R},\ v_1(\Gamma, y + \pi/4) \neq -v_1(\Gamma, y)$. -/
theorem oneVortexVelX_not_quarter_reflect {Γ : ℝ} (hΓ : Γ ≠ 0) :
    ∃ y : ℝ, oneVortexVelX Γ (y + π / 4) ≠ -oneVortexVelX Γ y := by
  obtain ⟨y, hy⟩ := deriv_kleinRobinTerm_not_quarter_reflect
  refine ⟨y, fun heq ↦ hy ?_⟩
  have h1 : (logDeriv tauTwo.thetaFour (2 * ((y + π / 4 : ℝ) : ℂ))).re =
      deriv kleinRobinTerm (y + π / 4) / 2 := by
    rw [(hasDerivAt_kleinRobinTerm_thetaFour (y + π / 4)).deriv]
    ring
  have h2 : (logDeriv tauTwo.thetaFour (2 * (y : ℂ))).re =
      deriv kleinRobinTerm y / 2 := by
    rw [(hasDerivAt_kleinRobinTerm_thetaFour y).deriv]
    ring
  rw [oneVortexVelX_eq_thetaFour, oneVortexVelX_eq_thetaFour, h1, h2] at heq
  have hpre : Γ / (4 * π) ≠ 0 := div_ne_zero hΓ (by positivity)
  have hmul : (Γ / (4 * π)) * deriv kleinRobinTerm (y + π / 4) =
      (Γ / (4 * π)) * (-deriv kleinRobinTerm y) := by
    calc (Γ / (4 * π)) * deriv kleinRobinTerm (y + π / 4)
        = (Γ / (2 * π)) * (deriv kleinRobinTerm (y + π / 4) / 2) := by ring
      _ = -((Γ / (2 * π)) * (deriv kleinRobinTerm y / 2)) := heq
      _ = (Γ / (4 * π)) * (-deriv kleinRobinTerm y) := by ring
  exact mul_left_cancel₀ hpre hmul

/-- Hamilton's $x$-equation for $N = 1$: $\partial_x \mathcal{H}_1 = -\Gamma \dot{y} = 0$. -/
theorem hasDerivAt_kleinOneVortexHamiltonian_x (Γ : ℝ) (z : ℂ) :
    HasDerivAt (fun x : ℝ ↦ kleinOneVortexHamiltonian Γ (x + Complex.I * z.im))
      (-Γ * oneVortexVelY Γ z.im) z.re := by
  have hfn : (fun x : ℝ ↦ kleinOneVortexHamiltonian Γ ((x : ℂ) + Complex.I * (z.im : ℂ))) =
      fun _ ↦ (Γ ^ 2 / (4 * π)) * kleinRobinTerm z.im := by
    ext x
    rw [kleinOneVortexHamiltonian_def]
    simp
  rw [hfn, oneVortexVelY_def, mul_zero]
  exact hasDerivAt_const z.re _

/-- Hamilton's $y$-equation for $N = 1$: $\partial_y \mathcal{H}_1 = \Gamma \dot{x}$. -/
theorem hasDerivAt_kleinOneVortexHamiltonian_y (Γ : ℝ) (z : ℂ) :
    HasDerivAt (fun y : ℝ ↦ kleinOneVortexHamiltonian Γ (z.re + Complex.I * y))
      (Γ * oneVortexVelX Γ z.im) z.im := by
  have hfn : (fun y : ℝ ↦ kleinOneVortexHamiltonian Γ ((z.re : ℂ) + Complex.I * (y : ℂ))) =
      fun y ↦ (Γ ^ 2 / (4 * π)) * kleinRobinTerm y := by
    ext y
    rw [kleinOneVortexHamiltonian_def]
    simp
  rw [hfn]
  refine ((hasDerivAt_kleinRobinTerm z.im).const_mul (Γ ^ 2 / (4 * π))).congr_deriv ?_
  rw [oneVortexVelX_def]
  ring

/-- Straight-line horizontal trajectory $z(t) = (x_0 + v_1(\Gamma, y_0) t) + i y_0$ of a solitary
point vortex on the Klein bottle (Section 3, line 133). -/
def oneVortexTrajectory (Γ : ℝ) (z₀ : ℂ) (t : ℝ) : ℂ :=
  (z₀.re + oneVortexVelX Γ z₀.im * t : ℝ) + Complex.I * (z₀.im : ℝ)

/-- Definitional unfolding of `oneVortexTrajectory`. -/
theorem oneVortexTrajectory_def (Γ : ℝ) (z₀ : ℂ) (t : ℝ) :
    oneVortexTrajectory Γ z₀ t =
      (z₀.re + oneVortexVelX Γ z₀.im * t : ℝ) + Complex.I * (z₀.im : ℝ) := rfl

/-- `oneVortexTrajectory` is an exact solution of the single-vortex equations of motion with
constant velocity. -/
theorem oneVortexTrajectory_hasDerivAt (Γ : ℝ) (z₀ : ℂ) (t : ℝ) :
    HasDerivAt (oneVortexTrajectory Γ z₀)
      ((oneVortexVelX Γ (oneVortexTrajectory Γ z₀ t).im : ℝ) +
        Complex.I * (oneVortexVelY Γ (oneVortexTrajectory Γ z₀ t).im : ℝ)) t := by
  have him : (oneVortexTrajectory Γ z₀ t).im = z₀.im := by simp [oneVortexTrajectory_def]
  rw [him, oneVortexVelY_def]
  have hreal : HasDerivAt (fun s : ℝ ↦ z₀.re + oneVortexVelX Γ z₀.im * s)
      (oneVortexVelX Γ z₀.im) t := by
    simpa using ((hasDerivAt_id' t).const_mul (oneVortexVelX Γ z₀.im)).const_add z₀.re
  have hall := hreal.ofReal_comp.add_const (Complex.I * (z₀.im : ℂ))
  refine hall.congr_deriv ?_
  simp

/-- Exact stationary locus of a solitary vortex of nonzero strength $\Gamma \neq 0$ on
$\mathbb{R}$: $\dot{x}(\Gamma, y) = 0 \iff y \in \frac{\pi}{4}\mathbb{Z}$. -/
theorem oneVortexVelX_eq_zero_iff {Γ y : ℝ} (hΓ : Γ ≠ 0) :
    oneVortexVelX Γ y = 0 ↔ ∃ k : ℤ, y = k * (π / 4) := by
  obtain ⟨w, hw, heq⟩ :=
    UpperHalfPlane.logDeriv_thetaFour_imag_eq_sin_mul_pos (t := 2) (by norm_num) (2 * y)
  rw [show UpperHalfPlane.imagAxis 2 (by norm_num) = tauTwo from rfl] at heq
  rw [oneVortexVelX_eq_thetaFour,
    show (2 : ℂ) * (y : ℂ) = ((2 * y : ℝ) : ℂ) by push_cast; ring, heq, Complex.ofReal_re]
  have hpref : (Γ / (2 * π)) * w ≠ 0 :=
    mul_ne_zero (div_ne_zero hΓ (by positivity)) hw.ne'
  rw [← mul_assoc, mul_eq_zero, or_iff_right hpref,
    show 2 * (2 * y) = 4 * y by ring, Real.sin_eq_zero_iff]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, by linarith⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, by ring⟩

/-- Exact stationary lines of a solitary vortex ($\Gamma \neq 0$) on the fundamental square
$y \in [-\pi/2, \pi/2]$ (Section 3, line 812):
$\dot{x} = 0 \iff y \in \{0, \pm\frac{\pi}{4}, \pm\frac{\pi}{2}\}$. -/
theorem oneVortexVelX_eq_zero_iff_mem_Icc {Γ y : ℝ} (hΓ : Γ ≠ 0)
    (hy1 : -(π / 2) ≤ y) (hy2 : y ≤ π / 2) :
    oneVortexVelX Γ y = 0 ↔
      y = 0 ∨ y = π / 4 ∨ y = -(π / 4) ∨ y = π / 2 ∨ y = -(π / 2) := by
  rw [oneVortexVelX_eq_zero_iff hΓ]
  constructor
  · rintro ⟨k, rfl⟩
    have hpi4 : 0 < π / 4 := by positivity
    have hlo : (-2 : ℝ) * (π / 4) ≤ (k : ℝ) * (π / 4) := by linarith
    have hhi : (k : ℝ) * (π / 4) ≤ (2 : ℝ) * (π / 4) := by linarith
    have hk_lo : (-2 : ℤ) ≤ k := by
      exact_mod_cast le_of_mul_le_mul_right hlo hpi4
    have hk_hi : k ≤ 2 := by
      exact_mod_cast le_of_mul_le_mul_right hhi hpi4
    have hk_cases : k = 0 ∨ k = 1 ∨ k = -1 ∨ k = 2 ∨ k = -2 := by omega
    rcases hk_cases with rfl | rfl | rfl | rfl | rfl <;>
      [left; (right; left); (right; right; left);
       (right; right; right; left); (right; right; right; right)] <;>
      push_cast <;> ring
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ⟨-1, by push_cast; ring⟩
    · exact ⟨2, by push_cast; ring⟩
    · exact ⟨-2, by push_cast; ring⟩

end Papers.arxiv_2202_06175

end
