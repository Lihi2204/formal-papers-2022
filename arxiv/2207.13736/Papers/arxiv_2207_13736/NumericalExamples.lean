module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xue Hong, Jing-Mei Qiu, "A mass
   conservative Eulerian-Lagrangian Runge-Kutta discontinuous Galerkin method for wave equations
   with large time stepping", arXiv:2207.13736 (v1), https://arxiv.org/abs/2207.13736. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_13736.StrangSplitting2D

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Section 4 Numerical Examples 1–6 and Joint Non-Vacuity Witness

Verifies the analytical PDE models, periodicities, initial conditions, non-commuting matrix
properties, and exact solutions of Section 4 Examples 1–6 (`numerical.tex:22–995`) of Hong–Qiu
(`arXiv:2207.13736v1`), together with a joint non-vacuity witness on Example 4's variable-speed
periodic wave system instantiating all hypotheses of the 1D mass-conservation theorems under
large time stepping ($\mathrm{CFL} = 1.2 > 1$).

## Main declarations

* `Papers.arxiv_2207_13736.ex1_exact_isWaveEq1D`: Example 1 (`u(x, t) = sin(x + t)`).
* `Papers.arxiv_2207_13736.ex2_exact_system`: Example 2 (d'Alembert Gaussian superposition).
* `Papers.arxiv_2207_13736.ex3_step_initial_props`: Example 3 (discontinuous step initial data).
* `Papers.arxiv_2207_13736.ex4_exact_wave`: Example 4 ($a(x) = 2 + \sin x$ and source $f$).
* `Papers.arxiv_2207_13736.ex4_joint_mass_conservation_witness`: joint intended-domain
  non-vacuity witness instantiating `forwardEulerWaveStep_waveEig_mass_conserving`,
  `rk2MidpointWaveStep_mass_conserving`, and `ssprk2WaveStep_mass_conserving` on Example 4's
  variable speed $a_p(x) = 2 + \sin x$ with $k = 1$, $N = 4$, nonzero `U0`, and $\mathrm{CFL} =
  1.2 > 1$.
* `Papers.arxiv_2207_13736.ex5_matrices_noncommute`,
  `Papers.arxiv_2207_13736.ex5_system_implies_wave`,
  `Papers.arxiv_2207_13736.ex5_exact_satisfies_system`: Example 5 (`\eqref{eqn:2d_wave}`,
  `\eqref{eqn:2d_wave_exactsolution}`).
* `Papers.arxiv_2207_13736.ex6_coeff_properties`,
  `Papers.arxiv_2207_13736.ex6_exact_satisfies_system`: Example 6 (`\eqref{eqn:2d_wavevariable}`,
  `\eqref{eqn:2d_wave_exactsolutionvariable}`).

## Source correspondence

* `numerical.tex`: Sec 4 Examples 1–6 (lines 22–995).

## Formalization Notes

See `README.md#formalization-notes` (`erratum_example4_caption_initial_mismatch` for
Example 4's caption mismatch).
-/

@[expose] public section

namespace Papers.arxiv_2207_13736

open MeasureTheory Set

section NumericalExamples

private lemma hasDerivAt_sin_linear (a b t : ℝ) :
    HasDerivAt (fun s ↦ Real.sin (a * s + b)) (a * Real.cos (a * t + b)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ a * s + b) a t := by
    refine (((hasDerivAt_id' t).const_mul a).add_const b).congr_deriv ?_; ring
  refine ((Real.hasDerivAt_sin (a * t + b)).comp t hlin).congr_deriv ?_; ring

private lemma hasDerivAt_cos_linear (a b t : ℝ) :
    HasDerivAt (fun s ↦ Real.cos (a * s + b)) (-(a * Real.sin (a * t + b))) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ a * s + b) a t := by
    refine (((hasDerivAt_id' t).const_mul a).add_const b).congr_deriv ?_; ring
  refine ((Real.hasDerivAt_cos (a * t + b)).comp t hlin).congr_deriv ?_; ring

/-- **Example 1 (`numerical.tex:23–25`)**: $u(x, t) = \sin(x + t)$ satisfies `IsWaveEq1D` for
constant speed $a(x) = 1$ and $f = 0$. -/
theorem ex1_exact_isWaveEq1D :
    IsWaveEq1D (fun _ ↦ 1) (fun _ _ ↦ 0) (fun x t ↦ Real.sin (x + t)) := by
  intro x t
  have hdt : ∀ τ : ℝ, deriv (fun s ↦ Real.sin (x + s)) τ = Real.cos (x + τ) := fun τ ↦ by
    have h : (fun s ↦ Real.sin (x + s)) = fun s ↦ Real.sin (1 * s + x) := by ext s; ring_nf
    rw [h, (hasDerivAt_sin_linear 1 x τ).deriv]; ring_nf
  have hdx : ∀ r : ℝ, deriv (fun s ↦ Real.sin (s + t)) r = Real.cos (r + t) := fun r ↦ by
    have h : (fun s ↦ Real.sin (s + t)) = fun s ↦ Real.sin (1 * s + t) := by ext s; ring_nf
    rw [h, (hasDerivAt_sin_linear 1 t r).deriv]; ring_nf
  simp_rw [hdt, hdx, one_pow, one_mul]
  have hdtt : deriv (fun τ ↦ Real.cos (x + τ)) t = -Real.sin (x + t) := by
    have h : (fun τ ↦ Real.cos (x + τ)) = fun τ ↦ Real.cos (1 * τ + x) := by ext τ; ring_nf
    rw [h, (hasDerivAt_cos_linear 1 x t).deriv]; ring_nf
  have hdxx : deriv (fun r ↦ Real.cos (r + t)) x = -Real.sin (x + t) := by
    have h : (fun r ↦ Real.cos (r + t)) = fun r ↦ Real.cos (1 * r + t) := by ext r; ring_nf
    rw [h, (hasDerivAt_cos_linear 1 t x).deriv]; ring_nf
  rw [hdtt, hdxx, add_zero]

/-- **Example 2 (`numerical.tex:220–223`)**: the d'Alembert Gaussian superposition
$u^1(x, t) = \tfrac12(\exp(-(x+t)^2/0.005) + \exp(-(x-t)^2/0.005))$,
$u^2(x, t) = \tfrac12(\exp(-(x+t)^2/0.005) - \exp(-(x-t)^2/0.005))$
matches the Gaussian initial condition at $t = 0$ and solves `IsWaveSystem1D (fun _ ↦ 1) 0`. -/
theorem ex2_exact_system :
    let g : ℝ → ℝ := fun s ↦ Real.exp (-(s ^ 2 / 0.005))
    let U : ℝ → ℝ → Fin 2 → ℝ := fun x t ↦
      ![0.5 * (g (x + t) + g (x - t)), 0.5 * (g (x + t) - g (x - t))]
    (∀ x : ℝ, U x 0 0 = Real.exp (-(x ^ 2 / 0.005)) ∧ U x 0 1 = 0) ∧
      IsWaveSystem1D (fun _ ↦ 1) (fun _ _ ↦ 0) U := by
  intro g U
  constructor
  · intro x; dsimp only [U, g]; exact ⟨by simp; ring, by simp⟩
  · have hg : ∀ s : ℝ, HasDerivAt g (-(400 * s) * g s) s := fun s ↦ by
      have hp : HasDerivAt (fun r ↦ -(r ^ 2 / 0.005)) (-(400 * s)) s :=
        (((hasDerivAt_pow 2 s).div_const 0.005).neg).congr_deriv (by ring)
      exact hp.exp.congr_deriv (by ring)
    intro x t i
    have hpt : HasDerivAt (fun τ ↦ g (x + τ)) (-(400 * (x + t)) * g (x + t)) t := by
      have hc := (hg (x + t)).comp t ((hasDerivAt_const t x).add (hasDerivAt_id t))
      exact hc.congr_deriv (by ring)
    have hmt : HasDerivAt (fun τ ↦ g (x - τ)) (400 * (x - t) * g (x - t)) t := by
      have hc := (hg (x - t)).comp t ((hasDerivAt_const t x).sub (hasDerivAt_id t))
      exact hc.congr_deriv (by ring)
    have hpx : HasDerivAt (fun s ↦ g (s + t)) (-(400 * (x + t)) * g (x + t)) x := by
      have hc := (hg (x + t)).comp x ((hasDerivAt_id x).add (hasDerivAt_const x t))
      exact hc.congr_deriv (by ring)
    have hmx : HasDerivAt (fun s ↦ g (s - t)) (-(400 * (x - t)) * g (x - t)) x := by
      have hc := (hg (x - t)).comp x ((hasDerivAt_id x).sub (hasDerivAt_const x t))
      exact hc.congr_deriv (by ring)
    have hdt0 : HasDerivAt (fun τ ↦ U x τ 0)
        (0.5 * (-(400 * (x + t)) * g (x + t) + 400 * (x - t) * g (x - t))) t :=
      (hpt.add hmt).const_mul 0.5
    have hdt1 : HasDerivAt (fun τ ↦ U x τ 1)
        (0.5 * (-(400 * (x + t)) * g (x + t) - 400 * (x - t) * g (x - t))) t :=
      (hpt.sub hmt).const_mul 0.5
    have hdx0 : HasDerivAt (fun s ↦ (waveMatrix1D (fun _ ↦ 1) s).mulVec (U s t) 0)
        (-(0.5 * (-(400 * (x + t)) * g (x + t) - -(400 * (x - t)) * g (x - t)))) x := by
      have hfun : (fun s ↦ (waveMatrix1D (fun _ ↦ 1) s).mulVec (U s t) 0) =
          fun s ↦ -(0.5 * (g (s + t) - g (s - t))) := by
        ext s
        change (!![0, -((1 : ℝ) ^ 2); -1, 0] : Matrix (Fin 2) (Fin 2) ℝ).mulVec (U s t) 0 = _
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, U]
      rw [hfun]; exact ((hpx.sub hmx).const_mul 0.5).neg
    have hdx1 : HasDerivAt (fun s ↦ (waveMatrix1D (fun _ ↦ 1) s).mulVec (U s t) 1)
        (-(0.5 * (-(400 * (x + t)) * g (x + t) + -(400 * (x - t)) * g (x - t)))) x := by
      have hfun : (fun s ↦ (waveMatrix1D (fun _ ↦ 1) s).mulVec (U s t) 1) =
          fun s ↦ -(0.5 * (g (s + t) + g (s - t))) := by
        ext s
        change (!![0, -((1 : ℝ) ^ 2); -1, 0] : Matrix (Fin 2) (Fin 2) ℝ).mulVec (U s t) 1 = _
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, U]
      rw [hfun]; exact ((hpx.add hmx).const_mul 0.5).neg
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi with rfl | rfl
    · rw [hdt0.deriv, hdx0.deriv, show waveSource1D (fun _ _ ↦ 0) x t 0 = 0 from rfl]; ring
    · rw [hdt1.deriv, hdx1.deriv, show waveSource1D (fun _ _ ↦ 0) x t 1 = 0 from rfl]; ring

/-- **Example 3 (`numerical.tex:295–305`, `\eqref{stepfunctioninitial}`)**: discontinuous step
initial condition on $[0, 2\pi]$ (`u^1_0 = 1` on `[0.95π, 1.05π]`, `0.5` otherwise; `u^2_0 = 1`)
takes distinct values inside and outside the pulse. -/
theorem ex3_step_initial_props :
    let u0 : ℝ → Fin 2 → ℝ := fun x ↦
      ![if 0.95 * Real.pi ≤ x ∧ x ≤ 1.05 * Real.pi then 1 else 0.5, 1]
    u0 Real.pi 0 = 1 ∧ u0 0 0 = 0.5 ∧ u0 0 0 ≠ u0 Real.pi 0 ∧ ∀ x : ℝ, u0 x 1 = 1 := by
  intro u0
  have hpi : 0.95 * Real.pi ≤ Real.pi ∧ Real.pi ≤ 1.05 * Real.pi :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have h0 : ¬ (0.95 * Real.pi ≤ 0 ∧ (0 : ℝ) ≤ 1.05 * Real.pi) :=
    fun ⟨hle, _⟩ ↦ by linarith [Real.pi_pos]
  refine ⟨by simp [u0, hpi], by simp [u0, h0], by simp [u0, hpi, h0]; norm_num,
    fun _ ↦ rfl⟩

/-- **Example 4 (`numerical.tex:494–496`)**: variable-coefficient wave PDE with
$a(x) = 2 + \sin x$, source $f(x, t)$, and periodic exact solution $u(x, t) = \sin(x - 2t)$. -/
theorem ex4_exact_wave :
    let a : ℝ → ℝ := fun x ↦ 2 + Real.sin x
    let f : ℝ → ℝ → ℝ := fun x t ↦
      -4 * Real.sin (x - 2 * t) + Real.sin (x - 2 * t) * (2 + Real.sin x) ^ 2 -
        2 * (2 + Real.sin x) * Real.cos x * Real.cos (x - 2 * t)
    let u : ℝ → ℝ → ℝ := fun x t ↦ Real.sin (x - 2 * t)
    Function.Periodic a (2 * Real.pi) ∧
      (∀ t : ℝ, Function.Periodic (fun y ↦ u y t) (2 * Real.pi)) ∧
      IsWaveEq1D a f u := by
  refine ⟨fun x ↦ by simp [Real.sin_add_two_pi], fun t y ↦ ?_, fun x t ↦ ?_⟩
  · change Real.sin (y + 2 * Real.pi - 2 * t) = Real.sin (y - 2 * t)
    rw [show y + 2 * Real.pi - 2 * t = (y - 2 * t) + 2 * Real.pi by ring, Real.sin_add_two_pi]
  · have hdt : ∀ τ : ℝ, deriv (fun s ↦ Real.sin (x - 2 * s)) τ =
        -2 * Real.cos (x - 2 * τ) := fun τ ↦ by
      have h : (fun s ↦ Real.sin (x - 2 * s)) = fun s ↦ Real.sin ((-2) * s + x) := by
        ext s; ring_nf
      rw [h, (hasDerivAt_sin_linear (-2) x τ).deriv]; ring_nf
    have hdtt : deriv (fun τ ↦ -2 * Real.cos (x - 2 * τ)) t = -4 * Real.sin (x - 2 * t) := by
      have h : (fun τ ↦ -2 * Real.cos (x - 2 * τ)) = fun τ ↦ (-2) * Real.cos ((-2) * τ + x) := by
        ext τ; ring_nf
      rw [h]
      have hd := (hasDerivAt_cos_linear (-2) x t).const_mul (-2 : ℝ)
      rw [hd.deriv]; ring_nf
    have hdx : ∀ y : ℝ, deriv (fun z ↦ Real.sin (z - 2 * t)) y = Real.cos (y - 2 * t) := fun y ↦ by
      have h : (fun z ↦ Real.sin (z - 2 * t)) = fun z ↦ Real.sin (1 * z + (-2 * t)) := by
        ext z; ring_nf
      rw [h, (hasDerivAt_sin_linear 1 (-2 * t) y).deriv]; ring_nf
    simp_rw [hdt, hdtt, hdx]
    have ha_d : HasDerivAt (fun y ↦ (2 + Real.sin y) ^ 2)
        (2 * (2 + Real.sin x) * Real.cos x) x := by
      have ha1 : HasDerivAt (fun y ↦ 2 + Real.sin y) (Real.cos x) x := by
        refine ((Real.hasDerivAt_sin x).const_add 2).congr_deriv ?_; ring
      refine (ha1.pow 2).congr_deriv ?_; ring
    have hc_d : HasDerivAt (fun y ↦ Real.cos (y - 2 * t)) (-Real.sin (x - 2 * t)) x := by
      have h : (fun y ↦ Real.cos (y - 2 * t)) = fun y ↦ Real.cos (1 * y + (-2 * t)) := by
        ext y; ring_nf
      rw [h]
      refine (hasDerivAt_cos_linear 1 (-2 * t) x).congr_deriv ?_; ring_nf
    have hprod := (ha_d.mul hc_d).deriv
    change deriv (fun y ↦ (2 + Real.sin y) ^ 2 * Real.cos (y - 2 * t)) x = _ at hprod
    rw [hprod]
    ring

/-- **Joint intended-domain non-vacuity witness**: instantiates *every* hypothesis and conclusion
of `forwardEulerWaveStep_waveEig_mass_conserving`, `rk2MidpointWaveStep_mass_conserving`, and
`ssprk2WaveStep_mass_conserving` simultaneously on Example 4's variable speed
$a_p(x) = 2 + \sin x$ on $[0, 2\pi]$ with $N = 4$ cells, degree $k = 1$ ($P^1$ broken polynomials),
nonzero $U^n$ (`dgTotalMass ≠ 0`), large time step $\Delta t = \pi / 5$ ($\mathrm{CFL} = 1.2 > 1$),
and homogeneous source $F = 0$. -/
theorem ex4_joint_mass_conservation_witness :
    let m := uniformMesh1D 0 (2 * Real.pi) Real.two_pi_pos 4 (by norm_num)
    let a_p : ℝ → ℝ := fun x ↦ 2 + Real.sin x
    let nu : Fin 2 → Fin 5 → ℝ := fun q i ↦ if q = 0 then a_p (m.nodes i) else -(a_p (m.nodes i))
    let alpha12 : Fin 2 → Fin 5 → ℝ := fun _ _ ↦ 0
    let dt : ℝ := Real.pi / 5
    let R := waveRightEigMatrix a_p
    let L := waveLeftEigMatrix a_p
    let A := waveMatrix1D a_p
    let U0 : Fin 2 → dgSpace 1 m := fun c ↦
      ⟨fun _ ↦ if c = 0 then 1 else 2,
        FiniteElement.const_mem_brokenPolySubmodule volume 1 m.cell (if c = 0 then 1 else 2)⟩
    ∃ (hnc : ∀ q : Fin 2, IsNonCrossingMesh m (nu q) 0 dt)
      (hR : ∀ r c, ContDiff ℝ 1 (fun x ↦ R x r c))
      (hL : ∀ r c, ContDiff ℝ 1 (fun x ↦ L x r c))
      (hA : ∀ r c, ContDiff ℝ 1 (fun x ↦ A x r c)),
      dgTotalMass m 1 (U0 0) ≠ 0 ∧
      (∀ i : Fin 2,
        dgTotalMass m 1 (forwardEulerWaveStep m 1 nu (by positivity) hnc R L A hR hL hA
          (fun _ _ _ ↦ 0) continuous_const alpha12 U0 i) = dgTotalMass m 1 (U0 i) ∧
        dgTotalMass m 1 (rk2MidpointWaveStep m 1 nu (by positivity) hnc R L A hR hL hA
          (fun _ _ _ ↦ 0) continuous_const alpha12 U0 i) = dgTotalMass m 1 (U0 i) ∧
        dgTotalMass m 1 (ssprk2WaveStep m 1 nu (by positivity) hnc R L A hR hL hA
          (fun _ _ _ ↦ 0) continuous_const alpha12 U0 i) = dgTotalMass m 1 (U0 i)) := by
  intro m a_p nu alpha12 dt R L A U0
  have ha_cd : ContDiff ℝ 1 a_p := contDiff_const.add Real.contDiff_sin
  have ha_ne : ∀ x : ℝ, a_p x ≠ 0 := fun x ↦ by linarith [Real.neg_one_le_sin x]
  have ha_per : Function.Periodic a_p m.domainLength := fun x ↦ by
    have hlen : m.domainLength = 2 * Real.pi := by
      change m.rightEnd - m.leftEnd = 2 * Real.pi
      rw [uniformMesh1D_leftEnd, uniformMesh1D_rightEnd]; ring
    rw [hlen]; simp [a_p, Real.sin_add_two_pi]
  have hA_cd : ∀ r c : Fin 2, ContDiff ℝ 1 (fun x ↦ A x r c) := fun r c ↦ by
    fin_cases r <;> fin_cases c
    · exact contDiff_const
    · exact (ha_cd.pow 2).neg
    · exact contDiff_const
    · exact contDiff_const
  have hnc : ∀ q : Fin 2, IsNonCrossingMesh m (nu q) 0 dt := fun q t ht i j hij ↦ by
    have hwidth : ∀ l : Fin 4, m.nodes l.succ - m.nodes l.castSucc = Real.pi / 2 := fun l ↦ by
      have hw := uniformMesh1D_width Real.two_pi_pos (by norm_num : 0 < 4) l
      change m.rightEdge l - m.leftEdge l = _ at hw
      rw [Mesh1D.leftEdge_def, Mesh1D.rightEdge_def] at hw
      linarith
    have hgap : Real.pi / 2 ≤ m.nodes j - m.nodes i := by
      have hsucc : i.val + 1 ≤ j.val := hij
      have hle : m.nodes ⟨i.val + 1, by omega⟩ ≤ m.nodes j :=
        m.strictMono.monotone (by simp [Fin.le_def]; omega)
      have hstep := hwidth ⟨i.val, by omega⟩
      have heq1 : (⟨i.val, by omega⟩ : Fin 4).castSucc = i := Fin.ext rfl
      have heq2 : (⟨i.val, by omega⟩ : Fin 4).succ = ⟨i.val + 1, by omega⟩ := Fin.ext rfl
      rw [heq1, heq2] at hstep
      linarith
    have hdiff : |nu q j - nu q i| ≤ 2 := by
      have hi_sin := abs_le.mp (Real.abs_sin_le_one (m.nodes i))
      have hj_sin := abs_le.mp (Real.abs_sin_le_one (m.nodes j))
      dsimp only [nu, a_p]
      split_ifs <;> rw [abs_le] <;> constructor <;> linarith
    have ht_nonneg : 0 ≤ dt - t := by linarith [ht.2]
    have ht_le : dt - t ≤ Real.pi / 5 := by dsimp only [dt]; linarith [ht.1]
    have hnu_diff : (nu q j - nu q i) * (dt - t) ≤ 2 * (Real.pi / 5) := by
      calc (nu q j - nu q i) * (dt - t) ≤ |nu q j - nu q i| * (dt - t) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) ht_nonneg
        _ ≤ 2 * (Real.pi / 5) := mul_le_mul hdiff ht_le ht_nonneg (by norm_num)
    simp only [dynamicEdge_def]
    dsimp only [dt] at hnu_diff ⊢
    linarith [Real.pi_pos]
  refine ⟨hnc, waveRightEigMatrix_contDiff ha_cd, waveLeftEigMatrix_contDiff ha_cd ha_ne, hA_cd,
    ?_, fun i ↦ ?_⟩
  · rw [dgTotalMass_eq_domain]
    have hm_len : m.rightEnd - m.leftEnd = 2 * Real.pi := by
      rw [uniformMesh1D_leftEnd, uniformMesh1D_rightEnd]; ring
    have heq : (fun x ↦ (U0 0).1 x) = fun _ ↦ 1 := rfl
    rw [heq, intervalIntegral.integral_const, smul_eq_mul, hm_len, mul_one]
    exact Real.two_pi_pos.ne'
  · have hA_per : Function.Periodic A m.domainLength := fun x ↦ by
      change !![0, -(a_p (x + m.domainLength) ^ 2); -1, 0] = !![0, -(a_p x ^ 2); -1, 0]
      rw [ha_per x]
    have hR_per : Function.Periodic R m.domainLength := fun x ↦ by
      change !![-a_p (x + m.domainLength), a_p (x + m.domainLength); 1, 1] =
        !![-a_p x, a_p x; 1, 1]
      rw [ha_per x]
    have hL_per : Function.Periodic L m.domainLength := fun x ↦ by
      change !![(-1) / (2 * a_p (x + m.domainLength)), 1 / 2;
          1 / (2 * a_p (x + m.domainLength)), 1 / 2] =
        !![(-1) / (2 * a_p x), 1 / 2; 1 / (2 * a_p x), 1 / 2]
      rw [ha_per x]
    have hnodes : m.nodes ⟨4, Nat.lt_succ_self 4⟩ =
        m.nodes ⟨0, Nat.succ_pos 4⟩ + m.domainLength := by
      change m.rightEnd = m.leftEnd + (m.rightEnd - m.leftEnd); ring
    have hnu_per : ∀ q : Fin 2, nu q ⟨0, Nat.succ_pos 4⟩ = nu q ⟨4, Nat.lt_succ_self 4⟩ :=
      fun q ↦ by dsimp only [nu]; rw [hnodes, ha_per]
    have ha_per_bd : ∀ q : Fin 2,
        alpha12 q ⟨0, Nat.succ_pos 4⟩ = alpha12 q ⟨4, Nat.lt_succ_self 4⟩ := fun _ ↦ rfl
    refine ⟨forwardEulerWaveStep_waveEig_mass_conserving m 1 nu alpha12 (by positivity) hnc
        a_p ha_cd ha_ne ha_per A hA_cd hA_per hnu_per ha_per_bd U0 i,
      rk2MidpointWaveStep_mass_conserving m 1 nu alpha12 (by positivity) hnc R L A
        (waveRightEigMatrix_contDiff ha_cd) (waveLeftEigMatrix_contDiff ha_cd ha_ne) hA_cd
        hR_per hL_per hA_per (fun x ↦ waveRightEigMatrix_mul_left (ha_ne x))
        hnu_per ha_per_bd U0 i,
      ssprk2WaveStep_mass_conserving m 1 nu alpha12 (by positivity) hnc R L A
        (waveRightEigMatrix_contDiff ha_cd) (waveLeftEigMatrix_contDiff ha_cd ha_ne) hA_cd
        hR_per hL_per hA_per (fun x ↦ waveRightEigMatrix_mul_left (ha_ne x))
        hnu_per ha_per_bd U0 i⟩

/-- **Example 5 (`numerical.tex:718–763`, `\eqref{eqn:2d_wave}`)**: constant symmetric coefficient
matrices $A = \begin{pmatrix} -1 & 0 \\ 0 & 1 \end{pmatrix}$ and
$B = \begin{pmatrix} 0 & -1 \\ -1 & 0 \end{pmatrix}$ satisfy $A^2 = B^2 = I$, $AB \neq BA$, and
$AB + BA = 0$. -/
theorem ex5_matrices_noncommute :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 0; 0, 1]
    let B : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; -1, 0]
    A * A = 1 ∧ B * B = 1 ∧ A * B ≠ B * A ∧ A * B + B * A = 0 := by
  intro A B
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [B]
  · intro h
    have h01 := congrFun (congrFun h 0) 1
    simp [A, B] at h01
    norm_num at h01
  · ext i j; fin_cases i <;> fin_cases j <;> simp [A, B]

private lemma ex5_dir_hasDerivAt {g : (ℝ × ℝ) × ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (p v : (ℝ × ℝ) × ℝ) :
    HasDerivAt (fun r : ℝ ↦ g (p + r • v)) (fderiv ℝ g p v) 0 := by
  have hp : HasDerivAt (fun r : ℝ ↦ p + r • v) v 0 := by
    have h := ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add p
    simpa using h
  have hd : DifferentiableAt ℝ g p := (hg.contDiffAt (x := p)).differentiableAt (by simp)
  have hp0 : p + (0 : ℝ) • v = p := by simp
  have hd0 : DifferentiableAt ℝ g (p + (0 : ℝ) • v) := hp0.symm ▸ hd
  have hcomp := hd0.hasFDerivAt.comp_hasDerivAt 0 hp
  rwa [hp0] at hcomp

private lemma ex5_fderiv_dir_hasDerivAt {g : (ℝ × ℝ) × ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (p v₁ v₂ : (ℝ × ℝ) × ℝ) :
    HasDerivAt (fun r : ℝ ↦ fderiv ℝ g (p + r • v₁) v₂)
      ((fderiv ℝ (fderiv ℝ g) p v₁) v₂) 0 := by
  have hg' : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (m := (1 : ℕ∞)) (by norm_num)
  have hp : HasDerivAt (fun r : ℝ ↦ p + r • v₁) v₁ 0 := by
    have h := ((hasDerivAt_id' (0 : ℝ)).smul_const v₁).const_add p
    simpa using h
  have hd : DifferentiableAt ℝ (fderiv ℝ g) p :=
    (hg'.contDiffAt (x := p)).differentiableAt (by simp)
  have hp0 : p + (0 : ℝ) • v₁ = p := by simp
  have hd0 : DifferentiableAt ℝ (fderiv ℝ g) (p + (0 : ℝ) • v₁) := hp0.symm ▸ hd
  have hcomp := (ContinuousLinearMap.apply ℝ ℝ v₂).hasFDerivAt.comp_hasDerivAt 0
    (hd0.hasFDerivAt.comp_hasDerivAt 0 hp)
  rwa [hp0] at hcomp

private lemma ex5_partial_coords {w : ℝ → ℝ → ℝ → ℝ}
    (hw : ContDiff ℝ 2 (fun p : (ℝ × ℝ) × ℝ ↦ w p.1.1 p.1.2 p.2)) (x y t : ℝ) :
    let g := fun p : (ℝ × ℝ) × ℝ ↦ w p.1.1 p.1.2 p.2
    deriv (fun s ↦ w s y t) x = fderiv ℝ g ((x, y), t) ((1, 0), 0) ∧
      deriv (fun s ↦ w x s t) y = fderiv ℝ g ((x, y), t) ((0, 1), 0) ∧
      deriv (fun τ ↦ w x y τ) t = fderiv ℝ g ((x, y), t) ((0, 0), 1) := by
  intro g
  refine ⟨?_, ?_, ?_⟩
  · have h := (ex5_dir_hasDerivAt hw ((x, y), t) ((1, 0), 0)).deriv
    have hfun : (fun r : ℝ ↦ g (((x, y), t) + r • ((1, 0), 0))) =
        fun r : ℝ ↦ w (x + r) y t := by ext r; simp [g]
    have hdc := deriv_comp_const_add (fun s ↦ w s y t) x 0
    rw [add_zero] at hdc
    rw [hfun, hdc] at h
    exact h
  · have h := (ex5_dir_hasDerivAt hw ((x, y), t) ((0, 1), 0)).deriv
    have hfun : (fun r : ℝ ↦ g (((x, y), t) + r • ((0, 1), 0))) =
        fun r : ℝ ↦ w x (y + r) t := by ext r; simp [g]
    have hdc := deriv_comp_const_add (fun s ↦ w x s t) y 0
    rw [add_zero] at hdc
    rw [hfun, hdc] at h
    exact h
  · have h := (ex5_dir_hasDerivAt hw ((x, y), t) ((0, 0), 1)).deriv
    have hfun : (fun r : ℝ ↦ g (((x, y), t) + r • ((0, 0), 1))) =
        fun r : ℝ ↦ w x y (t + r) := by ext r; simp [g]
    have hdc := deriv_comp_const_add (fun τ ↦ w x y τ) t 0
    rw [add_zero] at hdc
    rw [hfun, hdc] at h
    exact h

/-- **Example 5 reduction**: any $C^2$ solution $(u, v)$ of the first-order system
$(u, v)_t + A(u, v)_x + B(u, v)_y = 0$ solves $u_{tt} = u_{xx} + u_{yy}$ and
$v_{tt} = v_{xx} + v_{yy}$. -/
theorem ex5_system_implies_wave (u v : ℝ → ℝ → ℝ → ℝ)
    (hu : ContDiff ℝ 2 (fun p : (ℝ × ℝ) × ℝ ↦ u p.1.1 p.1.2 p.2))
    (hv : ContDiff ℝ 2 (fun p : (ℝ × ℝ) × ℝ ↦ v p.1.1 p.1.2 p.2))
    (hsys : ∀ x y t : ℝ,
      deriv (fun τ ↦ u x y τ) t - deriv (fun s ↦ u s y t) x - deriv (fun s ↦ v x s t) y = 0 ∧
      deriv (fun τ ↦ v x y τ) t + deriv (fun s ↦ v s y t) x - deriv (fun s ↦ u x s t) y = 0) :
    ∀ x y t : ℝ,
      deriv (fun τ ↦ deriv (fun s ↦ u x y s) τ) t =
        deriv (fun s ↦ deriv (fun r ↦ u r y t) s) x +
          deriv (fun s ↦ deriv (fun r ↦ u x r t) s) y ∧
      deriv (fun τ ↦ deriv (fun s ↦ v x y s) τ) t =
        deriv (fun s ↦ deriv (fun r ↦ v r y t) s) x +
          deriv (fun s ↦ deriv (fun r ↦ v x r t) s) y := by
  let gu := fun p : (ℝ × ℝ) × ℝ ↦ u p.1.1 p.1.2 p.2
  let gv := fun p : (ℝ × ℝ) × ℝ ↦ v p.1.1 p.1.2 p.2
  let eX : (ℝ × ℝ) × ℝ := ((1, 0), 0)
  let eY : (ℝ × ℝ) × ℝ := ((0, 1), 0)
  let eT : (ℝ × ℝ) × ℝ := ((0, 0), 1)
  have hsys_fd : ∀ p : (ℝ × ℝ) × ℝ,
      fderiv ℝ gu p eT = fderiv ℝ gu p eX + fderiv ℝ gv p eY ∧
      fderiv ℝ gv p eT = -fderiv ℝ gv p eX + fderiv ℝ gu p eY := fun ((x', y'), t') ↦ by
    obtain ⟨h1, h2⟩ := hsys x' y' t'
    obtain ⟨ux, uy, ut⟩ := ex5_partial_coords hu x' y' t'
    obtain ⟨vx, vy, vt⟩ := ex5_partial_coords hv x' y' t'
    rw [ut, ux, vy] at h1
    rw [vt, vx, uy] at h2
    exact ⟨by linarith, by linarith⟩
  intro x y t
  let p0 : (ℝ × ℝ) × ℝ := ((x, y), t)
  have hsymm_u : ∀ v₁ v₂, (fderiv ℝ (fderiv ℝ gu) p0 v₁) v₂ =
      (fderiv ℝ (fderiv ℝ gu) p0 v₂) v₁ :=
    fun v₁ v₂ ↦ ((hu.contDiffAt (x := p0)).isSymmSndFDerivAt (by simp)).eq v₁ v₂
  have hsymm_v : ∀ v₁ v₂, (fderiv ℝ (fderiv ℝ gv) p0 v₁) v₂ =
      (fderiv ℝ (fderiv ℝ gv) p0 v₂) v₁ :=
    fun v₁ v₂ ↦ ((hv.contDiffAt (x := p0)).isSymmSndFDerivAt (by simp)).eq v₁ v₂
  have h2u_tt : deriv (fun τ ↦ deriv (fun s ↦ u x y s) τ) t =
      (fderiv ℝ (fderiv ℝ gu) p0 eT) eT := by
    have heq : (fun τ ↦ deriv (fun s ↦ u x y s) τ) =
        fun τ ↦ fderiv ℝ gu ((x, y), τ) eT := funext fun τ ↦ (ex5_partial_coords hu x y τ).2.2
    have hdc := deriv_comp_const_add (fun τ ↦ fderiv ℝ gu ((x, y), τ) eT) t 0
    rw [add_zero] at hdc
    have hfun : (fun r : ℝ ↦ fderiv ℝ gu (((x, y), t) + r • eT) eT) =
        fun r ↦ fderiv ℝ gu ((x, y), t + r) eT := by ext r; simp [eT]
    rw [heq, ← hdc, ← hfun]
    exact (ex5_fderiv_dir_hasDerivAt hu p0 eT eT).deriv
  have h2u_xx : deriv (fun s ↦ deriv (fun r ↦ u r y t) s) x =
      (fderiv ℝ (fderiv ℝ gu) p0 eX) eX := by
    have heq : (fun s ↦ deriv (fun r ↦ u r y t) s) =
        fun s ↦ fderiv ℝ gu ((s, y), t) eX := funext fun s ↦ (ex5_partial_coords hu s y t).1
    have hdc := deriv_comp_const_add (fun s ↦ fderiv ℝ gu ((s, y), t) eX) x 0
    rw [add_zero] at hdc
    have hfun : (fun r : ℝ ↦ fderiv ℝ gu (((x, y), t) + r • eX) eX) =
        fun r ↦ fderiv ℝ gu ((x + r, y), t) eX := by ext r; simp [eX]
    rw [heq, ← hdc, ← hfun]
    exact (ex5_fderiv_dir_hasDerivAt hu p0 eX eX).deriv
  have h2u_yy : deriv (fun s ↦ deriv (fun r ↦ u x r t) s) y =
      (fderiv ℝ (fderiv ℝ gu) p0 eY) eY := by
    have heq : (fun s ↦ deriv (fun r ↦ u x r t) s) =
        fun s ↦ fderiv ℝ gu ((x, s), t) eY := funext fun s ↦ (ex5_partial_coords hu x s t).2.1
    have hdc := deriv_comp_const_add (fun s ↦ fderiv ℝ gu ((x, s), t) eY) y 0
    rw [add_zero] at hdc
    have hfun : (fun r : ℝ ↦ fderiv ℝ gu (((x, y), t) + r • eY) eY) =
        fun r ↦ fderiv ℝ gu ((x, y + r), t) eY := by ext r; simp [eY]
    rw [heq, ← hdc, ← hfun]
    exact (ex5_fderiv_dir_hasDerivAt hu p0 eY eY).deriv
  have h2v_tt : deriv (fun τ ↦ deriv (fun s ↦ v x y s) τ) t =
      (fderiv ℝ (fderiv ℝ gv) p0 eT) eT := by
    have heq : (fun τ ↦ deriv (fun s ↦ v x y s) τ) =
        fun τ ↦ fderiv ℝ gv ((x, y), τ) eT := funext fun τ ↦ (ex5_partial_coords hv x y τ).2.2
    have hdc := deriv_comp_const_add (fun τ ↦ fderiv ℝ gv ((x, y), τ) eT) t 0
    rw [add_zero] at hdc
    have hfun : (fun r : ℝ ↦ fderiv ℝ gv (((x, y), t) + r • eT) eT) =
        fun r ↦ fderiv ℝ gv ((x, y), t + r) eT := by ext r; simp [eT]
    rw [heq, ← hdc, ← hfun]
    exact (ex5_fderiv_dir_hasDerivAt hv p0 eT eT).deriv
  have h2v_xx : deriv (fun s ↦ deriv (fun r ↦ v r y t) s) x =
      (fderiv ℝ (fderiv ℝ gv) p0 eX) eX := by
    have heq : (fun s ↦ deriv (fun r ↦ v r y t) s) =
        fun s ↦ fderiv ℝ gv ((s, y), t) eX := funext fun s ↦ (ex5_partial_coords hv s y t).1
    have hdc := deriv_comp_const_add (fun s ↦ fderiv ℝ gv ((s, y), t) eX) x 0
    rw [add_zero] at hdc
    have hfun : (fun r : ℝ ↦ fderiv ℝ gv (((x, y), t) + r • eX) eX) =
        fun r ↦ fderiv ℝ gv ((x + r, y), t) eX := by ext r; simp [eX]
    rw [heq, ← hdc, ← hfun]
    exact (ex5_fderiv_dir_hasDerivAt hv p0 eX eX).deriv
  have h2v_yy : deriv (fun s ↦ deriv (fun r ↦ v x r t) s) y =
      (fderiv ℝ (fderiv ℝ gv) p0 eY) eY := by
    have heq : (fun s ↦ deriv (fun r ↦ v x r t) s) =
        fun s ↦ fderiv ℝ gv ((x, s), t) eY := funext fun s ↦ (ex5_partial_coords hv x s t).2.1
    have hdc := deriv_comp_const_add (fun s ↦ fderiv ℝ gv ((x, s), t) eY) y 0
    rw [add_zero] at hdc
    have hfun : (fun r : ℝ ↦ fderiv ℝ gv (((x, y), t) + r • eY) eY) =
        fun r ↦ fderiv ℝ gv ((x, y + r), t) eY := by ext r; simp [eY]
    rw [heq, ← hdc, ← hfun]
    exact (ex5_fderiv_dir_hasDerivAt hv p0 eY eY).deriv
  have hu_t_deriv : ∀ d : (ℝ × ℝ) × ℝ,
      (fderiv ℝ (fderiv ℝ gu) p0 d) eT =
        (fderiv ℝ (fderiv ℝ gu) p0 d) eX + (fderiv ℝ (fderiv ℝ gv) p0 d) eY := fun d ↦ by
    have h2 := ((ex5_fderiv_dir_hasDerivAt hu p0 d eX).add
      (ex5_fderiv_dir_hasDerivAt hv p0 d eY)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun r ↦ (hsys_fd (p0 + r • d)).1)
    exact (ex5_fderiv_dir_hasDerivAt hu p0 d eT).unique h2
  have hv_t_deriv : ∀ d : (ℝ × ℝ) × ℝ,
      (fderiv ℝ (fderiv ℝ gv) p0 d) eT =
        -((fderiv ℝ (fderiv ℝ gv) p0 d) eX) + (fderiv ℝ (fderiv ℝ gu) p0 d) eY := fun d ↦ by
    have h2 := ((ex5_fderiv_dir_hasDerivAt hv p0 d eX).neg.add
      (ex5_fderiv_dir_hasDerivAt hu p0 d eY)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun r ↦ (hsys_fd (p0 + r • d)).2)
    exact (ex5_fderiv_dir_hasDerivAt hv p0 d eT).unique h2
  rw [h2u_tt, h2u_xx, h2u_yy, h2v_tt, h2v_xx, h2v_yy]
  constructor
  · rw [hu_t_deriv eT, hsymm_u eT eX, hsymm_v eT eY, hu_t_deriv eX, hv_t_deriv eY,
      hsymm_v eY eX]
    ring
  · rw [hv_t_deriv eT, hsymm_v eT eX, hsymm_u eT eY, hv_t_deriv eX, hu_t_deriv eY,
      hsymm_u eY eX]
    ring

private lemma ex5_combo_derivs (c₁ c₂ x y t : ℝ) :
    let w : ℝ → ℝ → ℝ → ℝ := fun x' y' t' ↦
      c₁ * Real.sin (x' + y' + Real.sqrt 2 * t') +
        c₂ * Real.cos (x' + y' - Real.sqrt 2 * t')
    HasDerivAt (fun τ ↦ w x y τ)
        (c₁ * Real.sqrt 2 * Real.cos (x + y + Real.sqrt 2 * t) +
          c₂ * Real.sqrt 2 * Real.sin (x + y - Real.sqrt 2 * t)) t ∧
      HasDerivAt (fun s ↦ w s y t)
        (c₁ * Real.cos (x + y + Real.sqrt 2 * t) -
          c₂ * Real.sin (x + y - Real.sqrt 2 * t)) x ∧
      HasDerivAt (fun s ↦ w x s t)
        (c₁ * Real.cos (x + y + Real.sqrt 2 * t) -
          c₂ * Real.sin (x + y - Real.sqrt 2 * t)) y := by
  intro w
  refine ⟨?_, ?_, ?_⟩
  · have h1 : HasDerivAt (fun τ ↦ Real.sin (x + y + Real.sqrt 2 * τ))
        (Real.sqrt 2 * Real.cos (x + y + Real.sqrt 2 * t)) t := by
      have hf : (fun τ ↦ Real.sin (Real.sqrt 2 * τ + (x + y))) =
          fun τ ↦ Real.sin (x + y + Real.sqrt 2 * τ) := funext fun _ ↦ congrArg Real.sin (by ring)
      refine ((hasDerivAt_sin_linear (Real.sqrt 2) (x + y) t).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun τ ↦ congrFun hf.symm τ)).congr_deriv ?_; ring_nf
    have h2 : HasDerivAt (fun τ ↦ Real.cos (x + y - Real.sqrt 2 * τ))
        (Real.sqrt 2 * Real.sin (x + y - Real.sqrt 2 * t)) t := by
      have hf : (fun τ ↦ Real.cos (-Real.sqrt 2 * τ + (x + y))) =
          fun τ ↦ Real.cos (x + y - Real.sqrt 2 * τ) := funext fun _ ↦ congrArg Real.cos (by ring)
      refine ((hasDerivAt_cos_linear (-Real.sqrt 2) (x + y) t).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun τ ↦ congrFun hf.symm τ)).congr_deriv ?_; ring_nf
    refine ((h1.const_mul c₁).add (h2.const_mul c₂)).congr_deriv ?_; ring
  · have h1 : HasDerivAt (fun s ↦ Real.sin (s + y + Real.sqrt 2 * t))
        (Real.cos (x + y + Real.sqrt 2 * t)) x := by
      have hf : (fun s ↦ Real.sin (1 * s + (y + Real.sqrt 2 * t))) =
          fun s ↦ Real.sin (s + y + Real.sqrt 2 * t) := funext fun _ ↦ congrArg Real.sin (by ring)
      refine ((hasDerivAt_sin_linear 1 (y + Real.sqrt 2 * t) x).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ congrFun hf.symm s)).congr_deriv ?_; ring_nf
    have h2 : HasDerivAt (fun s ↦ Real.cos (s + y - Real.sqrt 2 * t))
        (-Real.sin (x + y - Real.sqrt 2 * t)) x := by
      have hf : (fun s ↦ Real.cos (1 * s + (y - Real.sqrt 2 * t))) =
          fun s ↦ Real.cos (s + y - Real.sqrt 2 * t) := funext fun _ ↦ congrArg Real.cos (by ring)
      refine ((hasDerivAt_cos_linear 1 (y - Real.sqrt 2 * t) x).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ congrFun hf.symm s)).congr_deriv ?_; ring_nf
    refine ((h1.const_mul c₁).add (h2.const_mul c₂)).congr_deriv ?_; ring
  · have h1 : HasDerivAt (fun s ↦ Real.sin (x + s + Real.sqrt 2 * t))
        (Real.cos (x + y + Real.sqrt 2 * t)) y := by
      have hf : (fun s ↦ Real.sin (1 * s + (x + Real.sqrt 2 * t))) =
          fun s ↦ Real.sin (x + s + Real.sqrt 2 * t) := funext fun _ ↦ congrArg Real.sin (by ring)
      refine ((hasDerivAt_sin_linear 1 (x + Real.sqrt 2 * t) y).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ congrFun hf.symm s)).congr_deriv ?_; ring_nf
    have h2 : HasDerivAt (fun s ↦ Real.cos (x + s - Real.sqrt 2 * t))
        (-Real.sin (x + y - Real.sqrt 2 * t)) y := by
      have hf : (fun s ↦ Real.cos (1 * s + (x - Real.sqrt 2 * t))) =
          fun s ↦ Real.cos (x + s - Real.sqrt 2 * t) := funext fun _ ↦ congrArg Real.cos (by ring)
      refine ((hasDerivAt_cos_linear 1 (x - Real.sqrt 2 * t) y).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ congrFun hf.symm s)).congr_deriv ?_; ring_nf
    refine ((h1.const_mul c₁).add (h2.const_mul c₂)).congr_deriv ?_; ring

/-- **Example 5 exact solution (`numerical.tex:751–762`, `\eqref{eqn:2d_wave_exactsolution}`)**:
verifies the temporal $\sqrt{2}\pi$-periodicity and first-order PDE system `\eqref{eqn:2d_wave}`.
-/
theorem ex5_exact_satisfies_system :
    let u : ℝ → ℝ → ℝ → ℝ := fun x y t ↦
      (1 / (2 * Real.sqrt 2)) * Real.sin (x + y + Real.sqrt 2 * t) +
        (-(1 / (2 * Real.sqrt 2))) * Real.cos (x + y - Real.sqrt 2 * t)
    let v : ℝ → ℝ → ℝ → ℝ := fun x y t ↦
      ((Real.sqrt 2 - 1) / (2 * Real.sqrt 2)) * Real.sin (x + y + Real.sqrt 2 * t) +
        ((Real.sqrt 2 + 1) / (2 * Real.sqrt 2)) * Real.cos (x + y - Real.sqrt 2 * t)
    (∀ x y : ℝ, Function.Periodic (fun τ ↦ u x y τ) (Real.sqrt 2 * Real.pi)) ∧
      (∀ x y t : ℝ,
        deriv (fun τ ↦ u x y τ) t - deriv (fun s ↦ u s y t) x -
          deriv (fun s ↦ v x s t) y = 0 ∧
        deriv (fun τ ↦ v x y τ) t + deriv (fun s ↦ v s y t) x -
          deriv (fun s ↦ u x s t) y = 0) := by
  intro u v
  constructor
  · intro x y τ
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hmul : Real.sqrt 2 * (τ + Real.sqrt 2 * Real.pi) = Real.sqrt 2 * τ + 2 * Real.pi := by
      calc Real.sqrt 2 * (τ + Real.sqrt 2 * Real.pi)
          = Real.sqrt 2 * τ + (Real.sqrt 2 * Real.sqrt 2) * Real.pi := by ring
        _ = Real.sqrt 2 * τ + 2 * Real.pi := by rw [hsq]
    dsimp only [u]
    have hadd : x + y + Real.sqrt 2 * (τ + Real.sqrt 2 * Real.pi) =
        x + y + Real.sqrt 2 * τ + 2 * Real.pi := by linarith
    have hsub : x + y - Real.sqrt 2 * (τ + Real.sqrt 2 * Real.pi) =
        (x + y - Real.sqrt 2 * τ) - 2 * Real.pi := by linarith
    rw [hadd, hsub, Real.sin_add_two_pi, Real.cos_sub_two_pi]
  · intro x y t
    obtain ⟨hdt_u, hdx_u, hdy_u⟩ :=
      ex5_combo_derivs (1 / (2 * Real.sqrt 2)) (-(1 / (2 * Real.sqrt 2))) x y t
    obtain ⟨hdt_v, hdx_v, hdy_v⟩ :=
      ex5_combo_derivs ((Real.sqrt 2 - 1) / (2 * Real.sqrt 2))
        ((Real.sqrt 2 + 1) / (2 * Real.sqrt 2)) x y t
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs2 : Real.sqrt 2 ≠ 0 := by positivity
    rw [hdt_u.deriv, hdx_u.deriv, hdy_v.deriv, hdt_v.deriv, hdx_v.deriv, hdy_u.deriv]
    constructor
    · field_simp [hs2]; ring_nf
    · field_simp [hs2]; ring_nf; rw [hsq]; ring

/-- **Example 6 (`numerical.tex:836–923`, `\eqref{eqn:2d_wavevariable}`)**: coefficient
functions $a(x,y) = 1 + 0.5\sin(x+y)$ and $b(x,y) = \sqrt{4 - a(x,y)^2}$ satisfy
$a^2 + b^2 = 4$, $4 - a^2 \ge 7/4 > 0$, and non-commuting $3\times 3$ flux matrices $A, B$. -/
theorem ex6_coeff_properties :
    let a : ℝ → ℝ → ℝ := fun x y ↦ 1 + 0.5 * Real.sin (x + y)
    let b : ℝ → ℝ → ℝ := fun x y ↦ Real.sqrt (4 - (a x y) ^ 2)
    (∀ x y : ℝ, 7 / 4 ≤ 4 - (a x y) ^ 2) ∧
      (∀ x y : ℝ, (a x y) ^ 2 + (b x y) ^ 2 = 4) ∧
      (∀ x y t : ℝ,
        waveMatrix2DX (fun x' y' _ ↦ (a x' y') ^ 2) x y t *
            waveMatrix2DY (fun x' y' _ ↦ (b x' y') ^ 2) x y t ≠
          waveMatrix2DY (fun x' y' _ ↦ (b x' y') ^ 2) x y t *
            waveMatrix2DX (fun x' y' _ ↦ (a x' y') ^ 2) x y t) := by
  intro a b
  have hbd : ∀ x y : ℝ, 7 / 4 ≤ 4 - (a x y) ^ 2 := fun x y ↦ by
    have h1 := Real.neg_one_le_sin (x + y)
    have h2 := Real.sin_le_one (x + y)
    dsimp only [a]; nlinarith
  refine ⟨hbd, fun x y ↦ ?_, fun x y t h ↦ ?_⟩
  · have hpos : 0 ≤ 4 - (a x y) ^ 2 := by linarith [hbd x y]
    dsimp only [b]; rw [Real.sq_sqrt hpos]; ring
  · have h12 := congrFun (congrFun h 1) 2
    change ((!![0, -((a x y) ^ 2), 0; -1, 0, 0; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℝ) *
        !![0, 0, -((b x y) ^ 2); 0, 0, 0; -1, 0, 0]) 1 2 =
      ((!![0, 0, -((b x y) ^ 2); 0, 0, 0; -1, 0, 0] : Matrix (Fin 3) (Fin 3) ℝ) *
        !![0, -((a x y) ^ 2), 0; -1, 0, 0; 0, 0, 0]) 1 2 at h12
    simp [Matrix.mul_apply, Fin.sum_univ_three] at h12
    have hb_sq : b x y ^ 2 = 4 - a x y ^ 2 := Real.sq_sqrt (by linarith [hbd x y])
    have hb_pos : 0 < b x y := Real.sqrt_pos.mpr (by linarith [hbd x y])
    nlinarith [hbd x y, h12, hb_sq, hb_pos]

/-- **Example 6 exact solution (`numerical.tex:912–923`,
`\eqref{eqn:2d_wave_exactsolutionvariable}`)**: verifies that
$U(x,y,t) = (2\cos(x+y+2t), \cos(x+y+2t), \cos(x+y+2t))^T$ satisfies `IsWaveSystem2D` for
`\eqref{eqn:2d_wavevariable}`. -/
theorem ex6_exact_satisfies_system :
    let aSq : ℝ → ℝ → ℝ → ℝ := fun x y _ ↦ (1 + 0.5 * Real.sin (x + y)) ^ 2
    let bSq : ℝ → ℝ → ℝ → ℝ := fun x y _ ↦ 4 - (1 + 0.5 * Real.sin (x + y)) ^ 2
    let U : ℝ → ℝ → ℝ → Fin 3 → ℝ := fun x y t ↦
      ![2 * Real.cos (x + y + 2 * t), Real.cos (x + y + 2 * t), Real.cos (x + y + 2 * t)]
    IsWaveSystem2D (waveMatrix2DX aSq) (waveMatrix2DY bSq) U := by
  intro aSq bSq U x y t i
  have hdt_c : HasDerivAt (fun τ ↦ Real.cos (x + y + 2 * τ))
      (-2 * Real.sin (x + y + 2 * t)) t := by
    have hf : (fun τ ↦ Real.cos (2 * τ + (x + y))) =
        fun τ ↦ Real.cos (x + y + 2 * τ) := funext fun _ ↦ congrArg Real.cos (by ring)
    refine ((hasDerivAt_cos_linear 2 (x + y) t).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun τ ↦ congrFun hf.symm τ)).congr_deriv ?_; ring_nf
  have hdx_c : HasDerivAt (fun s ↦ Real.cos (s + y + 2 * t))
      (-Real.sin (x + y + 2 * t)) x := by
    have hf : (fun s ↦ Real.cos (1 * s + (y + 2 * t))) =
        fun s ↦ Real.cos (s + y + 2 * t) := funext fun _ ↦ congrArg Real.cos (by ring)
    refine ((hasDerivAt_cos_linear 1 (y + 2 * t) x).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ congrFun hf.symm s)).congr_deriv ?_; ring_nf
  have hdy_c : HasDerivAt (fun s ↦ Real.cos (x + s + 2 * t))
      (-Real.sin (x + y + 2 * t)) y := by
    have hf : (fun s ↦ Real.cos (1 * s + (x + 2 * t))) =
        fun s ↦ Real.cos (x + s + 2 * t) := funext fun _ ↦ congrArg Real.cos (by ring)
    refine ((hasDerivAt_cos_linear 1 (x + 2 * t) y).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ congrFun hf.symm s)).congr_deriv ?_; ring_nf
  have hdx_a : HasDerivAt (fun s ↦ aSq s y t)
      (2 * (1 + 0.5 * Real.sin (x + y)) * (0.5 * Real.cos (x + y))) x := by
    have hf : (fun s ↦ Real.sin (1 * s + y)) = fun s ↦ Real.sin (s + y) :=
      funext fun _ ↦ congrArg Real.sin (by ring)
    have hs : HasDerivAt (fun s ↦ Real.sin (s + y)) (Real.cos (x + y)) x := by
      refine ((hasDerivAt_sin_linear 1 y x).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ congrFun hf.symm s)).congr_deriv ?_; ring_nf
    refine (((hs.const_mul (0.5 : ℝ)).const_add 1).pow 2).congr_deriv ?_; ring
  have hdy_b : HasDerivAt (fun s ↦ bSq x s t)
      (-(2 * (1 + 0.5 * Real.sin (x + y)) * (0.5 * Real.cos (x + y)))) y := by
    have hf : (fun s ↦ Real.sin (1 * s + x)) = fun s ↦ Real.sin (x + s) :=
      funext fun _ ↦ congrArg Real.sin (by ring)
    have hs : HasDerivAt (fun s ↦ Real.sin (x + s)) (Real.cos (x + y)) y := by
      refine ((hasDerivAt_sin_linear 1 x y).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ congrFun hf.symm s)).congr_deriv ?_; ring_nf
    refine ((((hs.const_mul (0.5 : ℝ)).const_add 1).pow 2).const_sub 4).congr_deriv ?_; ring
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  rcases hi with rfl | rfl | rfl
  · have hdt : HasDerivAt (fun τ ↦ U x y τ 0) (-4 * Real.sin (x + y + 2 * t)) t :=
      (hdt_c.const_mul 2).congr_deriv (by ring)
    have hdx_mul : (fun s ↦ (waveMatrix2DX aSq s y t).mulVec (U s y t) 0) =
        fun s ↦ -(aSq s y t * Real.cos (s + y + 2 * t)) := by
      ext s
      change (!![0, -(aSq s y t), 0; -1, 0, 0; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℝ).mulVec
          (U s y t) 0 = _
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, U]
    have hdy_mul : (fun s ↦ (waveMatrix2DY bSq x s t).mulVec (U x s t) 0) =
        fun s ↦ -(bSq x s t * Real.cos (x + s + 2 * t)) := by
      ext s
      change (!![0, 0, -(bSq x s t); 0, 0, 0; -1, 0, 0] : Matrix (Fin 3) (Fin 3) ℝ).mulVec
          (U x s t) 0 = _
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, U]
    have hdx_d : deriv (fun s ↦ aSq s y t * Real.cos (s + y + 2 * t)) x = _ :=
      (hdx_a.mul hdx_c).deriv
    have hdy_d : deriv (fun s ↦ bSq x s t * Real.cos (x + s + 2 * t)) y = _ :=
      (hdy_b.mul hdy_c).deriv
    rw [hdt.deriv, hdx_mul, hdy_mul, deriv.fun_neg, deriv.fun_neg, hdx_d, hdy_d]
    dsimp only [aSq, bSq]
    ring
  · have hdt : HasDerivAt (fun τ ↦ U x y τ 1) (-2 * Real.sin (x + y + 2 * t)) t := hdt_c
    have hdx_mul : (fun s ↦ (waveMatrix2DX aSq s y t).mulVec (U s y t) 1) =
        fun s ↦ -(2 * Real.cos (s + y + 2 * t)) := by
      ext s
      change (!![0, -(aSq s y t), 0; -1, 0, 0; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℝ).mulVec
          (U s y t) 1 = _
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, U]
    have hdy_mul : (fun s ↦ (waveMatrix2DY bSq x s t).mulVec (U x s t) 1) = fun _ ↦ 0 := by
      ext s
      change (!![0, 0, -(bSq x s t); 0, 0, 0; -1, 0, 0] : Matrix (Fin 3) (Fin 3) ℝ).mulVec
          (U x s t) 1 = _
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hdx_d : deriv (fun s ↦ 2 * Real.cos (s + y + 2 * t)) x = _ :=
      (hdx_c.const_mul 2).deriv
    rw [hdt.deriv, hdx_mul, hdy_mul, deriv.fun_neg, deriv_const, hdx_d]
    ring
  · have hdt : HasDerivAt (fun τ ↦ U x y τ 2) (-2 * Real.sin (x + y + 2 * t)) t := hdt_c
    have hdx_mul : (fun s ↦ (waveMatrix2DX aSq s y t).mulVec (U s y t) 2) = fun _ ↦ 0 := by
      ext s
      change (!![0, -(aSq s y t), 0; -1, 0, 0; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℝ).mulVec
          (U s y t) 2 = _
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hdy_mul : (fun s ↦ (waveMatrix2DY bSq x s t).mulVec (U x s t) 2) =
        fun s ↦ -(2 * Real.cos (x + s + 2 * t)) := by
      ext s
      change (!![0, 0, -(bSq x s t); 0, 0, 0; -1, 0, 0] : Matrix (Fin 3) (Fin 3) ℝ).mulVec
          (U x s t) 2 = _
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, U]
    have hdy_d : deriv (fun s ↦ 2 * Real.cos (x + s + 2 * t)) y = _ :=
      (hdy_c.const_mul 2).deriv
    rw [hdt.deriv, hdx_mul, hdy_mul, deriv_const, deriv.fun_neg, hdy_d]
    ring

end NumericalExamples

end Papers.arxiv_2207_13736
