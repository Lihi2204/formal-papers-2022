/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihail Nedjalkov, Mauro Ballicchia, Robert
   Kosik, Josef Weinbub, "Gauge-Invariant Semi-Discrete Wigner Theory", arXiv:2208.09208 (v3),
   https://arxiv.org/abs/2208.09208, DOI: https://doi.org/10.1103/PhysRevA.106.052213. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_09208.VolterraScattering

import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# Bounded-Domain Clamped Linear Lorentz Force and Volterra Non-Vacuity Witness

This module builds on `VolterraScattering` to connect Eq. (27) of
*Gauge-Invariant Semi-Discrete Wigner Theory* (`arXiv:2208.09208v3`, Phys. Rev. A 106, 052213
(2022)) directly to the planar linear Lorentz force `linearLorentzForce2D` on any bounded
computational domain `Ω` and finite momentum mesh (`main.tex:255-278, 1143-1146`):
* `eq_freeVolterraNeumannSolution_of_isFreeVolterraSolutionOn`: identifies any bounded continuous
  solution of `IsFreeVolterraSolutionOn` with the Neumann series `freeVolterraNeumannSolution`.
* `clampReal` and `clampedLinearLorentzForce2D`: continuous bounded-box cutoff of
  `linearLorentzForce2D` agreeing identically with `linearLorentzForce2D` on
  `[-R_P, R_P]² × [-R_x, R_x]²`.
* `isFreeVolterraSolutionOn_clampedLinearLorentz`,
  `eq_of_isFreeVolterraSolutionOn_clampedLinearLorentz`, and
  `im_eq_zero_of_isComplexFreeVolterraSolutionOn_clampedLinearLorentz`: global existence,
  uniqueness, and real-valuedness on `[0, T]` under `clampedLinearLorentzForce2D`.
* `not_bounded_linearLorentzForce2D`: proves untruncated `linearLorentzForce2D` is globally
  unbounded whenever `e ≠ 0` and any field component `(Ex, Ey, B₀, B₁)` is nonzero.
* `exists_nontrivial_freeVolterraSolution_witness`: non-vacuous non-constant solution witness for
  `IsFreeVolterraSolutionOn` with non-degenerate scales (`B₁, ℏ, e, m, ΔP, Δx, L, R_P, R_x`),
  positive damping `γ > 0`, bounded continuous profile `f₀(0, x) = x₀ / (1 + x₀²)`, and nonzero
  `B₁` semi-local finite-difference action on `u 0`.
* `isComplexFreeVolterraSolutionOn_ofReal` and
  `exists_nontrivial_complexFreeVolterraSolution_witness`: lifting real Volterra solutions to
  `IsComplexFreeVolterraSolutionOn` and non-vacuous non-constant complex solution witness.

## Main declarations

* `Papers.arxiv_2208_09208.eq_freeVolterraNeumannSolution_of_isFreeVolterraSolutionOn`,
* `Papers.arxiv_2208_09208.clampReal`, `Papers.arxiv_2208_09208.clampReal_def`,
* `Papers.arxiv_2208_09208.continuous_clampReal`, `Papers.arxiv_2208_09208.abs_clampReal_le`,
* `Papers.arxiv_2208_09208.clampReal_eq_self_of_abs_le`,
* `Papers.arxiv_2208_09208.clampedLinearLorentzForce2D`,
* `Papers.arxiv_2208_09208.clampedLinearLorentzForce2D_def`,
* `Papers.arxiv_2208_09208.clampedLinearLorentzForce2D_eq_linearLorentzForce2D`,
* `Papers.arxiv_2208_09208.continuous_clampedLinearLorentzForce2D`,
* `Papers.arxiv_2208_09208.abs_clampedLinearLorentzForce2D_le`,
* `Papers.arxiv_2208_09208.isFreeVolterraSolutionOn_clampedLinearLorentz`,
* `Papers.arxiv_2208_09208.eq_of_isFreeVolterraSolutionOn_clampedLinearLorentz`,
* `Papers.arxiv_2208_09208.im_eq_zero_of_isComplexFreeVolterraSolutionOn_clampedLinearLorentz`,
* `Papers.arxiv_2208_09208.not_bounded_linearLorentzForce2D`,
* `Papers.arxiv_2208_09208.exists_nontrivial_freeVolterraSolution_witness`,
* `Papers.arxiv_2208_09208.isComplexFreeVolterraSolutionOn_ofReal`,
* `Papers.arxiv_2208_09208.exists_nontrivial_complexFreeVolterraSolution_witness`.

## Source correspondence

In `main.tex` (`arXiv:2208.09208v3`):
* Section I–II.A (`main.tex:255-278`) and Appendix B (`main.tex:1143-1146`): bounded
  computational domain `Ω` and finite discrete momentum mesh.
* Section III.C.2 (`main.tex:1032-1044`): Neumann series solvability and uniqueness for
  Eq. (27).
-/

public noncomputable section

open MeasureTheory Real Set Filter Topology
open scoped BigOperators Nat Interval

namespace Papers.arxiv_2208_09208

section ClampedLorentzVolterra

private lemma abs_dampingFactor_Icc_zero {γ : ℝ → ℝ} {T M_γ : ℝ} (hT : 0 ≤ T)
    (hMγ : ∀ τ ∈ Icc (0 : ℝ) T, |γ τ| ≤ M_γ) {t' t : ℝ} (ht' : 0 ≤ t') (ht't : t' ≤ t)
    (ht : t ≤ T) :
    dampingFactor γ t' t ≤ Real.exp (M_γ * T) := by
  rw [dampingFactor_def]
  refine Real.exp_le_exp.mpr ?_
  have h1 : |∫ τ in t'..t, γ τ| ≤ M_γ * |t - t'| := by
    have hbd : ∀ τ ∈ Ι t' t, ‖γ τ‖ ≤ M_γ := fun τ hτ ↦ by
      have hτ' : τ ∈ uIcc t' t := uIoc_subset_uIcc hτ
      rw [uIcc_of_le ht't] at hτ'
      exact hMγ τ ⟨ht'.trans hτ'.1, hτ'.2.trans ht⟩
    simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const hbd
  calc -(∫ τ in t'..t, γ τ) ≤ |∫ τ in t'..t, γ τ| := neg_le_abs _
    _ ≤ M_γ * |t - t'| := h1
    _ = M_γ * (t - t') := by rw [abs_of_nonneg (sub_nonneg.mpr ht't)]
    _ ≤ M_γ * T := by
      have hMγ0 : 0 ≤ M_γ := (abs_nonneg _).trans (hMγ 0 ⟨le_rfl, hT⟩)
      gcongr; linarith

/-- Any bounded continuous solution `u` of `IsFreeVolterraSolutionOn` with bounded continuous
initial data `f₀` coincides everywhere on `[0, T]` with the Neumann series
`freeVolterraNeumannSolution`. -/
theorem eq_freeVolterraNeumannSolution_of_isFreeVolterraSolutionOn (B₁ ℏ e m : ℝ) (L ΔP Δx : Vec2)
    (F : Mode2 → Vec2 → Vec2) {γ : ℝ → ℝ} (hγ : Continuous γ) (hF : ∀ M, Continuous (F M))
    {M_F C₀ Cu T : ℝ} (hT : 0 < T) (hMF : ∀ M x i, |F M x i| ≤ M_F)
    {f₀ : Mode2 → Vec2 → ℝ} (hf₀_cont : ∀ M, Continuous (f₀ M))
    (hf₀_bd : ∀ M x, |f₀ M x| ≤ C₀) {u : ℝ → Mode2 → Vec2 → ℝ}
    (hu_cont : ∀ M, ContinuousOn (fun p : Vec2 × ℝ ↦ u p.2 M p.1) (Set.univ ×ˢ Icc 0 T))
    (hu_bd : ∀ t ∈ Icc (0 : ℝ) T, ∀ M x, |u t M x| ≤ Cu)
    (hu : IsFreeVolterraSolutionOn B₁ ℏ e m L ΔP Δx F γ f₀ T u)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (M : Mode2) (x : Vec2) :
    u t M x =
      freeVolterraNeumannSolution B₁ ℏ e m L ΔP Δx F γ
        (freeVolterraZeroTerm γ f₀ m L ℏ) t M x := by
  let g := freeVolterraZeroTerm γ f₀ m L ℏ
  let v := freeVolterraNeumannSolution B₁ ℏ e m L ΔP Δx F γ g
  have hg_cont : ∀ N, Continuous (fun p : Vec2 × ℝ ↦ g p.2 N p.1) := fun N ↦ by
    have htraj : Continuous (fun p : Vec2 × ℝ ↦
        freeTrajectoryPos m (discreteMomentum2D ℏ L N) p.1 p.2 0) := by
      refine continuous_pi fun i ↦ ?_
      simp only [freeTrajectoryPos_apply]
      fun_prop
    have hdamp : Continuous (fun p : Vec2 × ℝ ↦ dampingFactor γ 0 p.2) := by
      have hint : Continuous (fun t' : ℝ ↦ ∫ τ in (0 : ℝ)..t', γ τ) :=
        intervalIntegral.continuous_primitive (fun a b ↦ hγ.intervalIntegrable a b) 0
      simp only [dampingFactor_def]
      exact Real.continuous_exp.comp (Continuous.neg (hint.comp continuous_snd))
    have heq : (fun p : Vec2 × ℝ ↦ g p.2 N p.1) =
        fun p ↦ dampingFactor γ 0 p.2 *
          f₀ N (freeTrajectoryPos m (discreteMomentum2D ℏ L N) p.1 p.2 0) :=
      funext fun p ↦ freeVolterraZeroTerm_def γ f₀ m L ℏ p.2 N p.1
    rw [heq]
    exact hdamp.mul ((hf₀_cont N).comp htraj)
  obtain ⟨M_γ, hMγ⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hγ.continuousOn (s := Icc (0 : ℝ) T))
  have hMγ0 : 0 ≤ M_γ := (norm_nonneg _).trans (hMγ 0 ⟨le_rfl, hT.le⟩)
  have hMF0 : 0 ≤ M_F := (abs_nonneg _).trans (hMF 0 0 0)
  have hC0 : 0 ≤ C₀ := (abs_nonneg _).trans (hf₀_bd 0 0)
  set C₀' : ℝ := Real.exp (M_γ * T) * C₀
  set K_op : ℝ := Real.exp (M_γ * T) * discreteSemiLocalOpBound B₁ ℏ e m ΔP Δx M_F M_γ
  have hKop0 : 0 ≤ K_op := by
    have hbd0 : 0 ≤ discreteSemiLocalOpBound B₁ ℏ e m ΔP Δx M_F M_γ := by
      rw [discreteSemiLocalOpBound_def]; positivity
    exact mul_nonneg (Real.exp_pos _).le hbd0
  have hg_bd : ∀ s ∈ Icc (0 : ℝ) T, ∀ N y, |g s N y| ≤ C₀' := fun s hs N y ↦ by
    dsimp only [g]
    rw [freeVolterraZeroTerm_def, abs_mul, abs_of_pos (dampingFactor_pos γ 0 s)]
    exact mul_le_mul (abs_dampingFactor_Icc_zero hT.le hMγ le_rfl hs.1 hs.2)
      (hf₀_bd N _) (abs_nonneg _) (Real.exp_pos _).le
  have hv_bd : ∀ s ∈ Icc (0 : ℝ) T, ∀ N y, |v s N y| ≤ C₀' * Real.exp (K_op * T) := by
    intro s hs N y
    have hsum_s := summable_freeVolterraNeumannTerm B₁ ℏ e m L ΔP Δx F hγ hF hMF hT.le
      (fun N' ↦ (hg_cont N').continuousOn) hg_bd hs N y
    have hmaj := (Real.summable_pow_div_factorial (K_op * T)).mul_left C₀'
    dsimp only [v]
    rw [freeVolterraNeumannSolution_def, ← Real.norm_eq_abs]
    calc ‖∑' n : ℕ, freeVolterraNeumannTerm B₁ ℏ e m L ΔP Δx F γ n g s N y‖
        ≤ ∑' n : ℕ, ‖freeVolterraNeumannTerm B₁ ℏ e m L ΔP Δx F γ n g s N y‖ :=
          norm_tsum_le_tsum_norm hsum_s.norm
      _ ≤ ∑' n : ℕ, C₀' * ((K_op * T) ^ n / (n ! : ℝ)) := by
          refine hsum_s.norm.tsum_le_tsum (fun n ↦ ?_) hmaj
          rw [Real.norm_eq_abs, ← mul_div_assoc]
          refine (abs_freeVolterraNeumannTerm_le B₁ ℏ e m L ΔP Δx F hγ hF hT.le hMF
            (fun τ hτ ↦ hMγ τ hτ) (fun N' ↦ (hg_cont N').continuousOn) hg_bd n hs N y).trans ?_
          have hKs : 0 ≤ K_op * s := mul_nonneg hKop0 hs.1
          gcongr; exact hs.2
      _ = C₀' * Real.exp (K_op * T) := by
          rw [tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have hv_cont : ∀ N, ContinuousOn (fun p : Vec2 × ℝ ↦ v p.2 N p.1) (Set.univ ×ˢ Icc 0 T) :=
    fun N ↦ (continuous_freeVolterraNeumannSolution B₁ ℏ e m L ΔP Δx F hγ hF hMF
      hf₀_cont hf₀_bd N).continuousOn
  have hv_sol : IsFreeVolterraSolutionOn B₁ ℏ e m L ΔP Δx F γ f₀ T v :=
    isFreeVolterraSolutionOn_freeVolterraNeumannSolution B₁ ℏ e m L ΔP Δx F hγ hF hMF
      hf₀_cont hf₀_bd hT
  exact eq_of_isFreeVolterraSolutionOn B₁ ℏ e m L ΔP Δx F hγ hF hT hMF f₀
    hu_cont hv_cont hu_bd hv_bd hu hv_sol ht M x

/-- Symmetric cutoff `t ↦ max (-R) (min R t)` projecting `ℝ` continuously onto `[-R, R]`. -/
def clampReal (R t : ℝ) : ℝ := max (-R) (min R t)

theorem clampReal_def (R t : ℝ) : clampReal R t = max (-R) (min R t) := by
  rw [clampReal]

theorem continuous_clampReal (R : ℝ) : Continuous (clampReal R) :=
  continuous_const.max (continuous_const.min continuous_id)

theorem abs_clampReal_le {R : ℝ} (hR : 0 ≤ R) (t : ℝ) : |clampReal R t| ≤ R := by
  rw [clampReal_def, abs_le]
  exact ⟨le_max_left _ _, max_le (neg_le_self hR) (min_le_left _ _)⟩

theorem clampReal_eq_self_of_abs_le {R t : ℝ} (ht : |t| ≤ R) : clampReal R t = t := by
  obtain ⟨ht_lo, ht_hi⟩ := abs_le.1 ht
  rw [clampReal_def, min_eq_right ht_hi, max_eq_right ht_lo]

/-- Bounded-domain / finite-momentum cutoff of `linearLorentzForce2D` agreeing identically with
`linearLorentzForce2D` on `[-R_P, R_P]² × [-R_x, R_x]²` (`main.tex:255-278, 1143-1146`). -/
def clampedLinearLorentzForce2D (e m Ex Ey B₀ B₁ ℏ : ℝ) (L : Vec2) (R_P R_x : ℝ)
    (M : Mode2) (x : Vec2) : Vec2 :=
  linearLorentzForce2D e m Ex Ey B₀ B₁
    (fun i ↦ clampReal R_P (discreteMomentum2D ℏ L M i))
    (fun i ↦ clampReal R_x (x i))

theorem clampedLinearLorentzForce2D_def (e m Ex Ey B₀ B₁ ℏ : ℝ) (L : Vec2) (R_P R_x : ℝ)
    (M : Mode2) (x : Vec2) :
    clampedLinearLorentzForce2D e m Ex Ey B₀ B₁ ℏ L R_P R_x M x =
      linearLorentzForce2D e m Ex Ey B₀ B₁
        (fun i ↦ clampReal R_P (discreteMomentum2D ℏ L M i))
        (fun i ↦ clampReal R_x (x i)) := by
  rw [clampedLinearLorentzForce2D]

theorem clampedLinearLorentzForce2D_eq_linearLorentzForce2D (e m Ex Ey B₀ B₁ ℏ : ℝ) (L : Vec2)
    {R_P R_x : ℝ} {M : Mode2} {x : Vec2}
    (hP : ∀ i, |discreteMomentum2D ℏ L M i| ≤ R_P) (hx : ∀ i, |x i| ≤ R_x) :
    clampedLinearLorentzForce2D e m Ex Ey B₀ B₁ ℏ L R_P R_x M x =
      linearLorentzForce2D e m Ex Ey B₀ B₁ (discreteMomentum2D ℏ L M) x := by
  have hPeq : (fun i ↦ clampReal R_P (discreteMomentum2D ℏ L M i)) = discreteMomentum2D ℏ L M :=
    funext fun i ↦ clampReal_eq_self_of_abs_le (hP i)
  have hxeq : (fun i ↦ clampReal R_x (x i)) = x :=
    funext fun i ↦ clampReal_eq_self_of_abs_le (hx i)
  rw [clampedLinearLorentzForce2D_def, hPeq, hxeq]

theorem continuous_clampedLinearLorentzForce2D (e m Ex Ey B₀ B₁ ℏ : ℝ) (L : Vec2)
    (R_P R_x : ℝ) (M : Mode2) :
    Continuous (clampedLinearLorentzForce2D e m Ex Ey B₀ B₁ ℏ L R_P R_x M) := by
  have heq : clampedLinearLorentzForce2D e m Ex Ey B₀ B₁ ℏ L R_P R_x M =
      fun x : Vec2 ↦ ![e * (Ex * clampReal R_x (x 0) +
          clampReal R_P (discreteMomentum2D ℏ L M 1) *
            linearMagneticScalar B₀ B₁ (clampReal R_x (x 1)) / m),
        e * (Ey * clampReal R_x (x 1) -
          clampReal R_P (discreteMomentum2D ℏ L M 0) *
            linearMagneticScalar B₀ B₁ (clampReal R_x (x 1)) / m)] := by
    ext x i
    rw [clampedLinearLorentzForce2D_def, linearLorentzForce2D_apply]
  rw [heq]
  refine continuous_pi fun i ↦ ?_
  fin_cases i
  · dsimp
    have h0 : Continuous (fun x : Vec2 ↦ clampReal R_x (x 0)) :=
      (continuous_clampReal R_x).comp (continuous_apply 0)
    have h1 : Continuous (fun x : Vec2 ↦ clampReal R_x (x 1)) :=
      (continuous_clampReal R_x).comp (continuous_apply 1)
    simp only [linearMagneticScalar_def]
    exact Continuous.mul continuous_const
      (Continuous.add (Continuous.mul continuous_const h0)
        (Continuous.div_const
          (Continuous.mul continuous_const
            (Continuous.add continuous_const (Continuous.mul continuous_const h1))) m))
  · dsimp
    have h1 : Continuous (fun x : Vec2 ↦ clampReal R_x (x 1)) :=
      (continuous_clampReal R_x).comp (continuous_apply 1)
    simp only [linearMagneticScalar_def]
    exact Continuous.mul continuous_const
      (Continuous.sub (Continuous.mul continuous_const h1)
        (Continuous.div_const
          (Continuous.mul continuous_const
            (Continuous.add continuous_const (Continuous.mul continuous_const h1))) m))

theorem abs_clampedLinearLorentzForce2D_le (e m Ex Ey B₀ B₁ ℏ : ℝ) (L : Vec2)
    {R_P R_x : ℝ} (hRP : 0 ≤ R_P) (hRx : 0 ≤ R_x) (M : Mode2) (x : Vec2) (i : Fin 2) :
    |clampedLinearLorentzForce2D e m Ex Ey B₀ B₁ ℏ L R_P R_x M x i| ≤
      |e| * ((|Ex| + |Ey|) * R_x + R_P * (|B₀| + |B₁| * R_x) / |m|) := by
  have hB : |linearMagneticScalar B₀ B₁ (clampReal R_x (x 1))| ≤ |B₀| + |B₁| * R_x := by
    rw [linearMagneticScalar_def]
    calc |B₀ + B₁ * clampReal R_x (x 1)|
        ≤ |B₀| + |B₁ * clampReal R_x (x 1)| := abs_add_le _ _
      _ = |B₀| + |B₁| * |clampReal R_x (x 1)| := by rw [abs_mul]
      _ ≤ |B₀| + |B₁| * R_x := by gcongr; exact abs_clampReal_le hRx _
  have hP0 := abs_clampReal_le hRP (discreteMomentum2D ℏ L M 0)
  have hP1 := abs_clampReal_le hRP (discreteMomentum2D ℏ L M 1)
  have hx0 := abs_clampReal_le hRx (x 0)
  have hx1 := abs_clampReal_le hRx (x 1)
  have hB0 : 0 ≤ |B₀| + |B₁| * R_x := by positivity
  rw [clampedLinearLorentzForce2D_def, linearLorentzForce2D_apply]
  fin_cases i <;> dsimp <;> rw [abs_mul] <;> refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  · calc |Ex * clampReal R_x (x 0) + clampReal R_P (discreteMomentum2D ℏ L M 1) *
            linearMagneticScalar B₀ B₁ (clampReal R_x (x 1)) / m|
        ≤ |Ex * clampReal R_x (x 0)| +
            |clampReal R_P (discreteMomentum2D ℏ L M 1) *
              linearMagneticScalar B₀ B₁ (clampReal R_x (x 1)) / m| := abs_add_le _ _
      _ = |Ex| * |clampReal R_x (x 0)| +
            |clampReal R_P (discreteMomentum2D ℏ L M 1)| *
              |linearMagneticScalar B₀ B₁ (clampReal R_x (x 1))| / |m| := by
            rw [abs_mul, abs_div, abs_mul]
      _ ≤ |Ex| * R_x + R_P * (|B₀| + |B₁| * R_x) / |m| := by gcongr
      _ ≤ (|Ex| + |Ey|) * R_x + R_P * (|B₀| + |B₁| * R_x) / |m| := by
            nlinarith [abs_nonneg Ey]
  · calc |Ey * clampReal R_x (x 1) - clampReal R_P (discreteMomentum2D ℏ L M 0) *
            linearMagneticScalar B₀ B₁ (clampReal R_x (x 1)) / m|
        ≤ |Ey * clampReal R_x (x 1)| +
            |clampReal R_P (discreteMomentum2D ℏ L M 0) *
              linearMagneticScalar B₀ B₁ (clampReal R_x (x 1)) / m| := abs_sub _ _
      _ = |Ey| * |clampReal R_x (x 1)| +
            |clampReal R_P (discreteMomentum2D ℏ L M 0)| *
              |linearMagneticScalar B₀ B₁ (clampReal R_x (x 1))| / |m| := by
            rw [abs_mul, abs_div, abs_mul]
      _ ≤ |Ey| * R_x + R_P * (|B₀| + |B₁| * R_x) / |m| := by gcongr
      _ ≤ (|Ex| + |Ey|) * R_x + R_P * (|B₀| + |B₁| * R_x) / |m| := by
            nlinarith [abs_nonneg Ex]

/-- Global existence of a Volterra Neumann solution for Eq. (27) under the bounded-domain
clamped linear Lorentz force `clampedLinearLorentzForce2D`. -/
theorem isFreeVolterraSolutionOn_clampedLinearLorentz (B₁ ℏ e m Ex Ey B₀ : ℝ) (L ΔP Δx : Vec2)
    {R_P R_x : ℝ} (hRP : 0 ≤ R_P) (hRx : 0 ≤ R_x) {γ : ℝ → ℝ} (hγ : Continuous γ)
    {C₀ : ℝ} {f₀ : Mode2 → Vec2 → ℝ} (hf₀_cont : ∀ M, Continuous (f₀ M))
    (hf₀_bd : ∀ M x, |f₀ M x| ≤ C₀) {T : ℝ} (hT : 0 < T) :
    let F := clampedLinearLorentzForce2D e m Ex Ey B₀ B₁ ℏ L R_P R_x
    IsFreeVolterraSolutionOn B₁ ℏ e m L ΔP Δx F γ f₀ T
      (freeVolterraNeumannSolution B₁ ℏ e m L ΔP Δx F γ (freeVolterraZeroTerm γ f₀ m L ℏ)) :=
  isFreeVolterraSolutionOn_freeVolterraNeumannSolution B₁ ℏ e m L ΔP Δx
    (clampedLinearLorentzForce2D e m Ex Ey B₀ B₁ ℏ L R_P R_x) hγ
    (continuous_clampedLinearLorentzForce2D e m Ex Ey B₀ B₁ ℏ L R_P R_x)
    (abs_clampedLinearLorentzForce2D_le e m Ex Ey B₀ B₁ ℏ L hRP hRx)
    hf₀_cont hf₀_bd hT

/-- Uniqueness among bounded continuous solutions for Eq. (27) under the bounded-domain
clamped linear Lorentz force `clampedLinearLorentzForce2D`. -/
theorem eq_of_isFreeVolterraSolutionOn_clampedLinearLorentz (B₁ ℏ e m Ex Ey B₀ : ℝ)
    (L ΔP Δx : Vec2) {R_P R_x : ℝ} (hRP : 0 ≤ R_P) (hRx : 0 ≤ R_x) {γ : ℝ → ℝ}
    (hγ : Continuous γ) {Cu Cv T : ℝ} (hT : 0 < T) (f₀ : Mode2 → Vec2 → ℝ)
    {u v : ℝ → Mode2 → Vec2 → ℝ}
    (hu_cont : ∀ M, ContinuousOn (fun p : Vec2 × ℝ ↦ u p.2 M p.1) (Set.univ ×ˢ Icc 0 T))
    (hv_cont : ∀ M, ContinuousOn (fun p : Vec2 × ℝ ↦ v p.2 M p.1) (Set.univ ×ˢ Icc 0 T))
    (hu_bd : ∀ t ∈ Icc (0 : ℝ) T, ∀ M x, |u t M x| ≤ Cu)
    (hv_bd : ∀ t ∈ Icc (0 : ℝ) T, ∀ M x, |v t M x| ≤ Cv)
    (hu : IsFreeVolterraSolutionOn B₁ ℏ e m L ΔP Δx
      (clampedLinearLorentzForce2D e m Ex Ey B₀ B₁ ℏ L R_P R_x) γ f₀ T u)
    (hv : IsFreeVolterraSolutionOn B₁ ℏ e m L ΔP Δx
      (clampedLinearLorentzForce2D e m Ex Ey B₀ B₁ ℏ L R_P R_x) γ f₀ T v)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (M : Mode2) (x : Vec2) :
    u t M x = v t M x :=
  eq_of_isFreeVolterraSolutionOn B₁ ℏ e m L ΔP Δx
    (clampedLinearLorentzForce2D e m Ex Ey B₀ B₁ ℏ L R_P R_x) hγ
    (continuous_clampedLinearLorentzForce2D e m Ex Ey B₀ B₁ ℏ L R_P R_x)
    hT (abs_clampedLinearLorentzForce2D_le e m Ex Ey B₀ B₁ ℏ L hRP hRx)
    f₀ hu_cont hv_cont hu_bd hv_bd hu hv ht M x

/-- Real-valuedness among bounded continuous complex solutions for Eq. (27) under the
bounded-domain clamped linear Lorentz force `clampedLinearLorentzForce2D`. -/
theorem im_eq_zero_of_isComplexFreeVolterraSolutionOn_clampedLinearLorentz
    (B₁ ℏ e m Ex Ey B₀ : ℝ) (L ΔP Δx : Vec2) {R_P R_x : ℝ} (hRP : 0 ≤ R_P) (hRx : 0 ≤ R_x)
    {γ : ℝ → ℝ} (hγ : Continuous γ) {C T : ℝ} (hT : 0 < T)
    {f₀ : Mode2 → Vec2 → ℂ} (hf₀_im : ∀ M x, (f₀ M x).im = 0)
    {u : ℝ → Mode2 → Vec2 → ℂ}
    (hu_cont : ∀ M, ContinuousOn (fun p : Vec2 × ℝ ↦ u p.2 M p.1) (Set.univ ×ˢ Icc 0 T))
    (hu_bd : ∀ t ∈ Icc (0 : ℝ) T, ∀ M x, ‖u t M x‖ ≤ C)
    (hu : IsComplexFreeVolterraSolutionOn B₁ ℏ e m L ΔP Δx
      (clampedLinearLorentzForce2D e m Ex Ey B₀ B₁ ℏ L R_P R_x) γ f₀ T u)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (M : Mode2) (x : Vec2) :
    (u t M x).im = 0 :=
  im_eq_zero_of_isComplexFreeVolterraSolutionOn B₁ ℏ e m L ΔP Δx
    (clampedLinearLorentzForce2D e m Ex Ey B₀ B₁ ℏ L R_P R_x) hγ
    (continuous_clampedLinearLorentzForce2D e m Ex Ey B₀ B₁ ℏ L R_P R_x) hT
    (abs_clampedLinearLorentzForce2D_le e m Ex Ey B₀ B₁ ℏ L hRP hRx)
    hf₀_im hu_cont hu_bd hu ht M x

/-- Untruncated `linearLorentzForce2D` is globally unbounded on `Mode2 × Vec2` whenever `e ≠ 0`
and any linear electromagnetic field parameter `(Ex, Ey, B₀, B₁)` is nonzero, explaining why the
global Neumann theory requires bounded-domain clamping (`clampedLinearLorentzForce2D`). -/
theorem not_bounded_linearLorentzForce2D {ℏ e m : ℝ} (hℏ : ℏ ≠ 0) (he : e ≠ 0) (hm : m ≠ 0)
    (Ex Ey B₀ B₁ : ℝ) {L : Vec2} (hL : ∀ i, 0 < L i)
    (hfield : Ex ≠ 0 ∨ Ey ≠ 0 ∨ B₀ ≠ 0 ∨ B₁ ≠ 0) :
    ¬ ∃ M_F : ℝ,
      ∀ M x i, |linearLorentzForce2D e m Ex Ey B₀ B₁ (discreteMomentum2D ℏ L M) x i| ≤ M_F := by
  rintro ⟨M_F, hMF⟩
  rcases hfield with hEx | hEy | hB₀ | hB₁
  · have hc : 0 < |e * Ex| := abs_pos.mpr (mul_ne_zero he hEx)
    have hlt := hMF 0 ![((|M_F| + 1) / |e * Ex|), 0] 0
    have heq :
        |linearLorentzForce2D e m Ex Ey B₀ B₁ (discreteMomentum2D ℏ L 0)
          ![(|M_F| + 1) / |e * Ex|, 0] 0| = |M_F| + 1 := by
      rw [linearLorentzForce2D_apply]
      have hP1 : discreteMomentum2D ℏ L 0 1 = 0 := by simp [discreteMomentum2D_def]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hP1, zero_mul, zero_div, add_zero]
      rw [← mul_assoc, abs_mul, abs_of_pos (div_pos (by positivity) hc), mul_div_cancel₀ _ hc.ne']
    linarith [le_abs_self M_F]
  · have hc : 0 < |e * Ey| := abs_pos.mpr (mul_ne_zero he hEy)
    have hlt := hMF 0 ![0, ((|M_F| + 1) / |e * Ey|)] 1
    have heq :
        |linearLorentzForce2D e m Ex Ey B₀ B₁ (discreteMomentum2D ℏ L 0)
          ![0, (|M_F| + 1) / |e * Ey|] 1| = |M_F| + 1 := by
      rw [linearLorentzForce2D_apply]
      have hP0 : discreteMomentum2D ℏ L 0 0 = 0 := by simp [discreteMomentum2D_def]
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, hP0, zero_mul, zero_div, sub_zero]
      rw [← mul_assoc, abs_mul, abs_of_pos (div_pos (by positivity) hc), mul_div_cancel₀ _ hc.ne']
    linarith [le_abs_self M_F]
  · have hΔP1 : discreteMomentumStep2D ℏ L 1 ≠ 0 := by
      rw [discreteMomentumStep2D_def]
      exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hℏ) (hL 1).ne'
    have hc : 0 < |e * discreteMomentumStep2D ℏ L 1 * B₀ / m| :=
      abs_pos.mpr (div_ne_zero (mul_ne_zero (mul_ne_zero he hΔP1) hB₀) hm)
    obtain ⟨k, hk⟩ := exists_nat_gt ((|M_F| + 1) / |e * discreteMomentumStep2D ℏ L 1 * B₀ / m|)
    have hlt := hMF ![0, (k : ℤ)] 0 0
    have heq :
        |linearLorentzForce2D e m Ex Ey B₀ B₁ (discreteMomentum2D ℏ L ![0, (k : ℤ)]) 0 0| =
          (k : ℝ) * |e * discreteMomentumStep2D ℏ L 1 * B₀ / m| := by
      rw [linearLorentzForce2D_apply, discreteMomentum2D_def, linearMagneticScalar_def]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply, mul_zero, zero_add,
        add_zero, Int.cast_natCast]
      rw [show e * ((k : ℝ) * discreteMomentumStep2D ℏ L 1 * B₀ / m) =
          (k : ℝ) * (e * discreteMomentumStep2D ℏ L 1 * B₀ / m) by ring,
        abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
    have hgt : |M_F| + 1 < (k : ℝ) * |e * discreteMomentumStep2D ℏ L 1 * B₀ / m| :=
      (div_lt_iff₀ hc).mp hk
    linarith [le_abs_self M_F]
  · have hΔP1 : discreteMomentumStep2D ℏ L 1 ≠ 0 := by
      rw [discreteMomentumStep2D_def]
      exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hℏ) (hL 1).ne'
    have hc : 0 < |e * discreteMomentumStep2D ℏ L 1 / m| :=
      abs_pos.mpr (div_ne_zero (mul_ne_zero he hΔP1) hm)
    set t : ℝ := ((|M_F| + 1) / |e * discreteMomentumStep2D ℏ L 1 / m| - B₀) / B₁
    have hlt := hMF ![0, 1] ![0, t] 0
    have hB : B₀ + B₁ * t = (|M_F| + 1) / |e * discreteMomentumStep2D ℏ L 1 / m| := by
      dsimp only [t]; field_simp [hB₁]; ring
    have heq :
        |linearLorentzForce2D e m Ex Ey B₀ B₁ (discreteMomentum2D ℏ L ![0, 1]) ![0, t] 0| =
          |M_F| + 1 := by
      rw [linearLorentzForce2D_apply, discreteMomentum2D_def, linearMagneticScalar_def]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_add, Int.cast_one,
        one_mul, hB]
      rw [show e * (discreteMomentumStep2D ℏ L 1 *
            ((|M_F| + 1) / |e * discreteMomentumStep2D ℏ L 1 / m|) / m) =
          (e * discreteMomentumStep2D ℏ L 1 / m) *
            ((|M_F| + 1) / |e * discreteMomentumStep2D ℏ L 1 / m|) by ring,
        abs_mul, abs_of_pos (div_pos (by positivity) hc), mul_div_cancel₀ _ hc.ne']
    linarith [le_abs_self M_F]

/-- Non-vacuity witness for `IsFreeVolterraSolutionOn` with non-degenerate parameters
(`B₁, ℏ, e, m, ΔP, Δx, L, R_P, R_x` nonzero/positive), positive damping `c > 0`, bounded continuous
non-constant initial data `f₀(M, x) = 1_{M = 0} x₀ / (1 + x₀²)`, and `clampedLinearLorentzForce2D`:
* `u` solves `IsFreeVolterraSolutionOn` on `[0, T]`,
* `u 0` is non-constant in both `x` and `M`,
* the `B₁` semi-local finite-difference operator acts nontrivially on `u 0`,
* `∫_0^T scatteringDensity γ t' T > 0`, and
* `clampedLinearLorentzForce2D` agrees identically with untruncated `linearLorentzForce2D` inside
  the non-degenerate box `[-R_P, R_P]² × [-R_x, R_x]²` (with `discreteMomentumStep2D ℏ L i ≠ 0` and
  explicit nonzero interior/boundary point `![R_x, 0]`). -/
theorem exists_nontrivial_freeVolterraSolution_witness {B₁ ℏ e m c T R_P R_x : ℝ}
    (hB₁ : B₁ ≠ 0) (hℏ : ℏ ≠ 0) (he : e ≠ 0) (hm : m ≠ 0) (hc : 0 < c) (hT : 0 < T)
    (hRP : 0 < R_P) (hRx : 0 < R_x) (Ex Ey B₀ : ℝ) {L ΔP Δx : Vec2}
    (hL : ∀ i, 0 < L i) (hΔP : ∀ i, ΔP i ≠ 0) (hΔx : ∀ i, Δx i ≠ 0) :
    let F := clampedLinearLorentzForce2D e m Ex Ey B₀ B₁ ℏ L R_P R_x
    let γ : ℝ → ℝ := fun _ ↦ c
    let f₀ : Mode2 → Vec2 → ℝ := fun M y ↦ if M = 0 then y 0 / (1 + (y 0) ^ 2) else 0
    let u := freeVolterraNeumannSolution B₁ ℏ e m L ΔP Δx F γ (freeVolterraZeroTerm γ f₀ m L ℏ)
    IsFreeVolterraSolutionOn B₁ ℏ e m L ΔP Δx F γ f₀ T u ∧
      u 0 0 0 ≠ u 0 0 ![1, 0] ∧
      u 0 0 ![1, 0] ≠ u 0 ![1, 0] ![1, 0] ∧
      discreteSemiLocalOp B₁ ℏ e m ΔP Δx F (γ 0) (u 0) ![0, 1] 0 ≠ 0 ∧
      (0 < ∫ t' in (0 : ℝ)..T, scatteringDensity γ t' T) ∧
      (∀ M x, (∀ i, |discreteMomentum2D ℏ L M i| ≤ R_P) → (∀ i, |x i| ≤ R_x) →
        F M x = linearLorentzForce2D e m Ex Ey B₀ B₁ (discreteMomentum2D ℏ L M) x) ∧
      (discreteMomentumStep2D ℏ L 0 ≠ 0 ∧ discreteMomentumStep2D ℏ L 1 ≠ 0) ∧
      F 0 ![R_x, 0] =
        linearLorentzForce2D e m Ex Ey B₀ B₁ (discreteMomentum2D ℏ L 0) ![R_x, 0] := by
  intro F γ f₀ u
  have hf₀_cont : ∀ M, Continuous (f₀ M) := fun M ↦ by
    dsimp only [f₀]
    by_cases hM : M = 0
    · simp only [hM, ↓reduceIte]
      exact (continuous_apply 0).div (continuous_const.add ((continuous_apply 0).pow 2))
        (fun y ↦ by positivity)
    · simp only [hM, ↓reduceIte]
      exact continuous_const
  have hf₀_bd : ∀ M y, |f₀ M y| ≤ (1 / 2 : ℝ) := fun M y ↦ by
    dsimp only [f₀]
    by_cases hM : M = 0
    · simp only [hM, ↓reduceIte, abs_div]
      have hden : 0 < 1 + (y 0) ^ 2 := by positivity
      rw [abs_of_pos hden, div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)]
      nlinarith [sq_nonneg (1 - |y 0|), sq_abs (y 0)]
    · simp only [hM, ↓reduceIte, abs_zero]
      norm_num
  have hsol : IsFreeVolterraSolutionOn B₁ ℏ e m L ΔP Δx F γ f₀ T u :=
    isFreeVolterraSolutionOn_clampedLinearLorentz B₁ ℏ e m Ex Ey B₀ L ΔP Δx hRP.le hRx.le
      continuous_const hf₀_cont hf₀_bd hT
  have hu0 : ∀ M x, u 0 M x = f₀ M x := fun M x ↦ by
    have h0 := (isFreeVolterraSolutionOn_iff B₁ ℏ e m L ΔP Δx F γ f₀ T u).1 hsol 0
      ⟨le_rfl, hT.le⟩ M x
    simpa using h0
  have hu0_fun : u 0 = f₀ := by ext M x; exact hu0 M x
  have h10_ne : (![1, 0] : Mode2) ≠ 0 := fun h ↦ by simpa using congrFun h 0
  have h01_ne : (![0, 1] : Mode2) ≠ 0 := fun h ↦ by simpa using congrFun h 1
  have hdiff_x : u 0 0 0 ≠ u 0 0 ![1, 0] := by
    rw [hu0, hu0]
    norm_num [f₀]
  have hdiff_M : u 0 0 ![1, 0] ≠ u 0 ![1, 0] ![1, 0] := by
    rw [hu0, hu0]
    simp [f₀, h10_ne]
  have hop_ne : discreteSemiLocalOp B₁ ℏ e m ΔP Δx F (γ 0) (u 0) ![0, 1] 0 ≠ 0 := by
    have hm02 : (![0, (1 : ℤ)] + modeUnitY : Mode2) ≠ 0 := fun h ↦ by
      have := congrFun h 1; simp [modeUnitY_def] at this
    have hm00 : (![0, (1 : ℤ)] - modeUnitY : Mode2) = 0 := by
      ext i; fin_cases i <;> simp [modeUnitY_def]
    have hmxp : (![0, (1 : ℤ)] + modeUnitX : Mode2) ≠ 0 := fun h ↦ by
      have := congrFun h 0; simp [modeUnitX_def] at this
    have hmxm : (![0, (1 : ℤ)] - modeUnitX : Mode2) ≠ 0 := fun h ↦ by
      have := congrFun h 0; simp [modeUnitX_def] at this
    have hpp : ((![0, (1 : ℤ)] + modeUnitX) + modeUnitY : Mode2) ≠ 0 := fun h ↦ by
      have := congrFun h 0; simp [modeUnitX_def, modeUnitY_def] at this
    have hpm : ((![0, (1 : ℤ)] + modeUnitX) - modeUnitY : Mode2) ≠ 0 := fun h ↦ by
      have := congrFun h 0; simp [modeUnitX_def, modeUnitY_def] at this
    have hmp : ((![0, (1 : ℤ)] - modeUnitX) + modeUnitY : Mode2) ≠ 0 := fun h ↦ by
      have := congrFun h 0; simp [modeUnitX_def, modeUnitY_def] at this
    have hmm : ((![0, (1 : ℤ)] - modeUnitX) - modeUnitY : Mode2) ≠ 0 := fun h ↦ by
      have := congrFun h 0; simp [modeUnitX_def, modeUnitY_def] at this
    have hsx_pos : shiftVec2 0 vecUnitX (Δx 0) 0 = Δx 0 := by
      simp [vecUnitX_def]
    have hsx_neg : shiftVec2 0 vecUnitX (-(Δx 0)) 0 = -(Δx 0) := by
      simp [vecUnitX_def]
    have hF01 : F ![0, 1] 0 1 = 0 := by
      simp [F, clampedLinearLorentzForce2D_def, linearLorentzForce2D_apply,
        clampReal_eq_self_of_abs_le, hRx.le, hRP.le, discreteMomentum2D_def]
    have hf_eval :
        discreteSemiLocalOp B₁ ℏ e m ΔP Δx F (γ 0) f₀ ![0, 1] 0 =
          (B₁ * ℏ ^ 2 * e / (12 * m)) *
            ((Δx 0 / (1 + (Δx 0) ^ 2) / (ΔP 1) ^ 2 -
              (-(Δx 0)) / (1 + (-(Δx 0)) ^ 2) / (ΔP 1) ^ 2) / (2 * Δx 0)) := by
      rw [discreteSemiLocalOp_def, fdThirdPyyX_def, fdThirdPxPyY_def,
        fdMomentumYY_def, fdMomentumYY_def, fdMomentumX_def, fdMomentumY_def,
        fdMomentumY_def, fdMomentumY_def, fdMomentumY_def, fdMomentumY_def]
      dsimp only [f₀]
      simp only [h01_ne, hm02, hm00, hmxp, hmxm, hpp, hpm, hmp, hmm, ↓reduceIte,
        Pi.zero_apply, hsx_pos, hsx_neg, hF01]
      ring
    have heq_val :
        ((B₁ * ℏ ^ 2 * e / (12 * m)) *
          ((Δx 0 / (1 + (Δx 0) ^ 2) / (ΔP 1) ^ 2 -
            (-(Δx 0)) / (1 + (-(Δx 0)) ^ 2) / (ΔP 1) ^ 2) / (2 * Δx 0))) =
          (B₁ * ℏ ^ 2 * e / (12 * m)) / ((1 + (Δx 0) ^ 2) * (ΔP 1) ^ 2) := by
      have hden1 : 1 + (Δx 0) ^ 2 ≠ 0 := by positivity
      field_simp [hΔx 0, hΔP 1, hm, hden1]
      ring
    have hnum : B₁ * ℏ ^ 2 * e / (12 * m) ≠ 0 :=
      div_ne_zero (mul_ne_zero (mul_ne_zero hB₁ (pow_ne_zero 2 hℏ)) he)
        (mul_ne_zero (by norm_num) hm)
    have hden : (1 + (Δx 0) ^ 2) * (ΔP 1) ^ 2 ≠ 0 :=
      mul_ne_zero (by positivity) (pow_ne_zero 2 (hΔP 1))
    rw [hu0_fun, hf_eval, heq_val]
    exact div_ne_zero hnum hden
  have hscat : 0 < ∫ t' in (0 : ℝ)..T, scatteringDensity γ t' T := by
    rw [integral_scatteringDensity_eq_one_sub_dampingFactor continuous_const T, dampingFactor_def]
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm T c]
    have hlt : Real.exp (-(c * T)) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hc hT))
    linarith
  have hstep0 : discreteMomentumStep2D ℏ L 0 ≠ 0 := by
    rw [discreteMomentumStep2D_def]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hℏ) (hL 0).ne'
  have hstep1 : discreteMomentumStep2D ℏ L 1 ≠ 0 := by
    rw [discreteMomentumStep2D_def]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hℏ) (hL 1).ne'
  have hagree : ∀ M x, (∀ i, |discreteMomentum2D ℏ L M i| ≤ R_P) → (∀ i, |x i| ≤ R_x) →
      F M x = linearLorentzForce2D e m Ex Ey B₀ B₁ (discreteMomentum2D ℏ L M) x :=
    fun M x hP hx ↦ clampedLinearLorentzForce2D_eq_linearLorentzForce2D e m Ex Ey B₀ B₁ ℏ L hP hx
  have hagree_pt : F 0 ![R_x, 0] =
      linearLorentzForce2D e m Ex Ey B₀ B₁ (discreteMomentum2D ℏ L 0) ![R_x, 0] := by
    refine hagree 0 ![R_x, 0] (fun i ↦ ?_) (fun i ↦ ?_)
    · simp [discreteMomentum2D_def, hRP.le]
    · fin_cases i <;> simp [abs_of_pos hRx, hRx.le]
  exact ⟨hsol, hdiff_x, hdiff_M, hop_ne, hscat, hagree, ⟨hstep0, hstep1⟩, hagree_pt⟩

/-- Lifting a real-valued solution of `IsFreeVolterraSolutionOn` to a real-embedded complex
solution of `IsComplexFreeVolterraSolutionOn`. -/
theorem isComplexFreeVolterraSolutionOn_ofReal (B₁ ℏ e m : ℝ) (L ΔP Δx : Vec2)
    (F : Mode2 → Vec2 → Vec2) (γ : ℝ → ℝ) (f₀ : Mode2 → Vec2 → ℝ) (T : ℝ)
    {u : ℝ → Mode2 → Vec2 → ℝ}
    (hu : IsFreeVolterraSolutionOn B₁ ℏ e m L ΔP Δx F γ f₀ T u) :
    IsComplexFreeVolterraSolutionOn B₁ ℏ e m L ΔP Δx F γ (fun M x ↦ (f₀ M x : ℂ)) T
      (fun t M x ↦ (u t M x : ℂ)) := by
  rw [isComplexFreeVolterraSolutionOn_iff]
  intro t ht M x
  have hreal := (isFreeVolterraSolutionOn_iff B₁ ℏ e m L ΔP Δx F γ f₀ T u).1 hu t ht M x
  have hopℂ : ∀ t' N y,
      discreteSemiLocalOpℂ B₁ ℏ e m ΔP Δx F (γ t') (fun N' y' ↦ (u t' N' y' : ℂ)) N y =
        (discreteSemiLocalOp B₁ ℏ e m ΔP Δx F (γ t') (u t') N y : ℂ) := fun t' N y ↦ by
    rw [discreteSemiLocalOpℂ_def, discreteSemiLocalOp_def, fdThirdPyyX_def, fdThirdPxPyY_def,
      fdMomentumYY_def, fdMomentumYY_def, fdMomentumX_def, fdMomentumY_def, fdMomentumY_def,
      fdMomentumY_def, fdMomentumY_def, fdMomentumY_def]
    push_cast
    rfl
  calc (u t M x : ℂ)
      = ((dampingFactor γ 0 t * f₀ M (freeTrajectoryPos m (discreteMomentum2D ℏ L M) x t 0) +
            ∫ t' in (0 : ℝ)..t, dampingFactor γ t' t *
              discreteSemiLocalOp B₁ ℏ e m ΔP Δx F (γ t') (u t') M
                (freeTrajectoryPos m (discreteMomentum2D ℏ L M) x t t') : ℝ) : ℂ) := by
          exact congrArg Complex.ofReal hreal
    _ = (dampingFactor γ 0 t : ℂ) * (f₀ M (freeTrajectoryPos m (discreteMomentum2D ℏ L M) x t 0) :
            ℂ) +
          ∫ t' in (0 : ℝ)..t,
            ((dampingFactor γ t' t *
                discreteSemiLocalOp B₁ ℏ e m ΔP Δx F (γ t') (u t') M
                  (freeTrajectoryPos m (discreteMomentum2D ℏ L M) x t t') : ℝ) : ℂ) := by
          rw [Complex.ofReal_add, Complex.ofReal_mul, intervalIntegral.integral_ofReal]
    _ = (dampingFactor γ 0 t : ℂ) * (f₀ M (freeTrajectoryPos m (discreteMomentum2D ℏ L M) x t 0) :
            ℂ) +
          ∫ t' in (0 : ℝ)..t,
            (dampingFactor γ t' t : ℂ) *
              discreteSemiLocalOpℂ B₁ ℏ e m ΔP Δx F (γ t')
                (fun N' y' ↦ (u t' N' y' : ℂ)) M
                (freeTrajectoryPos m (discreteMomentum2D ℏ L M) x t t') := by
          refine congrArg (_ + ·) (intervalIntegral.integral_congr fun t' _ ↦ ?_)
          rw [Complex.ofReal_mul, hopℂ]

/-- Non-vacuity witness for `IsComplexFreeVolterraSolutionOn` with non-degenerate parameters,
real-valued non-constant bounded initial data `f₀ℂ`, vanishing imaginary part everywhere on
`[0, T]`, non-constant `uℂ`, and nonzero `discreteSemiLocalOpℂ` action on `uℂ 0`. -/
theorem exists_nontrivial_complexFreeVolterraSolution_witness {B₁ ℏ e m c T R_P R_x : ℝ}
    (hB₁ : B₁ ≠ 0) (hℏ : ℏ ≠ 0) (he : e ≠ 0) (hm : m ≠ 0) (hc : 0 < c) (hT : 0 < T)
    (hRP : 0 < R_P) (hRx : 0 < R_x) (Ex Ey B₀ : ℝ) {L ΔP Δx : Vec2}
    (hL : ∀ i, 0 < L i) (hΔP : ∀ i, ΔP i ≠ 0) (hΔx : ∀ i, Δx i ≠ 0) :
    let F := clampedLinearLorentzForce2D e m Ex Ey B₀ B₁ ℏ L R_P R_x
    let γ : ℝ → ℝ := fun _ ↦ c
    let f₀ : Mode2 → Vec2 → ℝ := fun M y ↦ if M = 0 then y 0 / (1 + (y 0) ^ 2) else 0
    let f₀ℂ : Mode2 → Vec2 → ℂ := fun M y ↦ (f₀ M y : ℂ)
    let u := freeVolterraNeumannSolution B₁ ℏ e m L ΔP Δx F γ (freeVolterraZeroTerm γ f₀ m L ℏ)
    let uℂ : ℝ → Mode2 → Vec2 → ℂ := fun t M x ↦ (u t M x : ℂ)
    IsComplexFreeVolterraSolutionOn B₁ ℏ e m L ΔP Δx F γ f₀ℂ T uℂ ∧
      (∀ M x, (f₀ℂ M x).im = 0) ∧
      (∀ t ∈ Icc (0 : ℝ) T, ∀ M x, (uℂ t M x).im = 0) ∧
      uℂ 0 0 0 ≠ uℂ 0 0 ![1, 0] ∧
      uℂ 0 0 ![1, 0] ≠ uℂ 0 ![1, 0] ![1, 0] ∧
      discreteSemiLocalOpℂ B₁ ℏ e m ΔP Δx F (γ 0) (uℂ 0) ![0, 1] 0 ≠ 0 := by
  intro F γ f₀ f₀ℂ u uℂ
  obtain ⟨hsol, hdiff_x, hdiff_M, hop_ne, _, _, _, _⟩ :=
    exists_nontrivial_freeVolterraSolution_witness hB₁ hℏ he hm hc hT hRP hRx Ex Ey B₀ hL hΔP hΔx
  refine ⟨isComplexFreeVolterraSolutionOn_ofReal B₁ ℏ e m L ΔP Δx F γ f₀ T hsol,
    fun M x ↦ Complex.ofReal_im _, fun t _ M x ↦ Complex.ofReal_im _, ?_, ?_, ?_⟩
  · exact fun h ↦ hdiff_x (Complex.ofReal_inj.mp h)
  · exact fun h ↦ hdiff_M (Complex.ofReal_inj.mp h)
  · rw [show discreteSemiLocalOpℂ B₁ ℏ e m ΔP Δx F (γ 0) (uℂ 0) ![0, 1] 0 =
        (discreteSemiLocalOp B₁ ℏ e m ΔP Δx F (γ 0) (u 0) ![0, 1] 0 : ℂ) by
      rw [discreteSemiLocalOpℂ_def, discreteSemiLocalOp_def, fdThirdPyyX_def, fdThirdPxPyY_def,
        fdMomentumYY_def, fdMomentumYY_def, fdMomentumX_def, fdMomentumY_def, fdMomentumY_def,
        fdMomentumY_def, fdMomentumY_def, fdMomentumY_def]
      push_cast; rfl]
    exact Complex.ofReal_ne_zero.2 hop_ne

end ClampedLorentzVolterra

end Papers.arxiv_2208_09208
