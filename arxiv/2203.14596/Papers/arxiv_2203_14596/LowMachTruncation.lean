module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rémi Bourgeois, Pascal Tremblin, Samuel
   Kokh, Thomas Padioleau, "Recasting an operator splitting solver into a standard finite volume
   flux-based algorithm. The case of a Lagrange-Projection-type method for gas dynamics",
   arXiv:2203.14596v2, https://arxiv.org/abs/2203.14596v2. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_14596.PressureRiemann
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Low-Mach Truncation Expansion of the Pressure Subsystem

Formalization of the Appendix B finite-volume low-Mach truncation expansion for the pressure
subsystem from Bourgeois–Tremblin–Kokh–Padioleau, *Recasting an operator splitting solver into a
standard finite volume flux-based algorithm. The case of a Lagrange-Projection-type method for gas
dynamics* (`arXiv:2203.14596`).

## Main declarations

* `Papers.«arxiv-2203.14596».pressureFVMomOp`,
  `Papers.«arxiv-2203.14596».pressureFVEnOp`: non-dimensional finite-volume momentum and energy
  residuals of the pressure subsystem built from `rpPiStar` and `rpUStar`.
* `Papers.«arxiv-2203.14596».pressure_lowMach_truncation`,
  `Papers.«arxiv-2203.14596».pressure_lowMach_truncation_nonvacuity_witness`,
  `Papers.«arxiv-2203.14596».pressure_lowMach_truncation_isBigO`,
  `Papers.«arxiv-2203.14596».not_pressureFVEnOp_eq_without_gravity_work`: non-asymptotic and
  `Asymptotics.IsBigO` low-Mach finite-volume truncation bounds (`O(dt) + O(dx / Ma)` in
  momentum and `O(dt) + O(Ma * dx)` in energy when `dx ≤ Ma ^ 2`), non-vacuity witness on a
  non-hydrostatic $O(\mathrm{Ma}^2)$ ideal-gas family, and counterexample to omitting the
  gravitational work term.

## Source correspondence

Corresponds to `main.tex`, Appendix B
(`section: appendix approx riemann solver acoustic`,
`pressure subsystem low mach equivalent eq`).

## Formalization notes

* In Appendix B (`\eqref{pressure subsystem low mach equivalent eq}`), the energy truncation
  display omits the non-dimensional gravitational work term
  $+\tilde{\rho}\tilde{u}\widetilde{(\partial_x \phi)}$ on the left-hand side
  (`not_pressureFVEnOp_eq_without_gravity_work`); `pressure_lowMach_truncation` and
  `pressure_lowMach_truncation_isBigO` establish the exact expansion including
  `+ ρ x t * u x t * φ_x x`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2203_14596

open Set

/-! ### 7. Low-Mach truncation expansion of the pressure subsystem (Appendix B) -/

/-- Non-dimensional finite-volume momentum residual of the pressure subsystem built from the
approximate Riemann solver flux `rpPiStar` and discrete gravity source term. -/
def pressureFVMomOp (ρ u p : ℝ → ℝ → ℝ) (φ : ℝ → ℝ)
    (aL aR x t dt dx Ma : ℝ) : ℝ :=
  (ρ x (t + dt) * u x (t + dt) - ρ x t * u x t) / dt +
    ((rpPiStar (u x t) (p x t / Ma ^ 2) (u (x + dx) t) (p (x + dx) t / Ma ^ 2) (aR / Ma) -
        rpPiStar (u (x - dx) t) (p (x - dx) t / Ma ^ 2) (u x t) (p x t / Ma ^ 2) (aL / Ma)) /
       dx +
      (((ρ x t + ρ (x + dx) t) / 2) * ((φ (x + dx) - φ x) / dx) +
        ((ρ (x - dx) t + ρ x t) / 2) * ((φ x - φ (x - dx)) / dx)) / (2 * Ma ^ 2))

/-- Definitional unfolding of `pressureFVMomOp`. -/
theorem pressureFVMomOp_def (ρ u p : ℝ → ℝ → ℝ) (φ : ℝ → ℝ) (aL aR x t dt dx Ma : ℝ) :
    pressureFVMomOp ρ u p φ aL aR x t dt dx Ma =
      (ρ x (t + dt) * u x (t + dt) - ρ x t * u x t) / dt +
        ((rpPiStar (u x t) (p x t / Ma ^ 2) (u (x + dx) t) (p (x + dx) t / Ma ^ 2) (aR / Ma) -
            rpPiStar (u (x - dx) t) (p (x - dx) t / Ma ^ 2) (u x t) (p x t / Ma ^ 2)
              (aL / Ma)) / dx +
          (((ρ x t + ρ (x + dx) t) / 2) * ((φ (x + dx) - φ x) / dx) +
            ((ρ (x - dx) t + ρ x t) / 2) * ((φ x - φ (x - dx)) / dx)) / (2 * Ma ^ 2)) := rfl

/-- Non-dimensional finite-volume energy residual of the pressure subsystem built from `rpUStar`,
`rpPiStar`, and the discrete gravitational work source term. -/
def pressureFVEnOp (ρ u E p : ℝ → ℝ → ℝ) (φ : ℝ → ℝ) (aL aR x t dt dx Ma : ℝ) : ℝ :=
  let uStarR := rpUStar (u x t) (p x t / Ma ^ 2) (ρ x t) (φ x / Ma ^ 2)
    (u (x + dx) t) (p (x + dx) t / Ma ^ 2) (ρ (x + dx) t) (φ (x + dx) / Ma ^ 2) (aR / Ma)
  let uStarL := rpUStar (u (x - dx) t) (p (x - dx) t / Ma ^ 2) (ρ (x - dx) t)
    (φ (x - dx) / Ma ^ 2) (u x t) (p x t / Ma ^ 2) (ρ x t) (φ x / Ma ^ 2) (aL / Ma)
  let piStarR := rpPiStar (u x t) (p x t / Ma ^ 2) (u (x + dx) t)
    (p (x + dx) t / Ma ^ 2) (aR / Ma)
  let piStarL := rpPiStar (u (x - dx) t) (p (x - dx) t / Ma ^ 2) (u x t)
    (p x t / Ma ^ 2) (aL / Ma)
  (ρ x (t + dt) * E x (t + dt) - ρ x t * E x t) / dt +
    Ma ^ 2 * ((piStarR * uStarR - piStarL * uStarL) / dx +
      (uStarR * ((ρ x t + ρ (x + dx) t) / 2) * ((φ (x + dx) - φ x) / dx) +
        uStarL * ((ρ (x - dx) t + ρ x t) / 2) * ((φ x - φ (x - dx)) / dx)) / (2 * Ma ^ 2))

/-- Definitional unfolding of `pressureFVEnOp`. -/
theorem pressureFVEnOp_def (ρ u E p : ℝ → ℝ → ℝ) (φ : ℝ → ℝ) (aL aR x t dt dx Ma : ℝ) :
    pressureFVEnOp ρ u E p φ aL aR x t dt dx Ma =
      let uStarR := rpUStar (u x t) (p x t / Ma ^ 2) (ρ x t) (φ x / Ma ^ 2)
        (u (x + dx) t) (p (x + dx) t / Ma ^ 2) (ρ (x + dx) t) (φ (x + dx) / Ma ^ 2) (aR / Ma)
      let uStarL := rpUStar (u (x - dx) t) (p (x - dx) t / Ma ^ 2) (ρ (x - dx) t)
        (φ (x - dx) / Ma ^ 2) (u x t) (p x t / Ma ^ 2) (ρ x t) (φ x / Ma ^ 2) (aL / Ma)
      let piStarR := rpPiStar (u x t) (p x t / Ma ^ 2) (u (x + dx) t)
        (p (x + dx) t / Ma ^ 2) (aR / Ma)
      let piStarL := rpPiStar (u (x - dx) t) (p (x - dx) t / Ma ^ 2) (u x t)
        (p x t / Ma ^ 2) (aL / Ma)
      (ρ x (t + dt) * E x (t + dt) - ρ x t * E x t) / dt +
        Ma ^ 2 * ((piStarR * uStarR - piStarL * uStarL) / dx +
          (uStarR * ((ρ x t + ρ (x + dx) t) / 2) * ((φ (x + dx) - φ x) / dx) +
            uStarL * ((ρ (x - dx) t + ρ x t) / 2) * ((φ x - φ (x - dx)) / dx)) /
            (2 * Ma ^ 2)) := rfl

private def C3Bd (f f' f'' f''' : ℝ → ℝ) (I : Set ℝ) (B : ℝ) : Prop :=
  ∀ y ∈ I, HasDerivAt f (f' y) y ∧ HasDerivAt f' (f'' y) y ∧ HasDerivAt f'' (f''' y) y ∧
    |f' y| ≤ B ∧ |f'' y| ≤ B ∧ |f''' y| ≤ B

private lemma C3Bd.mono {f f' f'' f''' : ℝ → ℝ} {I J : Set ℝ} {B : ℝ}
    (h : C3Bd f f' f'' f''' J B) (hIJ : I ⊆ J) : C3Bd f f' f'' f''' I B :=
  fun y hy ↦ h y (hIJ hy)

private lemma mvt_slope_bound {f f' : ℝ → ℝ} {a b M₁ : ℝ} (hab : a < b)
    (hf : ∀ y ∈ Set.Icc a b, HasDerivAt f (f' y) y ∧ |f' y| ≤ M₁) :
    |f b - f a| ≤ M₁ * (b - a) := by
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hab
    (fun y hy ↦ (hf y hy).1.continuousAt.continuousWithinAt)
    (fun y hy ↦ (hf y (Ioo_subset_Icc_self hy)).1)
  have hsub : f b - f a = f' c * (b - a) := by rw [hslope]; field_simp [(sub_pos.mpr hab).ne']
  rw [hsub, abs_mul, abs_of_pos (sub_pos.mpr hab)]
  exact mul_le_mul_of_nonneg_right (hf c (Ioo_subset_Icc_self hc)).2 (sub_pos.mpr hab).le

private lemma step_diff_bound {f f' : ℝ → ℝ} {y₀ h B : ℝ} (hh : 0 < h)
    (hf : ∀ y ∈ Set.Icc y₀ (y₀ + h), HasDerivAt f (f' y) y ∧ |f' y| ≤ B) :
    |f (y₀ + h) - f y₀| ≤ B * h := by
  simpa [add_sub_cancel_left] using mvt_slope_bound (by linarith : y₀ < y₀ + h) hf

private lemma step_slope_bound {f f' : ℝ → ℝ} {y₀ h B : ℝ} (hh : 0 < h)
    (hf : ∀ y ∈ Set.Icc y₀ (y₀ + h), HasDerivAt f (f' y) y ∧ |f' y| ≤ B) :
    |(f (y₀ + h) - f y₀) / h| ≤ B := by
  rw [abs_div, abs_of_pos hh]; exact (div_le_iff₀ hh).mpr (step_diff_bound hh hf)

private lemma avg_abs_bound {a b B : ℝ} (ha : |a| ≤ B) (hb : |b| ≤ B) : |(a + b) / 2| ≤ B := by
  rw [abs_div, abs_two]; linarith [abs_add_le a b]

private lemma taylor_forward_bound {f f' f'' : ℝ → ℝ} {a h M₂ : ℝ} (hh : 0 < h)
    (hf : ∀ y ∈ Set.Icc a (a + h),
      HasDerivAt f (f' y) y ∧ HasDerivAt f' (f'' y) y ∧ |f'' y| ≤ M₂) :
    |f (a + h) - f a - h * f' a| ≤ (M₂ / 2) * h ^ 2 := by
  let F : ℝ → ℝ := fun s ↦ f (a + s) - f a - s * f' a
  let F' : ℝ → ℝ := fun s ↦ f' (a + s) - f' a
  let G : ℝ → ℝ := fun s ↦ s ^ 2 / 2
  have hF : ∀ s ∈ Set.Icc 0 h, HasDerivAt F (F' s) s := fun s hs ↦ by
    have hd := ((hf (a + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩).1.comp s
      ((hasDerivAt_id s).const_add a)).congr_deriv (mul_one _)
    exact ((hd.sub_const (f a)).sub ((hasDerivAt_id s).mul_const (f' a))).congr_deriv (by ring)
  have hG : ∀ s : ℝ, HasDerivAt G s s := fun s ↦
    ((hasDerivAt_pow 2 s).div_const 2).congr_deriv (by ring)
  obtain ⟨c, hc, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope F F' hh
    (fun s hs ↦ (hF s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ hF s (Ioo_subset_Icc_self hs)) G id
    (fun s _ ↦ (hG s).continuousAt.continuousWithinAt) (fun s _ ↦ hG s)
  have hslope_f' : |f' (a + c) - f' a| ≤ M₂ * c := by
    have hIcc : Set.Icc a (a + c) ⊆ Set.Icc a (a + h) :=
      Set.Icc_subset_Icc_right (by linarith [hc.2])
    exact step_diff_bound hc.1 (fun y hy ↦ ⟨(hf y (hIcc hy)).2.1, (hf y (hIcc hy)).2.2⟩)
  have hEq : F h * c = (h ^ 2 / 2) * F' c := by
    have h0 : F 0 = 0 := by simp [F]
    have hg0 : G 0 = 0 := by dsimp [G]; ring
    rw [h0, hg0, sub_zero, sub_zero] at hratio
    simp only [id_eq] at hratio; dsimp [G] at hratio; linarith
  have hF_abs : |F h| * c ≤ (M₂ / 2) * h ^ 2 * c := by
    calc |F h| * c = |F h * c| := by rw [abs_mul, abs_of_pos hc.1]
      _ = (h ^ 2 / 2) * |F' c| := by rw [hEq, abs_mul, abs_of_nonneg (by positivity)]
      _ ≤ (h ^ 2 / 2) * (M₂ * c) := by gcongr
      _ = (M₂ / 2) * h ^ 2 * c := by ring
  simpa [F] using le_of_mul_le_mul_right hF_abs hc.1

private lemma taylor_backward_bound {f f' f'' : ℝ → ℝ} {a h M₂ : ℝ} (hh : 0 < h)
    (hf : ∀ y ∈ Set.Icc (a - h) a,
      HasDerivAt f (f' y) y ∧ HasDerivAt f' (f'' y) y ∧ |f'' y| ≤ M₂) :
    |f (a - h) - f a + h * f' a| ≤ (M₂ / 2) * h ^ 2 := by
  let g : ℝ → ℝ := fun y ↦ f (-y)
  let g' : ℝ → ℝ := fun y ↦ -f' (-y)
  have hb := taylor_forward_bound (f := g) (f' := g') (f'' := fun y ↦ f'' (-y)) (a := -a) hh
    fun y hy ↦ by
      have h1 := hf (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩
      exact ⟨(h1.1.comp y (hasDerivAt_neg y)).congr_deriv (by dsimp [g']; ring),
        ((h1.2.1.comp y (hasDerivAt_neg y)).neg).congr_deriv (by ring), h1.2.2⟩
  have heq : g (-a + h) - g (-a) - h * g' (-a) = f (a - h) - f a + h * f' a := by
    simp only [g, g']; rw [show -(-a + h) = a - h by ring, neg_neg]; ring
  rwa [heq] at hb

private lemma second_diff_bound {f f' f'' : ℝ → ℝ} {a h M₂ : ℝ} (hh : 0 < h)
    (hf : ∀ y ∈ Set.Icc (a - h) (a + h),
      HasDerivAt f (f' y) y ∧ HasDerivAt f' (f'' y) y ∧ |f'' y| ≤ M₂) :
    |(f (a + h) - f a) / h - (f a - f (a - h)) / h| ≤ 2 * M₂ * h := by
  have h1 : ∀ y ∈ Set.Icc a (a + h), HasDerivAt f (f' y) y :=
    fun y hy ↦ (hf y ⟨by linarith [hy.1], hy.2⟩).1
  have h2 : ∀ y ∈ Set.Icc (a - h) a, HasDerivAt f (f' y) y :=
    fun y hy ↦ (hf y ⟨hy.1, by linarith [hy.2]⟩).1
  obtain ⟨c₁, hc₁, hs₁⟩ := exists_hasDerivAt_eq_slope f f' (by linarith : a < a + h)
    (fun y hy ↦ (h1 y hy).continuousAt.continuousWithinAt)
    (fun y hy ↦ h1 y (Ioo_subset_Icc_self hy))
  obtain ⟨c₂, hc₂, hs₂⟩ := exists_hasDerivAt_eq_slope f f' (by linarith : a - h < a)
    (fun y hy ↦ (h2 y hy).continuousAt.continuousWithinAt)
    (fun y hy ↦ h2 y (Ioo_subset_Icc_self hy))
  have hIcc : Set.Icc c₂ c₁ ⊆ Set.Icc (a - h) (a + h) :=
    fun y hy ↦ ⟨by linarith [hc₂.1, hy.1], by linarith [hc₁.2, hy.2]⟩
  have hm := mvt_slope_bound (lt_trans hc₂.2 hc₁.1)
    (fun y hy ↦ ⟨(hf y (hIcc hy)).2.1, (hf y (hIcc hy)).2.2⟩)
  have hM₂ : 0 ≤ M₂ := le_trans (abs_nonneg _) (hf a ⟨by linarith, by linarith⟩).2.2
  rw [show (f (a + h) - f a) / h = f' c₁ by rw [hs₁, add_sub_cancel_left],
    show (f a - f (a - h)) / h = f' c₂ by rw [hs₂, show a - (a - h) = h by ring]]
  calc |f' c₁ - f' c₂| ≤ M₂ * (c₁ - c₂) := hm
    _ ≤ M₂ * (2 * h) := by gcongr; linarith [hc₁.2, hc₂.1]
    _ = 2 * M₂ * h := by ring

private lemma centered_diff_bound {f f' f'' f''' : ℝ → ℝ} {a h M₃ : ℝ} (hh : 0 < h)
    (hf : C3Bd f f' f'' f''' (Set.Icc (a - h) (a + h)) M₃) :
    |(f (a + h) - f (a - h)) / (2 * h) - f' a| ≤ (M₃ / 3) * h ^ 2 := by
  let F : ℝ → ℝ := fun s ↦ f (a + s) - f (a - s) - 2 * s * f' a
  let F' : ℝ → ℝ := fun s ↦ f' (a + s) + f' (a - s) - 2 * f' a
  let G : ℝ → ℝ := fun s ↦ s ^ 3
  let G' : ℝ → ℝ := fun s ↦ 3 * s ^ 2
  have hF : ∀ s ∈ Set.Icc 0 h, HasDerivAt F (F' s) s := fun s hs ↦ by
    have hp := ((hf (a + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩).1.comp s
      ((hasDerivAt_id s).const_add a)).congr_deriv (mul_one _)
    have hm := ((hf (a - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).1.comp s
      ((hasDerivAt_const s a).sub (hasDerivAt_id s))).congr_deriv
      (by ring : f' (a - s) * (0 - 1) = -f' (a - s))
    exact ((hp.sub hm).sub (((hasDerivAt_id s).const_mul 2).mul_const (f' a))).congr_deriv
      (by dsimp [F']; ring)
  have hG : ∀ s : ℝ, HasDerivAt G (G' s) s := fun s ↦ by
    simpa [G, G'] using hasDerivAt_pow 3 s
  obtain ⟨c, hc, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope F F' hh
    (fun s hs ↦ (hF s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ hF s (Ioo_subset_Icc_self hs)) G G'
    (fun s _ ↦ (hG s).continuousAt.continuousWithinAt) (fun s _ ↦ hG s)
  have hsec : |F' c| ≤ 2 * M₃ * c ^ 2 := by
    have hIcc : Set.Icc (a - c) (a + c) ⊆ Set.Icc (a - h) (a + h) :=
      Set.Icc_subset_Icc (by linarith [hc.2]) (by linarith [hc.2])
    have hmul := mul_le_mul_of_nonneg_right (second_diff_bound hc.1
      (fun y hy ↦ ⟨(hf y (hIcc hy)).2.1, (hf y (hIcc hy)).2.2.1, (hf y (hIcc hy)).2.2.2.2.2⟩))
      hc.1.le
    calc |F' c| = |((f' (a + c) - f' a) / c - (f' a - f' (a - c)) / c) * c| := by
          congr 1; dsimp [F']; field_simp [hc.1.ne']; ring
      _ = |(f' (a + c) - f' a) / c - (f' a - f' (a - c)) / c| * c := by
          rw [abs_mul, abs_of_pos hc.1]
      _ ≤ (2 * M₃ * c) * c := hmul
      _ = 2 * M₃ * c ^ 2 := by ring
  have hEq : F h * (3 * c ^ 2) = h ^ 3 * F' c := by
    have h0 : F 0 = 0 := by simp [F]
    have hg0 : G 0 = 0 := by dsimp [G]; ring
    rw [h0, hg0, sub_zero, sub_zero] at hratio
    dsimp [G, G'] at hratio; linarith
  have h3c : 0 < 3 * c ^ 2 := mul_pos (by norm_num) (sq_pos_of_pos hc.1)
  have hAbs : |F h| * (3 * c ^ 2) ≤ (2 * M₃ * h ^ 3 / 3) * (3 * c ^ 2) := by
    calc |F h| * (3 * c ^ 2) = |F h * (3 * c ^ 2)| := by rw [abs_mul, abs_of_pos h3c]
      _ = h ^ 3 * |F' c| := by rw [hEq, abs_mul, abs_of_nonneg (by positivity)]
      _ ≤ h ^ 3 * (2 * M₃ * c ^ 2) := by gcongr
      _ = (2 * M₃ * h ^ 3 / 3) * (3 * c ^ 2) := by ring
  have hFh := le_of_mul_le_mul_right hAbs h3c
  rw [show (f (a + h) - f (a - h)) / (2 * h) - f' a = F h / (2 * h) by
      dsimp [F]; field_simp [hh.ne'], abs_div, abs_of_pos (mul_pos two_pos hh)]
  calc |F h| / (2 * h) ≤ (2 * M₃ * h ^ 3 / 3) / (2 * h) := by gcongr
    _ = (M₃ / 3) * h ^ 2 := by field_simp [hh.ne']

private lemma midpoint_centered_diff_bound {f f' f'' f''' : ℝ → ℝ} {a h M₃ : ℝ} (hh : 0 < h)
    (hf : C3Bd f f' f'' f''' (Set.Icc a (a + h)) M₃) :
    |(f (a + h) - f a) / h - f' (a + h / 2)| ≤ (M₃ / 12) * h ^ 2 := by
  have hb := centered_diff_bound (a := a + h / 2) (half_pos hh)
    (hf.mono (fun y hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩))
  rw [show a + h / 2 + h / 2 = a + h by ring, show a + h / 2 - h / 2 = a by ring,
    show 2 * (h / 2) = h by ring] at hb
  linarith [show (M₃ / 3) * (h / 2) ^ 2 = (M₃ / 12) * h ^ 2 by ring]

private lemma midpoint_avg_bound {f f' f'' : ℝ → ℝ} {a h M₂ : ℝ} (hh : 0 < h)
    (hf : ∀ y ∈ Set.Icc a (a + h),
      HasDerivAt f (f' y) y ∧ HasDerivAt f' (f'' y) y ∧ |f'' y| ≤ M₂) :
    |(f (a + h) + f a) / 2 - f (a + h / 2)| ≤ (M₂ / 8) * h ^ 2 := by
  have hbR := taylor_forward_bound (a := a + h / 2) (half_pos hh)
    (fun y hy ↦ hf y ⟨by linarith [hy.1], by linarith [hy.2]⟩)
  have hbL := taylor_backward_bound (a := a + h / 2) (half_pos hh)
    (fun y hy ↦ hf y ⟨by linarith [hy.1], by linarith [hy.2]⟩)
  rw [show a + h / 2 + h / 2 = a + h by ring] at hbR
  rw [show a + h / 2 - h / 2 = a by ring] at hbL
  rw [show (f (a + h) + f a) / 2 - f (a + h / 2) =
      ((f (a + h) - f (a + h / 2) - (h / 2) * f' (a + h / 2)) +
        (f a - f (a + h / 2) + (h / 2) * f' (a + h / 2))) / 2 by ring, abs_div, abs_two]
  have htri := abs_add_le (f (a + h) - f (a + h / 2) - (h / 2) * f' (a + h / 2))
    (f a - f (a + h / 2) + (h / 2) * f' (a + h / 2))
  linarith [show (M₂ / 2 * (h / 2) ^ 2 + M₂ / 2 * (h / 2) ^ 2) / 2 = (M₂ / 8) * h ^ 2 by ring]

private lemma cross_diff_bound {f f' f'' f''' g g' g'' g''' : ℝ → ℝ} {x h B : ℝ} (hh : 0 < h)
    (hf : C3Bd f f' f'' f''' (Set.Icc (x - h) (x + h)) B)
    (hg : C3Bd g g' g'' g''' (Set.Icc (x - h) (x + h)) B) :
    |((f (x + h) - f x) * (g (x + h) - g x) - (f x - f (x - h)) * (g x - g (x - h))) /
        (4 * h)| ≤ B ^ 2 * h ^ 2 := by
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (hf x ⟨by linarith, by linarith⟩).2.2.2.1
  have hdfL : |f x - f (x - h)| ≤ B * h := by
    simpa [sub_sub_cancel] using mvt_slope_bound (by linarith : x - h < x)
      (fun y hy ↦ ⟨(hf y ⟨hy.1, by linarith [hy.2]⟩).1,
        (hf y ⟨hy.1, by linarith [hy.2]⟩).2.2.2.1⟩)
  have hdgR : |g (x + h) - g x| ≤ B * h := step_diff_bound hh
    (fun y hy ↦ ⟨(hg y ⟨by linarith [hy.1], hy.2⟩).1,
      (hg y ⟨by linarith [hy.1], hy.2⟩).2.2.2.1⟩)
  have hd2f : |f (x + h) - f x - (f x - f (x - h))| ≤ 2 * B * h ^ 2 := by
    have hm := mul_le_mul_of_nonneg_right (second_diff_bound hh
      (fun y hy ↦ ⟨(hf y hy).1, (hf y hy).2.1, (hf y hy).2.2.2.2.1⟩)) hh.le
    have heq : f (x + h) - f x - (f x - f (x - h)) =
        ((f (x + h) - f x) / h - (f x - f (x - h)) / h) * h := by field_simp [hh.ne']
    rw [heq, abs_mul, abs_of_pos hh]; linarith [show 2 * B * h * h = 2 * B * h ^ 2 by ring]
  have hd2g : |g (x + h) - g x - (g x - g (x - h))| ≤ 2 * B * h ^ 2 := by
    have hm := mul_le_mul_of_nonneg_right (second_diff_bound hh
      (fun y hy ↦ ⟨(hg y hy).1, (hg y hy).2.1, (hg y hy).2.2.2.2.1⟩)) hh.le
    have heq : g (x + h) - g x - (g x - g (x - h)) =
        ((g (x + h) - g x) / h - (g x - g (x - h)) / h) * h := by field_simp [hh.ne']
    rw [heq, abs_mul, abs_of_pos hh]; linarith [show 2 * B * h * h = 2 * B * h ^ 2 by ring]
  have hnum : |(f (x + h) - f x) * (g (x + h) - g x) -
      (f x - f (x - h)) * (g x - g (x - h))| ≤ 4 * B ^ 2 * h ^ 3 := by
    rw [show (f (x + h) - f x) * (g (x + h) - g x) - (f x - f (x - h)) * (g x - g (x - h)) =
      (f (x + h) - f x - (f x - f (x - h))) * (g (x + h) - g x) +
        (f x - f (x - h)) * (g (x + h) - g x - (g x - g (x - h))) by ring]
    calc _ ≤ |f (x + h) - f x - (f x - f (x - h))| * |g (x + h) - g x| +
            |f x - f (x - h)| * |g (x + h) - g x - (g x - g (x - h))| := by
          simpa [abs_mul] using abs_add_le
            ((f (x + h) - f x - (f x - f (x - h))) * (g (x + h) - g x))
            ((f x - f (x - h)) * (g (x + h) - g x - (g x - g (x - h))))
      _ ≤ (2 * B * h ^ 2) * (B * h) + (B * h) * (2 * B * h ^ 2) := by gcongr
      _ = 4 * B ^ 2 * h ^ 3 := by ring
  rw [abs_div, abs_of_pos (mul_pos (by norm_num) hh)]
  calc _ ≤ (4 * B ^ 2 * h ^ 3) / (4 * h) := by gcongr
    _ = B ^ 2 * h ^ 2 := by field_simp [hh.ne']

private lemma fv_res_midpoint_bound
    {ρ ρ_x ρ_xx ρ_xxx p p_x p_xx p_xxx φ φ_x φ_xx φ_xxx : ℝ → ℝ}
    {y₀ dx B : ℝ} (hdx : 0 < dx) (hB : 0 ≤ B)
    (hρ : C3Bd ρ ρ_x ρ_xx ρ_xxx (Set.Icc y₀ (y₀ + dx)) B)
    (hρB : ∀ y ∈ Set.Icc y₀ (y₀ + dx), |ρ y| ≤ B)
    (hp : C3Bd p p_x p_xx p_xxx (Set.Icc y₀ (y₀ + dx)) B)
    (hφ : C3Bd φ φ_x φ_xx φ_xxx (Set.Icc y₀ (y₀ + dx)) B) :
    |((p (y₀ + dx) - p y₀) / dx + ((ρ (y₀ + dx) + ρ y₀) / 2) * ((φ (y₀ + dx) - φ y₀) / dx)) -
        (p_x (y₀ + dx / 2) + ρ (y₀ + dx / 2) * φ_x (y₀ + dx / 2))| ≤
      (B / 12 + 5 * B ^ 2 / 24) * dx ^ 2 := by
  have hp_bd := midpoint_centered_diff_bound hdx hp
  have hφ_bd := midpoint_centered_diff_bound hdx hφ
  have hmρ_bd := midpoint_avg_bound hdx
    (fun y hy ↦ ⟨(hρ y hy).1, (hρ y hy).2.1, (hρ y hy).2.2.2.2.1⟩)
  have hdφ := step_slope_bound hdx (fun y hy ↦ ⟨(hφ y hy).1, (hφ y hy).2.2.2.1⟩)
  have hρm : |ρ (y₀ + dx / 2)| ≤ B := hρB (y₀ + dx / 2) ⟨by linarith, by linarith⟩
  rw [show ((p (y₀ + dx) - p y₀) / dx +
        ((ρ (y₀ + dx) + ρ y₀) / 2) * ((φ (y₀ + dx) - φ y₀) / dx)) -
        (p_x (y₀ + dx / 2) + ρ (y₀ + dx / 2) * φ_x (y₀ + dx / 2)) =
      ((p (y₀ + dx) - p y₀) / dx - p_x (y₀ + dx / 2)) +
        (((ρ (y₀ + dx) + ρ y₀) / 2 - ρ (y₀ + dx / 2)) * ((φ (y₀ + dx) - φ y₀) / dx) +
          ρ (y₀ + dx / 2) * ((φ (y₀ + dx) - φ y₀) / dx - φ_x (y₀ + dx / 2))) by ring]
  have h1 := abs_add_le ((p (y₀ + dx) - p y₀) / dx - p_x (y₀ + dx / 2))
    (((ρ (y₀ + dx) + ρ y₀) / 2 - ρ (y₀ + dx / 2)) * ((φ (y₀ + dx) - φ y₀) / dx) +
      ρ (y₀ + dx / 2) * ((φ (y₀ + dx) - φ y₀) / dx - φ_x (y₀ + dx / 2)))
  have h2 := abs_add_le
    (((ρ (y₀ + dx) + ρ y₀) / 2 - ρ (y₀ + dx / 2)) * ((φ (y₀ + dx) - φ y₀) / dx))
    (ρ (y₀ + dx / 2) * ((φ (y₀ + dx) - φ y₀) / dx - φ_x (y₀ + dx / 2)))
  rw [abs_mul, abs_mul] at h2
  have hm1 := mul_le_mul hmρ_bd hdφ (abs_nonneg _) (by positivity)
  have hm2 := mul_le_mul hρm hφ_bd (abs_nonneg _) hB
  have hk1 : (B / 8) * dx ^ 2 * |(φ (y₀ + dx) - φ y₀) / dx| ≤ (B / 8) * dx ^ 2 * B :=
    mul_le_mul_of_nonneg_left hdφ (by positivity)
  have hk2 : B * ((B / 12) * dx ^ 2) = (B ^ 2 / 12) * dx ^ 2 := by ring
  linarith only [h1, h2, hp_bd, hm1, hm2, hk1, hk2,
    show (B / 12) * dx ^ 2 + (B / 8) * dx ^ 2 * B + (B ^ 2 / 12) * dx ^ 2 =
      (B / 12 + 5 * B ^ 2 / 24) * dx ^ 2 by ring]

private lemma avg_src_center_bound {ρ ρ_x ρ_xx ρ_xxx φ φ_x φ_xx φ_xxx : ℝ → ℝ} {x dx B : ℝ}
    (hdx : 0 < dx) (hρ : C3Bd ρ ρ_x ρ_xx ρ_xxx (Set.Icc (x - dx) (x + dx)) B)
    (hρ0 : |ρ x| ≤ B) (hφ : C3Bd φ φ_x φ_xx φ_xxx (Set.Icc (x - dx) (x + dx)) B) :
    |(((ρ x + ρ (x + dx)) / 2) * ((φ (x + dx) - φ x) / dx) +
        ((ρ (x - dx) + ρ x) / 2) * ((φ x - φ (x - dx)) / dx)) / 2 - ρ x * φ_x x| ≤
      (B ^ 2 + B ^ 2 / 3) * dx ^ 2 := by
  have hB : 0 ≤ B := le_trans (abs_nonneg _) hρ0
  have hφ_cd := centered_diff_bound hdx hφ
  have hcr := cross_diff_bound hdx hρ hφ
  rw [show (((ρ x + ρ (x + dx)) / 2) * ((φ (x + dx) - φ x) / dx) +
        ((ρ (x - dx) + ρ x) / 2) * ((φ x - φ (x - dx)) / dx)) / 2 - ρ x * φ_x x =
      ρ x * ((φ (x + dx) - φ (x - dx)) / (2 * dx) - φ_x x) +
        ((ρ (x + dx) - ρ x) * (φ (x + dx) - φ x) -
          (ρ x - ρ (x - dx)) * (φ x - φ (x - dx))) / (4 * dx) by
      field_simp [hdx.ne']; ring]
  calc _ ≤ |ρ x| * |(φ (x + dx) - φ (x - dx)) / (2 * dx) - φ_x x| +
          |((ρ (x + dx) - ρ x) * (φ (x + dx) - φ x) -
            (ρ x - ρ (x - dx)) * (φ x - φ (x - dx))) / (4 * dx)| := by
        simpa [abs_mul] using abs_add_le (ρ x * ((φ (x + dx) - φ (x - dx)) / (2 * dx) - φ_x x))
          (((ρ (x + dx) - ρ x) * (φ (x + dx) - φ x) -
            (ρ x - ρ (x - dx)) * (φ x - φ (x - dx))) / (4 * dx))
    _ ≤ B * ((B / 3) * dx ^ 2) + B ^ 2 * dx ^ 2 := by gcongr
    _ = (B ^ 2 + B ^ 2 / 3) * dx ^ 2 := by ring

private lemma fv_time_bound {f f' f'' : ℝ → ℝ} {t dt rt B : ℝ} (hdt : 0 < dt) (hdt_le : dt ≤ rt)
    (hf : ∀ s ∈ Set.Icc t (t + rt), HasDerivAt f (f' s) s ∧ HasDerivAt f' (f'' s) s ∧ |f'' s| ≤ B) :
    |(f (t + dt) - f t) / dt - f' t| ≤ (B / 2) * dt := by
  have hb := taylor_forward_bound hdt (fun s hs ↦ hf s ⟨hs.1, hs.2.trans (by linarith)⟩)
  have heq : (f (t + dt) - f t) / dt - f' t = (f (t + dt) - f t - dt * f' t) / dt := by
    field_simp [hdt.ne']
  rw [heq, abs_div, abs_of_pos hdt]
  calc |f (t + dt) - f t - dt * f' t| / dt ≤ ((B / 2) * dt ^ 2) / dt := by gcongr
    _ = (B / 2) * dt := by field_simp [hdt.ne']

private lemma fv_mom_diff_eq
    (ρL ρC ρR uL uC uR pL pC pR φL φC φR aL aR dx Ma ρuDt m_t p_x φ_x : ℝ)
    (hdx : dx ≠ 0) (hMa : Ma ≠ 0) :
    ρuDt + ((rpPiStar uC (pC / Ma ^ 2) uR (pR / Ma ^ 2) (aR / Ma) -
        rpPiStar uL (pL / Ma ^ 2) uC (pC / Ma ^ 2) (aL / Ma)) / dx +
      (((ρC + ρR) / 2) * ((φR - φC) / dx) +
        ((ρL + ρC) / 2) * ((φC - φL) / dx)) / (2 * Ma ^ 2)) -
      (m_t + (p_x + ρC * φ_x) / Ma ^ 2) =
    (ρuDt - m_t) + (((pR - pL) / (2 * dx) - p_x) +
      ((((ρC + ρR) / 2) * ((φR - φC) / dx) +
        ((ρL + ρC) / 2) * ((φC - φL) / dx)) / 2 - ρC * φ_x)) / Ma ^ 2 -
      ((aR * ((uR - uC) / dx) - aL * ((uC - uL) / dx)) / 2) / Ma := by
  simp only [rpPiStar_def]; field_simp [hdx, hMa]; ring

private lemma fv_en_diff_eq
    (ρL ρC ρR uL uC uR pL pC pR φL φC φR aL aR dx Ma ρEDt en_t p_x u_x φ_x : ℝ)
    (hdx : dx ≠ 0) (hMa : Ma ≠ 0) (haL : aL ≠ 0) (haR : aR ≠ 0) :
    let uStarR := rpUStar uC (pC / Ma ^ 2) ρC (φC / Ma ^ 2) uR (pR / Ma ^ 2) ρR (φR / Ma ^ 2)
      (aR / Ma)
    let uStarL := rpUStar uL (pL / Ma ^ 2) ρL (φL / Ma ^ 2) uC (pC / Ma ^ 2) ρC (φC / Ma ^ 2)
      (aL / Ma)
    let piStarR := rpPiStar uC (pC / Ma ^ 2) uR (pR / Ma ^ 2) (aR / Ma)
    let piStarL := rpPiStar uL (pL / Ma ^ 2) uC (pC / Ma ^ 2) (aL / Ma)
    let dpR := (pR - pC) / dx; let dpL := (pC - pL) / dx
    let duR := (uR - uC) / dx; let duL := (uC - uL) / dx
    let dφR := (φR - φC) / dx; let dφL := (φC - φL) / dx
    let mpR := (pR + pC) / 2; let mpL := (pC + pL) / 2
    let muR := (uR + uC) / 2; let muL := (uC + uL) / 2
    let mρR := (ρR + ρC) / 2; let mρL := (ρC + ρL) / 2
    let resR := dpR + mρR * dφR; let resL := dpL + mρL * dφL
    ρEDt + Ma ^ 2 * ((piStarR * uStarR - piStarL * uStarL) / dx +
        (uStarR * ((ρC + ρR) / 2) * dφR + uStarL * ((ρL + ρC) / 2) * dφL) / (2 * Ma ^ 2)) -
      (en_t + (p_x * uC + pC * u_x + ρC * uC * φ_x)) =
    (ρEDt - en_t) + ((mpR * muR - mpL * muL) / dx - (p_x * uC + pC * u_x)) +
      ((muR * mρR * dφR + muL * mρL * dφL) / 2 - ρC * uC * φ_x) -
      Ma * ((aR * muR * duR - aL * muL * duL) / 2) -
      (1 / (2 * Ma)) * ((mpR / aR) * resR - (mpL / aL) * resL) +
      (dx / 4) * (duR * resR - duL * resL) -
      (dx / (4 * Ma)) * ((mρR * dφR / aR) * resR + (mρL * dφL / aL) * resL) := by
  simp only [rpUStar_def, rpPiStar_def, rpPiJump_def]; field_simp [hdx, hMa, haL, haR]; ring

private lemma fv_mom_trunc_aux
    {ρ u p : ℝ → ℝ → ℝ} {φ : ℝ → ℝ}
    {m_t m_tt ρ_x ρ_xx ρ_xxx u_x u_xx u_xxx p_x p_xx p_xxx φ_x φ_xx φ_xxx : ℝ → ℝ}
    {x t rx rt B a_min a_max La Ma dt dx aL aR : ℝ}
    (hamin : 0 < a_min) (hamax : a_min ≤ a_max) (hLa : 0 ≤ La) (hMa : 0 < Ma)
    (hdt : 0 < dt) (hdt_le : dt ≤ rt) (hdx : 0 < dx) (hdx_le : dx ≤ rx)
    (haL : a_min ≤ aL) (haL_le : aL ≤ a_max) (ha_diff : |aR - aL| ≤ La * dx)
    (hm_t : ∀ s ∈ Set.Icc t (t + rt),
      HasDerivAt (fun τ ↦ ρ x τ * u x τ) (m_t s) s ∧ HasDerivAt m_t (m_tt s) s ∧ |m_tt s| ≤ B)
    (hρ : C3Bd (fun z ↦ ρ z t) ρ_x ρ_xx ρ_xxx (Set.Icc (x - rx) (x + rx)) B)
    (hρB : ∀ y ∈ Set.Icc (x - rx) (x + rx), |ρ y t| ≤ B)
    (hu : C3Bd (fun z ↦ u z t) u_x u_xx u_xxx (Set.Icc (x - rx) (x + rx)) B)
    (hp : C3Bd (fun z ↦ p z t) p_x p_xx p_xxx (Set.Icc (x - rx) (x + rx)) B)
    (hφ : C3Bd φ φ_x φ_xx φ_xxx (Set.Icc (x - rx) (x + rx)) B) :
    |pressureFVMomOp ρ u p φ aL aR x t dt dx Ma - (m_t t + (p_x x + ρ x t * φ_x x) / Ma ^ 2)| ≤
      (B / 2) * dt + (a_max * B + La * B / 2) * (dx / Ma) +
        (B / 3 + B ^ 2 + B ^ 2 / 3) * (dx ^ 2 / Ma ^ 2) := by
  have hIccX : Set.Icc (x - dx) (x + dx) ⊆ Set.Icc (x - rx) (x + rx) :=
    Set.Icc_subset_Icc (by linarith) (by linarith)
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (hρB x ⟨by linarith, by linarith⟩)
  have ht_mom := fv_time_bound hdt hdt_le hm_t
  have hp_cd := centered_diff_bound hdx (hp.mono hIccX)
  have hsrc := avg_src_center_bound hdx (hρ.mono hIccX)
    (hρB x ⟨by linarith, by linarith⟩) (hφ.mono hIccX)
  have hduR := step_slope_bound hdx
    (fun y hy ↦ let h := hu y (hIccX ⟨by linarith [hy.1], hy.2⟩); ⟨h.1, h.2.2.2.1⟩)
  have hdu2 := second_diff_bound hdx
    (fun y hy ↦ let h := hu y (hIccX hy); ⟨h.1, h.2.1, h.2.2.2.2.1⟩)
  have haL_abs : |aL| ≤ a_max := (abs_of_nonneg (hamin.le.trans haL)).trans_le haL_le
  have ha_max : 0 ≤ a_max := (hamin.trans_le hamax).le
  have hvisc : |(aR * ((u (x + dx) t - u x t) / dx) - aL * ((u x t - u (x - dx) t) / dx)) / 2| ≤
      (a_max * B + La * B / 2) * dx := by
    rw [show (aR * ((u (x + dx) t - u x t) / dx) - aL * ((u x t - u (x - dx) t) / dx)) / 2 =
        ((aR - aL) * ((u (x + dx) t - u x t) / dx) +
          aL * ((u (x + dx) t - u x t) / dx - (u x t - u (x - dx) t) / dx)) / 2 by ring,
      abs_div, abs_two]
    calc _ ≤ (|aR - aL| * |(u (x + dx) t - u x t) / dx| +
            |aL| * |(u (x + dx) t - u x t) / dx - (u x t - u (x - dx) t) / dx|) / 2 := by
          gcongr; simpa [abs_mul] using abs_add_le
            ((aR - aL) * ((u (x + dx) t - u x t) / dx))
            (aL * ((u (x + dx) t - u x t) / dx - (u x t - u (x - dx) t) / dx))
      _ ≤ (La * dx * B + a_max * (2 * B * dx)) / 2 := by gcongr
      _ = (a_max * B + La * B / 2) * dx := by ring
  have heq := fv_mom_diff_eq (ρ (x - dx) t) (ρ x t) (ρ (x + dx) t) (u (x - dx) t) (u x t)
    (u (x + dx) t) (p (x - dx) t) (p x t) (p (x + dx) t) (φ (x - dx)) (φ x) (φ (x + dx))
    aL aR dx Ma ((ρ x (t + dt) * u x (t + dt) - ρ x t * u x t) / dt) (m_t t) (p_x x) (φ_x x)
    hdx.ne' hMa.ne'
  change pressureFVMomOp ρ u p φ aL aR x t dt dx Ma - _ = _ at heq
  rw [heq]
  have hMa2 : 0 < Ma ^ 2 := sq_pos_of_pos hMa
  let t0 := (ρ x (t + dt) * u x (t + dt) - ρ x t * u x t) / dt - m_t t
  let t1 := (p (x + dx) t - p (x - dx) t) / (2 * dx) - p_x x
  let t2 := (((ρ x t + ρ (x + dx) t) / 2) * ((φ (x + dx) - φ x) / dx) +
    ((ρ (x - dx) t + ρ x t) / 2) * ((φ x - φ (x - dx)) / dx)) / 2 - ρ x t * φ_x x
  let t3 := (aR * ((u (x + dx) t - u x t) / dx) - aL * ((u x t - u (x - dx) t) / dx)) / 2
  have htri : |t0 + (t1 + t2) / Ma ^ 2 - t3 / Ma| ≤
      |t0| + (|t1| + |t2|) / Ma ^ 2 + |t3| / Ma := by
    have h1 := abs_sub (t0 + (t1 + t2) / Ma ^ 2) (t3 / Ma)
    have h2 := abs_add_le t0 ((t1 + t2) / Ma ^ 2)
    have h3 := abs_add_le t1 t2
    rw [abs_div, abs_of_pos hMa2] at h2; rw [abs_div, abs_of_pos hMa] at h1
    have hd := div_le_div_of_nonneg_right h3 hMa2.le
    linarith only [h1, h2, hd]
  calc |t0 + (t1 + t2) / Ma ^ 2 - t3 / Ma|
      ≤ |t0| + (|t1| + |t2|) / Ma ^ 2 + |t3| / Ma := htri
    _ ≤ (B / 2) * dt + ((B / 3) * dx ^ 2 + (B ^ 2 + B ^ 2 / 3) * dx ^ 2) / Ma ^ 2 +
          ((a_max * B + La * B / 2) * dx) / Ma := by gcongr
    _ = _ := by ring

private lemma fv_en_combine_terms
    {s0 s1 s2 s3 s4 s5 s6 e0 c1 c2 c3 b1 b2 b3 b4 d1 d2 Ma dx : ℝ}
    (hMa : 0 ≤ Ma) (hc : 0 ≤ c1 + c2 + c3) (hd : 0 ≤ d1 + d2)
    (h0 : s0 ≤ e0) (h1 : s1 ≤ c1 * dx ^ 2) (h2 : s2 ≤ c2 * dx ^ 2)
    (h3 : s3 ≤ b1 * (Ma * dx)) (h4 : s4 ≤ b2 * (Ma * dx) + d1 * (dx ^ 2 / Ma))
    (h5 : s5 ≤ b3 * (Ma * dx) + c3 * dx ^ 2) (h6 : s6 ≤ b4 * (Ma * dx) + d2 * (dx ^ 2 / Ma)) :
    s0 + s1 + s2 + s3 + s4 + s5 + s6 ≤
      e0 + (b1 + b2 + b3 + b4) * (Ma * dx) +
        (c1 + c2 + c3 + (d1 + d2)) * (dx ^ 2 / Ma + dx ^ 2) := by
  have hdx2 : 0 ≤ dx ^ 2 := sq_nonneg dx
  have hdx2Ma : 0 ≤ dx ^ 2 / Ma := div_nonneg hdx2 hMa
  have hle1 : (c1 + c2 + c3) * dx ^ 2 ≤ (c1 + c2 + c3) * (dx ^ 2 / Ma + dx ^ 2) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hdx2Ma) hc
  have hle2 : (d1 + d2) * (dx ^ 2 / Ma) ≤ (d1 + d2) * (dx ^ 2 / Ma + dx ^ 2) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hdx2) hd
  linarith only [h0, h1, h2, h3, h4, h5, h6, hle1, hle2,
    show (b1 + b2 + b3 + b4) * (Ma * dx) =
      b1 * (Ma * dx) + b2 * (Ma * dx) + b3 * (Ma * dx) + b4 * (Ma * dx) by ring,
    show (c1 + c2 + c3 + (d1 + d2)) * (dx ^ 2 / Ma + dx ^ 2) =
      (c1 + c2 + c3) * (dx ^ 2 / Ma + dx ^ 2) + (d1 + d2) * (dx ^ 2 / Ma + dx ^ 2) by ring,
    show (c1 + c2 + c3) * dx ^ 2 = c1 * dx ^ 2 + c2 * dx ^ 2 + c3 * dx ^ 2 by ring,
    show (d1 + d2) * (dx ^ 2 / Ma) = d1 * (dx ^ 2 / Ma) + d2 * (dx ^ 2 / Ma) by ring]

private lemma fv_en_trunc_aux
    {ρ u E p : ℝ → ℝ → ℝ} {φ : ℝ → ℝ}
    {en_t en_tt ρ_x ρ_xx ρ_xxx u_x u_xx u_xxx p_x p_xx p_xxx φ_x φ_xx φ_xxx g' : ℝ → ℝ}
    {x t rx rt B K_lm a_min a_max La Ma dt dx aL aR : ℝ}
    (hB : 0 ≤ B) (hK : 0 ≤ K_lm) (hamin : 0 < a_min) (hamax : a_min ≤ a_max) (hLa : 0 ≤ La)
    (hMa : 0 < Ma) (hMa1 : Ma ≤ 1)
    (hdt : 0 < dt) (hdt_le : dt ≤ rt) (hdx : 0 < dx) (hdx_le : dx ≤ rx)
    (haL : a_min ≤ aL) (haL_le : aL ≤ a_max) (haR : a_min ≤ aR) (ha_diff : |aR - aL| ≤ La * dx)
    (hen_t : ∀ s ∈ Set.Icc t (t + rt),
      HasDerivAt (fun τ ↦ ρ x τ * E x τ) (en_t s) s ∧ HasDerivAt en_t (en_tt s) s ∧ |en_tt s| ≤ B)
    (hρ : C3Bd (fun z ↦ ρ z t) ρ_x ρ_xx ρ_xxx (Set.Icc (x - rx) (x + rx)) B)
    (hρB : ∀ y ∈ Set.Icc (x - rx) (x + rx), |ρ y t| ≤ B)
    (hu : C3Bd (fun z ↦ u z t) u_x u_xx u_xxx (Set.Icc (x - rx) (x + rx)) B)
    (huB : ∀ y ∈ Set.Icc (x - rx) (x + rx), |u y t| ≤ B)
    (hp : C3Bd (fun z ↦ p z t) p_x p_xx p_xxx (Set.Icc (x - rx) (x + rx)) B)
    (hpB : ∀ y ∈ Set.Icc (x - rx) (x + rx), |p y t| ≤ B)
    (hφ : C3Bd φ φ_x φ_xx φ_xxx (Set.Icc (x - rx) (x + rx)) B)
    (hLM : ∀ y ∈ Set.Icc (x - rx) (x + rx),
      HasDerivAt (fun z ↦ p_x z + ρ z t * φ_x z) (g' y) y ∧
        |p_x y + ρ y t * φ_x y| ≤ K_lm * Ma ^ 2 ∧ |g' y| ≤ K_lm * Ma ^ 2) :
    let Cr := B / 12 + 5 * B ^ 2 / 24
    let C_en1 := La * B ^ 2 / 2 + 3 * a_max * B ^ 2 / 2 +
      (B / a_min) * K_lm / 2 + (B / a_min + B * La / a_min ^ 2) * K_lm / 2 +
      B * K_lm / 2 + B ^ 2 * K_lm / (2 * a_min)
    let C_en2 := 5 * B ^ 2 / 3 + 31 * B ^ 3 / 12 + B * Cr / a_min +
      (B / a_min + B * La / a_min ^ 2) * Cr * rx / 2 +
      B * Cr * rx / 2 + B ^ 2 * Cr * rx / (2 * a_min)
    |pressureFVEnOp ρ u E p φ aL aR x t dt dx Ma -
        (en_t t + (p_x x * u x t + p x t * u_x x + ρ x t * u x t * φ_x x))| ≤
      (B / 2) * dt + C_en1 * (Ma * dx) + C_en2 * (dx ^ 2 / Ma + dx ^ 2) := by
  dsimp only
  have hIccX : Set.Icc (x - dx) (x + dx) ⊆ Set.Icc (x - rx) (x + rx) :=
    Set.Icc_subset_Icc (by linarith) (by linarith)
  have hx_mem : x ∈ Set.Icc (x - rx) (x + rx) := hIccX ⟨by linarith, by linarith⟩
  have hxp_mem : x + dx ∈ Set.Icc (x - rx) (x + rx) := hIccX ⟨by linarith, le_rfl⟩
  have hxm_mem : x - dx ∈ Set.Icc (x - rx) (x + rx) := hIccX ⟨le_rfl, by linarith⟩
  have hIccL : Set.Icc (x - dx) ((x - dx) + dx) ⊆ Set.Icc (x - rx) (x + rx) :=
    fun y hy ↦ hIccX ⟨hy.1, by linarith [hy.2]⟩
  have hIccR : Set.Icc x (x + dx) ⊆ Set.Icc (x - rx) (x + rx) :=
    fun y hy ↦ hIccX ⟨by linarith [hy.1], hy.2⟩
  have ha_max : 0 ≤ a_max := (hamin.trans_le hamax).le
  have haL_pos : 0 < aL := lt_of_lt_of_le hamin haL
  have haR_pos : 0 < aR := lt_of_lt_of_le hamin haR
  have h_e0 := fv_time_bound hdt hdt_le hen_t
  have hp_cd := centered_diff_bound hdx (hp.mono hIccX)
  have hu_cd := centered_diff_bound hdx (hu.mono hIccX)
  have hsrc := avg_src_center_bound hdx (hρ.mono hIccX) (hρB x hx_mem) (hφ.mono hIccX)
  have hduR := step_slope_bound hdx (fun y hy ↦ let h := hu y (hIccR hy); ⟨h.1, h.2.2.2.1⟩)
  have hduL : |(u x t - u (x - dx) t) / dx| ≤ B := by
    have hb := step_slope_bound (f := fun z ↦ u z t) (y₀ := x - dx) hdx
      (fun y hy ↦ let h := hu y (hIccL hy); ⟨h.1, h.2.2.2.1⟩)
    simpa [sub_add_cancel] using hb
  have hdφR := step_slope_bound hdx (fun y hy ↦ let h := hφ y (hIccR hy); ⟨h.1, h.2.2.2.1⟩)
  have hdφL : |(φ x - φ (x - dx)) / dx| ≤ B := by
    have hb := step_slope_bound (f := φ) (y₀ := x - dx) hdx
      (fun y hy ↦ let h := hφ y (hIccL hy); ⟨h.1, h.2.2.2.1⟩)
    simpa [sub_add_cancel] using hb
  have hdu_diffR := step_diff_bound hdx (fun y hy ↦ let h := hu y (hIccR hy); ⟨h.1, h.2.2.2.1⟩)
  have hdu_diffL : |u x t - u (x - dx) t| ≤ B * dx := by
    have hb := step_diff_bound (f := fun z ↦ u z t) (y₀ := x - dx) hdx
      (fun y hy ↦ let h := hu y (hIccL hy); ⟨h.1, h.2.2.2.1⟩)
    simpa [sub_add_cancel] using hb
  have hdρ_diffR := step_diff_bound hdx (fun y hy ↦ let h := hρ y (hIccR hy); ⟨h.1, h.2.2.2.1⟩)
  have hdρ_diffL : |ρ x t - ρ (x - dx) t| ≤ B * dx := by
    have hb := step_diff_bound (f := fun z ↦ ρ z t) (y₀ := x - dx) hdx
      (fun y hy ↦ let h := hρ y (hIccL hy); ⟨h.1, h.2.2.2.1⟩)
    simpa [sub_add_cancel] using hb
  have hdu2 := second_diff_bound hdx
    (fun y hy ↦ let h := hu y (hIccX hy); ⟨h.1, h.2.1, h.2.2.2.2.1⟩)
  have hmuR := avg_abs_bound (huB (x + dx) hxp_mem) (huB x hx_mem)
  have hmuL := avg_abs_bound (huB x hx_mem) (huB (x - dx) hxm_mem)
  have hmpR := avg_abs_bound (hpB (x + dx) hxp_mem) (hpB x hx_mem)
  have hmpL := avg_abs_bound (hpB x hx_mem) (hpB (x - dx) hxm_mem)
  have hmρR := avg_abs_bound (hρB (x + dx) hxp_mem) (hρB x hx_mem)
  have hmρL := avg_abs_bound (hρB x hx_mem) (hρB (x - dx) hxm_mem)
  have hcr_pu := cross_diff_bound hdx (hp.mono hIccX) (hu.mono hIccX)
  have hcr_uφ := cross_diff_bound hdx (hu.mono hIccX) (hφ.mono hIccX)
  have hp0 := hpB x hx_mem; have hu0 := huB x hx_mem; have hρ0 := hρB x hx_mem
  let dpR := (p (x + dx) t - p x t) / dx; let dpL := (p x t - p (x - dx) t) / dx
  let duR := (u (x + dx) t - u x t) / dx; let duL := (u x t - u (x - dx) t) / dx
  let dφR := (φ (x + dx) - φ x) / dx; let dφL := (φ x - φ (x - dx)) / dx
  let mpR := (p (x + dx) t + p x t) / 2; let mpL := (p x t + p (x - dx) t) / 2
  let muR := (u (x + dx) t + u x t) / 2; let muL := (u x t + u (x - dx) t) / 2
  let mρR := (ρ (x + dx) t + ρ x t) / 2; let mρL := (ρ x t + ρ (x - dx) t) / 2
  let resR := dpR + mρR * dφR; let resL := dpL + mρL * dφL
  let Cr := B / 12 + 5 * B ^ 2 / 24
  have h_e1 : |(mpR * muR - mpL * muL) / dx - (p_x x * u x t + p x t * u_x x)| ≤
      (5 * B ^ 2 / 3) * dx ^ 2 := by
    rw [show (mpR * muR - mpL * muL) / dx - (p_x x * u x t + p x t * u_x x) =
        p x t * ((u (x + dx) t - u (x - dx) t) / (2 * dx) - u_x x) +
          u x t * ((p (x + dx) t - p (x - dx) t) / (2 * dx) - p_x x) +
          ((p (x + dx) t - p x t) * (u (x + dx) t - u x t) -
            (p x t - p (x - dx) t) * (u x t - u (x - dx) t)) / (4 * dx) by
        dsimp [mpR, mpL, muR, muL]; field_simp [hdx.ne']; ring]
    have h1 := abs_add_le (p x t * ((u (x + dx) t - u (x - dx) t) / (2 * dx) - u_x x) +
      u x t * ((p (x + dx) t - p (x - dx) t) / (2 * dx) - p_x x))
      (((p (x + dx) t - p x t) * (u (x + dx) t - u x t) -
        (p x t - p (x - dx) t) * (u x t - u (x - dx) t)) / (4 * dx))
    have h2 := abs_add_le (p x t * ((u (x + dx) t - u (x - dx) t) / (2 * dx) - u_x x))
      (u x t * ((p (x + dx) t - p (x - dx) t) / (2 * dx) - p_x x))
    rw [abs_mul, abs_mul] at h2
    have hm1 : |p x t| * |(u (x + dx) t - u (x - dx) t) / (2 * dx) - u_x x| ≤
        B * ((B / 3) * dx ^ 2) := mul_le_mul hp0 hu_cd (abs_nonneg _) hB
    have hm2 : |u x t| * |(p (x + dx) t - p (x - dx) t) / (2 * dx) - p_x x| ≤
        B * ((B / 3) * dx ^ 2) := mul_le_mul hu0 hp_cd (abs_nonneg _) hB
    linarith only [h1, h2, hm1, hm2, hcr_pu,
      show B * ((B / 3) * dx ^ 2) + B * ((B / 3) * dx ^ 2) + B ^ 2 * dx ^ 2 =
        (5 * B ^ 2 / 3) * dx ^ 2 by ring]
  have h_e2 : |(muR * mρR * dφR + muL * mρL * dφL) / 2 - ρ x t * u x t * φ_x x| ≤
      (31 * B ^ 3 / 12) * dx ^ 2 := by
    rw [show (muR * mρR * dφR + muL * mρL * dφL) / 2 - ρ x t * u x t * φ_x x =
        u x t * ((((ρ x t + ρ (x + dx) t) / 2) * dφR +
            ((ρ (x - dx) t + ρ x t) / 2) * dφL) / 2 - ρ x t * φ_x x) +
          ρ x t * (((u (x + dx) t - u x t) * (φ (x + dx) - φ x) -
            (u x t - u (x - dx) t) * (φ x - φ (x - dx))) / (4 * dx)) +
          ((u (x + dx) t - u x t) * (ρ (x + dx) t - ρ x t) * dφR +
            (u x t - u (x - dx) t) * (ρ x t - ρ (x - dx) t) * dφL) / 8 by
        dsimp [muR, muL, mρR, mρL, dφR, dφL]; field_simp [hdx.ne']; ring]
    have hrem : |((u (x + dx) t - u x t) * (ρ (x + dx) t - ρ x t) * dφR +
          (u x t - u (x - dx) t) * (ρ x t - ρ (x - dx) t) * dφL) / 8| ≤
        (B ^ 3 / 4) * dx ^ 2 := by
      rw [abs_div, show |(8 : ℝ)| = 8 by norm_num]
      calc _ ≤ (|u (x + dx) t - u x t| * |ρ (x + dx) t - ρ x t| * |dφR| +
              |u x t - u (x - dx) t| * |ρ x t - ρ (x - dx) t| * |dφL|) / 8 := by
            gcongr; exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_mul, abs_mul])
        _ ≤ ((B * dx) * (B * dx) * B + (B * dx) * (B * dx) * B) / 8 := by gcongr
        _ = (B ^ 3 / 4) * dx ^ 2 := by ring
    have h1 := abs_add_le
      (u x t * ((((ρ x t + ρ (x + dx) t) / 2) * dφR +
          ((ρ (x - dx) t + ρ x t) / 2) * dφL) / 2 - ρ x t * φ_x x) +
        ρ x t * (((u (x + dx) t - u x t) * (φ (x + dx) - φ x) -
          (u x t - u (x - dx) t) * (φ x - φ (x - dx))) / (4 * dx)))
      (((u (x + dx) t - u x t) * (ρ (x + dx) t - ρ x t) * dφR +
        (u x t - u (x - dx) t) * (ρ x t - ρ (x - dx) t) * dφL) / 8)
    have h2 := abs_add_le
      (u x t * ((((ρ x t + ρ (x + dx) t) / 2) * dφR +
          ((ρ (x - dx) t + ρ x t) / 2) * dφL) / 2 - ρ x t * φ_x x))
      (ρ x t * (((u (x + dx) t - u x t) * (φ (x + dx) - φ x) -
        (u x t - u (x - dx) t) * (φ x - φ (x - dx))) / (4 * dx)))
    rw [abs_mul, abs_mul] at h2
    have hm1 := mul_le_mul hu0 hsrc (abs_nonneg _) hB
    have hm2 := mul_le_mul hρ0 hcr_uφ (abs_nonneg _) hB
    linarith only [h1, h2, hm1, hm2, hrem,
      show B * ((B ^ 2 + B ^ 2 / 3) * dx ^ 2) + B * (B ^ 2 * dx ^ 2) + (B ^ 3 / 4) * dx ^ 2 =
        (31 * B ^ 3 / 12) * dx ^ 2 by ring]
  have h_e3 : |Ma * ((aR * muR * duR - aL * muL * duL) / 2)| ≤
      (La * B ^ 2 / 2 + 3 * a_max * B ^ 2 / 2) * (Ma * dx) := by
    have hmu_diff : |muR - muL| ≤ B * dx := by
      rw [show muR - muL = (u (x + dx) t - u (x - dx) t) / 2 by dsimp [muR, muL]; ring,
        abs_div, abs_two]
      have hm := mvt_slope_bound (by linarith : x - dx < x + dx)
        (fun y hy ↦ let h := hu y (hIccX hy); ⟨h.1, h.2.2.2.1⟩)
      linarith only [hm, show x + dx - (x - dx) = 2 * dx by ring]
    have haL_abs : |aL| ≤ a_max := (abs_of_nonneg haL_pos.le).trans_le haL_le
    rw [abs_mul, abs_of_pos hMa, abs_div, abs_two,
      show aR * muR * duR - aL * muL * duL =
        (aR - aL) * muR * duR + aL * (muR - muL) * duR + aL * muL * (duR - duL) by ring]
    have h1 := abs_add_le ((aR - aL) * muR * duR + aL * (muR - muL) * duR) (aL * muL * (duR - duL))
    have h2 := abs_add_le ((aR - aL) * muR * duR) (aL * (muR - muL) * duR)
    simp only [abs_mul] at h1 h2
    calc Ma * (|(aR - aL) * muR * duR + aL * (muR - muL) * duR + aL * muL * (duR - duL)| / 2)
        ≤ Ma * ((|aR - aL| * |muR| * |duR| + |aL| * |muR - muL| * |duR| +
            |aL| * |muL| * |duR - duL|) / 2) := by gcongr; linarith only [h1, h2]
      _ ≤ Ma * ((La * dx * B * B + a_max * (B * dx) * B + a_max * B * (2 * B * dx)) / 2) := by
          gcongr
      _ = _ := by ring
  have hresR_mid : |resR - (p_x (x + dx / 2) + ρ (x + dx / 2) t * φ_x (x + dx / 2))| ≤
      Cr * dx ^ 2 := by
    simpa [resR, dpR, mρR, dφR, add_comm (ρ x t) (ρ (x + dx) t)] using
      fv_res_midpoint_bound hdx hB (hρ.mono hIccR) (fun y hy ↦ hρB y (hIccR hy))
        (hp.mono hIccR) (hφ.mono hIccR)
  have hresL_mid : |resL - (p_x (x - dx / 2) + ρ (x - dx / 2) t * φ_x (x - dx / 2))| ≤
      Cr * dx ^ 2 := by
    simpa [resL, dpL, mρL, dφL, show (x - dx) + dx = x by ring,
      show (x - dx) + dx / 2 = x - dx / 2 by ring] using
      fv_res_midpoint_bound (y₀ := x - dx) hdx hB (hρ.mono hIccL) (fun y hy ↦ hρB y (hIccL hy))
        (hp.mono hIccL) (hφ.mono hIccL)
  have hresR : |resR| ≤ K_lm * Ma ^ 2 + Cr * dx ^ 2 := by
    have hg := (hLM (x + dx / 2) (hIccX ⟨by linarith, by linarith⟩)).2.1
    linarith only [hg, hresR_mid,
      abs_sub_abs_le_abs_sub resR (p_x (x + dx / 2) + ρ (x + dx / 2) t * φ_x (x + dx / 2))]
  have hresL : |resL| ≤ K_lm * Ma ^ 2 + Cr * dx ^ 2 := by
    have hg := (hLM (x - dx / 2) (hIccX ⟨by linarith, by linarith⟩)).2.1
    linarith only [hg, hresL_mid,
      abs_sub_abs_le_abs_sub resL (p_x (x - dx / 2) + ρ (x - dx / 2) t * φ_x (x - dx / 2))]
  have hres_diff : |resR - resL| ≤ K_lm * Ma ^ 2 * dx + 2 * Cr * dx ^ 2 := by
    have hg_diff : |(p_x (x + dx / 2) + ρ (x + dx / 2) t * φ_x (x + dx / 2)) -
        (p_x (x - dx / 2) + ρ (x - dx / 2) t * φ_x (x - dx / 2))| ≤ K_lm * Ma ^ 2 * dx := by
      have hm := mvt_slope_bound (by linarith : x - dx / 2 < x + dx / 2)
        (fun y hy ↦ let h := hLM y (hIccX ⟨by linarith [hy.1], by linarith [hy.2]⟩); ⟨h.1, h.2.2⟩)
      linarith only [hm, show x + dx / 2 - (x - dx / 2) = dx by ring]
    let gR := p_x (x + dx / 2) + ρ (x + dx / 2) t * φ_x (x + dx / 2)
    let gL := p_x (x - dx / 2) + ρ (x - dx / 2) t * φ_x (x - dx / 2)
    rw [show resR - resL = (resR - gR) + (gR - gL) - (resL - gL) by ring]
    linarith only [hresR_mid, hresL_mid, hg_diff,
      abs_sub ((resR - gR) + (gR - gL)) (resL - gL), abs_add_le (resR - gR) (gR - gL)]
  have hCr_nn : 0 ≤ Cr := by positivity
  have hdx3 : dx ^ 3 ≤ rx * dx ^ 2 := by
    calc dx ^ 3 = dx * dx ^ 2 := by ring
      _ ≤ rx * dx ^ 2 := by gcongr
  have h_e4 : |(1 / (2 * Ma)) * ((mpR / aR) * resR - (mpL / aL) * resL)| ≤
      ((B / a_min) * K_lm / 2 + (B / a_min + B * La / a_min ^ 2) * K_lm / 2) * (Ma * dx) +
        (B * Cr / a_min + (B / a_min + B * La / a_min ^ 2) * Cr * rx / 2) * (dx ^ 2 / Ma) := by
    have hmp_diff : |mpR - mpL| ≤ B * dx := by
      rw [show mpR - mpL = (p (x + dx) t - p (x - dx) t) / 2 by dsimp [mpR, mpL]; ring,
        abs_div, abs_two]
      have hm := mvt_slope_bound (by linarith : x - dx < x + dx)
        (fun y hy ↦ let h := hp y (hIccX hy); ⟨h.1, h.2.2.2.1⟩)
      linarith only [hm, show x + dx - (x - dx) = 2 * dx by ring]
    have hcoeff : |mpR / aR - mpL / aL| ≤ (B / a_min + B * La / a_min ^ 2) * dx := by
      rw [show mpR / aR - mpL / aL = (mpR - mpL) / aR + mpL * (aL - aR) / (aR * aL) by
          field_simp [haR_pos.ne', haL_pos.ne']; ring]
      have haRL : a_min ^ 2 ≤ aR * aL := by nlinarith only [hamin, haR, haL]
      have h1 := abs_add_le ((mpR - mpL) / aR) (mpL * (aL - aR) / (aR * aL))
      rw [abs_div, abs_of_pos haR_pos, abs_div, abs_of_pos (mul_pos haR_pos haL_pos),
        abs_mul, abs_sub_comm aL aR] at h1
      have hd1 := div_le_div₀ (by positivity) hmp_diff hamin haR
      have hd2 := div_le_div₀ (by positivity) (mul_le_mul hmpL ha_diff (abs_nonneg _) hB)
        (sq_pos_of_pos hamin) haRL
      linarith only [h1, hd1, hd2,
        show (B * dx) / a_min + B * (La * dx) / a_min ^ 2 =
          (B / a_min + B * La / a_min ^ 2) * dx by ring]
    have hresL_rx : |resL| * dx ≤ K_lm * Ma ^ 2 * dx + Cr * rx * dx ^ 2 := by
      calc |resL| * dx ≤ (K_lm * Ma ^ 2 + Cr * dx ^ 2) * dx := by gcongr
        _ = K_lm * Ma ^ 2 * dx + Cr * dx * dx ^ 2 := by ring
        _ ≤ K_lm * Ma ^ 2 * dx + Cr * rx * dx ^ 2 := by gcongr
    rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * Ma)),
      show (mpR / aR) * resR - (mpL / aL) * resL =
        (mpR / aR) * (resR - resL) + (mpR / aR - mpL / aL) * resL by ring]
    have h1 := abs_add_le ((mpR / aR) * (resR - resL)) ((mpR / aR - mpL / aL) * resL)
    rw [abs_mul, abs_mul, abs_div, abs_of_pos haR_pos] at h1
    have ht1 : (|mpR| / aR) * |resR - resL| ≤
        (B / a_min) * (K_lm * Ma ^ 2 * dx + 2 * Cr * dx ^ 2) :=
      mul_le_mul (div_le_div₀ hB hmpR hamin haR) hres_diff (abs_nonneg _) (by positivity)
    have ht2 : |mpR / aR - mpL / aL| * |resL| ≤
        (B / a_min + B * La / a_min ^ 2) * (K_lm * Ma ^ 2 * dx + Cr * rx * dx ^ 2) := by
      calc |mpR / aR - mpL / aL| * |resL|
          ≤ ((B / a_min + B * La / a_min ^ 2) * dx) * |resL| := by gcongr
        _ = (B / a_min + B * La / a_min ^ 2) * (|resL| * dx) := by ring
        _ ≤ _ := by gcongr
    calc (1 / (2 * Ma)) * _ ≤ (1 / (2 * Ma)) *
          ((B / a_min) * (K_lm * Ma ^ 2 * dx + 2 * Cr * dx ^ 2) +
            (B / a_min + B * La / a_min ^ 2) * (K_lm * Ma ^ 2 * dx + Cr * rx * dx ^ 2)) := by
          gcongr; linarith only [h1, ht1, ht2]
      _ = _ := by field_simp [hMa.ne']; ring
  have h_e5 : |(dx / 4) * (duR * resR - duL * resL)| ≤
      (B * K_lm / 2) * (Ma * dx) + (B * Cr * rx / 2) * dx ^ 2 := by
    have hMa2_le : Ma ^ 2 ≤ Ma := by nlinarith only [hMa, hMa1]
    rw [abs_mul, abs_of_pos (by positivity : 0 < dx / 4)]
    have h1 := abs_sub (duR * resR) (duL * resL)
    rw [abs_mul, abs_mul] at h1
    have hm1 := mul_le_mul hduR (le_refl |resR|) (abs_nonneg resR) hB
    have hm2 := mul_le_mul hduL (le_refl |resL|) (abs_nonneg resL) hB
    calc (dx / 4) * |duR * resR - duL * resL| ≤ (dx / 4) * (B * |resR| + B * |resL|) := by
          gcongr; linarith only [h1, hm1, hm2]
      _ ≤ (dx / 4) * (B * (K_lm * Ma ^ 2 + Cr * dx ^ 2) + B * (K_lm * Ma ^ 2 + Cr * dx ^ 2)) := by
          gcongr
      _ = (B * K_lm / 2) * (Ma ^ 2 * dx) + (B * Cr / 2) * dx ^ 3 := by ring
      _ ≤ (B * K_lm / 2) * (Ma * dx) + (B * Cr / 2) * (rx * dx ^ 2) := by gcongr
      _ = _ := by ring
  have h_e6 : |(dx / (4 * Ma)) * ((mρR * dφR / aR) * resR + (mρL * dφL / aL) * resL)| ≤
      (B ^ 2 * K_lm / (2 * a_min)) * (Ma * dx) +
        (B ^ 2 * Cr * rx / (2 * a_min)) * (dx ^ 2 / Ma) := by
    have hcR : |mρR * dφR / aR| ≤ B ^ 2 / a_min := by
      rw [abs_div, abs_of_pos haR_pos, abs_mul, show B ^ 2 / a_min = (B * B) / a_min by ring]
      exact div_le_div₀ (by positivity) (mul_le_mul hmρR hdφR (abs_nonneg _) hB) hamin haR
    have hcL : |mρL * dφL / aL| ≤ B ^ 2 / a_min := by
      rw [abs_div, abs_of_pos haL_pos, abs_mul, show B ^ 2 / a_min = (B * B) / a_min by ring]
      exact div_le_div₀ (by positivity) (mul_le_mul hmρL hdφL (abs_nonneg _) hB) hamin haL
    rw [abs_mul, abs_of_pos (by positivity : 0 < dx / (4 * Ma))]
    have h1 := abs_add_le ((mρR * dφR / aR) * resR) ((mρL * dφL / aL) * resL)
    rw [abs_mul, abs_mul] at h1
    have hm1 := mul_le_mul hcR (le_refl |resR|) (abs_nonneg resR) (by positivity)
    have hm2 := mul_le_mul hcL (le_refl |resL|) (abs_nonneg resL) (by positivity)
    calc (dx / (4 * Ma)) * |(mρR * dφR / aR) * resR + (mρL * dφL / aL) * resL|
        ≤ (dx / (4 * Ma)) * ((B ^ 2 / a_min) * |resR| + (B ^ 2 / a_min) * |resL|) := by
          gcongr; linarith only [h1, hm1, hm2]
      _ ≤ (dx / (4 * Ma)) * ((B ^ 2 / a_min) * (K_lm * Ma ^ 2 + Cr * dx ^ 2) +
            (B ^ 2 / a_min) * (K_lm * Ma ^ 2 + Cr * dx ^ 2)) := by gcongr
      _ = (B ^ 2 * K_lm / (2 * a_min)) * (Ma * dx) +
            (B ^ 2 * Cr / (2 * a_min)) * (dx ^ 3 / Ma) := by
          field_simp [hMa.ne', hamin.ne']; ring
      _ ≤ (B ^ 2 * K_lm / (2 * a_min)) * (Ma * dx) +
            (B ^ 2 * Cr / (2 * a_min)) * (rx * dx ^ 2 / Ma) := by gcongr
      _ = _ := by ring
  have heq := fv_en_diff_eq (ρ (x - dx) t) (ρ x t) (ρ (x + dx) t) (u (x - dx) t) (u x t)
    (u (x + dx) t) (p (x - dx) t) (p x t) (p (x + dx) t) (φ (x - dx)) (φ x) (φ (x + dx))
    aL aR dx Ma ((ρ x (t + dt) * E x (t + dt) - ρ x t * E x t) / dt) (en_t t)
    (p_x x) (u_x x) (φ_x x) hdx.ne' hMa.ne' haL_pos.ne' haR_pos.ne'
  change pressureFVEnOp ρ u E p φ aL aR x t dt dx Ma - _ = _ at heq
  rw [heq]
  have htri : ∀ a0 a1 a2 a3 a4 a5 a6 : ℝ,
      |a0 + a1 + a2 - a3 - a4 + a5 - a6| ≤ |a0| + |a1| + |a2| + |a3| + |a4| + |a5| + |a6| :=
    fun a0 a1 a2 a3 a4 a5 a6 ↦ by
      have h1 := abs_sub (a0 + a1 + a2 - a3 - a4 + a5) a6
      have h2 := abs_add_le (a0 + a1 + a2 - a3 - a4) a5
      have h3 := abs_sub (a0 + a1 + a2 - a3) a4
      have h4 := abs_sub (a0 + a1 + a2) a3
      have h5 := abs_add_le (a0 + a1) a2
      have h6 := abs_add_le a0 a1
      linarith only [h1, h2, h3, h4, h5, h6]
  refine (htri _ _ _ _ _ _ _).trans ?_
  dsimp only [dpR, dpL, duR, duL, dφR, dφL, mpR, mpL, muR, muL, mρR, mρL, resR, resL]
    at h_e1 h_e2 h_e3 h_e4 h_e5 h_e6
  have hrx : 0 < rx := hdx.trans_le hdx_le
  refine (fv_en_combine_terms hMa.le (by positivity) (by positivity)
    h_e0 h_e1 h_e2 h_e3 h_e4 h_e5 h_e6).trans_eq ?_
  dsimp only [Cr]; ring

private lemma fv_trunc_regime_bound
    {ρ u E p : ℝ → ℝ → ℝ} {φ : ℝ → ℝ}
    {m_t m_tt en_t en_tt ρ_x ρ_xx ρ_xxx u_x u_xx u_xxx p_x p_xx p_xxx φ_x φ_xx φ_xxx
      g' : ℝ → ℝ}
    {x t rx rt B K_lm a_min a_max La Ma dt dx aL aR : ℝ}
    (hB : 0 ≤ B) (hK : 0 ≤ K_lm) (hamin : 0 < a_min) (hamax : a_min ≤ a_max)
    (hLa : 0 ≤ La) (hMa : 0 < Ma) (hMa1 : Ma ≤ 1)
    (hdt : 0 < dt) (hdt_le : dt ≤ rt) (hdx : 0 < dx) (hdx_le : dx ≤ rx)
    (haL : a_min ≤ aL) (haL_le : aL ≤ a_max) (haR : a_min ≤ aR) (ha_diff : |aR - aL| ≤ La * dx)
    (hm_t : ∀ s ∈ Set.Icc t (t + rt),
      HasDerivAt (fun τ ↦ ρ x τ * u x τ) (m_t s) s ∧ HasDerivAt m_t (m_tt s) s ∧ |m_tt s| ≤ B)
    (hen_t : ∀ s ∈ Set.Icc t (t + rt),
      HasDerivAt (fun τ ↦ ρ x τ * E x τ) (en_t s) s ∧ HasDerivAt en_t (en_tt s) s ∧ |en_tt s| ≤ B)
    (hρ : C3Bd (fun z ↦ ρ z t) ρ_x ρ_xx ρ_xxx (Set.Icc (x - rx) (x + rx)) B)
    (hρB : ∀ y ∈ Set.Icc (x - rx) (x + rx), |ρ y t| ≤ B)
    (hu : C3Bd (fun z ↦ u z t) u_x u_xx u_xxx (Set.Icc (x - rx) (x + rx)) B)
    (huB : ∀ y ∈ Set.Icc (x - rx) (x + rx), |u y t| ≤ B)
    (hp : C3Bd (fun z ↦ p z t) p_x p_xx p_xxx (Set.Icc (x - rx) (x + rx)) B)
    (hpB : ∀ y ∈ Set.Icc (x - rx) (x + rx), |p y t| ≤ B)
    (hφ : C3Bd φ φ_x φ_xx φ_xxx (Set.Icc (x - rx) (x + rx)) B)
    (hLM : ∀ y ∈ Set.Icc (x - rx) (x + rx),
      HasDerivAt (fun z ↦ p_x z + ρ z t * φ_x z) (g' y) y ∧
        |p_x y + ρ y t * φ_x y| ≤ K_lm * Ma ^ 2 ∧ |g' y| ≤ K_lm * Ma ^ 2) :
    let C_mom := B / 2 + (a_max * B + La * B / 2) + (B / 3 + B ^ 2 + B ^ 2 / 3)
    let Cr := B / 12 + 5 * B ^ 2 / 24
    let C_en1 := La * B ^ 2 / 2 + 3 * a_max * B ^ 2 / 2 +
      (B / a_min) * K_lm / 2 + (B / a_min + B * La / a_min ^ 2) * K_lm / 2 +
      B * K_lm / 2 + B ^ 2 * K_lm / (2 * a_min)
    let C_en2 := 5 * B ^ 2 / 3 + 31 * B ^ 3 / 12 + B * Cr / a_min +
      (B / a_min + B * La / a_min ^ 2) * Cr * rx / 2 +
      B * Cr * rx / 2 + B ^ 2 * Cr * rx / (2 * a_min)
    let C_en := B / 2 + C_en1 + 2 * C_en2
    (dx ≤ Ma →
      |pressureFVMomOp ρ u p φ aL aR x t dt dx Ma -
          (m_t t + (p_x x + ρ x t * φ_x x) / Ma ^ 2)| ≤ C_mom * (dt + dx / Ma)) ∧
    (dx ≤ Ma ^ 2 →
      |pressureFVEnOp ρ u E p φ aL aR x t dt dx Ma -
          (en_t t + (p_x x * u x t + p x t * u_x x + ρ x t * u x t * φ_x x))| ≤
        C_en * (dt + Ma * dx)) := by
  dsimp only
  have ha_max : 0 ≤ a_max := (hamin.trans_le hamax).le
  have hm_bd := fv_mom_trunc_aux hamin hamax hLa hMa hdt hdt_le hdx hdx_le haL haL_le
    ha_diff hm_t hρ hρB hu hp hφ
  have he_bd := fv_en_trunc_aux hB hK hamin hamax hLa hMa hMa1 hdt hdt_le hdx hdx_le
    haL haL_le haR ha_diff hen_t hρ hρB hu huB hp hpB hφ hLM
  dsimp only at he_bd
  refine ⟨fun hdxMa ↦ ?_, fun hdxMa2 ↦ ?_⟩
  · have hq : dx ^ 2 / Ma ^ 2 ≤ dx / Ma := by
      have h1 : dx / Ma ≤ 1 := (div_le_one hMa).mpr hdxMa
      calc dx ^ 2 / Ma ^ 2 = (dx / Ma) * (dx / Ma) := by ring
        _ ≤ (dx / Ma) * 1 := by gcongr
        _ = dx / Ma := by ring
    have hc0 : 0 ≤ a_max * B + La * B / 2 := by positivity
    have hc2 : 0 ≤ B / 3 + B ^ 2 + B ^ 2 / 3 := by positivity
    have hb2 : 0 ≤ B / 2 := by positivity
    have hdxMa_nn : 0 ≤ dx / Ma := div_nonneg hdx.le hMa.le
    calc |pressureFVMomOp ρ u p φ aL aR x t dt dx Ma - (m_t t + (p_x x + ρ x t * φ_x x) / Ma ^ 2)|
        ≤ (B / 2) * dt + (a_max * B + La * B / 2) * (dx / Ma) +
            (B / 3 + B ^ 2 + B ^ 2 / 3) * (dx ^ 2 / Ma ^ 2) := hm_bd
      _ ≤ (B / 2) * dt + (a_max * B + La * B / 2) * (dx / Ma) +
            (B / 3 + B ^ 2 + B ^ 2 / 3) * (dx / Ma) := by gcongr
      _ ≤ _ := by nlinarith only [hdt, hdxMa_nn, hc0, hc2, hb2]
  · have hq1 : dx ^ 2 / Ma ≤ Ma * dx := by
      have h1 : dx / Ma ≤ Ma := (div_le_iff₀ hMa).mpr (by linarith [show Ma * Ma = Ma ^ 2 by ring])
      calc dx ^ 2 / Ma = (dx / Ma) * dx := by ring
        _ ≤ Ma * dx := by gcongr
    have hMa2_le : Ma ^ 2 ≤ Ma := by nlinarith only [hMa, hMa1]
    have hq2 : dx ^ 2 ≤ Ma * dx := by nlinarith only [hdx, hdxMa2, hMa2_le]
    have hCr_nn : 0 ≤ B / 12 + 5 * B ^ 2 / 24 := by positivity
    have hrx : 0 ≤ rx := (hdx.trans_le hdx_le).le
    have hc1 : 0 ≤ La * B ^ 2 / 2 + 3 * a_max * B ^ 2 / 2 +
        (B / a_min) * K_lm / 2 + (B / a_min + B * La / a_min ^ 2) * K_lm / 2 +
        B * K_lm / 2 + B ^ 2 * K_lm / (2 * a_min) := by positivity
    have hc2 : 0 ≤ 5 * B ^ 2 / 3 + 31 * B ^ 3 / 12 + B * (B / 12 + 5 * B ^ 2 / 24) / a_min +
        (B / a_min + B * La / a_min ^ 2) * (B / 12 + 5 * B ^ 2 / 24) * rx / 2 +
        B * (B / 12 + 5 * B ^ 2 / 24) * rx / 2 +
        B ^ 2 * (B / 12 + 5 * B ^ 2 / 24) * rx / (2 * a_min) := by positivity
    have hb2 : 0 ≤ B / 2 := by positivity
    have hMadx_nn : 0 ≤ Ma * dx := mul_nonneg hMa.le hdx.le
    calc |pressureFVEnOp ρ u E p φ aL aR x t dt dx Ma -
          (en_t t + (p_x x * u x t + p x t * u_x x + ρ x t * u x t * φ_x x))|
        ≤ (B / 2) * dt + _ * (Ma * dx) + _ * (dx ^ 2 / Ma + dx ^ 2) := he_bd
      _ ≤ (B / 2) * dt + _ * (Ma * dx) + _ * (Ma * dx + Ma * dx) := by gcongr
      _ ≤ _ := by nlinarith only [hdt, hMadx_nn, hc1, hc2, hb2]

/-- Low-Mach consistency of the pressure finite-volume discretization (`O(dt) + O(dx / Ma)` in
momentum and `O(dt) + O(Ma * dx)` in energy when `dx ≤ Ma ^ 2`) for a `Ma`-indexed family of
smooth flows satisfying uniform `C^2`/`C^3` bounds and `p_x Ma + ρ Ma * φ_x = O(Ma ^ 2)`. -/
theorem pressure_lowMach_truncation
    {ρ u E p : ℝ → ℝ → ℝ → ℝ} {φ : ℝ → ℝ}
    {m_t m_tt en_t en_tt ρ_x ρ_xx ρ_xxx u_x u_xx u_xxx p_x p_xx p_xxx g' : ℝ → ℝ → ℝ}
    {φ_x φ_xx φ_xxx : ℝ → ℝ}
    {x t rx rt B K_lm a_min a_max La : ℝ}
    (hrx : 0 < rx) (hrt : 0 < rt) (hB : 0 ≤ B) (hK : 0 ≤ K_lm)
    (hamin : 0 < a_min) (hamax : a_min ≤ a_max) (hLa : 0 ≤ La)
    (hm_t : ∀ Ma ∈ Set.Ioc 0 1, ∀ s ∈ Set.Icc t (t + rt),
      HasDerivAt (fun τ ↦ ρ Ma x τ * u Ma x τ) (m_t Ma s) s ∧
        HasDerivAt (m_t Ma) (m_tt Ma s) s ∧ |m_tt Ma s| ≤ B)
    (hen_t : ∀ Ma ∈ Set.Ioc 0 1, ∀ s ∈ Set.Icc t (t + rt),
      HasDerivAt (fun τ ↦ ρ Ma x τ * E Ma x τ) (en_t Ma s) s ∧
        HasDerivAt (en_t Ma) (en_tt Ma s) s ∧ |en_tt Ma s| ≤ B)
    (hρ : ∀ Ma ∈ Set.Ioc 0 1, ∀ y ∈ Set.Icc (x - rx) (x + rx),
      HasDerivAt (fun z ↦ ρ Ma z t) (ρ_x Ma y) y ∧
        HasDerivAt (ρ_x Ma) (ρ_xx Ma y) y ∧ HasDerivAt (ρ_xx Ma) (ρ_xxx Ma y) y ∧
        |ρ Ma y t| ≤ B ∧ |ρ_x Ma y| ≤ B ∧ |ρ_xx Ma y| ≤ B ∧ |ρ_xxx Ma y| ≤ B)
    (hu : ∀ Ma ∈ Set.Ioc 0 1, ∀ y ∈ Set.Icc (x - rx) (x + rx),
      HasDerivAt (fun z ↦ u Ma z t) (u_x Ma y) y ∧
        HasDerivAt (u_x Ma) (u_xx Ma y) y ∧ HasDerivAt (u_xx Ma) (u_xxx Ma y) y ∧
        |u Ma y t| ≤ B ∧ |u_x Ma y| ≤ B ∧ |u_xx Ma y| ≤ B ∧ |u_xxx Ma y| ≤ B)
    (hp : ∀ Ma ∈ Set.Ioc 0 1, ∀ y ∈ Set.Icc (x - rx) (x + rx),
      HasDerivAt (fun z ↦ p Ma z t) (p_x Ma y) y ∧
        HasDerivAt (p_x Ma) (p_xx Ma y) y ∧ HasDerivAt (p_xx Ma) (p_xxx Ma y) y ∧
        |p Ma y t| ≤ B ∧ |p_x Ma y| ≤ B ∧ |p_xx Ma y| ≤ B ∧ |p_xxx Ma y| ≤ B)
    (hφ : ∀ y ∈ Set.Icc (x - rx) (x + rx),
      HasDerivAt φ (φ_x y) y ∧ HasDerivAt φ_x (φ_xx y) y ∧ HasDerivAt φ_xx (φ_xxx y) y ∧
        |φ_x y| ≤ B ∧ |φ_xx y| ≤ B ∧ |φ_xxx y| ≤ B)
    (hLM : ∀ Ma ∈ Set.Ioc 0 1, ∀ y ∈ Set.Icc (x - rx) (x + rx),
      HasDerivAt (fun z ↦ p_x Ma z + ρ Ma z t * φ_x z) (g' Ma y) y ∧
        |p_x Ma y + ρ Ma y t * φ_x y| ≤ K_lm * Ma ^ 2 ∧ |g' Ma y| ≤ K_lm * Ma ^ 2) :
    let pdeMom : ℝ → ℝ := fun Ma ↦ m_t Ma t + (p_x Ma x + ρ Ma x t * φ_x x) / Ma ^ 2
    let pdeEn : ℝ → ℝ := fun Ma ↦
      en_t Ma t + (p_x Ma x * u Ma x t + p Ma x t * u_x Ma x + ρ Ma x t * u Ma x t * φ_x x)
    ∃ C_mom C_en : ℝ, 0 ≤ C_mom ∧ 0 ≤ C_en ∧
      ∀ Ma ∈ Set.Ioc 0 1, ∀ dt ∈ Set.Ioc 0 rt, ∀ dx ∈ Set.Ioc 0 rx, ∀ aL aR : ℝ,
        a_min ≤ aL → aL ≤ a_max → a_min ≤ aR → aR ≤ a_max → |aR - aL| ≤ La * dx →
        (dx ≤ Ma →
          |pressureFVMomOp (ρ Ma) (u Ma) (p Ma) φ aL aR x t dt dx Ma - pdeMom Ma| ≤
            C_mom * (dt + dx / Ma)) ∧
        (dx ≤ Ma ^ 2 →
          |pressureFVEnOp (ρ Ma) (u Ma) (E Ma) (p Ma) φ aL aR x t dt dx Ma - pdeEn Ma| ≤
            C_en * (dt + Ma * dx)) := by
  dsimp only
  have _ := hrt
  have ha_max : 0 ≤ a_max := (hamin.trans_le hamax).le
  let Cr := B / 12 + 5 * B ^ 2 / 24
  have hCr : 0 ≤ Cr := by positivity
  let C_mom := B / 2 + (a_max * B + La * B / 2) + (B / 3 + B ^ 2 + B ^ 2 / 3)
  let C_en1 := La * B ^ 2 / 2 + 3 * a_max * B ^ 2 / 2 +
    (B / a_min) * K_lm / 2 + (B / a_min + B * La / a_min ^ 2) * K_lm / 2 +
    B * K_lm / 2 + B ^ 2 * K_lm / (2 * a_min)
  let C_en2 := 5 * B ^ 2 / 3 + 31 * B ^ 3 / 12 + B * Cr / a_min +
    (B / a_min + B * La / a_min ^ 2) * Cr * rx / 2 + B * Cr * rx / 2 + B ^ 2 * Cr * rx / (2 * a_min)
  refine ⟨C_mom, B / 2 + C_en1 + 2 * C_en2, by positivity, by positivity, fun Ma hMa dt hdt dx hdx
    aL aR haL haL_le haR _ ha_diff ↦ ?_⟩
  exact fv_trunc_regime_bound hB hK hamin hamax hLa hMa.1 hMa.2 hdt.1 hdt.2 hdx.1 hdx.2
    haL haL_le haR ha_diff (hm_t Ma hMa) (hen_t Ma hMa)
    (fun y hy ↦ let h := hρ Ma hMa y hy; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
      h.2.2.2.2.2.2⟩)
    (fun y hy ↦ (hρ Ma hMa y hy).2.2.2.1)
    (fun y hy ↦ let h := hu Ma hMa y hy; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
      h.2.2.2.2.2.2⟩)
    (fun y hy ↦ (hu Ma hMa y hy).2.2.2.1)
    (fun y hy ↦ let h := hp Ma hMa y hy; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
      h.2.2.2.2.2.2⟩)
    (fun y hy ↦ (hp Ma hMa y hy).2.2.2.1) hφ (hLM Ma hMa)

/-- Non-vacuity witness for `pressure_lowMach_truncation`: the non-hydrostatic $O(\mathrm{Ma}^2)$
ideal-gas family ($\gamma = 5/3$) with $\tilde{\rho} \equiv 1$, $\tilde{u} \equiv 1$,
$\tilde{p}_{\mathrm{Ma}}(y) = 2 - (1 - \mathrm{Ma}^2) y$, and $\tilde{\phi}(y) = y$ on
$[-1/2, 1/2]$ satisfies $\partial_{\tilde{x}}\tilde{p}_{\mathrm{Ma}} +
\tilde{\rho}\partial_{\tilde{x}}\tilde{\phi} = \mathrm{Ma}^2 \ne 0$, admissibility, EOS
consistency, and every hypothesis of `pressure_lowMach_truncation`, yielding `Ma`-uniform truncation
constants `C_mom, C_en`. -/
theorem pressure_lowMach_truncation_nonvacuity_witness :
    let eos := idealGasEOS (5 / 3) (by norm_num)
    let ρ : ℝ → ℝ → ℝ → ℝ := fun _ _ _ ↦ 1
    let u : ℝ → ℝ → ℝ → ℝ := fun _ _ _ ↦ 1
    let p : ℝ → ℝ → ℝ → ℝ := fun Ma y _ ↦ 2 - (1 - Ma ^ 2) * y
    let E : ℝ → ℝ → ℝ → ℝ := fun Ma y _ ↦ (3 / 2) * (2 - (1 - Ma ^ 2) * y) + 1 / 2
    let φ : ℝ → ℝ := fun y ↦ y
    let p_x : ℝ → ℝ → ℝ := fun Ma _ ↦ -(1 - Ma ^ 2)
    let u_x : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let φ_x : ℝ → ℝ := fun _ ↦ 1
    (∀ Ma ∈ Set.Ioc (0 : ℝ) 1, ∀ y ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), ∀ t : ℝ,
      (ρ Ma y t, ρ Ma y t * u Ma y t, ρ Ma y t * E Ma y t) ∈ admissibleSet ∧
        p Ma y t = eos.pEOS (1 / ρ Ma y t)
          (eos.sEOS (1 / ρ Ma y t) (E Ma y t - u Ma y t ^ 2 / 2)) ∧
        p_x Ma y + ρ Ma y t * φ_x y = Ma ^ 2 ∧
        p_x Ma y + ρ Ma y t * φ_x y ≠ 0) ∧
      ∃ C_mom C_en : ℝ, 0 ≤ C_mom ∧ 0 ≤ C_en ∧
        ∀ Ma ∈ Set.Ioc (0 : ℝ) 1, ∀ dt ∈ Set.Ioc (0 : ℝ) 1, ∀ dx ∈ Set.Ioc (0 : ℝ) (1 / 2),
          ∀ aL aR : ℝ, 1 ≤ aL → aL ≤ 2 → 1 ≤ aR → aR ≤ 2 → |aR - aL| ≤ 1 * dx →
          (dx ≤ Ma →
            |pressureFVMomOp (ρ Ma) (u Ma) (p Ma) φ aL aR 0 0 dt dx Ma -
                (0 + (p_x Ma 0 + ρ Ma 0 0 * φ_x 0) / Ma ^ 2)| ≤ C_mom * (dt + dx / Ma)) ∧
          (dx ≤ Ma ^ 2 →
            |pressureFVEnOp (ρ Ma) (u Ma) (E Ma) (p Ma) φ aL aR 0 0 dt dx Ma -
                (0 + (p_x Ma 0 * u Ma 0 0 + p Ma 0 0 * u_x Ma 0 +
                  ρ Ma 0 0 * u Ma 0 0 * φ_x 0))| ≤ C_en * (dt + Ma * dx)) := by
  dsimp only
  let eos := idealGasEOS (5 / 3) (by norm_num)
  let ρ : ℝ → ℝ → ℝ → ℝ := fun _ _ _ ↦ 1
  let u : ℝ → ℝ → ℝ → ℝ := fun _ _ _ ↦ 1
  let p : ℝ → ℝ → ℝ → ℝ := fun Ma y _ ↦ 2 - (1 - Ma ^ 2) * y
  let E : ℝ → ℝ → ℝ → ℝ := fun Ma y _ ↦ (3 / 2) * (2 - (1 - Ma ^ 2) * y) + 1 / 2
  let φ : ℝ → ℝ := fun y ↦ y
  let m_t : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  let m_tt : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  let en_t : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  let en_tt : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  let ρ_x : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  let ρ_xx : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  let ρ_xxx : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  let u_x : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  let u_xx : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  let u_xxx : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  let p_x : ℝ → ℝ → ℝ := fun Ma _ ↦ -(1 - Ma ^ 2)
  let p_xx : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  let p_xxx : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  let g' : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  let φ_x : ℝ → ℝ := fun _ ↦ 1
  let φ_xx : ℝ → ℝ := fun _ ↦ 0
  let φ_xxx : ℝ → ℝ := fun _ ↦ 0
  have hadm : ∀ Ma ∈ Set.Ioc (0 : ℝ) 1, ∀ y ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), ∀ t : ℝ,
      (ρ Ma y t, ρ Ma y t * u Ma y t, ρ Ma y t * E Ma y t) ∈ admissibleSet ∧
        p Ma y t = eos.pEOS (1 / ρ Ma y t)
          (eos.sEOS (1 / ρ Ma y t) (E Ma y t - u Ma y t ^ 2 / 2)) ∧
        p_x Ma y + ρ Ma y t * φ_x y = Ma ^ 2 ∧
        p_x Ma y + ρ Ma y t * φ_x y ≠ 0 := by
    intro Ma hMa y hy t
    have hMa2_lo : 0 < Ma ^ 2 := sq_pos_of_pos hMa.1
    have hMa2_hi : Ma ^ 2 ≤ 1 := by nlinarith [hMa.1, hMa.2]
    have hp_lo : 0 < 2 - (1 - Ma ^ 2) * y := by nlinarith [hy.1, hy.2, hMa2_lo, hMa2_hi]
    have he_pos : 0 < (3 / 2 : ℝ) * (2 - (1 - Ma ^ 2) * y) := by positivity
    have hmem : ((1 : ℝ), (1 : ℝ) * 1, (1 : ℝ) * ((3 / 2) * (2 - (1 - Ma ^ 2) * y) + 1 / 2)) ∈
        admissibleSet := by
      rw [mem_admissibleSet_iff, internalEnergyDensity_mk]
      refine ⟨one_pos, ?_⟩
      linarith [show (1 : ℝ) * ((3 / 2) * (2 - (1 - Ma ^ 2) * y) + 1 / 2) -
        ((1 : ℝ) * 1) ^ 2 / (2 * 1) = (3 / 2) * (2 - (1 - Ma ^ 2) * y) by ring]
    refine ⟨hmem, ?_, by dsimp [p_x, ρ, φ_x]; ring, ?_⟩
    · dsimp [ρ, p, E, u]
      have hid : (3 / 2 : ℝ) * (2 - (1 - Ma ^ 2) * y) + 1 / 2 - 1 ^ 2 / 2 =
          (3 / 2) * (2 - (1 - Ma ^ 2) * y) := by ring
      rw [hid]
      simp only [one_div, inv_one]
      rw [idealGasEOS_pEOS_apply (5 / 3) (by norm_num) _ one_pos,
        eos.eEOS_sEOS 1 ((3 / 2 : ℝ) * (2 - (1 - Ma ^ 2) * y)) one_pos he_pos]
      ring
    · rw [show p_x Ma y + ρ Ma y t * φ_x y = Ma ^ 2 by dsimp [p_x, ρ, φ_x]; ring]
      exact hMa2_lo.ne'
  refine ⟨hadm, ?_⟩
  have hzero : ∀ s : ℝ, HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 s := fun s ↦ hasDerivAt_const s (0 : ℝ)
  have hm_t : ∀ Ma ∈ Set.Ioc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) (0 + 1),
      HasDerivAt (fun τ ↦ ρ Ma 0 τ * u Ma 0 τ) (m_t Ma s) s ∧
        HasDerivAt (m_t Ma) (m_tt Ma s) s ∧ |m_tt Ma s| ≤ (5 : ℝ) := fun Ma _ s _ ↦
    ⟨by simpa [ρ, u, m_t] using hasDerivAt_const s ((1 : ℝ) * 1), hzero s, by norm_num⟩
  have hen_t : ∀ Ma ∈ Set.Ioc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) (0 + 1),
      HasDerivAt (fun τ ↦ ρ Ma 0 τ * E Ma 0 τ) (en_t Ma s) s ∧
        HasDerivAt (en_t Ma) (en_tt Ma s) s ∧ |en_tt Ma s| ≤ (5 : ℝ) := fun Ma _ s _ ↦
    ⟨by simpa [ρ, E, en_t] using hasDerivAt_const s (ρ Ma 0 0 * E Ma 0 0), hzero s, by norm_num⟩
  have hρ : ∀ Ma ∈ Set.Ioc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 - 1 / 2 : ℝ) (0 + 1 / 2),
      HasDerivAt (fun z ↦ ρ Ma z 0) (ρ_x Ma y) y ∧
        HasDerivAt (ρ_x Ma) (ρ_xx Ma y) y ∧ HasDerivAt (ρ_xx Ma) (ρ_xxx Ma y) y ∧
        |ρ Ma y 0| ≤ (5 : ℝ) ∧ |ρ_x Ma y| ≤ (5 : ℝ) ∧ |ρ_xx Ma y| ≤ (5 : ℝ) ∧
        |ρ_xxx Ma y| ≤ (5 : ℝ) := fun _ _ y _ ↦
    ⟨by simpa [ρ, ρ_x] using hasDerivAt_const y (1 : ℝ), hzero y, hzero y,
      by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hu : ∀ Ma ∈ Set.Ioc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 - 1 / 2 : ℝ) (0 + 1 / 2),
      HasDerivAt (fun z ↦ u Ma z 0) (u_x Ma y) y ∧
        HasDerivAt (u_x Ma) (u_xx Ma y) y ∧ HasDerivAt (u_xx Ma) (u_xxx Ma y) y ∧
        |u Ma y 0| ≤ (5 : ℝ) ∧ |u_x Ma y| ≤ (5 : ℝ) ∧ |u_xx Ma y| ≤ (5 : ℝ) ∧
        |u_xxx Ma y| ≤ (5 : ℝ) := fun _ _ y _ ↦
    ⟨by simpa [u, u_x] using hasDerivAt_const y (1 : ℝ), hzero y, hzero y,
      by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hp : ∀ Ma ∈ Set.Ioc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 - 1 / 2 : ℝ) (0 + 1 / 2),
      HasDerivAt (fun z ↦ p Ma z 0) (p_x Ma y) y ∧
        HasDerivAt (p_x Ma) (p_xx Ma y) y ∧ HasDerivAt (p_xx Ma) (p_xxx Ma y) y ∧
        |p Ma y 0| ≤ (5 : ℝ) ∧ |p_x Ma y| ≤ (5 : ℝ) ∧ |p_xx Ma y| ≤ (5 : ℝ) ∧
        |p_xxx Ma y| ≤ (5 : ℝ) := fun Ma hMa y hy ↦ by
    have hMa2_lo : 0 ≤ Ma ^ 2 := sq_nonneg Ma
    have hMa2_hi : Ma ^ 2 ≤ 1 := by nlinarith [hMa.1, hMa.2]
    have hp_deriv : HasDerivAt (fun z : ℝ ↦ p Ma z 0) (p_x Ma y) y := by
      dsimp [p, p_x]
      exact ((hasDerivAt_const y (2 : ℝ)).sub
        ((hasDerivAt_id y).const_mul (1 - Ma ^ 2))).congr_deriv (by ring)
    have hp_abs : |2 - (1 - Ma ^ 2) * y| ≤ (5 : ℝ) := by
      rw [abs_le]
      constructor <;> nlinarith [hy.1, hy.2, hMa2_lo, hMa2_hi]
    have hpx_abs : |-(1 - Ma ^ 2)| ≤ (5 : ℝ) := by
      rw [abs_neg, abs_le]
      constructor <;> linarith
    refine ⟨hp_deriv, hasDerivAt_const y _, hzero y, hp_abs, hpx_abs, by norm_num, by norm_num⟩
  have hφ : ∀ y ∈ Set.Icc (0 - 1 / 2 : ℝ) (0 + 1 / 2),
      HasDerivAt φ (φ_x y) y ∧ HasDerivAt φ_x (φ_xx y) y ∧ HasDerivAt φ_xx (φ_xxx y) y ∧
        |φ_x y| ≤ (5 : ℝ) ∧ |φ_xx y| ≤ (5 : ℝ) ∧ |φ_xxx y| ≤ (5 : ℝ) := fun y _ ↦
    ⟨hasDerivAt_id y, by simpa [φ_x, φ_xx] using hasDerivAt_const y (1 : ℝ), hzero y,
      by norm_num, by norm_num, by norm_num⟩
  have hLM : ∀ Ma ∈ Set.Ioc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 - 1 / 2 : ℝ) (0 + 1 / 2),
      HasDerivAt (fun z ↦ p_x Ma z + ρ Ma z 0 * φ_x z) (g' Ma y) y ∧
        |p_x Ma y + ρ Ma y 0 * φ_x y| ≤ (1 : ℝ) * Ma ^ 2 ∧ |g' Ma y| ≤ (1 : ℝ) * Ma ^ 2 :=
    fun Ma _ y _ ↦ by
      have hid : p_x Ma y + ρ Ma y 0 * φ_x y = Ma ^ 2 := by dsimp [p_x, ρ, φ_x]; ring
      refine ⟨by simpa [p_x, ρ, φ_x, g'] using hasDerivAt_const y (Ma ^ 2), ?_, ?_⟩
      · rw [hid, one_mul, abs_of_nonneg (sq_nonneg Ma)]
      · dsimp [g']; rw [abs_zero]; positivity
  exact pressure_lowMach_truncation (x := 0) (t := 0) (rx := 1 / 2) (rt := 1)
    (B := 5) (K_lm := 1) (a_min := 1) (a_max := 2) (La := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hm_t hen_t hρ hu hp hφ hLM

/-- Asymptotic `Asymptotics.IsBigO` formulation of the low-Mach truncation expansion as
$\Delta x \to 0^+$ with fixed $\mathrm{Ma} \in (0, 1]$. -/
theorem pressure_lowMach_truncation_isBigO
    {ρ u E p : ℝ → ℝ → ℝ} {φ : ℝ → ℝ}
    {m_t m_tt en_t en_tt ρ_x ρ_xx ρ_xxx u_x u_xx u_xxx p_x p_xx p_xxx φ_x φ_xx φ_xxx
      g' : ℝ → ℝ}
    {x t rx rt B K_lm a_min a_max La Ma : ℝ} {dt aL aR : ℝ → ℝ}
    (hrx : 0 < rx) (hB : 0 ≤ B) (hK : 0 ≤ K_lm)
    (hamin : 0 < a_min) (hamax : a_min ≤ a_max) (hLa : 0 ≤ La) (hMa : Ma ∈ Set.Ioc 0 1)
    (hdt : ∀ᶠ dx in nhdsWithin 0 (Set.Ioi 0), dt dx ∈ Set.Ioc 0 rt)
    (ha_bd : ∀ᶠ dx in nhdsWithin 0 (Set.Ioi 0),
      a_min ≤ aL dx ∧ aL dx ≤ a_max ∧ a_min ≤ aR dx ∧ aR dx ≤ a_max ∧ |aR dx - aL dx| ≤ La * dx)
    (hm_t : ∀ s ∈ Set.Icc t (t + rt),
      HasDerivAt (fun τ ↦ ρ x τ * u x τ) (m_t s) s ∧ HasDerivAt m_t (m_tt s) s ∧ |m_tt s| ≤ B)
    (hen_t : ∀ s ∈ Set.Icc t (t + rt),
      HasDerivAt (fun τ ↦ ρ x τ * E x τ) (en_t s) s ∧ HasDerivAt en_t (en_tt s) s ∧ |en_tt s| ≤ B)
    (hρ : ∀ y ∈ Set.Icc (x - rx) (x + rx),
      HasDerivAt (fun z ↦ ρ z t) (ρ_x y) y ∧ HasDerivAt ρ_x (ρ_xx y) y ∧
        HasDerivAt ρ_xx (ρ_xxx y) y ∧
        |ρ y t| ≤ B ∧ |ρ_x y| ≤ B ∧ |ρ_xx y| ≤ B ∧ |ρ_xxx y| ≤ B)
    (hu : ∀ y ∈ Set.Icc (x - rx) (x + rx),
      HasDerivAt (fun z ↦ u z t) (u_x y) y ∧ HasDerivAt u_x (u_xx y) y ∧
        HasDerivAt u_xx (u_xxx y) y ∧
        |u y t| ≤ B ∧ |u_x y| ≤ B ∧ |u_xx y| ≤ B ∧ |u_xxx y| ≤ B)
    (hp : ∀ y ∈ Set.Icc (x - rx) (x + rx),
      HasDerivAt (fun z ↦ p z t) (p_x y) y ∧ HasDerivAt p_x (p_xx y) y ∧
        HasDerivAt p_xx (p_xxx y) y ∧
        |p y t| ≤ B ∧ |p_x y| ≤ B ∧ |p_xx y| ≤ B ∧ |p_xxx y| ≤ B)
    (hφ : ∀ y ∈ Set.Icc (x - rx) (x + rx),
      HasDerivAt φ (φ_x y) y ∧ HasDerivAt φ_x (φ_xx y) y ∧ HasDerivAt φ_xx (φ_xxx y) y ∧
        |φ_x y| ≤ B ∧ |φ_xx y| ≤ B ∧ |φ_xxx y| ≤ B)
    (hLM : ∀ y ∈ Set.Icc (x - rx) (x + rx),
      HasDerivAt (fun z ↦ p_x z + ρ z t * φ_x z) (g' y) y ∧
        |p_x y + ρ y t * φ_x y| ≤ K_lm * Ma ^ 2 ∧ |g' y| ≤ K_lm * Ma ^ 2) :
    let pdeMom := m_t t + (p_x x + ρ x t * φ_x x) / Ma ^ 2
    let pdeEn := en_t t + (p_x x * u x t + p x t * u_x x + ρ x t * u x t * φ_x x)
    (fun dx ↦ pressureFVMomOp ρ u p φ (aL dx) (aR dx) x t (dt dx) dx Ma - pdeMom)
        =O[nhdsWithin 0 (Set.Ioi 0)] (fun dx ↦ dt dx + dx / Ma) ∧
      (fun dx ↦ pressureFVEnOp ρ u E p φ (aL dx) (aR dx) x t (dt dx) dx Ma - pdeEn)
        =O[nhdsWithin 0 (Set.Ioi 0)] (fun dx ↦ dt dx + Ma * dx) := by
  dsimp only
  let C_mom := B / 2 + (a_max * B + La * B / 2) + (B / 3 + B ^ 2 + B ^ 2 / 3)
  let Cr := B / 12 + 5 * B ^ 2 / 24
  let C_en1 := La * B ^ 2 / 2 + 3 * a_max * B ^ 2 / 2 +
    (B / a_min) * K_lm / 2 + (B / a_min + B * La / a_min ^ 2) * K_lm / 2 +
    B * K_lm / 2 + B ^ 2 * K_lm / (2 * a_min)
  let C_en2 := 5 * B ^ 2 / 3 + 31 * B ^ 3 / 12 + B * Cr / a_min +
    (B / a_min + B * La / a_min ^ 2) * Cr * rx / 2 + B * Cr * rx / 2 + B ^ 2 * Cr * rx / (2 * a_min)
  let C_en := B / 2 + C_en1 + 2 * C_en2
  have hsmall : ∀ᶠ dx in nhdsWithin 0 (Set.Ioi 0), dx ∈ Set.Ioo 0 (min rx (Ma ^ 2)) :=
    Ioo_mem_nhdsGT (lt_min hrx (sq_pos_of_pos hMa.1))
  have hEv : ∀ᶠ dx in nhdsWithin 0 (Set.Ioi 0),
      ‖pressureFVMomOp ρ u p φ (aL dx) (aR dx) x t (dt dx) dx Ma -
          (m_t t + (p_x x + ρ x t * φ_x x) / Ma ^ 2)‖ ≤ C_mom * ‖dt dx + dx / Ma‖ ∧
        ‖pressureFVEnOp ρ u E p φ (aL dx) (aR dx) x t (dt dx) dx Ma -
          (en_t t + (p_x x * u x t + p x t * u_x x + ρ x t * u x t * φ_x x))‖ ≤
          C_en * ‖dt dx + Ma * dx‖ := by
    filter_upwards [hdt, ha_bd, hsmall] with dx hdt_dx ha_dx hdx_small
    have hdx_pos : 0 < dx := hdx_small.1
    have hdx_rx : dx ≤ rx := le_trans hdx_small.2.le (min_le_left _ _)
    have hdx_Ma2 : dx ≤ Ma ^ 2 := le_trans hdx_small.2.le (min_le_right _ _)
    have hdx_Ma : dx ≤ Ma := hdx_Ma2.trans (by nlinarith [hMa.1, hMa.2])
    have hreg := fv_trunc_regime_bound hB hK hamin hamax hLa hMa.1 hMa.2 hdt_dx.1 hdt_dx.2
      hdx_pos hdx_rx ha_dx.1 ha_dx.2.1 ha_dx.2.2.1 ha_dx.2.2.2.2 hm_t hen_t
      (fun y hy ↦
        let h := hρ y hy; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩)
      (fun y hy ↦ (hρ y hy).2.2.2.1)
      (fun y hy ↦
        let h := hu y hy; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩)
      (fun y hy ↦ (hu y hy).2.2.2.1)
      (fun y hy ↦
        let h := hp y hy; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩)
      (fun y hy ↦ (hp y hy).2.2.2.1) hφ hLM
    dsimp only at hreg
    have hdxMa_nn : 0 ≤ dt dx + dx / Ma := add_nonneg hdt_dx.1.le (div_nonneg hdx_pos.le hMa.1.le)
    have hdtMa_nn : 0 ≤ dt dx + Ma * dx := add_nonneg hdt_dx.1.le (mul_nonneg hMa.1.le hdx_pos.le)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg hdxMa_nn, abs_of_nonneg hdtMa_nn]
    exact ⟨hreg.1 hdx_Ma, hreg.2 hdx_Ma2⟩
  exact ⟨Asymptotics.isBigO_iff.mpr ⟨C_mom, hEv.mono fun _ h ↦ h.1⟩,
    Asymptotics.isBigO_iff.mpr ⟨C_en, hEv.mono fun _ h ↦ h.2⟩⟩

/-- Counterexample showing that for a steady uniform-velocity ideal-gas flow ($\gamma = 5/3$) with
$\tilde{\rho} \equiv 1$, $\tilde{u} \equiv 1$, $\tilde{p}(x) = 2 - x$,
$\tilde{E}(x) = \frac{3}{2}(2 - x) + \frac{1}{2}$, and $\tilde{\phi}(x) = x$ on $[-1/2, 1/2]$ with
stencil spacing $\Delta x \in (0, 1/2]$ keeping $\{- \Delta x, 0, \Delta x\} \subseteq [-1/2, 1/2]$,
the low-Mach balance $\partial_{\tilde{x}}\tilde{p} + \tilde{\rho}\widetilde{(\partial_x\phi)} = 0$
holds identically and `pressureFVEnOp = 0`, whereas omitting the gravitational work term
$+\tilde{\rho}\tilde{u}\widetilde{(\partial_x\phi)}$ leaves a nonzero $O(1)$ residual
$\partial_{\tilde{t}}(\tilde{\rho}\tilde{E}) + \partial_{\tilde{x}}(\tilde{p}\tilde{u}) = -1$. -/
theorem not_pressureFVEnOp_eq_without_gravity_work (t dt dx Ma : ℝ)
    (hdx : dx ∈ Set.Ioc 0 (1 / 2)) (hMa : Ma ≠ 0) :
    let eos := idealGasEOS (5 / 3) (by norm_num)
    let ρ : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let u : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let p : ℝ → ℝ → ℝ := fun y _ ↦ 2 - y
    let E : ℝ → ℝ → ℝ := fun y _ ↦ (3 / 2) * (2 - y) + 1 / 2
    let φ : ℝ → ℝ := fun y ↦ y
    let p_x : ℝ → ℝ := fun _ ↦ -1
    let u_x : ℝ → ℝ := fun _ ↦ 0
    let φ_x : ℝ → ℝ := fun _ ↦ 1
    let en_t : ℝ → ℝ := fun _ ↦ 0
    (∀ y ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
      (ρ y t, ρ y t * u y t, ρ y t * E y t) ∈ admissibleSet ∧
        p y t = eos.pEOS (1 / ρ y t) (eos.sEOS (1 / ρ y t) (E y t - u y t ^ 2 / 2))) ∧
      (∀ y, HasDerivAt (fun z ↦ p z t) (p_x y) y ∧ HasDerivAt φ (φ_x y) y ∧
        p_x y + ρ y t * φ_x y = 0) ∧
      pressureFVEnOp ρ u E p φ 1 1 0 t dt dx Ma = 0 ∧
      |pressureFVEnOp ρ u E p φ 1 1 0 t dt dx Ma -
          (en_t t + (p_x 0 * u 0 t + p 0 t * u_x 0))| = 1 := by
  dsimp only
  let eos := idealGasEOS (5 / 3) (by norm_num)
  have hadm : ∀ y ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
      ((1 : ℝ), (1 : ℝ) * 1, (1 : ℝ) * ((3 / 2) * (2 - y) + 1 / 2)) ∈ admissibleSet ∧
        2 - y = eos.pEOS (1 / (1 : ℝ))
          (eos.sEOS (1 / (1 : ℝ)) (((3 / 2) * (2 - y) + 1 / 2) - 1 ^ 2 / 2)) := by
    intro y hy
    have he_pos : 0 < (3 / 2 : ℝ) * (2 - y) := by linarith [hy.2]
    have hmem : ((1 : ℝ), (1 : ℝ) * 1, (1 : ℝ) * ((3 / 2) * (2 - y) + 1 / 2)) ∈ admissibleSet := by
      rw [mem_admissibleSet_iff, internalEnergyDensity_mk]
      refine ⟨one_pos, ?_⟩
      linarith [show (1 : ℝ) * ((3 / 2) * (2 - y) + 1 / 2) - ((1 : ℝ) * 1) ^ 2 / (2 * 1) =
        (3 / 2 : ℝ) * (2 - y) by ring]
    refine ⟨hmem, ?_⟩
    have hid : ((3 / 2) * (2 - y) + 1 / 2) - (1 : ℝ) ^ 2 / 2 = (3 / 2) * (2 - y) := by ring
    rw [hid]
    simp only [one_div, inv_one]
    rw [idealGasEOS_pEOS_apply (5 / 3) (by norm_num) _ one_pos,
      eos.eEOS_sEOS 1 ((3 / 2 : ℝ) * (2 - y)) one_pos he_pos]
    ring
  have hderiv : ∀ y : ℝ, HasDerivAt (fun z : ℝ ↦ 2 - z) (-1) y ∧
      HasDerivAt (fun z : ℝ ↦ z) 1 y ∧ (-1 : ℝ) + 1 * 1 = 0 := fun y ↦ by
    refine ⟨((hasDerivAt_const y (2 : ℝ)).sub (hasDerivAt_id y)).congr_deriv (by ring),
      hasDerivAt_id y, by ring⟩
  have hfv : pressureFVEnOp (fun _ _ ↦ 1) (fun _ _ ↦ 1) (fun y _ ↦ (3 / 2) * (2 - y) + 1 / 2)
      (fun y _ ↦ 2 - y) (fun y ↦ y) 1 1 0 t dt dx Ma = 0 := by
    rw [pressureFVEnOp_def]
    simp only [rpUStar_def, rpPiStar_def, rpPiJump_def]
    field_simp [hdx.1.ne', hMa]
    ring
  refine ⟨hadm, hderiv, hfv, ?_⟩
  rw [hfv]
  norm_num

end Papers.arxiv_2203_14596
