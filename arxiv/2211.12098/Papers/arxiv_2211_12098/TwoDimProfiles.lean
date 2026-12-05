module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Berrone, Tommaso Vanzan, "Weak
   scalability of domain decomposition methods for discrete fracture networks",
   arXiv:2211.12098, https://arxiv.org/abs/2211.12098. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.HyperbolicCotangent
public import «Papers».arxiv_2211_12098.TwoDimModel

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Two-Dimensional Mode-`ω` Hyperbolic Profiles and Derivative Jumps

Closed-form mode-`ω` hyperbolic profiles (`sinh` for Dirichlet endpoints, `cosh`/`sinh` for
Neumann interior endpoints), uniqueness characterizations for `SolvesModeFracture1D`, one-sided
derivatives, PDE/BC soundness, and trace derivative jump formulas for Section 3 of Stefano Berrone
and Tommaso Vanzan, *Weak scalability of domain decomposition methods for discrete fracture
networks* (`arXiv:2211.12098`, `Vanzan_mini06.tex`,
lines 318–346).

## Main declarations

- **Profiles**: `sinhFirstDirichlet`, `sinhMidDirichlet`, `sinhLastDirichlet`,
  `coshSinhFirstNeumann`, `coshSinhMidNeumann`, `coshSinhLastNeumann` (with `_def` lemmas).
- **Uniqueness**: `eqOn_*_of_solvesModeFracture1D` for all six Dirichlet/Neumann fracture types.
- **One-sided derivatives**: `hasOneSidedDerivAt_sinh*` and `hasOneSidedDerivAt_coshSinh*`.
- **Soundness & jumps**: `solvesModeFracture1D_*`, `derivJump_*`, `sinh_dirichlet_jump_γ₁`,
  `sinh_dirichlet_jump_γ₂`, `coshSinh_neumann_jump_γ₁`, `coshSinh_neumann_jump_γ₂`.
-/

public section

namespace Papers.arxiv_2211_12098

noncomputable section

open Filter Set Topology

/-! ### 1. Dirichlet and Neumann Mode-ω Profile Definitions -/

/-- Mode-`ω` hyperbolic-sine profile on the first fracture `F_0` with Dirichlet BCs. -/
def sinhFirstDirichlet (L γ₂ ω e τ : ℝ) : ℝ :=
  if τ ≤ γ₂ then e * Real.sinh (ω * τ) / Real.sinh (ω * γ₂)
  else e * Real.sinh (ω * (L - τ)) / Real.sinh (ω * (L - γ₂))

theorem sinhFirstDirichlet_def (L γ₂ ω e τ : ℝ) : sinhFirstDirichlet L γ₂ ω e τ =
    if τ ≤ γ₂ then e * Real.sinh (ω * τ) / Real.sinh (ω * γ₂)
    else e * Real.sinh (ω * (L - τ)) / Real.sinh (ω * (L - γ₂)) := by unfold sinhFirstDirichlet; rfl

/-- Mode-`ω` hyperbolic-sine profile on an internal fracture `F_j` with Dirichlet BCs. -/
def sinhMidDirichlet (L γ₁ γ₂ ω e₁ e₂ τ : ℝ) : ℝ :=
  if τ ≤ γ₁ then e₁ * Real.sinh (ω * τ) / Real.sinh (ω * γ₁)
  else if τ ≤ γ₂ then
    (e₁ * Real.sinh (ω * (γ₂ - τ)) + e₂ * Real.sinh (ω * (τ - γ₁))) / Real.sinh (ω * (γ₂ - γ₁))
  else e₂ * Real.sinh (ω * (L - τ)) / Real.sinh (ω * (L - γ₂))

theorem sinhMidDirichlet_def (L γ₁ γ₂ ω e₁ e₂ τ : ℝ) : sinhMidDirichlet L γ₁ γ₂ ω e₁ e₂ τ =
    if τ ≤ γ₁ then e₁ * Real.sinh (ω * τ) / Real.sinh (ω * γ₁)
    else if τ ≤ γ₂ then (e₁ * Real.sinh (ω * (γ₂ - τ)) + e₂ * Real.sinh (ω * (τ - γ₁))) /
      Real.sinh (ω * (γ₂ - γ₁))
    else e₂ * Real.sinh (ω * (L - τ)) / Real.sinh (ω * (L - γ₂)) := by unfold sinhMidDirichlet; rfl

/-- Mode-`ω` hyperbolic-sine profile on the last fracture `F_{N-1}` with Dirichlet BCs. -/
def sinhLastDirichlet (L γ₁ ω e τ : ℝ) : ℝ :=
  if τ ≤ γ₁ then e * Real.sinh (ω * τ) / Real.sinh (ω * γ₁)
  else e * Real.sinh (ω * (L - τ)) / Real.sinh (ω * (L - γ₁))

theorem sinhLastDirichlet_def (L γ₁ ω e τ : ℝ) : sinhLastDirichlet L γ₁ ω e τ =
    if τ ≤ γ₁ then e * Real.sinh (ω * τ) / Real.sinh (ω * γ₁)
    else e * Real.sinh (ω * (L - τ)) / Real.sinh (ω * (L - γ₁)) := by unfold sinhLastDirichlet; rfl

/-- Mode-`ω` hyperbolic profile on `F_0` with Dirichlet BC at `0` and Neumann BC at `L`. -/
def coshSinhFirstNeumann (L γ₂ ω e τ : ℝ) : ℝ :=
  if τ ≤ γ₂ then e * Real.sinh (ω * τ) / Real.sinh (ω * γ₂)
  else e * Real.cosh (ω * (L - τ)) / Real.cosh (ω * (L - γ₂))

theorem coshSinhFirstNeumann_def (L γ₂ ω e τ : ℝ) : coshSinhFirstNeumann L γ₂ ω e τ =
    if τ ≤ γ₂ then e * Real.sinh (ω * τ) / Real.sinh (ω * γ₂)
    else e * Real.cosh (ω * (L - τ)) / Real.cosh (ω * (L - γ₂)) := by
  unfold coshSinhFirstNeumann; rfl

/-- Mode-`ω` hyperbolic profile on an internal fracture `F_j` with Neumann BCs at `0` and `L`. -/
def coshSinhMidNeumann (L γ₁ γ₂ ω e₁ e₂ τ : ℝ) : ℝ :=
  if τ ≤ γ₁ then e₁ * Real.cosh (ω * τ) / Real.cosh (ω * γ₁)
  else if τ ≤ γ₂ then
    (e₁ * Real.sinh (ω * (γ₂ - τ)) + e₂ * Real.sinh (ω * (τ - γ₁))) / Real.sinh (ω * (γ₂ - γ₁))
  else e₂ * Real.cosh (ω * (L - τ)) / Real.cosh (ω * (L - γ₂))

theorem coshSinhMidNeumann_def (L γ₁ γ₂ ω e₁ e₂ τ : ℝ) : coshSinhMidNeumann L γ₁ γ₂ ω e₁ e₂ τ =
    if τ ≤ γ₁ then e₁ * Real.cosh (ω * τ) / Real.cosh (ω * γ₁)
    else if τ ≤ γ₂ then (e₁ * Real.sinh (ω * (γ₂ - τ)) + e₂ * Real.sinh (ω * (τ - γ₁))) /
      Real.sinh (ω * (γ₂ - γ₁))
    else e₂ * Real.cosh (ω * (L - τ)) / Real.cosh (ω * (L - γ₂)) := by
  unfold coshSinhMidNeumann; rfl

/-- Mode-`ω` hyperbolic profile on `F_{N-1}` with Neumann BC at `0` and Dirichlet BC at `L`. -/
def coshSinhLastNeumann (L γ₁ ω e τ : ℝ) : ℝ :=
  if τ ≤ γ₁ then e * Real.cosh (ω * τ) / Real.cosh (ω * γ₁)
  else e * Real.sinh (ω * (L - τ)) / Real.sinh (ω * (L - γ₁))

theorem coshSinhLastNeumann_def (L γ₁ ω e τ : ℝ) : coshSinhLastNeumann L γ₁ ω e τ =
    if τ ≤ γ₁ then e * Real.cosh (ω * τ) / Real.cosh (ω * γ₁)
    else e * Real.sinh (ω * (L - τ)) / Real.sinh (ω * (L - γ₁)) := by
  unfold coshSinhLastNeumann; rfl

/-! ### 2. Uniqueness Characterizations for `SolvesModeFracture1D` -/

private lemma sinh_mul_ne_zero {ω d : ℝ} (hω : ω ≠ 0) (hd : 0 < d) : Real.sinh (ω * d) ≠ 0 :=
  Real.sinh_ne_zero.mpr (mul_ne_zero hω hd.ne')

private lemma hasDerivAt_cosh_sub (ω s τ : ℝ) :
    HasDerivAt (fun t ↦ Real.cosh (ω * (t - s))) (ω * Real.sinh (ω * (τ - s))) τ := by
  have h := (Real.hasDerivAt_cosh (ω * (τ - s))).comp τ
    (((hasDerivAt_id' τ).sub_const s).const_mul ω)
  exact h.congr_deriv (by ring)

private lemma hasDerivAt_sinh_sub (ω s τ : ℝ) :
    HasDerivAt (fun t ↦ Real.sinh (ω * (t - s))) (ω * Real.cosh (ω * (τ - s))) τ := by
  have h := (Real.hasDerivAt_sinh (ω * (τ - s))).comp τ
    (((hasDerivAt_id' τ).sub_const s).const_mul ω)
  exact h.congr_deriv (by ring)

private lemma hasDerivAt_cosh_rev (ω s τ : ℝ) :
    HasDerivAt (fun t ↦ Real.cosh (ω * (s - t))) (-ω * Real.sinh (ω * (s - τ))) τ := by
  have h := (Real.hasDerivAt_cosh (ω * (s - τ))).comp τ
    (((hasDerivAt_const τ s).sub (hasDerivAt_id' τ)).const_mul ω)
  exact h.congr_deriv (by ring)

private lemma hasDerivAt_sinh_rev (ω s τ : ℝ) :
    HasDerivAt (fun t ↦ Real.sinh (ω * (s - t))) (-ω * Real.cosh (ω * (s - τ))) τ := by
  have h := (Real.hasDerivAt_sinh (ω * (s - τ))).comp τ
    (((hasDerivAt_const τ s).sub (hasDerivAt_id' τ)).const_mul ω)
  exact h.congr_deriv (by ring)

private lemma eq_cosh_sinh_of_solvesMode1D {ν ω : ℝ} {v : ℝ → ℝ} {a b : ℝ}
    (hν : ν ≠ 0) (hω : ω ≠ 0) (hab : a < b) (h : SolvesMode1D ν ω v a b) :
    ∃ c₁ c₂ : ℝ, Set.EqOn v
      (fun τ ↦ c₁ * Real.cosh (ω * (τ - a)) - c₂ * Real.sinh (ω * (τ - a))) (Set.Icc a b) := by
  rw [solvesMode1D_iff] at h; rcases h with ⟨hcont, v', v'', hv'⟩
  let A : ℝ → ℝ := fun τ ↦ v τ * Real.cosh (ω * (τ - a)) - (v' τ / ω) * Real.sinh (ω * (τ - a))
  let B : ℝ → ℝ := fun τ ↦ v τ * Real.sinh (ω * (τ - a)) - (v' τ / ω) * Real.cosh (ω * (τ - a))
  have hAB : ∀ τ ∈ Set.Ioo a b, HasDerivAt A 0 τ ∧ HasDerivAt B 0 τ := fun τ hτ ↦ by
    rcases hv' τ hτ with ⟨h1, h2, hpde⟩
    have hv2 : v'' τ = ω ^ 2 * v τ := by
      linarith [(mul_eq_zero.mp hpde).resolve_left (neg_ne_zero.mpr hν)]
    exact ⟨((h1.mul (hasDerivAt_cosh_sub ω a τ)).sub ((h2.div_const ω).mul
        (hasDerivAt_sinh_sub ω a τ))).congr_deriv (by rw [hv2]; field_simp [hω]; ring),
      ((h1.mul (hasDerivAt_sinh_sub ω a τ)).sub ((h2.div_const ω).mul
        (hasDerivAt_cosh_sub ω a τ))).congr_deriv (by rw [hv2]; field_simp [hω]; ring)⟩
  obtain ⟨c₁, hc₁⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun τ hτ ↦ (hAB τ hτ).1.differentiableAt.differentiableWithinAt) fun τ hτ ↦ (hAB τ hτ).1.deriv
  obtain ⟨c₂, hc₂⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun τ hτ ↦ (hAB τ hτ).2.differentiableAt.differentiableWithinAt) fun τ hτ ↦ (hAB τ hτ).2.deriv
  let g : ℝ → ℝ := fun τ ↦ c₁ * Real.cosh (ω * (τ - a)) - c₂ * Real.sinh (ω * (τ - a))
  have hIoo : Set.EqOn v g (Set.Ioo a b) := fun τ hτ ↦ by
    dsimp only [g]; rw [← hc₁ τ hτ, ← hc₂ τ hτ]; dsimp only [A, B]
    linear_combination -v τ * Real.cosh_sq_sub_sinh_sq (ω * (τ - a))
  have hgc : Continuous g := by fun_prop
  have hlim : ∀ x ∈ Set.Icc a b, (𝓝[Set.Ioo a b] x).NeBot → v x = g x := fun x hx _ ↦
    tendsto_nhds_unique ((hcont.continuousWithinAt hx).mono_left
        (nhdsWithin_mono x Ioo_subset_Icc_self))
      ((hgc.continuousWithinAt.mono_left (nhdsWithin_mono x Ioo_subset_Icc_self)).congr'
        (Filter.eventuallyEq_of_mem (self_mem_nhdsWithin : Set.Ioo a b ∈ 𝓝[Set.Ioo a b] x)
          fun _ h ↦ (hIoo h).symm))
  refine ⟨c₁, c₂, fun τ hτ ↦ ?_⟩
  rcases eq_or_lt_of_le hτ.1 with rfl | haτ
  · exact hlim a ⟨le_rfl, hab.le⟩
      (mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hab.ne]; exact ⟨le_rfl, hab.le⟩))
  · exact (eq_or_lt_of_le hτ.2).elim (fun h ↦ h ▸ hlim b ⟨hab.le, le_rfl⟩
      (mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hab.ne]; exact ⟨hab.le, le_rfl⟩)))
      fun hτb ↦ hIoo ⟨haτ, hτb⟩

private lemma eq_sinh_interp_of_solvesMode1D {ν ω : ℝ} {v : ℝ → ℝ} {a b : ℝ}
    (hν : ν ≠ 0) (hω : ω ≠ 0) (hab : a < b) (h : SolvesMode1D ν ω v a b) :
    ∀ τ ∈ Set.Icc a b, v τ = (v a * Real.sinh (ω * (b - τ)) + v b * Real.sinh (ω * (τ - a))) /
      Real.sinh (ω * (b - a)) := by
  obtain ⟨c₁, c₂, heq⟩ := eq_cosh_sinh_of_solvesMode1D hν hω hab h
  have hva : v a = c₁ := by simpa using heq (show a ∈ Set.Icc a b from ⟨le_rfl, hab.le⟩)
  have hvb : v b = c₁ * Real.cosh (ω * (b - a)) - c₂ * Real.sinh (ω * (b - a)) :=
    heq (show b ∈ Set.Icc a b from ⟨hab.le, le_rfl⟩)
  have hsh := sinh_mul_ne_zero hω (sub_pos.mpr hab)
  intro τ hτ
  have hsub : Real.sinh (ω * (b - τ)) = Real.sinh (ω * (b - a)) * Real.cosh (ω * (τ - a)) -
      Real.cosh (ω * (b - a)) * Real.sinh (ω * (τ - a)) := by
    rw [show ω * (b - τ) = ω * (b - a) - ω * (τ - a) by ring, Real.sinh_sub]
  rw [heq hτ, hsub, hva, hvb]; field_simp [hsh]; ring

private lemma eqOn_Icc_of_solvesMode1D_neumann_left {ν ω : ℝ} {v : ℝ → ℝ} {b : ℝ}
    (hν : ν ≠ 0) (hω : ω ≠ 0) (hb : 0 < b) (h : SolvesMode1D ν ω v 0 b)
    (hd : HasDerivWithinAt v 0 (Set.Ici 0) 0) :
    ∀ τ ∈ Set.Icc 0 b, v τ = v b * Real.cosh (ω * τ) / Real.cosh (ω * b) := by
  obtain ⟨c₁, c₂, heq⟩ := eq_cosh_sinh_of_solvesMode1D hν hω hb h
  have hg0 : HasDerivAt (fun τ ↦ c₁ * Real.cosh (ω * (τ - 0)) - c₂ * Real.sinh (ω * (τ - 0)))
      (-c₂ * ω) 0 := (((hasDerivAt_cosh_sub ω 0 0).const_mul c₁).sub
    ((hasDerivAt_sinh_sub ω 0 0).const_mul c₂)).congr_deriv (by simp)
  have hc2 : c₂ = 0 := by
    have hvg := hg0.hasDerivWithinAt.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem
      (inter_mem_nhdsWithin (Set.Ici 0) (Iio_mem_nhds hb))
      fun τ (hτ : τ ∈ Set.Ici 0 ∩ Set.Iio b) ↦ heq (show τ ∈ Set.Icc 0 b from ⟨hτ.1, hτ.2.le⟩))
      (heq (show (0 : ℝ) ∈ Set.Icc 0 b from ⟨le_rfl, hb.le⟩))
    linarith [(mul_eq_zero.mp ((uniqueDiffWithinAt_Ici 0).eq_deriv _ hvg hd)).resolve_right hω]
  have hvb : v b = c₁ * Real.cosh (ω * b) := by
    simpa [hc2] using heq (show b ∈ Set.Icc 0 b from ⟨hb.le, le_rfl⟩)
  intro τ hτ; have hvt : v τ = c₁ * Real.cosh (ω * τ) := by simpa [hc2] using heq hτ
  rw [hvt, hvb]; field_simp [(Real.cosh_pos (ω * b)).ne']

private lemma eqOn_Icc_of_solvesMode1D_neumann_right {ν ω : ℝ} {v : ℝ → ℝ} {a L : ℝ}
    (hν : ν ≠ 0) (hω : ω ≠ 0) (ha : a < L) (h : SolvesMode1D ν ω v a L)
    (hd : HasDerivWithinAt v 0 (Set.Iic L) L) :
    ∀ τ ∈ Set.Icc a L, v τ = v a * Real.cosh (ω * (L - τ)) / Real.cosh (ω * (L - a)) := by
  obtain ⟨c₁, c₂, heq⟩ := eq_cosh_sinh_of_solvesMode1D hν hω ha h
  have hgL : HasDerivAt (fun τ ↦ c₁ * Real.cosh (ω * (τ - a)) - c₂ * Real.sinh (ω * (τ - a)))
      (ω * (c₁ * Real.sinh (ω * (L - a)) - c₂ * Real.cosh (ω * (L - a)))) L :=
    (((hasDerivAt_cosh_sub ω a L).const_mul c₁).sub
      ((hasDerivAt_sinh_sub ω a L).const_mul c₂)).congr_deriv (by ring)
  have hrel : c₁ * Real.sinh (ω * (L - a)) - c₂ * Real.cosh (ω * (L - a)) = 0 := by
    have hvL := hgL.hasDerivWithinAt.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem
      (inter_mem_nhdsWithin (Set.Iic L) (Ioi_mem_nhds ha))
      fun τ (hτ : τ ∈ Set.Iic L ∩ Set.Ioi a) ↦ heq (show τ ∈ Set.Icc a L from ⟨hτ.2.le, hτ.1⟩))
      (heq (show L ∈ Set.Icc a L from ⟨ha.le, le_rfl⟩))
    exact (mul_eq_zero.mp ((uniqueDiffWithinAt_Iic L).eq_deriv _ hvL hd)).resolve_left hω
  have hva : v a = c₁ := by simpa using heq (show a ∈ Set.Icc a L from ⟨le_rfl, ha.le⟩)
  intro τ hτ
  have hsub : Real.cosh (ω * (L - τ)) = Real.cosh (ω * (L - a)) * Real.cosh (ω * (τ - a)) -
      Real.sinh (ω * (L - a)) * Real.sinh (ω * (τ - a)) := by
    rw [show ω * (L - τ) = ω * (L - a) - ω * (τ - a) by ring, Real.cosh_sub]
  rw [heq hτ, hva, hsub]; field_simp [(Real.cosh_pos _).ne']
  linear_combination Real.sinh (ω * (τ - a)) * hrel

/-- Any mode-`ω` Dirichlet solution on `F_0` agrees with `sinhFirstDirichlet` on `[0, L]`. -/
theorem eqOn_sinhFirstDirichlet_of_solvesModeFracture1D {N : ℕ} {L γ₁ γ₂ ν ω : ℝ}
    {e : ℝ → ℝ} {j : Fin N} (hgeom : IsStaircaseGeom L γ₁ γ₂) (hν : ν ≠ 0) (hω : ω ≠ 0)
    (hsol : SolvesModeFracture1D .dirichlet N L γ₁ γ₂ ν ω e j) (hj : j.val = 0) :
    Set.EqOn e (sinhFirstDirichlet L γ₂ ω (e γ₂)) (Set.Icc 0 L) := by
  rw [solvesModeFracture1D_def] at hsol; simp only [hj, ↓reduceIte] at hsol
  rcases hsol.2 with ⟨hL, hR, _, h0,
    hEnd⟩; intro τ hτ; rw [sinhFirstDirichlet_def]; split_ifs with hle
  · simpa [h0] using eq_sinh_interp_of_solvesMode1D hν hω hgeom.γ₂_pos hL τ ⟨hτ.1, hle⟩
  · simpa [hEnd] using
      eq_sinh_interp_of_solvesMode1D hν hω hgeom.γ₂_lt_L hR τ ⟨(lt_of_not_ge hle).le, hτ.2⟩

/-- Any mode-`ω` Dirichlet solution on an internal fracture `F_j` agrees with `sinhMidDirichlet`
on `[0, L]`. -/
theorem eqOn_sinhMidDirichlet_of_solvesModeFracture1D {N : ℕ} {L γ₁ γ₂ ν ω : ℝ}
    {e : ℝ → ℝ} {j : Fin N} (hgeom : IsStaircaseGeom L γ₁ γ₂) (hν : ν ≠ 0) (hω : ω ≠ 0)
    (hsol : SolvesModeFracture1D .dirichlet N L γ₁ γ₂ ν ω e j)
    (hj0 : 0 < j.val) (hjN : j.val + 1 < N) :
    Set.EqOn e (sinhMidDirichlet L γ₁ γ₂ ω (e γ₁) (e γ₂)) (Set.Icc 0 L) := by
  rw [solvesModeFracture1D_def] at hsol; simp only [hj0.ne', ↓reduceIte, hjN.ne] at hsol
  rcases hsol.2 with ⟨hL, hM, hR, _, _, h0, hEnd⟩
  intro τ hτ; rw [sinhMidDirichlet_def]; split_ifs with h1le h2le
  · simpa [h0] using eq_sinh_interp_of_solvesMode1D hν hω hgeom.γ₁_pos hL τ ⟨hτ.1, h1le⟩
  · exact eq_sinh_interp_of_solvesMode1D hν hω hgeom.γ₁_lt_γ₂ hM τ ⟨(lt_of_not_ge h1le).le, h2le⟩
  · simpa [hEnd] using
      eq_sinh_interp_of_solvesMode1D hν hω hgeom.γ₂_lt_L hR τ ⟨(lt_of_not_ge h2le).le, hτ.2⟩

/-- Any mode-`ω` Dirichlet solution on `F_{N-1}` agrees with `sinhLastDirichlet` on `[0, L]`. -/
theorem eqOn_sinhLastDirichlet_of_solvesModeFracture1D {N : ℕ} {L γ₁ γ₂ ν ω : ℝ}
    {e : ℝ → ℝ} {j : Fin N} (hgeom : IsStaircaseGeom L γ₁ γ₂) (hν : ν ≠ 0) (hω : ω ≠ 0)
    (hsol : SolvesModeFracture1D .dirichlet N L γ₁ γ₂ ν ω e j) (hj : j.val + 1 = N) :
    Set.EqOn e (sinhLastDirichlet L γ₁ ω (e γ₁)) (Set.Icc 0 L) := by
  rw [solvesModeFracture1D_def] at hsol; obtain ⟨hN, hbody⟩ := hsol
  have hne0 : j.val ≠ 0 := by omega
  simp only [hne0, ↓reduceIte, hj] at hbody; rcases hbody with ⟨hL, hR, _, h0, hEnd⟩
  intro τ hτ; rw [sinhLastDirichlet_def]; split_ifs with hle
  · simpa [h0] using eq_sinh_interp_of_solvesMode1D hν hω hgeom.γ₁_pos hL τ ⟨hτ.1, hle⟩
  · simpa [hEnd] using eq_sinh_interp_of_solvesMode1D hν hω
      (hgeom.γ₁_lt_γ₂.trans hgeom.γ₂_lt_L) hR τ ⟨(lt_of_not_ge hle).le, hτ.2⟩

/-- Any mode-`ω` Neumann solution on `F_0` agrees with `coshSinhFirstNeumann` on `[0, L]`. -/
theorem eqOn_coshSinhFirstNeumann_of_solvesModeFracture1D {N : ℕ} {L γ₁ γ₂ ν ω : ℝ}
    {e : ℝ → ℝ} {j : Fin N} (hgeom : IsStaircaseGeom L γ₁ γ₂) (hν : ν ≠ 0) (hω : ω ≠ 0)
    (hsol : SolvesModeFracture1D .neumann N L γ₁ γ₂ ν ω e j) (hj : j.val = 0) :
    Set.EqOn e (coshSinhFirstNeumann L γ₂ ω (e γ₂)) (Set.Icc 0 L) := by
  rw [solvesModeFracture1D_def] at hsol; simp only [hj, ↓reduceIte] at hsol
  rcases hsol.2 with ⟨hL, hR, _, h0, hEnd⟩
  intro τ hτ; rw [coshSinhFirstNeumann_def]; split_ifs with hle
  · simpa [h0] using eq_sinh_interp_of_solvesMode1D hν hω hgeom.γ₂_pos hL τ ⟨hτ.1, hle⟩
  · exact eqOn_Icc_of_solvesMode1D_neumann_right hν hω hgeom.γ₂_lt_L hR hEnd τ
      ⟨(lt_of_not_ge hle).le, hτ.2⟩

/-- Any mode-`ω` Neumann solution on an internal fracture `F_j` agrees with `coshSinhMidNeumann`
on `[0, L]`. -/
theorem eqOn_coshSinhMidNeumann_of_solvesModeFracture1D {N : ℕ} {L γ₁ γ₂ ν ω : ℝ}
    {e : ℝ → ℝ} {j : Fin N} (hgeom : IsStaircaseGeom L γ₁ γ₂) (hν : ν ≠ 0) (hω : ω ≠ 0)
    (hsol : SolvesModeFracture1D .neumann N L γ₁ γ₂ ν ω e j)
    (hj0 : 0 < j.val) (hjN : j.val + 1 < N) :
    Set.EqOn e (coshSinhMidNeumann L γ₁ γ₂ ω (e γ₁) (e γ₂)) (Set.Icc 0 L) := by
  rw [solvesModeFracture1D_def] at hsol; simp only [hj0.ne', ↓reduceIte, hjN.ne] at hsol
  rcases hsol.2 with ⟨hL, hM, hR, _, _, h0, hEnd⟩
  intro τ hτ; rw [coshSinhMidNeumann_def]; split_ifs with h1le h2le
  · exact eqOn_Icc_of_solvesMode1D_neumann_left hν hω hgeom.γ₁_pos hL h0 τ ⟨hτ.1, h1le⟩
  · exact eq_sinh_interp_of_solvesMode1D hν hω hgeom.γ₁_lt_γ₂ hM τ ⟨(lt_of_not_ge h1le).le, h2le⟩
  · exact eqOn_Icc_of_solvesMode1D_neumann_right hν hω hgeom.γ₂_lt_L hR hEnd τ
      ⟨(lt_of_not_ge h2le).le, hτ.2⟩

/-- Any mode-`ω` Neumann solution on `F_{N-1}` agrees with `coshSinhLastNeumann` on `[0, L]`. -/
theorem eqOn_coshSinhLastNeumann_of_solvesModeFracture1D {N : ℕ} {L γ₁ γ₂ ν ω : ℝ}
    {e : ℝ → ℝ} {j : Fin N} (hgeom : IsStaircaseGeom L γ₁ γ₂) (hν : ν ≠ 0) (hω : ω ≠ 0)
    (hsol : SolvesModeFracture1D .neumann N L γ₁ γ₂ ν ω e j) (hj : j.val + 1 = N) :
    Set.EqOn e (coshSinhLastNeumann L γ₁ ω (e γ₁)) (Set.Icc 0 L) := by
  rw [solvesModeFracture1D_def] at hsol; obtain ⟨hN, hbody⟩ := hsol
  have hne0 : j.val ≠ 0 := by omega
  simp only [hne0, ↓reduceIte, hj] at hbody; rcases hbody with ⟨hL, hR, _, h0, hEnd⟩
  intro τ hτ; rw [coshSinhLastNeumann_def]; split_ifs with hle
  · exact eqOn_Icc_of_solvesMode1D_neumann_left hν hω hgeom.γ₁_pos hL h0 τ ⟨hτ.1, hle⟩
  · simpa [hEnd] using eq_sinh_interp_of_solvesMode1D hν hω
      (hgeom.γ₁_lt_γ₂.trans hgeom.γ₂_lt_L) hR τ ⟨(lt_of_not_ge hle).le, hτ.2⟩

/-! ### 3. One-Sided Derivatives -/

private lemma hasOneSidedDerivAt_of_pieces {f gL gR : ℝ → ℝ} {c γ d dL dR : ℝ}
    (hc : c < γ) (hd : γ < d) (hL : ∀ τ ∈ Set.Icc c γ, f τ = gL τ)
    (hγR : f γ = gR γ) (hR : ∀ τ ∈ Set.Ioc γ d, f τ = gR τ)
    (hdL : HasDerivAt gL dL γ) (hdR : HasDerivAt gR dR γ) : HasOneSidedDerivAt f γ dL dR :=
  (hasOneSidedDerivAt_iff _ _ _ _).mpr
    ⟨hdL.hasDerivWithinAt.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem
        (inter_mem_nhdsWithin (Set.Iic γ) (Ioi_mem_nhds hc))
        fun τ (hτ : τ ∈ Set.Iic γ ∩ Set.Ioi c) ↦ hL τ ⟨hτ.2.le, hτ.1⟩) (hL γ ⟨hc.le, le_rfl⟩),
      hdR.hasDerivWithinAt.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem
        (inter_mem_nhdsWithin (Set.Ici γ) (Iio_mem_nhds hd))
        fun τ (hτ : τ ∈ Set.Ici γ ∩ Set.Iio d) ↦
          (eq_or_lt_of_le hτ.1).elim (fun h ↦ h ▸ hγR) fun h ↦ hR τ ⟨h, hτ.2.le⟩) hγR⟩

private lemma hasDerivAt_sinh_left_piece (ω γ e : ℝ) :
    HasDerivAt (fun τ ↦ e * Real.sinh (ω * τ) / Real.sinh (ω * γ)) (ω * Real.coth (ω * γ) * e) γ :=
  ((((hasDerivAt_sinh_sub ω 0 γ).const_mul e).div_const (Real.sinh (ω * γ))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ by simp)).congr_deriv (by simp [Real.coth_def]; ring)

private lemma hasDerivAt_sinh_right_piece (L γ ω e : ℝ) :
    HasDerivAt (fun τ ↦ e * Real.sinh (ω * (L - τ)) / Real.sinh (ω * (L - γ)))
      (-ω * Real.coth (ω * (L - γ)) * e) γ :=
  (((hasDerivAt_sinh_rev ω L γ).const_mul e).div_const (Real.sinh (ω * (L - γ)))).congr_deriv
    (by rw [Real.coth_def]; ring)

private lemma hasDerivAt_cosh_left_piece (ω γ e : ℝ) :
    HasDerivAt (fun τ ↦ e * Real.cosh (ω * τ) / Real.cosh (ω * γ)) (ω * Real.tanh (ω * γ) * e) γ :=
  ((((hasDerivAt_cosh_sub ω 0 γ).const_mul e).div_const (Real.cosh (ω * γ))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ by simp)).congr_deriv
    (by simp [Real.tanh_eq_sinh_div_cosh]; ring)

private lemma hasDerivAt_cosh_right_piece (L γ ω e : ℝ) :
    HasDerivAt (fun τ ↦ e * Real.cosh (ω * (L - τ)) / Real.cosh (ω * (L - γ)))
      (-ω * Real.tanh (ω * (L - γ)) * e) γ :=
  (((hasDerivAt_cosh_rev ω L γ).const_mul e).div_const (Real.cosh (ω * (L - γ)))).congr_deriv
    (by rw [Real.tanh_eq_sinh_div_cosh]; ring)

private lemma hasDerivAt_mid_sinh_left (γ₁ γ₂ ω e₁ e₂ : ℝ) :
    HasDerivAt (fun τ ↦ (e₁ * Real.sinh (ω * (γ₂ - τ)) + e₂ * Real.sinh (ω * (τ - γ₁))) /
        Real.sinh (ω * (γ₂ - γ₁)))
      (-ω * Real.coth (ω * (γ₂ - γ₁)) * e₁ + (ω / Real.sinh (ω * (γ₂ - γ₁))) * e₂) γ₁ :=
  ((((hasDerivAt_sinh_rev ω γ₂ γ₁).const_mul e₁).add ((hasDerivAt_sinh_sub ω γ₁ γ₁).const_mul
    e₂)).div_const (Real.sinh (ω * (γ₂ - γ₁)))).congr_deriv (by simp [Real.coth_def]; ring)

private lemma hasDerivAt_mid_sinh_right (γ₁ γ₂ ω e₁ e₂ : ℝ) :
    HasDerivAt (fun τ ↦ (e₁ * Real.sinh (ω * (γ₂ - τ)) + e₂ * Real.sinh (ω * (τ - γ₁))) /
        Real.sinh (ω * (γ₂ - γ₁)))
      (-(ω / Real.sinh (ω * (γ₂ - γ₁))) * e₁ + ω * Real.coth (ω * (γ₂ - γ₁)) * e₂) γ₂ :=
  ((((hasDerivAt_sinh_rev ω γ₂ γ₂).const_mul e₁).add ((hasDerivAt_sinh_sub ω γ₁ γ₂).const_mul
    e₂)).div_const (Real.sinh (ω * (γ₂ - γ₁)))).congr_deriv (by simp [Real.coth_def]; ring)

/-- One-sided derivatives of `sinhFirstDirichlet` at `γ₂`. -/
theorem hasOneSidedDerivAt_sinhFirstDirichlet {L γ₂ ω e : ℝ}
    (hγ₂ : 0 < γ₂) (hL : γ₂ < L) (hω : ω ≠ 0) :
    HasOneSidedDerivAt (sinhFirstDirichlet L γ₂ ω e) γ₂
      (ω * Real.coth (ω * γ₂) * e) (-ω * Real.coth (ω * (L - γ₂)) * e) :=
  hasOneSidedDerivAt_of_pieces hγ₂ hL (fun _ hτ ↦ by simp [sinhFirstDirichlet_def, hτ.2])
    (by simp [sinhFirstDirichlet_def, sinh_mul_ne_zero hω hγ₂,
      sinh_mul_ne_zero hω (sub_pos.mpr hL)])
    (fun _ hτ ↦ by simp [sinhFirstDirichlet_def, hτ.1.not_ge])
    (hasDerivAt_sinh_left_piece ω γ₂ e) (hasDerivAt_sinh_right_piece L γ₂ ω e)

/-- One-sided derivatives of `sinhMidDirichlet` at `γ₁`. -/
theorem hasOneSidedDerivAt_sinhMidDirichlet_left {L γ₁ γ₂ ω e₁ e₂ : ℝ}
    (hgeom : IsStaircaseGeom L γ₁ γ₂) (hω : ω ≠ 0) :
    HasOneSidedDerivAt (sinhMidDirichlet L γ₁ γ₂ ω e₁ e₂) γ₁ (ω * Real.coth (ω * γ₁) * e₁)
      (-ω * Real.coth (ω * (γ₂ - γ₁)) * e₁ + (ω / Real.sinh (ω * (γ₂ - γ₁))) * e₂) :=
  hasOneSidedDerivAt_of_pieces hgeom.γ₁_pos hgeom.γ₁_lt_γ₂
    (fun _ hτ ↦ by simp [sinhMidDirichlet_def, hτ.2])
    (by simp [sinhMidDirichlet_def, sinh_mul_ne_zero hω hgeom.γ₁_pos,
      sinh_mul_ne_zero hω hgeom.γ₂_sub_γ₁_pos])
    (fun _ hτ ↦ by simp [sinhMidDirichlet_def, hτ.1.not_ge, hτ.2])
    (hasDerivAt_sinh_left_piece ω γ₁ e₁) (hasDerivAt_mid_sinh_left γ₁ γ₂ ω e₁ e₂)

/-- One-sided derivatives of `sinhMidDirichlet` at `γ₂`. -/
theorem hasOneSidedDerivAt_sinhMidDirichlet_right {L γ₁ γ₂ ω e₁ e₂ : ℝ}
    (hgeom : IsStaircaseGeom L γ₁ γ₂) (hω : ω ≠ 0) :
    HasOneSidedDerivAt (sinhMidDirichlet L γ₁ γ₂ ω e₁ e₂) γ₂
      (-(ω / Real.sinh (ω * (γ₂ - γ₁))) * e₁ + ω * Real.coth (ω * (γ₂ - γ₁)) * e₂)
      (-ω * Real.coth (ω * (L - γ₂)) * e₂) :=
  hasOneSidedDerivAt_of_pieces hgeom.γ₁_lt_γ₂ hgeom.γ₂_lt_L
    (fun _ hτ ↦ (eq_or_lt_of_le hτ.1).elim
      (fun h ↦ by subst h; simp [sinhMidDirichlet_def, sinh_mul_ne_zero hω hgeom.γ₁_pos,
        sinh_mul_ne_zero hω hgeom.γ₂_sub_γ₁_pos])
      fun hlt ↦ by simp [sinhMidDirichlet_def, hlt.not_ge, hτ.2])
    (by simp [sinhMidDirichlet_def, hgeom.γ₁_lt_γ₂.not_ge, sinh_mul_ne_zero hω hgeom.γ₂_sub_γ₁_pos,
      sinh_mul_ne_zero hω hgeom.L_sub_γ₂_pos])
    (fun _ hτ ↦ by simp [sinhMidDirichlet_def, (hgeom.γ₁_lt_γ₂.trans hτ.1).not_ge, hτ.1.not_ge])
    (hasDerivAt_mid_sinh_right γ₁ γ₂ ω e₁ e₂) (hasDerivAt_sinh_right_piece L γ₂ ω e₂)

/-- One-sided derivatives of `sinhLastDirichlet` at `γ₁`. -/
theorem hasOneSidedDerivAt_sinhLastDirichlet {L γ₁ ω e : ℝ}
    (hγ₁ : 0 < γ₁) (hL : γ₁ < L) (hω : ω ≠ 0) :
    HasOneSidedDerivAt (sinhLastDirichlet L γ₁ ω e) γ₁
      (ω * Real.coth (ω * γ₁) * e) (-ω * Real.coth (ω * (L - γ₁)) * e) :=
  hasOneSidedDerivAt_of_pieces hγ₁ hL (fun _ hτ ↦ by simp [sinhLastDirichlet_def, hτ.2])
    (by simp [sinhLastDirichlet_def, sinh_mul_ne_zero hω hγ₁, sinh_mul_ne_zero hω (sub_pos.mpr hL)])
    (fun _ hτ ↦ by simp [sinhLastDirichlet_def, hτ.1.not_ge])
    (hasDerivAt_sinh_left_piece ω γ₁ e) (hasDerivAt_sinh_right_piece L γ₁ ω e)

/-- One-sided derivatives of `coshSinhFirstNeumann` at `γ₂`. -/
theorem hasOneSidedDerivAt_coshSinhFirstNeumann {L γ₂ ω e : ℝ} (hγ₂ : 0 < γ₂) (hω : ω ≠ 0) :
    HasOneSidedDerivAt (coshSinhFirstNeumann L γ₂ ω e) γ₂
      (ω * Real.coth (ω * γ₂) * e) (-ω * Real.tanh (ω * (L - γ₂)) * e) :=
  hasOneSidedDerivAt_of_pieces hγ₂ (lt_add_one γ₂)
    (fun _ hτ ↦ by simp [coshSinhFirstNeumann_def, hτ.2])
    (by simp [coshSinhFirstNeumann_def, sinh_mul_ne_zero hω hγ₂, (Real.cosh_pos _).ne'])
    (fun _ hτ ↦ by simp [coshSinhFirstNeumann_def, hτ.1.not_ge])
    (hasDerivAt_sinh_left_piece ω γ₂ e) (hasDerivAt_cosh_right_piece L γ₂ ω e)

/-- One-sided derivatives of `coshSinhMidNeumann` at `γ₁`. -/
theorem hasOneSidedDerivAt_coshSinhMidNeumann_left {L γ₁ γ₂ ω e₁ e₂ : ℝ}
    (hgeom : IsStaircaseGeom L γ₁ γ₂) (hω : ω ≠ 0) :
    HasOneSidedDerivAt (coshSinhMidNeumann L γ₁ γ₂ ω e₁ e₂) γ₁ (ω * Real.tanh (ω * γ₁) * e₁)
      (-ω * Real.coth (ω * (γ₂ - γ₁)) * e₁ + (ω / Real.sinh (ω * (γ₂ - γ₁))) * e₂) :=
  hasOneSidedDerivAt_of_pieces hgeom.γ₁_pos hgeom.γ₁_lt_γ₂
    (fun _ hτ ↦ by simp [coshSinhMidNeumann_def, hτ.2])
    (by simp [coshSinhMidNeumann_def, (Real.cosh_pos _).ne',
      sinh_mul_ne_zero hω hgeom.γ₂_sub_γ₁_pos])
    (fun _ hτ ↦ by simp [coshSinhMidNeumann_def, hτ.1.not_ge, hτ.2])
    (hasDerivAt_cosh_left_piece ω γ₁ e₁) (hasDerivAt_mid_sinh_left γ₁ γ₂ ω e₁ e₂)

/-- One-sided derivatives of `coshSinhMidNeumann` at `γ₂`. -/
theorem hasOneSidedDerivAt_coshSinhMidNeumann_right {L γ₁ γ₂ ω e₁ e₂ : ℝ}
    (hgeom : IsStaircaseGeom L γ₁ γ₂) (hω : ω ≠ 0) :
    HasOneSidedDerivAt (coshSinhMidNeumann L γ₁ γ₂ ω e₁ e₂) γ₂
      (-(ω / Real.sinh (ω * (γ₂ - γ₁))) * e₁ + ω * Real.coth (ω * (γ₂ - γ₁)) * e₂)
      (-ω * Real.tanh (ω * (L - γ₂)) * e₂) :=
  hasOneSidedDerivAt_of_pieces hgeom.γ₁_lt_γ₂ hgeom.γ₂_lt_L
    (fun _ hτ ↦ (eq_or_lt_of_le hτ.1).elim
      (fun h ↦ by subst h; simp [coshSinhMidNeumann_def, (Real.cosh_pos _).ne',
        sinh_mul_ne_zero hω hgeom.γ₂_sub_γ₁_pos])
      fun hlt ↦ by simp [coshSinhMidNeumann_def, hlt.not_ge, hτ.2])
    (by simp [coshSinhMidNeumann_def, hgeom.γ₁_lt_γ₂.not_ge,
      sinh_mul_ne_zero hω hgeom.γ₂_sub_γ₁_pos, (Real.cosh_pos _).ne'])
    (fun _ hτ ↦ by simp [coshSinhMidNeumann_def, (hgeom.γ₁_lt_γ₂.trans hτ.1).not_ge, hτ.1.not_ge])
    (hasDerivAt_mid_sinh_right γ₁ γ₂ ω e₁ e₂) (hasDerivAt_cosh_right_piece L γ₂ ω e₂)

/-- One-sided derivatives of `coshSinhLastNeumann` at `γ₁`. -/
theorem hasOneSidedDerivAt_coshSinhLastNeumann {L γ₁ ω e : ℝ}
    (hγ₁ : 0 < γ₁) (hL : γ₁ < L) (hω : ω ≠ 0) :
    HasOneSidedDerivAt (coshSinhLastNeumann L γ₁ ω e) γ₁
      (ω * Real.tanh (ω * γ₁) * e) (-ω * Real.coth (ω * (L - γ₁)) * e) :=
  hasOneSidedDerivAt_of_pieces hγ₁ hL (fun _ hτ ↦ by simp [coshSinhLastNeumann_def, hτ.2])
    (by simp [coshSinhLastNeumann_def, (Real.cosh_pos _).ne', sinh_mul_ne_zero hω (sub_pos.mpr hL)])
    (fun _ hτ ↦ by simp [coshSinhLastNeumann_def, hτ.1.not_ge])
    (hasDerivAt_cosh_left_piece ω γ₁ e) (hasDerivAt_sinh_right_piece L γ₁ ω e)

/-! ### 4. PDE and Boundary-Condition Soundness (`SolvesModeFracture1D`) -/

private lemma solvesMode1D_sinh_sub (ν ω c₁ c₂ s₁ s₂ a b : ℝ) :
    SolvesMode1D ν ω (fun τ ↦ c₁ * Real.sinh (ω * (s₁ - τ)) + c₂ * Real.sinh (ω * (τ - s₂)))
      a b :=
  (solvesMode1D_iff _ _ _ _ _).mpr ⟨by fun_prop,
    fun τ ↦ c₁ * (-ω * Real.cosh (ω * (s₁ - τ))) + c₂ * (ω * Real.cosh (ω * (τ - s₂))),
    fun τ ↦ c₁ * (ω ^ 2 * Real.sinh (ω * (s₁ - τ))) + c₂ * (ω ^ 2 * Real.sinh (ω * (τ - s₂))),
    fun τ _ ↦ ⟨((hasDerivAt_sinh_rev ω s₁ τ).const_mul c₁).add
        ((hasDerivAt_sinh_sub ω s₂ τ).const_mul c₂),
      ((((hasDerivAt_cosh_rev ω s₁ τ).const_mul (-ω)).const_mul c₁).add
        (((hasDerivAt_cosh_sub ω s₂ τ).const_mul ω).const_mul c₂)).congr_deriv (by ring), by ring⟩⟩

private lemma solvesMode1D_cosh_sub (ν ω c s a b : ℝ) :
    SolvesMode1D ν ω (fun τ ↦ c * Real.cosh (ω * (s - τ))) a b :=
  (solvesMode1D_iff _ _ _ _ _).mpr ⟨by fun_prop,
    fun τ ↦ c * (-ω * Real.sinh (ω * (s - τ))), fun τ ↦ c * (ω ^ 2 * Real.cosh (ω * (s - τ))),
    fun τ _ ↦ ⟨(hasDerivAt_cosh_rev ω s τ).const_mul c,
      (((hasDerivAt_sinh_rev ω s τ).const_mul (-ω)).const_mul c).congr_deriv (by ring), by ring⟩⟩

private lemma solvesMode1D_sinh_left (ν ω γ e : ℝ) {u : ℝ → ℝ}
    (hu : ∀ τ ∈ Set.Icc 0 γ, u τ = e * Real.sinh (ω * τ) / Real.sinh (ω * γ)) :
    SolvesMode1D ν ω u 0 γ :=
  solvesMode1D_congr (fun τ hτ ↦ by rw [hu τ hτ]; simp; ring)
    (solvesMode1D_sinh_sub ν ω 0 (e / Real.sinh (ω * γ)) 0 0 0 γ)

private lemma solvesMode1D_sinh_right (ν ω γ L e : ℝ) {u : ℝ → ℝ}
    (hγ : u γ = e) (hsh : Real.sinh (ω * (L - γ)) ≠ 0)
    (hu : ∀ τ ∈ Set.Ioc γ L, u τ = e * Real.sinh (ω * (L - τ)) / Real.sinh (ω * (L - γ))) :
    SolvesMode1D ν ω u γ L :=
  solvesMode1D_congr (fun τ hτ ↦ (eq_or_lt_of_le hτ.1).elim
      (fun h ↦ by subst h; rw [hγ]; simp [div_mul_cancel₀ _ hsh])
      (fun hlt ↦ by rw [hu τ ⟨hlt, hτ.2⟩]; simp; ring))
    (solvesMode1D_sinh_sub ν ω (e / Real.sinh (ω * (L - γ))) 0 L 0 γ L)

private lemma solvesMode1D_sinh_mid (ν ω γ₁ γ₂ e₁ e₂ : ℝ) {u : ℝ → ℝ}
    (h1 : u γ₁ = e₁) (hsh : Real.sinh (ω * (γ₂ - γ₁)) ≠ 0)
    (hu : ∀ τ ∈ Set.Ioc γ₁ γ₂, u τ = (e₁ * Real.sinh (ω * (γ₂ - τ)) +
      e₂ * Real.sinh (ω * (τ - γ₁))) / Real.sinh (ω * (γ₂ - γ₁))) :
    SolvesMode1D ν ω u γ₁ γ₂ :=
  solvesMode1D_congr (fun τ hτ ↦ (eq_or_lt_of_le hτ.1).elim
      (fun h ↦ by subst h; rw [h1]; simp [div_mul_cancel₀ _ hsh])
      (fun hlt ↦ by rw [hu τ ⟨hlt, hτ.2⟩]; ring))
    (solvesMode1D_sinh_sub ν ω (e₁ / Real.sinh (ω * (γ₂ - γ₁)))
      (e₂ / Real.sinh (ω * (γ₂ - γ₁))) γ₂ γ₁ γ₁ γ₂)

private lemma solvesMode1D_cosh_left (ν ω γ₁ e : ℝ) {u : ℝ → ℝ}
    (hu : ∀ τ ∈ Set.Icc 0 γ₁, u τ = e * Real.cosh (ω * τ) / Real.cosh (ω * γ₁)) :
    SolvesMode1D ν ω u 0 γ₁ :=
  solvesMode1D_congr (fun τ hτ ↦ by rw [hu τ hτ, zero_sub, mul_neg, Real.cosh_neg]; ring)
    (solvesMode1D_cosh_sub ν ω (e / Real.cosh (ω * γ₁)) 0 0 γ₁)

private lemma solvesMode1D_cosh_right (ν ω γ₂ L e : ℝ) {u : ℝ → ℝ}
    (hγ₂ : u γ₂ = e) (hu : ∀ τ ∈ Set.Ioc γ₂ L,
      u τ = e * Real.cosh (ω * (L - τ)) / Real.cosh (ω * (L - γ₂))) :
    SolvesMode1D ν ω u γ₂ L :=
  solvesMode1D_congr (fun τ hτ ↦ (eq_or_lt_of_le hτ.1).elim
      (fun h ↦ by subst h; rw [hγ₂]; simp [div_mul_cancel₀ _ (Real.cosh_pos _).ne'])
      (fun hlt ↦ by rw [hu τ ⟨hlt, hτ.2⟩]; ring))
    (solvesMode1D_cosh_sub ν ω (e / Real.cosh (ω * (L - γ₂))) L γ₂ L)

private lemma hasDerivWithinAt_cosh_Ici_zero {v : ℝ → ℝ} (γ ω c : ℝ) (hγ : 0 < γ)
    (hv : ∀ τ ∈ Set.Icc 0 γ, v τ = c * Real.cosh (ω * τ)) :
    HasDerivWithinAt v 0 (Set.Ici 0) 0 :=
  ((hasDerivAt_cosh_rev ω 0 0).const_mul c |>.congr_deriv (by simp)).hasDerivWithinAt
    |>.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem
      (inter_mem_nhdsWithin (Set.Ici 0) (Iio_mem_nhds hγ))
      fun τ (hτ : τ ∈ Set.Ici 0 ∩ Set.Iio γ) ↦ by
        rw [hv τ ⟨hτ.1, hτ.2.le⟩, zero_sub, mul_neg, Real.cosh_neg])
    (by rw [hv 0 ⟨le_rfl, hγ.le⟩]; simp)

private lemma hasDerivWithinAt_cosh_Iic_zero {v : ℝ → ℝ} (γ L ω c : ℝ) (hγL : γ < L)
    (hv : ∀ τ ∈ Set.Ioc γ L, v τ = c * Real.cosh (ω * (L - τ))) :
    HasDerivWithinAt v 0 (Set.Iic L) L :=
  ((hasDerivAt_cosh_rev ω L L).const_mul c |>.congr_deriv (by simp)).hasDerivWithinAt
    |>.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem
      (inter_mem_nhdsWithin (Set.Iic L) (Ioi_mem_nhds hγL))
      fun τ (hτ : τ ∈ Set.Iic L ∩ Set.Ioi γ) ↦ hv τ ⟨hτ.2, hτ.1⟩) (hv L ⟨hγL, le_rfl⟩)

/-- `sinhFirstDirichlet L γ₂ ω e` solves the homogeneous mode-`ω` Dirichlet problem on `F_0`. -/
theorem solvesModeFracture1D_sinhFirstDirichlet {N : ℕ} {L γ₁ γ₂ ν ω e : ℝ} {j : Fin N}
    (hN : 2 ≤ N) (hgeom : IsStaircaseGeom L γ₁ γ₂) (hω : ω ≠ 0) (hj : j.val = 0) :
    SolvesModeFracture1D .dirichlet N L γ₁ γ₂ ν ω (sinhFirstDirichlet L γ₂ ω e) j := by
  rw [solvesModeFracture1D_def]; refine ⟨hN, ?_⟩; simp only [hj, ↓reduceIte]
  exact ⟨solvesMode1D_sinh_left ν ω γ₂ e fun _ hτ ↦ by simp [sinhFirstDirichlet_def, hτ.2],
    solvesMode1D_sinh_right ν ω γ₂ L e
      (by simp [sinhFirstDirichlet_def, sinh_mul_ne_zero hω hgeom.γ₂_pos])
      (sinh_mul_ne_zero hω hgeom.L_sub_γ₂_pos)
      fun _ hτ ↦ by simp [sinhFirstDirichlet_def, hτ.1.not_ge],
    ⟨_, _, hasOneSidedDerivAt_sinhFirstDirichlet hgeom.γ₂_pos hgeom.γ₂_lt_L hω⟩,
    by simp [sinhFirstDirichlet_def, hgeom.γ₂_pos.le],
    by simp [sinhFirstDirichlet_def, hgeom.γ₂_lt_L.not_ge]⟩

/-- `sinhMidDirichlet L γ₁ γ₂ ω e₁ e₂` solves the homogeneous mode-`ω` Dirichlet problem on an
interior fracture `F_j`. -/
theorem solvesModeFracture1D_sinhMidDirichlet {N : ℕ} {L γ₁ γ₂ ν ω e₁ e₂ : ℝ} {j : Fin N}
    (hN : 2 ≤ N) (hgeom : IsStaircaseGeom L γ₁ γ₂) (hω : ω ≠ 0)
    (hj0 : 0 < j.val) (hjN : j.val + 1 < N) :
    SolvesModeFracture1D .dirichlet N L γ₁ γ₂ ν ω (sinhMidDirichlet L γ₁ γ₂ ω e₁ e₂) j := by
  have hsh₁₂ := sinh_mul_ne_zero hω hgeom.γ₂_sub_γ₁_pos
  rw [solvesModeFracture1D_def]; refine ⟨hN, ?_⟩; simp only [hj0.ne', ↓reduceIte, hjN.ne]
  exact ⟨solvesMode1D_sinh_left ν ω γ₁ e₁ fun _ hτ ↦ by simp [sinhMidDirichlet_def, hτ.2],
    solvesMode1D_sinh_mid ν ω γ₁ γ₂ e₁ e₂
      (by simp [sinhMidDirichlet_def, sinh_mul_ne_zero hω hgeom.γ₁_pos]) hsh₁₂
      fun _ hτ ↦ by simp [sinhMidDirichlet_def, hτ.1.not_ge, hτ.2],
    solvesMode1D_sinh_right ν ω γ₂ L e₂
      (by simp [sinhMidDirichlet_def, hgeom.γ₁_lt_γ₂.not_ge, hsh₁₂])
      (sinh_mul_ne_zero hω hgeom.L_sub_γ₂_pos)
      fun _ hτ ↦ by simp [sinhMidDirichlet_def, (hgeom.γ₁_lt_γ₂.trans hτ.1).not_ge, hτ.1.not_ge],
    ⟨_, _, hasOneSidedDerivAt_sinhMidDirichlet_left hgeom hω⟩,
    ⟨_, _, hasOneSidedDerivAt_sinhMidDirichlet_right hgeom hω⟩,
    by simp [sinhMidDirichlet_def, hgeom.γ₁_pos.le], by simp [sinhMidDirichlet_def,
      (hgeom.γ₁_lt_γ₂.trans hgeom.γ₂_lt_L).not_ge, hgeom.γ₂_lt_L.not_ge]⟩

/-- `sinhLastDirichlet L γ₁ ω e` solves the homogeneous mode-`ω` Dirichlet problem on `F_{N-1}`. -/
theorem solvesModeFracture1D_sinhLastDirichlet {N : ℕ} {L γ₁ γ₂ ν ω e : ℝ} {j : Fin N}
    (hN : 2 ≤ N) (hgeom : IsStaircaseGeom L γ₁ γ₂) (hω : ω ≠ 0) (hj : j.val + 1 = N) :
    SolvesModeFracture1D .dirichlet N L γ₁ γ₂ ν ω (sinhLastDirichlet L γ₁ ω e) j := by
  have hγ₁L : γ₁ < L := hgeom.γ₁_lt_γ₂.trans hgeom.γ₂_lt_L
  have hne0 : j.val ≠ 0 := by omega
  rw [solvesModeFracture1D_def]; refine ⟨hN, ?_⟩; simp only [hne0, ↓reduceIte, hj]
  exact ⟨solvesMode1D_sinh_left ν ω γ₁ e fun _ hτ ↦ by simp [sinhLastDirichlet_def, hτ.2],
    solvesMode1D_sinh_right ν ω γ₁ L e
      (by simp [sinhLastDirichlet_def, sinh_mul_ne_zero hω hgeom.γ₁_pos])
      (sinh_mul_ne_zero hω hgeom.L_sub_γ₁_pos)
      fun _ hτ ↦ by simp [sinhLastDirichlet_def, hτ.1.not_ge],
    ⟨_, _, hasOneSidedDerivAt_sinhLastDirichlet hgeom.γ₁_pos hγ₁L hω⟩,
    by simp [sinhLastDirichlet_def, hgeom.γ₁_pos.le], by simp [sinhLastDirichlet_def, hγ₁L.not_ge]⟩

/-- `coshSinhFirstNeumann L γ₂ ω e` solves the homogeneous mode-`ω` Neumann problem on `F_0`. -/
theorem solvesModeFracture1D_coshSinhFirstNeumann {N : ℕ} {L γ₁ γ₂ ν ω e : ℝ} {j : Fin N}
    (hN : 2 ≤ N) (hgeom : IsStaircaseGeom L γ₁ γ₂) (hω : ω ≠ 0) (hj : j.val = 0) :
    SolvesModeFracture1D .neumann N L γ₁ γ₂ ν ω (coshSinhFirstNeumann L γ₂ ω e) j := by
  rw [solvesModeFracture1D_def]; refine ⟨hN, ?_⟩; simp only [hj, ↓reduceIte]
  exact ⟨solvesMode1D_sinh_left ν ω γ₂ e fun _ hτ ↦ by simp [coshSinhFirstNeumann_def, hτ.2],
    solvesMode1D_cosh_right ν ω γ₂ L e
      (by simp [coshSinhFirstNeumann_def, sinh_mul_ne_zero hω hgeom.γ₂_pos])
      fun _ hτ ↦ by simp [coshSinhFirstNeumann_def, hτ.1.not_ge],
    ⟨_, _, hasOneSidedDerivAt_coshSinhFirstNeumann hgeom.γ₂_pos hω⟩,
    by simp [coshSinhFirstNeumann_def, hgeom.γ₂_pos.le],
    hasDerivWithinAt_cosh_Iic_zero γ₂ L ω (e / Real.cosh (ω * (L - γ₂))) hgeom.γ₂_lt_L
      fun _ hτ ↦ by simp [coshSinhFirstNeumann_def, hτ.1.not_ge]; ring⟩

/-- `coshSinhMidNeumann L γ₁ γ₂ ω e₁ e₂` solves the homogeneous mode-`ω` Neumann problem on an
interior fracture `F_j`. -/
theorem solvesModeFracture1D_coshSinhMidNeumann {N : ℕ} {L γ₁ γ₂ ν ω e₁ e₂ : ℝ} {j : Fin N}
    (hN : 2 ≤ N) (hgeom : IsStaircaseGeom L γ₁ γ₂) (hω : ω ≠ 0)
    (hj0 : 0 < j.val) (hjN : j.val + 1 < N) :
    SolvesModeFracture1D .neumann N L γ₁ γ₂ ν ω (coshSinhMidNeumann L γ₁ γ₂ ω e₁ e₂) j := by
  have hsh₁₂ := sinh_mul_ne_zero hω hgeom.γ₂_sub_γ₁_pos
  rw [solvesModeFracture1D_def]; refine ⟨hN, ?_⟩; simp only [hj0.ne', ↓reduceIte, hjN.ne]
  exact ⟨solvesMode1D_cosh_left ν ω γ₁ e₁ fun _ hτ ↦ by simp [coshSinhMidNeumann_def, hτ.2],
    solvesMode1D_sinh_mid ν ω γ₁ γ₂ e₁ e₂
      (by simp [coshSinhMidNeumann_def, (Real.cosh_pos _).ne']) hsh₁₂
      fun _ hτ ↦ by simp [coshSinhMidNeumann_def, hτ.1.not_ge, hτ.2],
    solvesMode1D_cosh_right ν ω γ₂ L e₂
      (by simp [coshSinhMidNeumann_def, hgeom.γ₁_lt_γ₂.not_ge, hsh₁₂])
      fun _ hτ ↦ by simp [coshSinhMidNeumann_def, (hgeom.γ₁_lt_γ₂.trans hτ.1).not_ge, hτ.1.not_ge],
    ⟨_, _, hasOneSidedDerivAt_coshSinhMidNeumann_left hgeom hω⟩,
    ⟨_, _, hasOneSidedDerivAt_coshSinhMidNeumann_right hgeom hω⟩,
    hasDerivWithinAt_cosh_Ici_zero γ₁ ω (e₁ / Real.cosh (ω * γ₁)) hgeom.γ₁_pos fun _ hτ ↦ by
      simp [coshSinhMidNeumann_def, hτ.2]; ring,
    hasDerivWithinAt_cosh_Iic_zero γ₂ L ω (e₂ / Real.cosh (ω * (L - γ₂))) hgeom.γ₂_lt_L
      fun _ hτ ↦ by
        simp [coshSinhMidNeumann_def, (hgeom.γ₁_lt_γ₂.trans hτ.1).not_ge, hτ.1.not_ge]; ring⟩

/-- `coshSinhLastNeumann L γ₁ ω e` solves the homogeneous mode-`ω` Neumann problem on `F_{N-1}`. -/
theorem solvesModeFracture1D_coshSinhLastNeumann {N : ℕ} {L γ₁ γ₂ ν ω e : ℝ} {j : Fin N}
    (hN : 2 ≤ N) (hgeom : IsStaircaseGeom L γ₁ γ₂) (hω : ω ≠ 0) (hj : j.val + 1 = N) :
    SolvesModeFracture1D .neumann N L γ₁ γ₂ ν ω (coshSinhLastNeumann L γ₁ ω e) j := by
  have hγ₁L : γ₁ < L := hgeom.γ₁_lt_γ₂.trans hgeom.γ₂_lt_L
  have hne0 : j.val ≠ 0 := by omega
  rw [solvesModeFracture1D_def]; refine ⟨hN, ?_⟩; simp only [hne0, ↓reduceIte, hj]
  exact ⟨solvesMode1D_cosh_left ν ω γ₁ e fun _ hτ ↦ by simp [coshSinhLastNeumann_def, hτ.2],
    solvesMode1D_sinh_right ν ω γ₁ L e (by simp [coshSinhLastNeumann_def, (Real.cosh_pos _).ne'])
      (sinh_mul_ne_zero hω hgeom.L_sub_γ₁_pos)
      fun _ hτ ↦ by simp [coshSinhLastNeumann_def, hτ.1.not_ge],
    ⟨_, _, hasOneSidedDerivAt_coshSinhLastNeumann hgeom.γ₁_pos hγ₁L hω⟩,
    hasDerivWithinAt_cosh_Ici_zero γ₁ ω (e / Real.cosh (ω * γ₁)) hgeom.γ₁_pos fun _ hτ ↦ by
      simp [coshSinhLastNeumann_def, hτ.2]; ring,
    by simp [coshSinhLastNeumann_def, hγ₁L.not_ge]⟩

/-! ### 5. Derivative Jump Formulas -/

/-- Derivative jump of `sinhFirstDirichlet` at `γ₂`. -/
theorem derivJump_sinhFirstDirichlet {L γ₂ ω e dL dR : ℝ} (hγ₂ : 0 < γ₂) (hL : γ₂ < L)
    (hω : ω ≠ 0) (hd : HasOneSidedDerivAt (sinhFirstDirichlet L γ₂ ω e) γ₂ dL dR) :
    derivJump dL dR = ω * (Real.coth (ω * γ₂) + Real.coth (ω * (L - γ₂))) * e := by
  obtain ⟨rfl, rfl⟩ :=
    hasOneSidedDerivAt_unique hd (hasOneSidedDerivAt_sinhFirstDirichlet hγ₂ hL hω)
  rw [derivJump_def]; ring

/-- Derivative jump of `sinhMidDirichlet` at `γ₁`. -/
theorem derivJump_sinhMidDirichlet_left {L γ₁ γ₂ ω e₁ e₂ dL dR : ℝ}
    (hgeom : IsStaircaseGeom L γ₁ γ₂) (hω : ω ≠ 0)
    (hd : HasOneSidedDerivAt (sinhMidDirichlet L γ₁ γ₂ ω e₁ e₂) γ₁ dL dR) :
    derivJump dL dR = ω * (Real.coth (ω * γ₁) + Real.coth (ω * (γ₂ - γ₁))) * e₁ -
      (ω / Real.sinh (ω * (γ₂ - γ₁))) * e₂ := by
  obtain ⟨rfl, rfl⟩ :=
    hasOneSidedDerivAt_unique hd (hasOneSidedDerivAt_sinhMidDirichlet_left hgeom hω)
  rw [derivJump_def]; ring

/-- Derivative jump of `sinhMidDirichlet` at `γ₂`. -/
theorem derivJump_sinhMidDirichlet_right {L γ₁ γ₂ ω e₁ e₂ dL dR : ℝ}
    (hgeom : IsStaircaseGeom L γ₁ γ₂) (hω : ω ≠ 0)
    (hd : HasOneSidedDerivAt (sinhMidDirichlet L γ₁ γ₂ ω e₁ e₂) γ₂ dL dR) :
    derivJump dL dR = -(ω / Real.sinh (ω * (γ₂ - γ₁))) * e₁ +
      ω * (Real.coth (ω * (L - γ₂)) + Real.coth (ω * (γ₂ - γ₁))) * e₂ := by
  obtain ⟨rfl, rfl⟩ :=
    hasOneSidedDerivAt_unique hd (hasOneSidedDerivAt_sinhMidDirichlet_right hgeom hω)
  rw [derivJump_def]; ring

/-- Derivative jump of `sinhLastDirichlet` at `γ₁`. -/
theorem derivJump_sinhLastDirichlet {L γ₁ ω e dL dR : ℝ} (hγ₁ : 0 < γ₁) (hL : γ₁ < L)
    (hω : ω ≠ 0) (hd : HasOneSidedDerivAt (sinhLastDirichlet L γ₁ ω e) γ₁ dL dR) :
    derivJump dL dR = ω * (Real.coth (ω * γ₁) + Real.coth (ω * (L - γ₁))) * e := by
  obtain ⟨rfl, rfl⟩ := hasOneSidedDerivAt_unique hd (hasOneSidedDerivAt_sinhLastDirichlet hγ₁ hL hω)
  rw [derivJump_def]; ring

/-- Trace derivative jump at `γ₂` for any mode-`ω` Dirichlet solution `v` on `F_j` (`j + 1 < N`). -/
theorem sinh_dirichlet_jump_γ₂ {N : ℕ} {L γ₁ γ₂ ν ω dL dR : ℝ} {v : ℝ → ℝ} {j : Fin N}
    (hgeom : IsStaircaseGeom L γ₁ γ₂) (hν : ν ≠ 0) (hω : ω ≠ 0)
    (hsol : SolvesModeFracture1D .dirichlet N L γ₁ γ₂ ν ω v j) (hjN : j.val + 1 < N)
    (hd : HasOneSidedDerivAt v γ₂ dL dR) :
    if j.val = 0 then derivJump dL dR = ω * (Real.coth (ω * γ₂) + Real.coth (ω * (L - γ₂))) * v γ₂
    else derivJump dL dR = -(ω / Real.sinh (ω * (γ₂ - γ₁))) * v γ₁ +
        ω * (Real.coth (ω * (L - γ₂)) + Real.coth (ω * (γ₂ - γ₁))) * v γ₂ := by
  have h1 := hgeom.γ₂_pos; have h2 := hgeom.γ₂_lt_L
  split_ifs with hj0
  · exact derivJump_sinhFirstDirichlet h1 h2 hω (hasOneSidedDerivAt_congr_of_Icc h1 h2
      (eqOn_sinhFirstDirichlet_of_solvesModeFracture1D hgeom hν hω hsol hj0).symm hd)
  · exact derivJump_sinhMidDirichlet_right hgeom hω (hasOneSidedDerivAt_congr_of_Icc h1 h2
      (eqOn_sinhMidDirichlet_of_solvesModeFracture1D hgeom hν hω hsol
        (Nat.pos_of_ne_zero hj0) hjN).symm hd)

/-- Trace derivative jump at `γ₁` for any mode-`ω` Dirichlet solution `v` on `F_j` (`0 < j`). -/
theorem sinh_dirichlet_jump_γ₁ {N : ℕ} {L γ₁ γ₂ ν ω dL dR : ℝ} {v : ℝ → ℝ} {j : Fin N}
    (hgeom : IsStaircaseGeom L γ₁ γ₂) (hν : ν ≠ 0) (hω : ω ≠ 0)
    (hsol : SolvesModeFracture1D .dirichlet N L γ₁ γ₂ ν ω v j) (hj0 : 0 < j.val)
    (hd : HasOneSidedDerivAt v γ₁ dL dR) :
    if j.val + 1 = N then
      derivJump dL dR = ω * (Real.coth (ω * γ₁) + Real.coth (ω * (L - γ₁))) * v γ₁
    else derivJump dL dR = ω * (Real.coth (ω * γ₁) + Real.coth (ω * (γ₂ - γ₁))) * v γ₁ -
        (ω / Real.sinh (ω * (γ₂ - γ₁))) * v γ₂ := by
  have h1 := hgeom.γ₁_pos; have h2 : γ₁ < L := hgeom.γ₁_lt_γ₂.trans hgeom.γ₂_lt_L
  split_ifs with hjN
  · exact derivJump_sinhLastDirichlet h1 h2 hω (hasOneSidedDerivAt_congr_of_Icc h1 h2
      (eqOn_sinhLastDirichlet_of_solvesModeFracture1D hgeom hν hω hsol hjN).symm hd)
  · exact derivJump_sinhMidDirichlet_left hgeom hω (hasOneSidedDerivAt_congr_of_Icc h1 h2
      (eqOn_sinhMidDirichlet_of_solvesModeFracture1D hgeom hν hω hsol hj0
        (Nat.lt_of_le_of_ne j.isLt hjN)).symm hd)

/-- Derivative jump of `coshSinhFirstNeumann` at `γ₂`. -/
theorem derivJump_coshSinhFirstNeumann {L γ₂ ω e dL dR : ℝ} (hγ₂ : 0 < γ₂) (hω : ω ≠ 0)
    (hd : HasOneSidedDerivAt (coshSinhFirstNeumann L γ₂ ω e) γ₂ dL dR) :
    derivJump dL dR = ω * (Real.coth (ω * γ₂) + Real.tanh (ω * (L - γ₂))) * e := by
  obtain ⟨rfl, rfl⟩ := hasOneSidedDerivAt_unique hd (hasOneSidedDerivAt_coshSinhFirstNeumann hγ₂ hω)
  rw [derivJump_def]; ring

/-- Derivative jump of `coshSinhMidNeumann` at `γ₁`. -/
theorem derivJump_coshSinhMidNeumann_left {L γ₁ γ₂ ω e₁ e₂ dL dR : ℝ}
    (hgeom : IsStaircaseGeom L γ₁ γ₂) (hω : ω ≠ 0)
    (hd : HasOneSidedDerivAt (coshSinhMidNeumann L γ₁ γ₂ ω e₁ e₂) γ₁ dL dR) :
    derivJump dL dR = ω * (Real.tanh (ω * γ₁) + Real.coth (ω * (γ₂ - γ₁))) * e₁ -
      (ω / Real.sinh (ω * (γ₂ - γ₁))) * e₂ := by
  obtain ⟨rfl, rfl⟩ :=
    hasOneSidedDerivAt_unique hd (hasOneSidedDerivAt_coshSinhMidNeumann_left hgeom hω)
  rw [derivJump_def]; ring

/-- Derivative jump of `coshSinhMidNeumann` at `γ₂`. -/
theorem derivJump_coshSinhMidNeumann_right {L γ₁ γ₂ ω e₁ e₂ dL dR : ℝ}
    (hgeom : IsStaircaseGeom L γ₁ γ₂) (hω : ω ≠ 0)
    (hd : HasOneSidedDerivAt (coshSinhMidNeumann L γ₁ γ₂ ω e₁ e₂) γ₂ dL dR) :
    derivJump dL dR = -(ω / Real.sinh (ω * (γ₂ - γ₁))) * e₁ +
      ω * (Real.tanh (ω * (L - γ₂)) + Real.coth (ω * (γ₂ - γ₁))) * e₂ := by
  obtain ⟨rfl, rfl⟩ :=
    hasOneSidedDerivAt_unique hd (hasOneSidedDerivAt_coshSinhMidNeumann_right hgeom hω)
  rw [derivJump_def]; ring

/-- Derivative jump of `coshSinhLastNeumann` at `γ₁`. -/
theorem derivJump_coshSinhLastNeumann {L γ₁ ω e dL dR : ℝ} (hγ₁ : 0 < γ₁) (hL : γ₁ < L)
    (hω : ω ≠ 0) (hd : HasOneSidedDerivAt (coshSinhLastNeumann L γ₁ ω e) γ₁ dL dR) :
    derivJump dL dR = ω * (Real.tanh (ω * γ₁) + Real.coth (ω * (L - γ₁))) * e := by
  obtain ⟨rfl, rfl⟩ :=
    hasOneSidedDerivAt_unique hd (hasOneSidedDerivAt_coshSinhLastNeumann hγ₁ hL hω)
  rw [derivJump_def]; ring

/-- Trace derivative jump at `γ₂` for any mode-`ω` Neumann solution `v` on `F_j` (`j + 1 < N`). -/
theorem coshSinh_neumann_jump_γ₂ {N : ℕ} {L γ₁ γ₂ ν ω dL dR : ℝ} {v : ℝ → ℝ} {j : Fin N}
    (hgeom : IsStaircaseGeom L γ₁ γ₂) (hν : ν ≠ 0) (hω : ω ≠ 0)
    (hsol : SolvesModeFracture1D .neumann N L γ₁ γ₂ ν ω v j) (hjN : j.val + 1 < N)
    (hd : HasOneSidedDerivAt v γ₂ dL dR) :
    if j.val = 0 then derivJump dL dR = ω * (Real.coth (ω * γ₂) + Real.tanh (ω * (L - γ₂))) * v γ₂
    else derivJump dL dR = -(ω / Real.sinh (ω * (γ₂ - γ₁))) * v γ₁ +
        ω * (Real.tanh (ω * (L - γ₂)) + Real.coth (ω * (γ₂ - γ₁))) * v γ₂ := by
  have h1 := hgeom.γ₂_pos; have h2 := hgeom.γ₂_lt_L
  split_ifs with hj0
  · exact derivJump_coshSinhFirstNeumann h1 hω (hasOneSidedDerivAt_congr_of_Icc h1 h2
      (eqOn_coshSinhFirstNeumann_of_solvesModeFracture1D hgeom hν hω hsol hj0).symm hd)
  · exact derivJump_coshSinhMidNeumann_right hgeom hω (hasOneSidedDerivAt_congr_of_Icc h1 h2
      (eqOn_coshSinhMidNeumann_of_solvesModeFracture1D hgeom hν hω hsol
        (Nat.pos_of_ne_zero hj0) hjN).symm hd)

/-- Trace derivative jump at `γ₁` for any mode-`ω` Neumann solution `v` on `F_j` (`0 < j`). -/
theorem coshSinh_neumann_jump_γ₁ {N : ℕ} {L γ₁ γ₂ ν ω dL dR : ℝ} {v : ℝ → ℝ} {j : Fin N}
    (hgeom : IsStaircaseGeom L γ₁ γ₂) (hν : ν ≠ 0) (hω : ω ≠ 0)
    (hsol : SolvesModeFracture1D .neumann N L γ₁ γ₂ ν ω v j) (hj0 : 0 < j.val)
    (hd : HasOneSidedDerivAt v γ₁ dL dR) :
    if j.val + 1 = N then
      derivJump dL dR = ω * (Real.tanh (ω * γ₁) + Real.coth (ω * (L - γ₁))) * v γ₁
    else derivJump dL dR = ω * (Real.tanh (ω * γ₁) + Real.coth (ω * (γ₂ - γ₁))) * v γ₁ -
        (ω / Real.sinh (ω * (γ₂ - γ₁))) * v γ₂ := by
  have h1 := hgeom.γ₁_pos; have h2 : γ₁ < L := hgeom.γ₁_lt_γ₂.trans hgeom.γ₂_lt_L
  split_ifs with hjN
  · exact derivJump_coshSinhLastNeumann h1 h2 hω (hasOneSidedDerivAt_congr_of_Icc h1 h2
      (eqOn_coshSinhLastNeumann_of_solvesModeFracture1D hgeom hν hω hsol hjN).symm hd)
  · exact derivJump_coshSinhMidNeumann_left hgeom hω (hasOneSidedDerivAt_congr_of_Icc h1 h2
      (eqOn_coshSinhMidNeumann_of_solvesModeFracture1D hgeom hν hω hsol hj0
        (Nat.lt_of_le_of_ne j.isLt hjN)).symm hd)

end

end Papers.arxiv_2211_12098
