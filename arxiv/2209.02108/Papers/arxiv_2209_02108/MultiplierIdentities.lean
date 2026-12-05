module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno S. V. Araújo, Reginaldo Demarque,
   Luiz Viana, "Regularity results for degenerate wave equations in a neighborhood of the
   boundary", arXiv:2209.02108, https://arxiv.org/abs/2209.02108. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Semigroups.Duhamel
public import Papers.arxiv_2209_02108.WaveSemigroup
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Multiplier Identities and Auxiliary Cutoff Function

This module formalizes the auxiliary cutoff function, pointwise `H^1_\alpha` boundary estimates,
and classical multiplier identities from Araújo, Demarque, and Viana (`arXiv:2209.02108`,
Section 2, lines 584-761):

- The `W^{2,\infty}` cutoff function `rhoKappa`, its derivatives `rhoKappaDeriv` and
  `rhoKappaDeriv2`, and properties (i)-(iii).
- Pointwise `H^1_\alpha` boundary estimates `rep_sq_le_one_sub_div_rpow`, `rpow_mul_rep_sq_le`,
  and `inv_eps_sq_integral_rep_sq_le`.
- Exact spatial and space-time multiplier identities (`spatial_multiplier_identity_one`,
  `spatial_multiplier_identity_two`, `classical_multiplier_identity_2_9`,
  `classical_multiplier_identity_2_10`, and `classical_multiplier_identity_2_11`).

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2209_02108

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal InnerProductSpace

/-! ### Part 1: Auxiliary `W^{2,\infty}` Cutoff Function `rhoKappa` -/

/-- Auxiliary `W^{2,\infty}` cutoff function `\rho_\kappa` with `\kappa = \delta + \gamma`
(`arXiv:2209.02108`, eq. `\eqref{rhokappa}`). -/
def rhoKappa (δ γ x : ℝ) : ℝ :=
  if x ≤ 1 - (δ + γ) then 0
  else if x < 1 - δ then (x - (1 - (δ + γ))) ^ 2 / (2 * δ * γ)
  else (x - 1) / δ + 1 + γ / (2 * δ)

/-- First derivative `\rho_\kappa'` of the auxiliary cutoff function `rhoKappa`. -/
def rhoKappaDeriv (δ γ x : ℝ) : ℝ :=
  if x ≤ 1 - (δ + γ) then 0
  else if x < 1 - δ then (x - (1 - (δ + γ))) / (δ * γ)
  else 1 / δ

/-- Weak second derivative `\rho_\kappa''` of the auxiliary cutoff function `rhoKappa`. -/
def rhoKappaDeriv2 (δ γ x : ℝ) : ℝ :=
  if x ≤ 1 - (δ + γ) then 0
  else if x < 1 - δ then 1 / (δ * γ)
  else 0

theorem rhoKappa_def (δ γ x : ℝ) :
    rhoKappa δ γ x = if x ≤ 1 - (δ + γ) then 0 else if x < 1 - δ then
      (x - (1 - (δ + γ))) ^ 2 / (2 * δ * γ) else (x - 1) / δ + 1 + γ / (2 * δ) := by rfl

theorem rhoKappaDeriv_def (δ γ x : ℝ) :
    rhoKappaDeriv δ γ x = if x ≤ 1 - (δ + γ) then 0 else if x < 1 - δ then
      (x - (1 - (δ + γ))) / (δ * γ) else 1 / δ := by rfl

theorem rhoKappaDeriv2_def (δ γ x : ℝ) :
    rhoKappaDeriv2 δ γ x = if x ≤ 1 - (δ + γ) then 0 else if x < 1 - δ then
      1 / (δ * γ) else 0 := by rfl

theorem rhoKappa_eq_zero_of_le {δ γ x : ℝ} (hx : x ≤ 1 - (δ + γ)) : rhoKappa δ γ x = 0 := by
  rw [rhoKappa_def, ite_eq_left_iff.mpr fun h => absurd hx h]

theorem rhoKappa_nonneg {δ γ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ) (x : ℝ) : 0 ≤ rhoKappa δ γ x := by
  rw [rhoKappa_def]
  split_ifs with h1 h2
  · exact le_rfl
  · positivity
  · have hx : 1 - δ ≤ x := not_lt.mp h2
    have hlin : (x - 1) / δ + 1 = (x - (1 - δ)) / δ := by field_simp [hδ.ne']; ring
    linarith [hlin, div_nonneg (show 0 ≤ x - (1 - δ) by linarith) hδ.le,
      show 0 ≤ γ / (2 * δ) by positivity]

theorem rhoKappa_one {δ γ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ) : rhoKappa δ γ 1 = 1 + γ / (2 * δ) := by
  rw [rhoKappa_def]
  simp [show ¬ (1 : ℝ) ≤ 1 - (δ + γ) by linarith, show ¬ (1 : ℝ) < 1 - δ by linarith]

theorem rhoKappaDeriv_eq_zero_of_le {δ γ x : ℝ} (hx : x ≤ 1 - (δ + γ)) :
    rhoKappaDeriv δ γ x = 0 := by
  rw [rhoKappaDeriv_def, ite_eq_left_iff.mpr fun h => absurd hx h]

theorem rhoKappaDeriv_eq_inv_delta {δ γ x : ℝ} (hγ : 0 < γ) (hx : 1 - δ ≤ x) :
    rhoKappaDeriv δ γ x = 1 / δ := by
  rw [rhoKappaDeriv_def]; simp [show ¬ x ≤ 1 - (δ + γ) by linarith, not_lt.mpr hx]

theorem rhoKappaDeriv_nonneg {δ γ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ) (x : ℝ) :
    0 ≤ rhoKappaDeriv δ γ x := by
  rw [rhoKappaDeriv_def]
  split_ifs with h1 h2
  · exact le_rfl
  · exact div_nonneg (by linarith) (mul_pos hδ hγ).le
  · positivity

theorem rhoKappaDeriv_le_inv_delta {δ γ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ) (x : ℝ) :
    rhoKappaDeriv δ γ x ≤ 1 / δ := by
  rw [rhoKappaDeriv_def]
  split_ifs with h1 h2
  · positivity
  · rw [div_le_div_iff₀ (mul_pos hδ hγ) hδ]; nlinarith
  · exact le_rfl

theorem rhoKappaDeriv_le_two_div_kappa {δ γ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ) (hγδ : γ < δ)
    (x : ℝ) : rhoKappaDeriv δ γ x ≤ 2 / (δ + γ) :=
  (rhoKappaDeriv_le_inv_delta hδ hγ x).trans (by rw [div_le_div_iff₀ hδ (by linarith)]; linarith)

theorem hasDerivAt_rhoKappa {δ γ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ) (x : ℝ) :
    HasDerivAt (rhoKappa δ γ) (rhoKappaDeriv δ γ x) x := by
  have hd_mid : ∀ y : ℝ, HasDerivAt (fun t => (t - (1 - (δ + γ))) ^ 2 / (2 * δ * γ))
      ((y - (1 - (δ + γ))) / (δ * γ)) y := fun y => by
    have h2 : HasDerivAt (fun t => (t - (1 - (δ + γ))) ^ 2) (2 * (y - (1 - (δ + γ)))) y := by
      have h1 := (hasDerivAt_id y).sub_const (1 - (δ + γ))
      exact ((h1.mul h1).congr_of_eventuallyEq (Eventually.of_forall fun t => by
        simp [sq])).congr_deriv (by simp only [id_eq]; ring)
    refine (h2.div_const (2 * δ * γ)).congr_deriv ?_
    field_simp [hδ.ne', hγ.ne']
  have hd_top : ∀ y : ℝ, HasDerivAt (fun t => (t - 1) / δ + 1 + γ / (2 * δ)) (1 / δ) y :=
    fun y => by
      have h1 : HasDerivAt (fun t => (t - 1) / δ) (1 / δ) y :=
        ((hasDerivAt_id y).sub_const 1).div_const δ
      simpa using (h1.add_const 1).add_const (γ / (2 * δ))
  rcases lt_trichotomy x (1 - (δ + γ)) with hx1 | rfl | hx1
  · rw [rhoKappaDeriv_eq_zero_of_le hx1.le]
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hx1] with y hy; exact rhoKappa_eq_zero_of_le hy.le
  · rw [rhoKappaDeriv_eq_zero_of_le le_rfl]
    have hleft : HasDerivWithinAt (rhoKappa δ γ) 0 (Set.Iic (1 - (δ + γ))) (1 - (δ + γ)) :=
      (hasDerivAt_const _ (0 : ℝ)).hasDerivWithinAt.congr (fun y hy => rhoKappa_eq_zero_of_le hy)
        (rhoKappa_eq_zero_of_le le_rfl)
    have hright : HasDerivWithinAt (rhoKappa δ γ) 0 (Set.Ici (1 - (δ + γ))) (1 - (δ + γ)) := by
      have h0 : HasDerivAt (fun t => (t - (1 - (δ + γ))) ^ 2 / (2 * δ * γ)) 0 (1 - (δ + γ)) := by
        simpa using hd_mid (1 - (δ + γ))
      refine h0.hasDerivWithinAt.congr_of_eventuallyEq ?_ (by simp [rhoKappa_eq_zero_of_le le_rfl])
      filter_upwards [Ico_mem_nhdsGE (by linarith : 1 - (δ + γ) < 1 - δ)] with y hy
      rw [rhoKappa_def]
      by_cases hy0 : y ≤ 1 - (δ + γ)
      · have hy_eq : y = 1 - (δ + γ) := le_antisymm hy0 hy.1; subst hy_eq; simp
      · simp [hy0, hy.2]
    simpa [Set.Iic_union_Ici] using hleft.union hright
  · rcases lt_trichotomy x (1 - δ) with hx2 | rfl | hx2
    · have hdv : rhoKappaDeriv δ γ x = (x - (1 - (δ + γ))) / (δ * γ) := by
        rw [rhoKappaDeriv_def, ite_eq_right_iff.mpr fun h => absurd h (not_le.mpr hx1),
          ite_eq_left_iff.mpr fun h => absurd hx2 h]
      rw [hdv]
      refine (hd_mid x).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds ⟨hx1, hx2⟩] with y hy
      rw [rhoKappa_def, ite_eq_right_iff.mpr fun h => absurd h (not_le.mpr hy.1),
        ite_eq_left_iff.mpr fun h => absurd hy.2 h]
    · rw [rhoKappaDeriv_eq_inv_delta hγ le_rfl]
      have hval : rhoKappa δ γ (1 - δ) = γ / (2 * δ) := by
        rw [rhoKappa_def]
        have h1 : ¬ (1 - δ) ≤ 1 - (δ + γ) := by linarith
        simp only [h1, ↓reduceIte, lt_irrefl]; field_simp [hδ.ne']; ring
      have hleft : HasDerivWithinAt (rhoKappa δ γ) (1 / δ) (Set.Iic (1 - δ)) (1 - δ) := by
        have h0 : HasDerivAt (fun t => (t - (1 - (δ + γ))) ^ 2 / (2 * δ * γ)) (1 / δ) (1 - δ) := by
          convert hd_mid (1 - δ) using 1; field_simp [hδ.ne', hγ.ne']; ring
        refine h0.hasDerivWithinAt.congr_of_eventuallyEq ?_
          (by rw [hval]; field_simp [hδ.ne', hγ.ne']; ring)
        filter_upwards [Ioc_mem_nhdsLE (by linarith : 1 - (δ + γ) < 1 - δ)] with y hy
        by_cases hy2 : y < 1 - δ
        · rw [rhoKappa_def, ite_eq_right_iff.mpr fun h => absurd h (not_le.mpr hy.1),
            ite_eq_left_iff.mpr fun h => absurd hy2 h]
        · have hy_eq : y = 1 - δ := le_antisymm hy.2 (not_lt.mp hy2)
          subst hy_eq; rw [hval]; field_simp [hδ.ne', hγ.ne']; ring
      have hright : HasDerivWithinAt (rhoKappa δ γ) (1 / δ) (Set.Ici (1 - δ)) (1 - δ) := by
        refine (hd_top (1 - δ)).hasDerivWithinAt.congr ?_
          (by rw [hval]; field_simp [hδ.ne']; ring)
        intro y hy
        rw [rhoKappa_def]
        have h1 : ¬ y ≤ 1 - (δ + γ) := by linarith [mem_Ici.mp hy]
        simp [h1, not_lt.mpr hy]
      simpa [Set.Iic_union_Ici] using hleft.union hright
    · rw [rhoKappaDeriv_eq_inv_delta hγ hx2.le]
      refine (hd_top x).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hx2] with y hy
      rw [rhoKappa_def]
      have h1 : ¬ y ≤ 1 - (δ + γ) := by linarith [mem_Ioi.mp hy]
      simp [h1, not_lt.mpr (mem_Ioi.mp hy).le]

theorem rhoKappa_monotone {δ γ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ) : Monotone (rhoKappa δ γ) :=
  monotone_of_deriv_nonneg (fun x => (hasDerivAt_rhoKappa hδ hγ x).differentiableAt) fun x => by
    rw [(hasDerivAt_rhoKappa hδ hγ x).deriv]; exact rhoKappaDeriv_nonneg hδ hγ x

theorem rhoKappa_le {δ γ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ) {x : ℝ} (hx : x ≤ 1) :
    rhoKappa δ γ x ≤ 1 + γ / (2 * δ) :=
  rhoKappa_one hδ hγ ▸ rhoKappa_monotone hδ hγ hx

theorem rhoKappa_le_three_halves {δ γ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ) (hγδ : γ < δ)
    {x : ℝ} (hx : x ≤ 1) : rhoKappa δ γ x ≤ 3 / 2 := by
  have h1 : γ / (2 * δ) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) zero_lt_two]; linarith
  linarith [rhoKappa_le hδ hγ hx]

private lemma rhoKappaDeriv_eq_min_max {δ γ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ) (x : ℝ) :
    rhoKappaDeriv δ γ x = min (1 / δ) (max 0 ((x - (1 - (δ + γ))) / (δ * γ))) := by
  rw [rhoKappaDeriv_def]
  split_ifs with h1 h2
  · rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) (mul_pos hδ hγ).le),
      min_eq_right (by positivity)]
  · have hlt : (x - (1 - (δ + γ))) / (δ * γ) ≤ 1 / δ := by
      rw [div_le_div_iff₀ (mul_pos hδ hγ) hδ]; nlinarith
    rw [max_eq_right (div_nonneg (by linarith) (mul_pos hδ hγ).le), min_eq_right hlt]
  · have hge : 1 / δ ≤ (x - (1 - (δ + γ))) / (δ * γ) := by
      rw [div_le_div_iff₀ hδ (mul_pos hδ hγ)]; nlinarith
    rw [max_eq_right (le_trans (by positivity) hge), min_eq_left hge]

theorem rhoKappaDeriv_absolutelyContinuous {δ γ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ) (a : ℝ) :
    AbsolutelyContinuousOnInterval (rhoKappaDeriv δ γ) a 1 := by
  let K : ℝ≥0 := ⟨1 / (δ * γ), by positivity⟩
  have hlip : LipschitzWith K (rhoKappaDeriv δ γ) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    rw [rhoKappaDeriv_eq_min_max hδ hγ x, rhoKappaDeriv_eq_min_max hδ hγ y, Real.dist_eq,
      Real.dist_eq]
    set ax := (x - (1 - (δ + γ))) / (δ * γ)
    set ay := (y - (1 - (δ + γ))) / (δ * γ)
    have h1 : |min (1 / δ) (max 0 ax) - min (1 / δ) (max 0 ay)| ≤ |max 0 ax - max 0 ay| :=
      (abs_min_sub_min_le_max _ _ _ _).trans (by simp)
    have h2 : |max (0 : ℝ) ax - max 0 ay| ≤ |ax - ay| :=
      (abs_max_sub_max_le_max _ _ _ _).trans (by simp)
    refine (h1.trans h2).trans_eq ?_
    rw [show ax - ay = (1 / (δ * γ)) * (x - y) by simp only [ax, ay]; ring,
      abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (δ * γ))]
    rfl
  exact (hlip.lipschitzOnWith (s := Set.uIcc a 1)).absolutelyContinuousOnInterval

theorem deriv_rhoKappaDeriv_ae {δ γ : ℝ} (_hδ : 0 < δ) (hγ : 0 < γ) (a : ℝ) :
    deriv (rhoKappaDeriv δ γ) =ᵐ[volume.restrict (Set.Ioo a 1)] rhoKappaDeriv2 δ γ := by
  have hne1 : ∀ᵐ x ∂volume.restrict (Set.Ioo a 1), x ≠ 1 - (δ + γ) :=
    ae_restrict_of_ae (by rw [ae_iff]; simp)
  have hne2 : ∀ᵐ x ∂volume.restrict (Set.Ioo a 1), x ≠ 1 - δ :=
    ae_restrict_of_ae (by rw [ae_iff]; simp)
  filter_upwards [hne1, hne2] with x hx1 hx2
  rcases lt_or_gt_of_ne hx1 with hlt1 | hgt1
  · have hEq : rhoKappaDeriv δ γ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hlt1] with y hy; exact rhoKappaDeriv_eq_zero_of_le hy.le
    rw [hEq.deriv_eq, deriv_const', rhoKappaDeriv2_def,
      ite_eq_left_iff.mpr fun h => absurd hlt1.le h]
  · rcases lt_or_gt_of_ne hx2 with hlt2 | hgt2
    · have hEq : rhoKappaDeriv δ γ =ᶠ[𝓝 x] fun y => (y - (1 - (δ + γ))) / (δ * γ) := by
        filter_upwards [isOpen_Ioo.mem_nhds ⟨hgt1, hlt2⟩] with y hy
        rw [rhoKappaDeriv_def, ite_eq_right_iff.mpr fun h => absurd h (not_le.mpr hy.1),
          ite_eq_left_iff.mpr fun h => absurd hy.2 h]
      have hd : HasDerivAt (fun y => (y - (1 - (δ + γ))) / (δ * γ)) (1 / (δ * γ)) x :=
        ((hasDerivAt_id x).sub_const _).div_const (δ * γ)
      rw [hEq.deriv_eq, hd.deriv, rhoKappaDeriv2_def,
        ite_eq_right_iff.mpr fun h => absurd h (not_le.mpr hgt1),
        ite_eq_left_iff.mpr fun h => absurd hlt2 h]
    · have hEq : rhoKappaDeriv δ γ =ᶠ[𝓝 x] fun _ => (1 / δ : ℝ) := by
        filter_upwards [Ioi_mem_nhds hgt2] with y hy; exact rhoKappaDeriv_eq_inv_delta hγ hy.le
      rw [hEq.deriv_eq, deriv_const', rhoKappaDeriv2_def,
        ite_eq_right_iff.mpr fun h => absurd h (not_le.mpr hgt1),
        ite_eq_right_iff.mpr fun h => absurd h (not_lt.mpr hgt2.le)]

theorem rhoKappaDeriv2_eq_zero_of_le {δ γ x : ℝ} (hx : x ≤ 1 - (δ + γ)) :
    rhoKappaDeriv2 δ γ x = 0 := by
  rw [rhoKappaDeriv2_def, ite_eq_left_iff.mpr fun h => absurd hx h]

theorem rhoKappaDeriv2_eq_zero_of_gt {δ γ x : ℝ} (hγ : 0 < γ) (hx : 1 - δ ≤ x) :
    rhoKappaDeriv2 δ γ x = 0 := by
  rw [rhoKappaDeriv2_def]; simp [show ¬ x ≤ 1 - (δ + γ) by linarith, not_lt.mpr hx]

theorem rhoKappaDeriv2_nonneg {δ γ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ) (x : ℝ) :
    0 ≤ rhoKappaDeriv2 δ γ x := by
  rw [rhoKappaDeriv2_def]; split_ifs <;> positivity

theorem rhoKappaDeriv2_le {δ γ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ) (x : ℝ) :
    rhoKappaDeriv2 δ γ x ≤ 1 / (δ * γ) := by
  rw [rhoKappaDeriv2_def]; split_ifs <;> first | positivity | exact le_rfl

/-! ### Part 2: Pointwise `H^1_\alpha` Boundary Estimates -/

private lemma l2Unit_norm_sq_eq_integral (g : L2Unit) : ‖g‖ ^ 2 = ∫ x in unitIoo, (g x) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change ⟪g x, g x⟫_ℝ = (g x) ^ 2; rw [RCLike.inner_apply, conj_trivial, sq]

theorem integral_sq_Ioo_le_norm_sq (g : L2Unit) {s : Set ℝ} (hs : s ⊆ unitIoo) :
    ∫ x in s, (g x) ^ 2 ≤ ‖g‖ ^ 2 := by
  rw [l2Unit_norm_sq_eq_integral]
  exact setIntegral_mono_set (Lp.memLp g).integrable_sq
    (ae_of_all _ fun _ => sq_nonneg _) (Eventually.of_forall hs)

/-- Pointwise boundary estimate `\eqref{TFC}` (`arXiv:2209.02108`, line 752):
`|u(x)|^2 ≤ ((1 - x) / x^\alpha) ∫_x^1 (x^{\alpha/2} u_x)^2 ds`. -/
theorem rep_sq_le_one_sub_div_rpow {α : ℝ} (hα0 : 0 < α) (u : WeightedH1 α) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    (u.rep x) ^ 2 ≤ ((1 - x) / x ^ α) * ∫ s in Set.Ioo x 1, (u.wDeriv s) ^ 2 := by
  have hcont : ContinuousOn (fun s : ℝ => s ^ (-α)) (Set.Icc x 1) := fun s hs =>
    (Real.continuousAt_rpow_const s (-α)
      (Or.inl (lt_of_lt_of_le hx.1 hs.1).ne')).continuousWithinAt
  have hint : IntegrableOn (fun s : ℝ => s ^ (-α)) (Set.Ioo x 1) volume :=
    (hcont.integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self
  have hle_int : ∫ s in Set.Ioo x 1, s ^ (-α) ≤ (1 - x) / x ^ α := by
    rw [show (1 - x) / x ^ α = ∫ _s in Set.Ioo x 1, (1 / x ^ α : ℝ) by
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hx.2.le), mul_one_div]]
    refine setIntegral_mono_on hint
      (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne))
      measurableSet_Ioo fun s hs => ?_
    rw [one_div, ← Real.rpow_neg hx.1.le]
    exact Real.rpow_le_rpow_of_nonpos hx.1 hs.1.le (by linarith)
  exact (u.rep_sq_le_rpow_integral hx.1 hx.2.le).trans
    (mul_le_mul_of_nonneg_right hle_int (integral_nonneg fun _ => sq_nonneg _))

/-- Weight-multiplied boundary estimate `x^\alpha |u(x)|^2 ≤ (1 - x) ∫_x^1 (s^{\alpha/2} u_x)^2 ds`
for `x ∈ (0, 1)`. -/
theorem rpow_mul_rep_sq_le {α : ℝ} (hα0 : 0 < α) (u : WeightedH1 α) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    x ^ α * (u.rep x) ^ 2 ≤ (1 - x) * ∫ s in Set.Ioo x 1, (u.wDeriv s) ^ 2 := by
  have hxα : 0 < x ^ α := Real.rpow_pos_of_pos hx.1 α
  calc x ^ α * (u.rep x) ^ 2
      ≤ x ^ α * (((1 - x) / x ^ α) * ∫ s in Set.Ioo x 1, (u.wDeriv s) ^ 2) :=
        mul_le_mul_of_nonneg_left (rep_sq_le_one_sub_div_rpow hα0 u hx) hxα.le
    _ = (1 - x) * ∫ s in Set.Ioo x 1, (u.wDeriv s) ^ 2 := by field_simp [hxα.ne']

/-- Local `L^2` boundary estimate `\eqref{ineq-energy1}` (`arXiv:2209.02108`, lines 745-761):
`(1 / ε^2) ∫_{1-ε}^1 |u(x)|^2 dx ≤ (1 / (2 (1 - ε₀)^\alpha)) ‖x^{\alpha/2} u_x‖_{L^2}^2`. -/
theorem inv_eps_sq_integral_rep_sq_le {α ε₀ ε : ℝ} (hα0 : 0 < α) (_hε₀0 : 0 < ε₀) (hε₀1 : ε₀ < 1)
    (hε0 : 0 < ε) (hε : ε ≤ ε₀) (u : WeightedH1 α) :
    (1 / ε ^ 2) * ∫ x in Set.Ioo (1 - ε) 1, (u.rep x) ^ 2 ≤
      (1 / (2 * (1 - ε₀) ^ α)) * ‖u.wDeriv‖ ^ 2 := by
  have hc0 : 0 < 1 - ε₀ := by linarith
  have hc0α : 0 < (1 - ε₀) ^ α := Real.rpow_pos_of_pos hc0 α
  have hsub : Set.Ioo (1 - ε) 1 ⊆ unitIoo := Set.Ioo_subset_Ioo_left (by linarith)
  have hint_lhs : IntegrableOn (fun x => (u.rep x) ^ 2) (Set.Ioo (1 - ε) 1) volume :=
    (IntegrableOn.mono_set (Lp.memLp u.val).integrable_sq hsub).congr_fun_ae (by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub u.rep_ae_eq_val] with x hx
      rw [hx])
  have hint_rhs : IntegrableOn (fun x => ((1 - x) / (1 - ε₀) ^ α) * ‖u.wDeriv‖ ^ 2)
      (Set.Ioo (1 - ε) 1) volume :=
    ((((continuous_const.sub continuous_id).div_const _).mul_const _).continuousOn
      |>.integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self
  have hle_int : ∫ x in Set.Ioo (1 - ε) 1, (u.rep x) ^ 2 ≤
      ∫ x in Set.Ioo (1 - ε) 1, ((1 - x) / (1 - ε₀) ^ α) * ‖u.wDeriv‖ ^ 2 := by
    refine setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioo fun x hx => ?_
    have hxIoo : x ∈ Set.Ioo (0 : ℝ) 1 := hsub hx
    exact (rep_sq_le_one_sub_div_rpow hα0 u hxIoo).trans (mul_le_mul
      (div_le_div_of_nonneg_left (by linarith [hx.2]) hc0α
        (Real.rpow_le_rpow hc0.le (by linarith [hx.1]) hα0.le))
      (integral_sq_Ioo_le_norm_sq u.wDeriv (Set.Ioo_subset_Ioo_left hxIoo.1.le))
      (integral_nonneg fun _ => sq_nonneg _) (div_nonneg (by linarith [hx.2]) hc0α.le))
  have heval : ∫ x in Set.Ioo (1 - ε) 1, ((1 - x) / (1 - ε₀) ^ α) * ‖u.wDeriv‖ ^ 2 =
      (ε ^ 2 / (2 * (1 - ε₀) ^ α)) * ‖u.wDeriv‖ ^ 2 := by
    have hlin : ∫ x in Set.Ioo (1 - ε) 1, (1 - x) = ε ^ 2 / 2 := by
      have hid : IntervalIntegrable (fun x : ℝ => x) volume (1 - ε) 1 :=
        continuous_id.intervalIntegrable _ _
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le (by linarith : 1 - ε ≤ 1),
        intervalIntegral.integral_sub intervalIntegrable_const hid,
        intervalIntegral.integral_const, integral_id, smul_eq_mul]; ring
    rw [show ∫ x in Set.Ioo (1 - ε) 1, ((1 - x) / (1 - ε₀) ^ α) * ‖u.wDeriv‖ ^ 2 =
        ((1 / (1 - ε₀) ^ α) * ‖u.wDeriv‖ ^ 2) * ∫ x in Set.Ioo (1 - ε) 1, (1 - x) by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioo fun x _ => by ring, hlin]; ring
  calc (1 / ε ^ 2) * ∫ x in Set.Ioo (1 - ε) 1, (u.rep x) ^ 2
      ≤ (1 / ε ^ 2) * ((ε ^ 2 / (2 * (1 - ε₀) ^ α)) * ‖u.wDeriv‖ ^ 2) := by
        rw [← heval]; exact mul_le_mul_of_nonneg_left hle_int (by positivity)
    _ = (1 / (2 * (1 - ε₀) ^ α)) * ‖u.wDeriv‖ ^ 2 := by field_simp [hε0.ne', hc0α.ne']

/-! ### Part 3: Classical Multiplier Identities (Equations 2.9, 2.10, 2.11) -/

/-- Boundary normal derivative `u_x(t, 1)` along a classical wave trajectory for `t ≥ 0`. -/
def classicalBoundaryDeriv {α : ℝ} {hα0 : 0 < α} {hα2 : α < 2}
    {U : ℝ → WaveState α hα0 hα2} {f : ℝ → L2Unit}
    (hsol : TauCeti.Semigroups.IsInhomogeneousClassicalSolution
      (waveGenerator α hα0 hα2) (fun t => WithLp.toLp 2 (0, f t)) (U 0) U)
    (t : ℝ) : ℝ :=
  if ht : 0 ≤ t then
    boundaryDeriv hα0
      ⟨(WithLp.fst (U t)).toH1, (mem_waveGenerator_domain_iff.mp (hsol.mem_domain ht)).1⟩
  else 0

theorem classicalBoundaryDeriv_of_nonneg {α : ℝ} {hα0 : 0 < α} {hα2 : α < 2}
    {U : ℝ → WaveState α hα0 hα2} {f : ℝ → L2Unit}
    (hsol : TauCeti.Semigroups.IsInhomogeneousClassicalSolution
      (waveGenerator α hα0 hα2) (fun t => WithLp.toLp 2 (0, f t)) (U 0) U)
    {t : ℝ} (ht : 0 ≤ t) :
    classicalBoundaryDeriv hsol t =
      boundaryDeriv hα0
        ⟨(WithLp.fst (U t)).toH1, (mem_waveGenerator_domain_iff.mp (hsol.mem_domain ht)).1⟩ := by
  simp [classicalBoundaryDeriv, ht]

theorem classicalBoundaryDeriv_eq_of_mem {α : ℝ} {hα0 : 0 < α} {hα2 : α < 2}
    {U : ℝ → WaveState α hα0 hα2} {f : ℝ → L2Unit}
    (hsol : TauCeti.Semigroups.IsInhomogeneousClassicalSolution
      (waveGenerator α hα0 hα2) (fun t => WithLp.toLp 2 (0, f t)) (U 0) U)
    {t : ℝ} (ht : 0 ≤ t) (hu : (WithLp.fst (U t)).toH1 ∈ opDomain α) :
    classicalBoundaryDeriv hsol t = boundaryDeriv hα0 ⟨(WithLp.fst (U t)).toH1, hu⟩ :=
  classicalBoundaryDeriv_of_nonneg hsol ht

theorem ac_of_hasDerivAt_continuousOn {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x) (hc : ContinuousOn f' (Set.Icc a b)) :
    AbsolutelyContinuousOnInterval f a b := by
  have hint : IntervalIntegrable f' volume a b := (Set.uIcc_of_le hab ▸ hc).intervalIntegrable
  have hac := (contDiffOn_const (c := f a)).absolutelyContinuousOnInterval.add
    (hint.absolutelyContinuousOnInterval_intervalIntegral
      (by rw [Set.uIcc_of_le hab]; exact ⟨le_rfl, hab⟩))
  refine hac.congr ?_
  rw [Set.uIcc_of_le hab]
  intro x hx
  have hsub : Set.uIcc a x ⊆ Set.Icc a b := by
    rw [Set.uIcc_of_le hx.1]; exact Set.Icc_subset_Icc_right hx.2
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y hy => hd y (hsub hy))
    (hint.mono_set (by rw [Set.uIcc_of_le hab]; exact hsub))
  simp only [Pi.add_apply]; linarith

private lemma rpow_neg_half_wDeriv_intervalIntegrable {α a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1)
    (u : WeightedH1 α) :
    IntervalIntegrable (fun s : ℝ => s ^ (-(α / 2)) * u.wDeriv s) volume a 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ha1]
  have hsub : Set.Ioo a 1 ⊆ unitIoo := Set.Ioo_subset_Ioo_left ha0.le
  have hcont : ContinuousOn (fun s : ℝ => s ^ (-(α / 2))) (Set.Icc a 1) := fun s hs =>
    (Real.continuousAt_rpow_const s (-(α / 2))
      (Or.inl (lt_of_lt_of_le ha0 hs.1).ne')).continuousWithinAt
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  have _ : IsFiniteMeasure (volume.restrict (Set.Ioo a 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have h1 : MemLp (fun s : ℝ => s ^ (-(α / 2))) 2 (volume.restrict (Set.Ioo a 1)) :=
    MemLp.of_bound ((hcont.mono Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) C
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        exact hC s ⟨hs.1.le, hs.2.le⟩)
  exact h1.integrable_mul ((Lp.memLp u.wDeriv).mono_measure (Measure.restrict_mono hsub le_rfl))

theorem rep_ac_on_pos {α a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (u : WeightedH1 α) :
    AbsolutelyContinuousOnInterval u.rep a 1 := by
  have hac := (rpow_neg_half_wDeriv_intervalIntegrable ha0 ha1.le u
    ).absolutelyContinuousOnInterval_intervalIntegral
      (by rw [Set.uIcc_of_le ha1.le]; exact ⟨ha1.le, le_rfl⟩)
  refine hac.congr ?_
  rw [Set.uIcc_of_le ha1.le]
  intro x hx
  rw [u.rep_eq_neg_integral (lt_of_lt_of_le ha0 hx.1) hx.2, intervalIntegral.integral_symm, neg_neg]

theorem ae_deriv_rep_eq {α a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (u : WeightedH1 α) :
    ∀ᵐ x ∂volume.restrict (Set.Ioo a 1), deriv u.rep x = x ^ (-(α / 2)) * u.wDeriv x := by
  have hint := rpow_neg_half_wDeriv_intervalIntegrable ha0 ha1.le u
  filter_upwards [ae_restrict_of_ae (μ := volume) (s := Set.Ioo a 1) hint.ae_hasDerivAt_integral,
    ae_restrict_mem measurableSet_Ioo] with x hx hxIoo
  have hd1 := hx (by rw [Set.uIcc_of_le ha1.le]; exact ⟨hxIoo.1.le, hxIoo.2.le⟩) 1
    (by rw [Set.uIcc_of_le ha1.le]; exact ⟨ha1.le, le_rfl⟩)
  have hEq : u.rep =ᶠ[𝓝 x] (fun y => ∫ s in (1 : ℝ)..y, s ^ (-(α / 2)) * u.wDeriv s) := by
    filter_upwards [isOpen_Ioo.mem_nhds hxIoo] with y hy
    rw [u.rep_eq_neg_integral (lt_trans ha0 hy.1) hy.2.le, intervalIntegral.integral_symm, neg_neg]
  exact (hd1.congr_of_eventuallyEq hEq).deriv

private lemma ae_differentiableAt_Ioo_of_ac {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : AbsolutelyContinuousOnInterval f a b) :
    ∀ᵐ x ∂volume.restrict (Set.Ioo a b), DifferentiableAt ℝ f x := by
  filter_upwards [ae_restrict_of_ae hf.ae_differentiableAt,
    ae_restrict_mem measurableSet_Ioo] with x hx hxIoo
  exact hx (by rw [Set.uIcc_of_le hab]; exact ⟨hxIoo.1.le, hxIoo.2.le⟩)

private lemma integrableOn_mul_bdd_Ioo {a : ℝ} {φ g : ℝ → ℝ}
    (hmeas : AEStronglyMeasurable φ (volume.restrict (Set.Ioo a 1))) {M : ℝ}
    (hbdd : ∀ᵐ x ∂volume.restrict (Set.Ioo a 1), |φ x| ≤ M)
    (hg : IntegrableOn g (Set.Ioo a 1) volume) :
    IntegrableOn (fun x => φ x * g x) (Set.Ioo a 1) volume := by
  refine (hg.norm.const_mul M).mono' (hmeas.mul hg.aestronglyMeasurable) ?_
  filter_upwards [hbdd] with x hx
  rw [norm_mul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

theorem integrableOn_mul_cont_Ioo {a : ℝ} {φ g : ℝ → ℝ}
    (hφ : ContinuousOn φ (Set.Icc a 1)) (hg : IntegrableOn g (Set.Ioo a 1) volume) :
    IntegrableOn (fun x => φ x * g x) (Set.Ioo a 1) volume := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ
  refine integrableOn_mul_bdd_Ioo (M := M)
    ((hφ.mono Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) ?_ hg
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  simpa [Real.norm_eq_abs] using hM x (Set.Ioo_subset_Icc_self hx)

private lemma memLp_mulIndicator {a : ℝ} (ha0 : 0 < a) {φ : ℝ → ℝ}
    (hφ_meas : AEStronglyMeasurable φ (volume.restrict (Set.Ioo a 1)))
    {M : ℝ} (hM : 0 ≤ M) (hφ_bdd : ∀ᵐ x ∂volume.restrict (Set.Ioo a 1), |φ x| ≤ M) (g : L2Unit) :
    MemLp (fun x => (Set.Ioo a 1).indicator φ x * g x) 2 (volume.restrict unitIoo) := by
  have hsub : Set.Ioo a 1 ⊆ unitIoo := Set.Ioo_subset_Ioo_left ha0.le
  have hw_meas : AEStronglyMeasurable ((Set.Ioo a 1).indicator φ) (volume.restrict unitIoo) :=
    (aestronglyMeasurable_indicator_iff measurableSet_Ioo).mpr
      (by rwa [Measure.restrict_restrict measurableSet_Ioo, Set.inter_eq_left.mpr hsub])
  have hw_bdd : ∀ᵐ x ∂volume.restrict unitIoo, |(Set.Ioo a 1).indicator φ x| ≤ M := by
    have h1 : ∀ᵐ x ∂volume.restrict unitIoo, x ∈ Set.Ioo a 1 → |φ x| ≤ M := by
      rwa [← ae_restrict_iff' measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
        Set.inter_eq_left.mpr hsub]
    filter_upwards [h1] with x hx
    by_cases hmem : x ∈ Set.Ioo a 1
    · simp only [Set.indicator_of_mem hmem]; exact hx hmem
    · simp only [Set.indicator_of_notMem hmem, abs_zero]; exact hM
  refine (memLp_two_iff_integrable_sq_norm (hw_meas.mul (Lp.aestronglyMeasurable g))).2 ?_
  refine ((Lp.memLp g).integrable_sq.const_mul (M ^ 2)).mono'
    ((hw_meas.mul (Lp.aestronglyMeasurable g)).norm.pow 2) ?_
  filter_upwards [hw_bdd] with x hx
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  change ‖(Set.Ioo a 1).indicator φ x * g x‖ ^ 2 ≤ M ^ 2 * (g x) ^ 2
  rw [norm_mul, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs (g x)]
  exact mul_le_mul_of_nonneg_right
    (by nlinarith [hx, abs_nonneg ((Set.Ioo a 1).indicator φ x)]) (sq_nonneg _)

private lemma norm_toLp_mulIndicator_le {a : ℝ} (ha0 : 0 < a) {φ : ℝ → ℝ}
    (hφ_meas : AEStronglyMeasurable φ (volume.restrict (Set.Ioo a 1)))
    {M : ℝ} (hM : 0 ≤ M) (hφ_bdd : ∀ᵐ x ∂volume.restrict (Set.Ioo a 1), |φ x| ≤ M) (g : L2Unit) :
    ‖(memLp_mulIndicator ha0 hφ_meas hM hφ_bdd g).toLp _‖ ≤ M * ‖g‖ := by
  have hsub : Set.Ioo a 1 ⊆ unitIoo := Set.Ioo_subset_Ioo_left ha0.le
  have h1 : ∀ᵐ x ∂volume.restrict unitIoo, x ∈ Set.Ioo a 1 → |φ x| ≤ M := by
    rwa [← ae_restrict_iff' measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      Set.inter_eq_left.mpr hsub]
  have hsq : ‖(memLp_mulIndicator ha0 hφ_meas hM hφ_bdd g).toLp _‖ ^ 2 ≤ (M * ‖g‖) ^ 2 := by
    rw [l2Unit_norm_sq_eq_integral, mul_pow, l2Unit_norm_sq_eq_integral, ← integral_const_mul]
    rw [integral_congr_ae (by
      filter_upwards [(memLp_mulIndicator ha0 hφ_meas hM hφ_bdd g).coeFn_toLp] with x hx; rw [hx])]
    refine integral_mono_ae (memLp_mulIndicator ha0 hφ_meas hM hφ_bdd g).integrable_sq
      ((Lp.memLp g).integrable_sq.const_mul (M ^ 2)) ?_
    filter_upwards [h1] with x hx
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    by_cases hmem : x ∈ Set.Ioo a 1
    · rw [Set.indicator_of_mem hmem, ← sq_abs (φ x)]; nlinarith [hx hmem, abs_nonneg (φ x)]
    · rw [Set.indicator_of_notMem hmem, zero_pow two_ne_zero]; positivity
  exact le_of_sq_le_sq hsq (mul_nonneg hM (norm_nonneg g))

/-- Bounded multiplication operator `g ↦ 1_{(a,1)} · φ · g` on `L^2(0, 1)`. -/
def mulIndicatorL2 {a : ℝ} (ha0 : 0 < a) (φ : ℝ → ℝ)
    (hφ_meas : AEStronglyMeasurable φ (volume.restrict (Set.Ioo a 1)))
    {M : ℝ} (hM : 0 ≤ M) (hφ_bdd : ∀ᵐ x ∂volume.restrict (Set.Ioo a 1), |φ x| ≤ M) :
    L2Unit →L[ℝ] L2Unit :=
  let L : L2Unit →ₗ[ℝ] L2Unit :=
    { toFun := fun g => (memLp_mulIndicator ha0 hφ_meas hM hφ_bdd g).toLp _
      map_add' := fun g₁ g₂ => Lp.ext (by
        filter_upwards [(memLp_mulIndicator ha0 hφ_meas hM hφ_bdd (g₁ + g₂)).coeFn_toLp,
          Lp.coeFn_add ((memLp_mulIndicator ha0 hφ_meas hM hφ_bdd g₁).toLp _)
            ((memLp_mulIndicator ha0 hφ_meas hM hφ_bdd g₂).toLp _),
          (memLp_mulIndicator ha0 hφ_meas hM hφ_bdd g₁).coeFn_toLp,
          (memLp_mulIndicator ha0 hφ_meas hM hφ_bdd g₂).coeFn_toLp,
          Lp.coeFn_add g₁ g₂] with x h12 hadd h1 h2 hg
        rw [h12, hadd, Pi.add_apply, h1, h2, hg, Pi.add_apply, mul_add])
      map_smul' := fun c g => Lp.ext (by
        filter_upwards [(memLp_mulIndicator ha0 hφ_meas hM hφ_bdd (c • g)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_mulIndicator ha0 hφ_meas hM hφ_bdd g).toLp _),
          (memLp_mulIndicator ha0 hφ_meas hM hφ_bdd g).coeFn_toLp,
          Lp.coeFn_smul c g] with x hcg hsm hg1 hg2
        simp only [RingHom.id_apply]
        rw [hcg, hsm, Pi.smul_apply, smul_eq_mul, hg1, hg2, Pi.smul_apply, smul_eq_mul]; ring) }
  L.mkContinuous M (norm_toLp_mulIndicator_le ha0 hφ_meas hM hφ_bdd)

theorem inner_mulIndicatorL2 {a : ℝ} (ha0 : 0 < a) (φ : ℝ → ℝ)
    (hφ_meas : AEStronglyMeasurable φ (volume.restrict (Set.Ioo a 1)))
    {M : ℝ} (hM : 0 ≤ M) (hφ_bdd : ∀ᵐ x ∂volume.restrict (Set.Ioo a 1), |φ x| ≤ M)
    (f g : L2Unit) :
    ⟪f, mulIndicatorL2 ha0 φ hφ_meas hM hφ_bdd g⟫_ℝ =
      ∫ x in Set.Ioo a 1, f x * (φ x * g x) := by
  have hsub : Set.Ioo a 1 ⊆ unitIoo := Set.Ioo_subset_Ioo_left ha0.le
  rw [L2.inner_def]
  have hcoe : (mulIndicatorL2 ha0 φ hφ_meas hM hφ_bdd g : ℝ → ℝ) =ᵐ[volume.restrict unitIoo]
      fun x => (Set.Ioo a 1).indicator φ x * g x :=
    (memLp_mulIndicator ha0 hφ_meas hM hφ_bdd g).coeFn_toLp
  have h1 : ∫ x in unitIoo, ⟪f x, mulIndicatorL2 ha0 φ hφ_meas hM hφ_bdd g x⟫_ℝ =
      ∫ x in unitIoo, (Set.Ioo a 1).indicator (fun x => f x * (φ x * g x)) x := by
    refine integral_congr_ae ?_
    filter_upwards [hcoe] with x hx
    rw [RCLike.inner_apply, conj_trivial, hx, mul_comm]
    by_cases hmem : x ∈ Set.Ioo a 1 <;> simp [hmem]
  rw [h1, setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr hsub]

theorem abs_integral_mul_bdd_Ioo_le {a : ℝ} (ha0 : 0 < a) {φ : ℝ → ℝ}
    (hφ_meas : AEStronglyMeasurable φ (volume.restrict (Set.Ioo a 1)))
    {M : ℝ} (hM : 0 ≤ M) (hφ_bdd : ∀ᵐ x ∂volume.restrict (Set.Ioo a 1), |φ x| ≤ M)
    (f g : L2Unit) :
    |∫ x in Set.Ioo a 1, f x * (φ x * g x)| ≤ M * ‖f‖ * ‖g‖ := by
  rw [← inner_mulIndicatorL2 ha0 φ hφ_meas hM hφ_bdd f g]
  have hbound : ‖mulIndicatorL2 ha0 φ hφ_meas hM hφ_bdd g‖ ≤ M * ‖g‖ :=
    norm_toLp_mulIndicator_le ha0 hφ_meas hM hφ_bdd g
  calc |⟪f, mulIndicatorL2 ha0 φ hφ_meas hM hφ_bdd g⟫_ℝ|
      ≤ ‖f‖ * ‖mulIndicatorL2 ha0 φ hφ_meas hM hφ_bdd g‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖f‖ * (M * ‖g‖) := mul_le_mul_of_nonneg_left hbound (norm_nonneg f)
    _ = M * ‖f‖ * ‖g‖ := by ring

private lemma continuousOn_bound_Ioo {a : ℝ} {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Set.Icc a 1)) :
    ∀ᵐ x ∂volume.restrict (Set.Ioo a 1),
      |φ x| ≤ max (isCompact_Icc.exists_bound_of_continuousOn hφ).choose 0 := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have h1 : |φ x| ≤ (isCompact_Icc.exists_bound_of_continuousOn hφ).choose := by
    simpa [Real.norm_eq_abs] using
      (isCompact_Icc.exists_bound_of_continuousOn hφ).choose_spec x (Set.Ioo_subset_Icc_self hx)
  exact le_trans h1 (le_max_left _ 0)

private def mulContL2 {a : ℝ} (ha0 : 0 < a) {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Set.Icc a 1)) :
    L2Unit →L[ℝ] L2Unit :=
  mulIndicatorL2 ha0 φ ((hφ.mono Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
    (le_max_right _ 0) (continuousOn_bound_Ioo hφ)

private lemma inner_mulContL2 {a : ℝ} (ha0 : 0 < a) {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Set.Icc a 1)) (f g : L2Unit) :
    ⟪f, mulContL2 ha0 hφ g⟫_ℝ = ∫ x in Set.Ioo a 1, f x * (φ x * g x) := by
  dsimp only [mulContL2]; exact inner_mulIndicatorL2 ha0 φ _ _ _ f g

theorem integrableOn_time_mulCont {a T : ℝ} (ha0 : 0 < a) {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Set.Icc a 1)) {F G : ℝ → L2Unit}
    (hF : ContinuousOn F (Set.Icc 0 T)) (hG : ContinuousOn G (Set.Icc 0 T)) :
    IntegrableOn (fun t => ∫ x in Set.Ioo a 1, F t x * G t x * φ x) (timeIoo T) volume := by
  have heq : (fun t => ∫ x in Set.Ioo a 1, F t x * G t x * φ x) =
      fun t => ⟪F t, mulContL2 ha0 hφ (G t)⟫_ℝ := by
    ext t; rw [inner_mulContL2]
    refine setIntegral_congr_fun measurableSet_Ioo fun x _ => ?_; ring
  rw [heq]
  exact ((hF.inner ((mulContL2 ha0 hφ).continuous.comp_continuousOn hG)).integrableOn_compact
    isCompact_Icc).mono_set Set.Ioo_subset_Icc_self

private lemma integral_time_bilin_deriv {α T : ℝ} {hα0 : 0 < α} {hα2 : α < 2} (hT : 0 < T)
    {U U' : ℝ → WaveState α hα0 hα2}
    (hU : ContinuousOn U (Set.Icc 0 T)) (hU' : ContinuousOn U' (Set.Icc 0 T))
    (hd : ∀ t ∈ Set.Ioo 0 T, HasDerivAt U (U' t) t) (Op : EnergyH1 α hα0 hα2 →L[ℝ] L2Unit) :
    ∫ t in timeIoo T,
        (⟪WithLp.snd (U' t), Op (WithLp.fst (U t))⟫_ℝ +
          ⟪WithLp.snd (U t), Op (WithLp.fst (U' t))⟫_ℝ) =
      ⟪WithLp.snd (U T), Op (WithLp.fst (U T))⟫_ℝ -
        ⟪WithLp.snd (U 0), Op (WithLp.fst (U 0))⟫_ℝ := by
  have hM : ContinuousOn (fun t => ⟪WithLp.snd (U t), Op (WithLp.fst (U t))⟫_ℝ) (Set.Icc 0 T) :=
    ((WithLp.sndL 2 ℝ _ _).continuous.comp_continuousOn hU).inner
      ((Op.comp (WithLp.fstL 2 ℝ _ _)).continuous.comp_continuousOn hU)
  have hM' : ContinuousOn (fun t =>
      ⟪WithLp.snd (U' t), Op (WithLp.fst (U t))⟫_ℝ +
        ⟪WithLp.snd (U t), Op (WithLp.fst (U' t))⟫_ℝ) (Set.Icc 0 T) :=
    (((WithLp.sndL 2 ℝ _ _).continuous.comp_continuousOn hU').inner
      ((Op.comp (WithLp.fstL 2 ℝ _ _)).continuous.comp_continuousOn hU)).add
      (((WithLp.sndL 2 ℝ _ _).continuous.comp_continuousOn hU).inner
        ((Op.comp (WithLp.fstL 2 ℝ _ _)).continuous.comp_continuousOn hU'))
  have hderiv : ∀ t ∈ Set.Ioo 0 T,
      HasDerivAt (fun s => ⟪WithLp.snd (U s), Op (WithLp.fst (U s))⟫_ℝ)
        (⟪WithLp.snd (U' t), Op (WithLp.fst (U t))⟫_ℝ +
          ⟪WithLp.snd (U t), Op (WithLp.fst (U' t))⟫_ℝ) t := fun t ht => by
    have h1 := (WithLp.sndL 2 ℝ (EnergyH1 α hα0 hα2) L2Unit).hasFDerivAt.comp_hasDerivAt t (hd t ht)
    have h2 := (Op.comp (WithLp.fstL 2 ℝ (EnergyH1 α hα0 hα2) L2Unit)).hasFDerivAt.comp_hasDerivAt
      t (hd t ht)
    exact (h1.inner ℝ h2).congr_deriv (add_comm _ _)
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hT.le]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le hM hderiv
    (Set.uIcc_of_le hT.le ▸ hM').intervalIntegrable

theorem continuousOn_rpow_Icc {a p : ℝ} (ha0 : 0 < a) :
    ContinuousOn (fun x : ℝ => x ^ p) (Set.Icc a 1) := fun x hx =>
  (Real.continuousAt_rpow_const x p (Or.inl (lt_of_lt_of_le ha0 hx.1).ne')).continuousWithinAt

theorem fluxRep_ac_on_pos {α a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (f : L2Unit) :
    AbsolutelyContinuousOnInterval (fluxRep α f) a 1 :=
  (fluxRep_absolutelyContinuous α f).mono (by
    rw [Set.uIcc_of_le ha1, Set.uIcc_of_le zero_le_one]; exact Set.Icc_subset_Icc_left ha0)

/-- Spatial multiplier identity for `2 ρ u_x` on `(a, 1)` (`arXiv:2209.02108`, Section 2). -/
theorem spatial_multiplier_identity_one {α a : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (ha0 : 0 < a) (ha1 : a < 1) {ρ ρ' : ℝ → ℝ}
    (hρ0 : ∀ x ≤ a, ρ x = 0) (hρ_deriv : ∀ x, HasDerivAt ρ (ρ' x) x)
    (hρ'_cont : ContinuousOn ρ' (Set.Icc a 1)) (u : opDomain α) :
    ∫ x in Set.Ioo a 1, opApply hα0 u x * (2 * ρ x * x ^ (-(α / 2)) * u.1.wDeriv x) =
      -(boundaryDeriv hα0 u) ^ 2 * ρ 1 +
        (∫ x in Set.Ioo a 1, (u.1.wDeriv x) ^ 2 * ρ' x) -
        ∫ x in Set.Ioo a 1, α * x ^ (-1 : ℝ) * (u.1.wDeriv x) ^ 2 * ρ x := by
  set f := opApply hα0 u; set F := fluxRep α f
  have hsub : Set.Ioo a 1 ⊆ unitIoo := Set.Ioo_subset_Ioo_left ha0.le
  have hF_ac := fluxRep_ac_on_pos (α := α) ha0.le ha1.le f
  have hρ_ac := ac_of_hasDerivAt_continuousOn ha1.le (fun x _ => hρ_deriv x) hρ'_cont
  have hrpow_ac : AbsolutelyContinuousOnInterval (fun x : ℝ => x ^ (-α)) a 1 :=
    ac_of_hasDerivAt_continuousOn ha1.le
      (fun x hx => Real.hasDerivAt_rpow_const (Or.inl (lt_of_lt_of_le ha0 hx.1).ne'))
      (continuousOn_const.mul (continuousOn_rpow_Icc ha0))
  let G : ℝ → ℝ := (F * F) * ((fun x : ℝ => x ^ (-α)) * ρ)
  have hftc : ∫ x in Set.Ioo a 1, deriv G x = (boundaryDeriv hα0 u) ^ 2 * ρ 1 := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le ha1.le,
      ((hF_ac.mul hF_ac).mul (hrpow_ac.mul hρ_ac)).integral_deriv_eq_sub]
    change F 1 * F 1 * ((1 : ℝ) ^ (-α) * ρ 1) - F a * F a * (a ^ (-α) * ρ a) = _
    rw [Real.one_rpow, one_mul, hρ0 a le_rfl, mul_zero, mul_zero, sub_zero, sq,
      boundaryDeriv_eq_ofL2, boundaryDerivOfL2_apply]
  have hderivG : ∀ᵐ x ∂volume.restrict (Set.Ioo a 1), deriv G x =
      -(f x * (2 * ρ x * x ^ (-(α / 2)) * u.1.wDeriv x)) +
        ((u.1.wDeriv x) ^ 2 * ρ' x - α * x ^ (-1 : ℝ) * (u.1.wDeriv x) ^ 2 * ρ x) := by
    filter_upwards [ae_differentiableAt_Ioo_of_ac ha1.le hF_ac,
      ae_restrict_of_ae_restrict_of_subset hsub (deriv_fluxRep_ae α f),
      ae_restrict_of_ae_restrict_of_subset hsub (wDeriv_eq_rpow_fluxRep_ae hα0 hα2 u),
      ae_restrict_mem measurableSet_Ioo] with x hxF hdF hwx hxIoo
    have hx0 : 0 < x := lt_trans ha0 hxIoo.1
    have h1 : HasDerivAt F (-(f x)) x := hdF ▸ hxF.hasDerivAt
    have hrp : HasDerivAt (fun t : ℝ => t ^ (-α)) ((-α) * x ^ (-α - 1)) x :=
      Real.hasDerivAt_rpow_const (Or.inl hx0.ne')
    rw [((h1.mul h1).mul (hrp.mul (hρ_deriv x))).deriv, hwx]
    have hpow2 : (x ^ (-(α / 2))) ^ 2 = x ^ (-α) := by rw [sq, ← Real.rpow_add hx0]; congr 1; ring
    have hpow3 : x ^ (-α - 1) = x ^ (-1 : ℝ) * x ^ (-α) := by
      rw [← Real.rpow_add hx0]; congr 1; ring
    change (-(f x) * F x + F x * -(f x)) * (x ^ (-α) * ρ x) +
      (F x * F x) * ((-α) * x ^ (-α - 1) * ρ x + x ^ (-α) * ρ' x) = _
    rw [show fluxRep α (opApply hα0 u) x = F x from rfl, hpow3, mul_pow, hpow2,
      show 2 * ρ x * x ^ (-(α / 2)) * (x ^ (-(α / 2)) * F x) =
        2 * ρ x * (x ^ (-(α / 2))) ^ 2 * F x by ring, hpow2]; ring
  have hρ_cont : ContinuousOn ρ (Set.Icc a 1) := Set.uIcc_of_le ha1.le ▸ hρ_ac.continuousOn
  have hint_w2 : IntegrableOn (fun x => (u.1.wDeriv x) ^ 2) (Set.Ioo a 1) volume :=
    IntegrableOn.mono_set (Lp.memLp u.1.wDeriv).integrable_sq hsub
  have hint_t1 : IntegrableOn
      (fun x => f x * (2 * ρ x * x ^ (-(α / 2)) * u.1.wDeriv x)) (Set.Ioo a 1) volume := by
    rw [show (fun x => f x * (2 * ρ x * x ^ (-(α / 2)) * u.1.wDeriv x)) =
        fun x => (2 * ρ x * x ^ (-(α / 2))) * (f x * u.1.wDeriv x) by ext x; ring]
    exact integrableOn_mul_cont_Ioo
      ((continuousOn_const.mul hρ_cont).mul (continuousOn_rpow_Icc ha0))
      (IntegrableOn.mono_set ((Lp.memLp f).integrable_mul (Lp.memLp u.1.wDeriv)) hsub)
  have hint_t2 : IntegrableOn (fun x => (u.1.wDeriv x) ^ 2 * ρ' x) (Set.Ioo a 1) volume := by
    simpa [mul_comm] using integrableOn_mul_cont_Ioo hρ'_cont hint_w2
  have hint_t3 : IntegrableOn
      (fun x => α * x ^ (-1 : ℝ) * (u.1.wDeriv x) ^ 2 * ρ x) (Set.Ioo a 1) volume := by
    rw [show (fun x => α * x ^ (-1 : ℝ) * (u.1.wDeriv x) ^ 2 * ρ x) =
        fun x => (α * x ^ (-1 : ℝ) * ρ x) * (u.1.wDeriv x) ^ 2 by ext x; ring]
    exact integrableOn_mul_cont_Ioo
      ((continuousOn_const.mul (continuousOn_rpow_Icc ha0)).mul hρ_cont) hint_w2
  rw [integral_congr_ae hderivG] at hftc
  have h1 := integral_add hint_t1.neg (hint_t2.sub hint_t3)
  have h2 := integral_sub hint_t2 hint_t3
  have h3 : ∫ x in Set.Ioo a 1, -(f x * (2 * ρ x * x ^ (-(α / 2)) * u.1.wDeriv x)) =
      -(∫ x in Set.Ioo a 1, f x * (2 * ρ x * x ^ (-(α / 2)) * u.1.wDeriv x)) := integral_neg _
  simp only [Pi.neg_apply, Pi.sub_apply, h2, h3] at h1; linarith

/-- Spatial multiplier identity for `ρ' u` on `(a, 1)` (`arXiv:2209.02108`, Section 2). -/
theorem spatial_multiplier_identity_two {α a : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (ha0 : 0 < a) (ha1 : a < 1) {ρ' ρ'' : ℝ → ℝ}
    (hρ'0 : ∀ x ≤ a, ρ' x = 0)
    (hρ'_ac : AbsolutelyContinuousOnInterval ρ' a 1)
    (hρ'_deriv : deriv ρ' =ᵐ[volume.restrict (Set.Ioo a 1)] ρ'')
    (hρ''_bdd : ∃ M, ∀ x ∈ Set.Ioo a 1, |ρ'' x| ≤ M) (u : opDomain α) :
    ∫ x in Set.Ioo a 1, opApply hα0 u x * (ρ' x * u.1.rep x) =
      (∫ x in Set.Ioo a 1, (u.1.wDeriv x) ^ 2 * ρ' x) +
        ∫ x in Set.Ioo a 1, x ^ (α / 2) * u.1.wDeriv x * u.1.rep x * ρ'' x := by
  set f := opApply hα0 u; set F := fluxRep α f
  have hsub : Set.Ioo a 1 ⊆ unitIoo := Set.Ioo_subset_Ioo_left ha0.le
  have hF_ac := fluxRep_ac_on_pos (α := α) ha0.le ha1.le f
  have hu_ac := rep_ac_on_pos ha0 ha1 u.1
  let H : ℝ → ℝ := F * (ρ' * u.1.rep)
  have hftc : ∫ x in Set.Ioo a 1, deriv H x = 0 := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le ha1.le,
      (hF_ac.mul (hρ'_ac.mul hu_ac)).integral_deriv_eq_sub]
    change F 1 * (ρ' 1 * u.1.rep 1) - F a * (ρ' a * u.1.rep a) = 0
    rw [u.1.rep_one, hρ'0 a le_rfl]; ring
  have hderivH : ∀ᵐ x ∂volume.restrict (Set.Ioo a 1), deriv H x =
      -(f x * (ρ' x * u.1.rep x)) +
        ((u.1.wDeriv x) ^ 2 * ρ' x + x ^ (α / 2) * u.1.wDeriv x * u.1.rep x * ρ'' x) := by
    filter_upwards [ae_differentiableAt_Ioo_of_ac ha1.le hF_ac,
      ae_differentiableAt_Ioo_of_ac ha1.le hρ'_ac, ae_differentiableAt_Ioo_of_ac ha1.le hu_ac,
      ae_restrict_of_ae_restrict_of_subset hsub (deriv_fluxRep_ae α f), hρ'_deriv,
      ae_deriv_rep_eq ha0 ha1 u.1,
      ae_restrict_of_ae_restrict_of_subset hsub (wDeriv_eq_fluxRep_ae hα0 hα2 u),
      ae_restrict_mem measurableSet_Ioo] with x hxF hxρ' hxu hdF hdρ' hdu hwx hxIoo
    have hx0 : 0 < x := lt_trans ha0 hxIoo.1
    have h1 : HasDerivAt F (-(f x)) x := hdF ▸ hxF.hasDerivAt
    have h2 : HasDerivAt ρ' (ρ'' x) x := hdρ' ▸ hxρ'.hasDerivAt
    have h3 : HasDerivAt u.1.rep (x ^ (-(α / 2)) * u.1.wDeriv x) x := hdu ▸ hxu.hasDerivAt
    rw [(h1.mul (h2.mul h3)).deriv]
    change -(f x) * (ρ' x * u.1.rep x) +
      F x * (ρ'' x * u.1.rep x + ρ' x * (x ^ (-(α / 2)) * u.1.wDeriv x)) = _
    have hcancel : x ^ (α / 2) * x ^ (-(α / 2)) = 1 := by
      rw [← Real.rpow_add hx0, add_neg_cancel, Real.rpow_zero]
    rw [show F x = x ^ (α / 2) * u.1.wDeriv x from hwx.symm]
    calc -(f x) * (ρ' x * u.1.rep x) + x ^ (α / 2) * u.1.wDeriv x *
            (ρ'' x * u.1.rep x + ρ' x * (x ^ (-(α / 2)) * u.1.wDeriv x))
        = -(f x * (ρ' x * u.1.rep x)) + ((x ^ (α / 2) * x ^ (-(α / 2))) *
            (u.1.wDeriv x) ^ 2 * ρ' x + x ^ (α / 2) * u.1.wDeriv x * u.1.rep x * ρ'' x) := by ring
      _ = _ := by rw [hcancel, one_mul]
  have hρ'_cont : ContinuousOn ρ' (Set.Icc a 1) := Set.uIcc_of_le ha1.le ▸ hρ'_ac.continuousOn
  obtain ⟨Mρ'', hMρ''⟩ := hρ''_bdd
  have hrep_memLp : MemLp u.1.rep 2 (volume.restrict (Set.Ioo a 1)) :=
    ((Lp.memLp u.1.val).mono_measure (Measure.restrict_mono hsub le_rfl)).ae_eq
      (ae_restrict_of_ae_restrict_of_subset hsub u.1.rep_ae_eq_val.symm)
  have hint_t1 : IntegrableOn (fun x => f x * (ρ' x * u.1.rep x)) (Set.Ioo a 1) volume := by
    rw [show (fun x => f x * (ρ' x * u.1.rep x)) = fun x => ρ' x * (f x * u.1.rep x) by ext x; ring]
    exact integrableOn_mul_cont_Ioo hρ'_cont
      (((Lp.memLp f).mono_measure (Measure.restrict_mono hsub le_rfl)).integrable_mul hrep_memLp)
  have hint_t2 : IntegrableOn (fun x => (u.1.wDeriv x) ^ 2 * ρ' x) (Set.Ioo a 1) volume := by
    simpa [mul_comm] using integrableOn_mul_cont_Ioo hρ'_cont
      (IntegrableOn.mono_set (Lp.memLp u.1.wDeriv).integrable_sq hsub)
  have hint_t3 : IntegrableOn
      (fun x => x ^ (α / 2) * u.1.wDeriv x * u.1.rep x * ρ'' x) (Set.Ioo a 1) volume := by
    rw [show (fun x => x ^ (α / 2) * u.1.wDeriv x * u.1.rep x * ρ'' x) =
        fun x => (x ^ (α / 2) * ρ'' x) * (u.1.wDeriv x * u.1.rep x) by ext x; ring]
    refine integrableOn_mul_bdd_Ioo
      ((((continuousOn_rpow_Icc ha0).mono Set.Ioo_subset_Icc_self).aestronglyMeasurable
        measurableSet_Ioo).mul ((aestronglyMeasurable_deriv ρ' _).congr hρ'_deriv))
      (M := max Mρ'' 0) ?_
      (((Lp.memLp u.1.wDeriv).mono_measure (Measure.restrict_mono hsub le_rfl)).integrable_mul
        hrep_memLp)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hx0 : 0 < x := lt_trans ha0 hx.1
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hx0.le _)]
    calc x ^ (α / 2) * |ρ'' x| ≤ 1 * |ρ'' x| := mul_le_mul_of_nonneg_right
          (Real.rpow_le_one hx0.le hx.2.le (by positivity)) (abs_nonneg _)
      _ ≤ max Mρ'' 0 := by rw [one_mul]; exact le_trans (hMρ'' x hx) (le_max_left _ _)
  rw [integral_congr_ae hderivH] at hftc
  have h1 := integral_add hint_t1.neg (hint_t2.add hint_t3)
  have h2 := integral_add hint_t2 hint_t3
  have h3 : ∫ x in Set.Ioo a 1, -(f x * (ρ' x * u.1.rep x)) =
      -(∫ x in Set.Ioo a 1, f x * (ρ' x * u.1.rep x)) := integral_neg _
  simp only [Pi.add_apply, Pi.neg_apply, h2, h3] at h1; linarith

/-- Spatial integration by parts for the velocity term `∫_a^1 2 v (x^{-\alpha/2} w_x) ρ`. -/
private lemma spatial_velocity_ibp {α a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {ρ ρ' : ℝ → ℝ} (hρ0 : ∀ x ≤ a, ρ x = 0) (hρ_deriv : ∀ x, HasDerivAt ρ (ρ' x) x)
    (hρ'_cont : ContinuousOn ρ' (Set.Icc a 1)) (w : WeightedH1 α) {v : L2Unit} (hv : w.val = v) :
    ∫ x in Set.Ioo a 1, v x * (2 * ρ x * x ^ (-(α / 2)) * w.wDeriv x) =
      -(∫ x in Set.Ioo a 1, (v x) ^ 2 * ρ' x) := by
  have hsub : Set.Ioo a 1 ⊆ unitIoo := Set.Ioo_subset_Ioo_left ha0.le
  have hw_ac := rep_ac_on_pos ha0 ha1 w
  have hρ_ac := ac_of_hasDerivAt_continuousOn ha1.le (fun x _ => hρ_deriv x) hρ'_cont
  let K : ℝ → ℝ := (w.rep * w.rep) * ρ
  have hftc : ∫ x in Set.Ioo a 1, deriv K x = 0 := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le ha1.le,
      ((hw_ac.mul hw_ac).mul hρ_ac).integral_deriv_eq_sub]
    change w.rep 1 * w.rep 1 * ρ 1 - w.rep a * w.rep a * ρ a = 0
    rw [w.rep_one, hρ0 a le_rfl]; ring
  have hderivK : ∀ᵐ x ∂volume.restrict (Set.Ioo a 1),
      deriv K x = v x * (2 * ρ x * x ^ (-(α / 2)) * w.wDeriv x) + (v x) ^ 2 * ρ' x := by
    have hrep_v : w.rep =ᵐ[volume.restrict (Set.Ioo a 1)] (v : ℝ → ℝ) :=
      hv ▸ ae_restrict_of_ae_restrict_of_subset hsub w.rep_ae_eq_val
    filter_upwards [ae_differentiableAt_Ioo_of_ac ha1.le hw_ac, ae_deriv_rep_eq ha0 ha1 w, hrep_v]
      with x hxw hdw hxv
    have h1 : HasDerivAt w.rep (x ^ (-(α / 2)) * w.wDeriv x) x := hdw ▸ hxw.hasDerivAt
    rw [((h1.mul h1).mul (hρ_deriv x)).deriv]
    change ((x ^ (-(α / 2)) * w.wDeriv x) * w.rep x +
      w.rep x * (x ^ (-(α / 2)) * w.wDeriv x)) * ρ x + (w.rep x * w.rep x) * ρ' x = _
    rw [hxv]; ring
  have hint1 : IntegrableOn (fun x => v x * (2 * ρ x * x ^ (-(α / 2)) * w.wDeriv x))
      (Set.Ioo a 1) volume := by
    rw [show (fun x => v x * (2 * ρ x * x ^ (-(α / 2)) * w.wDeriv x)) =
        fun x => (2 * ρ x * x ^ (-(α / 2))) * (v x * w.wDeriv x) by ext x; ring]
    exact integrableOn_mul_cont_Ioo
      ((continuousOn_const.mul (Set.uIcc_of_le ha1.le ▸ hρ_ac.continuousOn)).mul
        (continuousOn_rpow_Icc ha0))
      (IntegrableOn.mono_set ((Lp.memLp v).integrable_mul (Lp.memLp w.wDeriv)) hsub)
  have hint2 : IntegrableOn (fun x => (v x) ^ 2 * ρ' x) (Set.Ioo a 1) volume := by
    simpa [mul_comm] using integrableOn_mul_cont_Ioo hρ'_cont
      (IntegrableOn.mono_set (Lp.memLp v).integrable_sq hsub)
  rw [integral_congr_ae hderivK] at hftc
  have hsum := integral_add hint1 hint2; linarith

/-- Classical energy bound on `[0, T]` for an inhomogeneous classical wave trajectory:
`‖U t‖ ≤ ‖U 0‖ + ∫_0^T ‖f s‖ ds`. -/
theorem classical_energy_bound {α T : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (_hT : 0 < T)
    {U : ℝ → WaveState α hα0 hα2} {f : ℝ → L2Unit}
    (hf_cont : ContinuousOn f (Set.Icc 0 T))
    (hsol : TauCeti.Semigroups.IsInhomogeneousClassicalSolution
      (waveGenerator α hα0 hα2) (fun t => WithLp.toLp 2 (0, f t)) (U 0) U)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ‖U t‖ ≤ ‖U 0‖ + ∫ s in timeIoo T, ‖f s‖ := by
  have hle_eps : ∀ ε > (0 : ℝ),
      Real.sqrt (‖U t‖ ^ 2 + ε ^ 2) - Real.sqrt (‖U 0‖ ^ 2 + ε ^ 2) ≤
        ∫ s in timeIoo T, ‖f s‖ := fun ε hε => by
    let g : ℝ → ℝ := fun s => Real.sqrt (‖U s‖ ^ 2 + ε ^ 2)
    let g' : ℝ → ℝ := fun s => ⟪f s, WithLp.snd (U s)⟫_ℝ / Real.sqrt (‖U s‖ ^ 2 + ε ^ 2)
    have hU_cont : ContinuousOn U (Set.Icc 0 t) := hsol.continuousOn.mono fun _ hs => hs.1
    have hg_cont : ContinuousOn g (Set.Icc 0 t) :=
      Real.continuous_sqrt.comp_continuousOn ((hU_cont.norm.pow 2).add continuousOn_const)
    have hg_deriv : ∀ s ∈ Set.Ioo 0 t, HasDerivAt g (g' s) s := fun s hs => by
      have hU_d := (hsol.hasDerivWithinAt hs.1.le).hasDerivAt (Ici_mem_nhds hs.1)
      have hsq_d : HasDerivAt (fun r => ‖U r‖ ^ 2) (2 * ⟪f s, WithLp.snd (U s)⟫_ℝ) s := by
        rw [show (fun r => ‖U r‖ ^ 2) = fun r => ⟪U r, U r⟫_ℝ by
          ext r; exact (real_inner_self_eq_norm_sq (U r)).symm]
        have hd := hU_d.inner ℝ hU_d
        have hval : ⟪U s, waveGenerator α hα0 hα2 ⟨U s, hsol.mem_domain hs.1.le⟩ +
            WithLp.toLp 2 (0, f s)⟫_ℝ + ⟪waveGenerator α hα0 hα2 ⟨U s, hsol.mem_domain hs.1.le⟩ +
              WithLp.toLp 2 (0, f s), U s⟫_ℝ = 2 * ⟪f s, WithLp.snd (U s)⟫_ℝ := by
          rw [real_inner_comm (waveGenerator α hα0 hα2 ⟨U s, hsol.mem_domain hs.1.le⟩ +
            WithLp.toLp 2 (0, f s)) (U s), ← two_mul, inner_add_left,
            inner_waveGenerator_self hα0 hα2, zero_add, WithLp.prod_inner_apply]; simp
        rwa [hval] at hd
      refine ((Real.hasDerivAt_sqrt (by positivity)).comp s
        (hsq_d.add_const (ε ^ 2))).congr_deriv ?_
      dsimp only [g']; have hsq_pos : 0 < Real.sqrt (‖U s‖ ^ 2 + ε ^ 2) :=
        Real.sqrt_pos.mpr (by positivity); field_simp [hsq_pos.ne']
    have hg'_cont : ContinuousOn g' (Set.Icc 0 t) :=
      ((hf_cont.mono (Set.Icc_subset_Icc_right ht.2)).inner
        ((WithLp.sndL 2 ℝ (EnergyH1 α hα0 hα2) L2Unit).continuous.comp_continuousOn hU_cont)).div
        hg_cont fun s _ => (Real.sqrt_pos.mpr (by positivity)).ne'
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hg_cont hg_deriv
      (Set.uIcc_of_le ht.1 ▸ hg'_cont).intervalIntegrable
    have hle_int : ∫ s in (0 : ℝ)..t, g' s ≤ ∫ s in (0 : ℝ)..t, ‖f s‖ := by
      refine intervalIntegral.integral_mono_on ht.1
        (Set.uIcc_of_le ht.1 ▸ hg'_cont).intervalIntegrable
        (Set.uIcc_of_le ht.1 ▸
          (hf_cont.mono (Set.Icc_subset_Icc_right ht.2)).norm).intervalIntegrable fun s _ => ?_
      have hv_le : ‖WithLp.snd (U s)‖ ≤ Real.sqrt (‖U s‖ ^ 2 + ε ^ 2) := by
        refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
        rw [Real.sq_sqrt (by positivity), WithLp.prod_norm_sq_eq_of_L2]
        nlinarith [sq_nonneg ‖WithLp.fst (U s)‖, sq_nonneg ε]
      calc ⟪f s, WithLp.snd (U s)⟫_ℝ / Real.sqrt (‖U s‖ ^ 2 + ε ^ 2)
          ≤ (‖f s‖ * Real.sqrt (‖U s‖ ^ 2 + ε ^ 2)) / Real.sqrt (‖U s‖ ^ 2 + ε ^ 2) :=
            div_le_div_of_nonneg_right ((real_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_left hv_le (norm_nonneg _))) (Real.sqrt_nonneg _)
        _ = ‖f s‖ := mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr (by positivity)).ne'
    have hsub_int : ∫ s in (0 : ℝ)..t, ‖f s‖ ≤ ∫ s in timeIoo T, ‖f s‖ := by
      rw [intervalIntegral.integral_of_le ht.1, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      exact setIntegral_mono_set
        ((hf_cont.norm.integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self)
        (ae_of_all _ fun _ => norm_nonneg _) (Eventually.of_forall (Set.Ioo_subset_Ioo_right ht.2))
    linarith
  have htend : Tendsto (fun ε : ℝ => Real.sqrt (‖U t‖ ^ 2 + ε ^ 2) -
      Real.sqrt (‖U 0‖ ^ 2 + ε ^ 2)) (𝓝[>] 0) (𝓝 (‖U t‖ - ‖U 0‖)) := by
    have h1 : ContinuousAt (fun ε : ℝ => Real.sqrt (‖U t‖ ^ 2 + ε ^ 2) -
        Real.sqrt (‖U 0‖ ^ 2 + ε ^ 2)) 0 :=
      ((Real.continuous_sqrt.comp (continuous_const.add (continuous_pow 2))).sub
        (Real.continuous_sqrt.comp (continuous_const.add (continuous_pow 2)))).continuousAt
    rw [show ‖U t‖ - ‖U 0‖ = Real.sqrt (‖U t‖ ^ 2 + (0 : ℝ) ^ 2) -
        Real.sqrt (‖U 0‖ ^ 2 + (0 : ℝ) ^ 2) by simp [Real.sqrt_sq (norm_nonneg _)]]
    exact h1.tendsto.mono_left nhdsWithin_le_nhds
  linarith [le_of_tendsto htend
    (by filter_upwards [self_mem_nhdsWithin] with ε hε; exact hle_eps ε hε)]

theorem continuousOn_wDeriv_fst {α T : ℝ} {hα0 : 0 < α} {hα2 : α < 2}
    {U : ℝ → WaveState α hα0 hα2} (hU : ContinuousOn U (Set.Icc 0 T)) :
    ContinuousOn (fun t => (WithLp.fst (U t)).toH1.wDeriv) (Set.Icc 0 T) := by
  let wDerivE : EnergyH1 α hα0 hα2 →L[ℝ] L2Unit :=
    WeightedH1.wDerivL.comp EnergyH1.toWeightedH1CLE.toContinuousLinearMap
  have hc : ContinuousOn (fun t => wDerivE (WithLp.fst (U t))) (Set.Icc 0 T) :=
    (wDerivE.comp (WithLp.fstL 2 ℝ _ _)).continuous.comp_continuousOn hU
  exact hc.congr fun t _ => by
    simp only [wDerivE, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      EnergyH1.toWeightedH1CLE_apply, WeightedH1.wDerivL_apply]

theorem integrableOn_sq_mul_rho' {α a T : ℝ} {hα0 : 0 < α} {hα2 : α < 2}
    (ha0 : 0 < a) {ρ' : ℝ → ℝ} (hρ'_cont : ContinuousOn ρ' (Set.Icc a 1))
    {U : ℝ → WaveState α hα0 hα2} (hU_cont : ContinuousOn U (Set.Icc 0 T)) :
    IntegrableOn (fun t => ∫ x in Set.Ioo a 1, (WithLp.snd (U t) x) ^ 2 * ρ' x) (timeIoo T) volume ∧
      IntegrableOn (fun t => ∫ x in Set.Ioo a 1, ((WithLp.fst (U t)).toH1.wDeriv x) ^ 2 * ρ' x)
        (timeIoo T) volume := by
  have hv : ContinuousOn (fun t => WithLp.snd (U t)) (Set.Icc 0 T) :=
    (WithLp.sndL 2 ℝ _ _).continuous.comp_continuousOn hU_cont
  have hw := continuousOn_wDeriv_fst hU_cont
  exact ⟨by simpa only [sq] using integrableOn_time_mulCont ha0 hρ'_cont hv hv,
    by simpa only [sq] using integrableOn_time_mulCont ha0 hρ'_cont hw hw⟩

theorem integral_diff_mul_rho' {α a T : ℝ} {hα0 : 0 < α} {hα2 : α < 2}
    (ha0 : 0 < a) {ρ' : ℝ → ℝ} (hρ'_cont : ContinuousOn ρ' (Set.Icc a 1))
    {U : ℝ → WaveState α hα0 hα2} (hU_cont : ContinuousOn U (Set.Icc 0 T)) :
    ∫ t in timeIoo T, ∫ x in Set.Ioo a 1,
        ((WithLp.snd (U t) x) ^ 2 - ((WithLp.fst (U t)).toH1.wDeriv x) ^ 2) * ρ' x =
      (∫ t in timeIoo T, ∫ x in Set.Ioo a 1, (WithLp.snd (U t) x) ^ 2 * ρ' x) -
        ∫ t in timeIoo T, ∫ x in Set.Ioo a 1, ((WithLp.fst (U t)).toH1.wDeriv x) ^ 2 * ρ' x := by
  have hsub : Set.Ioo a 1 ⊆ unitIoo := Set.Ioo_subset_Ioo_left ha0.le
  obtain ⟨hint_v2, hint_w2⟩ := integrableOn_sq_mul_rho' ha0 hρ'_cont hU_cont
  rw [← integral_sub hint_v2 hint_w2]
  refine setIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
  have hv_int : IntegrableOn (fun x => (WithLp.snd (U t) x) ^ 2 * ρ' x) (Set.Ioo a 1) volume := by
    simpa [mul_comm] using integrableOn_mul_cont_Ioo hρ'_cont
      (IntegrableOn.mono_set (Lp.memLp _).integrable_sq hsub)
  have hw_int : IntegrableOn (fun x => ((WithLp.fst (U t)).toH1.wDeriv x) ^ 2 * ρ' x)
      (Set.Ioo a 1) volume := by
    simpa [mul_comm] using integrableOn_mul_cont_Ioo hρ'_cont
      (IntegrableOn.mono_set (Lp.memLp _).integrable_sq hsub)
  rw [← integral_sub hv_int hw_int]
  exact setIntegral_congr_fun measurableSet_Ioo fun x _ => by ring

/-- Exact classical multiplier identity `\eqref{2.9}` (`arXiv:2209.02108`, lines 706-710). -/
theorem classical_multiplier_identity_2_9 {α a T : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (ha0 : 0 < a) (ha1 : a < 1) (hT : 0 < T) {ρ ρ' : ℝ → ℝ}
    (hρ0 : ∀ x ≤ a, ρ x = 0) (hρ_deriv : ∀ x, HasDerivAt ρ (ρ' x) x)
    (hρ'_cont : ContinuousOn ρ' (Set.Icc a 1))
    {U : ℝ → WaveState α hα0 hα2} {f : ℝ → L2Unit}
    (hf_cont : ContinuousOn f (Set.Icc 0 T))
    (hsol : TauCeti.Semigroups.IsInhomogeneousClassicalSolution
      (waveGenerator α hα0 hα2) (fun t => WithLp.toLp 2 (0, f t)) (U 0) U) :
    (∫ t in timeIoo T, ∫ x in Set.Ioo a 1,
        ((WithLp.snd (U t) x) ^ 2 - ((WithLp.fst (U t)).toH1.wDeriv x) ^ 2) * ρ' x) +
      (∫ t in timeIoo T, ∫ x in Set.Ioo a 1,
        2 * ((WithLp.fst (U t)).toH1.wDeriv x) ^ 2 * ρ' x) =
      (∫ t in timeIoo T, (classicalBoundaryDeriv hsol t) ^ 2 * ρ 1) +
        (∫ t in timeIoo T, ∫ x in Set.Ioo a 1,
          α * x ^ (-1 : ℝ) * ((WithLp.fst (U t)).toH1.wDeriv x) ^ 2 * ρ x) +
        (∫ t in timeIoo T, ∫ x in Set.Ioo a 1,
          2 * f t x * (x ^ (-(α / 2)) * (WithLp.fst (U t)).toH1.wDeriv x) * ρ x) -
        (∫ x in Set.Ioo a 1,
          2 * WithLp.snd (U T) x * (x ^ (-(α / 2)) * (WithLp.fst (U T)).toH1.wDeriv x) * ρ x) +
        (∫ x in Set.Ioo a 1,
          2 * WithLp.snd (U 0) x * (x ^ (-(α / 2)) * (WithLp.fst (U 0)).toH1.wDeriv x) * ρ x) := by
  have hρ_cont : ContinuousOn ρ (Set.Icc a 1) :=
    Set.uIcc_of_le ha1.le ▸ (ac_of_hasDerivAt_continuousOn ha1.le
      (fun x _ => hρ_deriv x) hρ'_cont).continuousOn
  have hφ_cont : ContinuousOn (fun x : ℝ => 2 * ρ x * x ^ (-(α / 2))) (Set.Icc a 1) :=
    (continuousOn_const.mul hρ_cont).mul (continuousOn_rpow_Icc ha0)
  let T₁ : EnergyH1 α hα0 hα2 →L[ℝ] L2Unit :=
    (mulContL2 ha0 hφ_cont).comp
      (WeightedH1.wDerivL.comp EnergyH1.toWeightedH1CLE.toContinuousLinearMap)
  have hT₁_apply : ∀ u : EnergyH1 α hα0 hα2, T₁ u = mulContL2 ha0 hφ_cont u.toH1.wDeriv :=
    fun u => by
      simp only [T₁, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        EnergyH1.toWeightedH1CLE_apply, WeightedH1.wDerivL_apply]
  obtain ⟨_, U', hU'_cont, hU'_spec⟩ :=
    TauCeti.Semigroups.isInhomogeneousClassicalSolution_iff.mp hsol
  have hU_cont : ContinuousOn U (Set.Icc 0 T) := hsol.continuousOn.mono fun _ h => h.1
  have hU'_T : ContinuousOn U' (Set.Icc 0 T) := hU'_cont.mono fun _ h => h.1
  have hftc := integral_time_bilin_deriv hT hU_cont hU'_T
    (fun t ht => (hU'_spec t ht.1.le).choose_spec.1.hasDerivAt (Ici_mem_nhds ht.1)) T₁
  have hM₁_eq : ∀ t : ℝ, ⟪WithLp.snd (U t), T₁ (WithLp.fst (U t))⟫_ℝ = ∫ x in Set.Ioo a 1,
      2 * WithLp.snd (U t) x * (x ^ (-(α / 2)) * (WithLp.fst (U t)).toH1.wDeriv x) * ρ x :=
    fun t => by
      rw [hT₁_apply, inner_mulContL2]
      exact setIntegral_congr_fun measurableSet_Ioo fun x _ => by ring
  have hM₁'_pt : ∀ t ∈ Set.Icc 0 T,
      ⟪WithLp.snd (U' t), T₁ (WithLp.fst (U t))⟫_ℝ + ⟪WithLp.snd (U t), T₁ (WithLp.fst (U' t))⟫_ℝ =
        (classicalBoundaryDeriv hsol t) ^ 2 * ρ 1 -
          (∫ x in Set.Ioo a 1, (WithLp.snd (U t) x) ^ 2 * ρ' x) -
          (∫ x in Set.Ioo a 1, ((WithLp.fst (U t)).toH1.wDeriv x) ^ 2 * ρ' x) +
          (∫ x in Set.Ioo a 1, α * x ^ (-1 : ℝ) * ((WithLp.fst (U t)).toH1.wDeriv x) ^ 2 * ρ x) +
          (∫ x in Set.Ioo a 1,
            2 * f t x * (x ^ (-(α / 2)) * (WithLp.fst (U t)).toH1.wDeriv x) * ρ x) := by
    intro t ht
    obtain ⟨hUt_dom, _, hUt_eq⟩ := hU'_spec t ht.1
    obtain ⟨hu_dom, w, hw_val⟩ := mem_waveGenerator_domain_iff.mp hUt_dom
    have hgen := waveGenerator_apply ⟨U t, hUt_dom⟩ hw_val
    have hterm1 : ⟪WithLp.snd (U' t), T₁ (WithLp.fst (U t))⟫_ℝ =
        -(∫ x in Set.Ioo a 1, opApply hα0 ⟨(WithLp.fst (U t)).toH1, hu_dom⟩ x *
          (2 * ρ x * x ^ (-(α / 2)) * (WithLp.fst (U t)).toH1.wDeriv x)) +
        ∫ x in Set.Ioo a 1,
          2 * f t x * (x ^ (-(α / 2)) * (WithLp.fst (U t)).toH1.wDeriv x) * ρ x := by
      rw [show WithLp.snd (U' t) = -opApply hα0 ⟨(WithLp.fst (U t)).toH1, hu_dom⟩ + f t by
        rw [hUt_eq, hgen]; simp, inner_add_left, inner_neg_left, hT₁_apply, inner_mulContL2,
        inner_mulContL2]
      congr 1; exact setIntegral_congr_fun measurableSet_Ioo fun x _ => by ring
    have hterm2 : ⟪WithLp.snd (U t), T₁ (WithLp.fst (U' t))⟫_ℝ =
        -(∫ x in Set.Ioo a 1, (WithLp.snd (U t) x) ^ 2 * ρ' x) := by
      rw [show WithLp.fst (U' t) = ⟨w⟩ by rw [hUt_eq, hgen]; simp, hT₁_apply, inner_mulContL2]
      exact spatial_velocity_ibp ha0 ha1 hρ0 hρ_deriv hρ'_cont w hw_val
    rw [hterm1, hterm2, spatial_multiplier_identity_one hα0 hα2 ha0 ha1 hρ0 hρ_deriv hρ'_cont
      ⟨(WithLp.fst (U t)).toH1, hu_dom⟩, classicalBoundaryDeriv_eq_of_mem hsol ht.1 hu_dom]; ring
  have hw_cont := continuousOn_wDeriv_fst hU_cont
  obtain ⟨hint_v2, hint_w2⟩ := integrableOn_sq_mul_rho' ha0 hρ'_cont hU_cont
  have hint_bd : IntegrableOn (fun t => (classicalBoundaryDeriv hsol t) ^ 2 * ρ 1)
      (timeIoo T) volume := by
    have heq : Set.EqOn (fun t => (classicalBoundaryDeriv hsol t) ^ 2 * ρ 1)
        (fun t => (boundaryDerivOfL2 α (f t - WithLp.snd (U' t))) ^ 2 * ρ 1) (Set.Icc 0 T) := by
      intro t ht; obtain ⟨hUt_dom, _, hUt_eq⟩ := hU'_spec t ht.1
      obtain ⟨hu_dom, w, hw_val⟩ := mem_waveGenerator_domain_iff.mp hUt_dom
      have hop : f t - WithLp.snd (U' t) = opApply hα0 ⟨(WithLp.fst (U t)).toH1, hu_dom⟩ := by
        rw [hUt_eq, waveGenerator_apply ⟨U t, hUt_dom⟩ hw_val]; simp
      dsimp only; rw [classicalBoundaryDeriv_eq_of_mem hsol ht.1 hu_dom, boundaryDeriv_eq_ofL2, hop]
    exact ((((((boundaryDerivOfL2 α).continuous.comp_continuousOn
      (hf_cont.sub ((WithLp.sndL 2 ℝ _ _).continuous.comp_continuousOn hU'_T))).pow 2).mul
      continuousOn_const).congr heq).integrableOn_compact isCompact_Icc).mono_set
      Set.Ioo_subset_Icc_self
  have hint_α : IntegrableOn (fun t => ∫ x in Set.Ioo a 1,
      α * x ^ (-1 : ℝ) * ((WithLp.fst (U t)).toH1.wDeriv x) ^ 2 * ρ x) (timeIoo T) volume := by
    have hα_cont : ContinuousOn (fun x : ℝ => α * x ^ (-1 : ℝ) * ρ x) (Set.Icc a 1) :=
      (continuousOn_const.mul (continuousOn_rpow_Icc ha0)).mul hρ_cont
    exact (integrableOn_time_mulCont ha0 hα_cont hw_cont hw_cont).congr_fun
      (fun t _ => setIntegral_congr_fun measurableSet_Ioo fun x _ => by ring) measurableSet_Ioo
  have hint_f : IntegrableOn (fun t => ∫ x in Set.Ioo a 1,
      2 * f t x * (x ^ (-(α / 2)) * (WithLp.fst (U t)).toH1.wDeriv x) * ρ x) (timeIoo T) volume :=
    (integrableOn_time_mulCont ha0 hφ_cont hf_cont hw_cont).congr_fun
      (fun t _ => setIntegral_congr_fun measurableSet_Ioo fun x _ => by ring) measurableSet_Ioo
  rw [setIntegral_congr_fun measurableSet_Ioo fun t ht => hM₁'_pt t (Set.Ioo_subset_Icc_self ht)]
    at hftc
  have h1 := integral_add (((hint_bd.sub hint_v2).sub hint_w2).add hint_α) hint_f
  have h2 := integral_add ((hint_bd.sub hint_v2).sub hint_w2) hint_α
  have h3 := integral_sub (hint_bd.sub hint_v2) hint_w2
  have h4 := integral_sub hint_bd hint_v2
  simp only [Pi.add_apply, Pi.sub_apply] at h1 h2; simp only [Pi.sub_apply] at h3 h4
  have hlhs2 : ∫ t in timeIoo T, ∫ x in Set.Ioo a 1,
      2 * ((WithLp.fst (U t)).toH1.wDeriv x) ^ 2 * ρ' x =
      2 * ∫ t in timeIoo T, ∫ x in Set.Ioo a 1, ((WithLp.fst (U t)).toH1.wDeriv x) ^ 2 * ρ' x := by
    rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
    rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioo fun x _ => by ring
  rw [integral_diff_mul_rho' ha0 hρ'_cont hU_cont, hlhs2, ← hM₁_eq T, ← hM₁_eq 0]; linarith

/-- Exact classical multiplier identity `\eqref{2.10}` (`arXiv:2209.02108`, lines 713-716). -/
theorem classical_multiplier_identity_2_10 {α a T : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (ha0 : 0 < a) (ha1 : a < 1) (hT : 0 < T) {ρ' ρ'' : ℝ → ℝ}
    (hρ'0 : ∀ x ≤ a, ρ' x = 0)
    (hρ'_ac : AbsolutelyContinuousOnInterval ρ' a 1)
    (hρ'_deriv : deriv ρ' =ᵐ[volume.restrict (Set.Ioo a 1)] ρ'')
    (hρ''_bdd : ∃ M, ∀ x ∈ Set.Ioo a 1, |ρ'' x| ≤ M)
    {U : ℝ → WaveState α hα0 hα2} {f : ℝ → L2Unit}
    (hf_cont : ContinuousOn f (Set.Icc 0 T))
    (hsol : TauCeti.Semigroups.IsInhomogeneousClassicalSolution
      (waveGenerator α hα0 hα2) (fun t => WithLp.toLp 2 (0, f t)) (U 0) U) :
    -(∫ t in timeIoo T, ∫ x in Set.Ioo a 1,
        ((WithLp.snd (U t) x) ^ 2 - ((WithLp.fst (U t)).toH1.wDeriv x) ^ 2) * ρ' x) +
      (∫ t in timeIoo T, ∫ x in Set.Ioo a 1,
        x ^ (α / 2) * (WithLp.fst (U t)).toH1.wDeriv x * (WithLp.fst (U t)).toH1.rep x * ρ'' x) =
      (∫ t in timeIoo T, ∫ x in Set.Ioo a 1, f t x * (WithLp.fst (U t)).toH1.rep x * ρ' x) -
        (∫ x in Set.Ioo a 1, WithLp.snd (U T) x * (WithLp.fst (U T)).toH1.rep x * ρ' x) +
        (∫ x in Set.Ioo a 1, WithLp.snd (U 0) x * (WithLp.fst (U 0)).toH1.rep x * ρ' x) := by
  have hsub : Set.Ioo a 1 ⊆ unitIoo := Set.Ioo_subset_Ioo_left ha0.le
  have hρ'_cont : ContinuousOn ρ' (Set.Icc a 1) := Set.uIcc_of_le ha1.le ▸ hρ'_ac.continuousOn
  let valE : EnergyH1 α hα0 hα2 →L[ℝ] L2Unit :=
    WeightedH1.valL.comp EnergyH1.toWeightedH1CLE.toContinuousLinearMap
  let T₂ : EnergyH1 α hα0 hα2 →L[ℝ] L2Unit := (mulContL2 ha0 hρ'_cont).comp valE
  have hT₂_apply : ∀ u : EnergyH1 α hα0 hα2, T₂ u = mulContL2 ha0 hρ'_cont u.toH1.val := fun u => by
    simp only [T₂, valE, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      EnergyH1.toWeightedH1CLE_apply, WeightedH1.valL_apply]
  obtain ⟨Mρ'', hMρ''⟩ := hρ''_bdd
  have hρ''_meas : AEStronglyMeasurable (fun x => x ^ (α / 2) * ρ'' x)
      (volume.restrict (Set.Ioo a 1)) :=
    (((continuousOn_rpow_Icc ha0).mono Set.Ioo_subset_Icc_self).aestronglyMeasurable
      measurableSet_Ioo).mul ((aestronglyMeasurable_deriv ρ' _).congr hρ'_deriv)
  have hρ''_ae : ∀ᵐ x ∂volume.restrict (Set.Ioo a 1), |x ^ (α / 2) * ρ'' x| ≤ max Mρ'' 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hx0 : 0 < x := lt_trans ha0 hx.1
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hx0.le _)]
    calc x ^ (α / 2) * |ρ'' x| ≤ 1 * |ρ'' x| := mul_le_mul_of_nonneg_right
          (Real.rpow_le_one hx0.le hx.2.le (by positivity)) (abs_nonneg _)
      _ ≤ max Mρ'' 0 := by rw [one_mul]; exact le_trans (hMρ'' x hx) (le_max_left _ _)
  let Lρ'' := mulIndicatorL2 ha0 (fun x => x ^ (α / 2) * ρ'' x) hρ''_meas
    (le_max_right Mρ'' 0) hρ''_ae
  have hLρ'' := inner_mulIndicatorL2 ha0 (fun x => x ^ (α / 2) * ρ'' x) hρ''_meas
    (le_max_right Mρ'' 0) hρ''_ae
  obtain ⟨_, U', hU'_cont, hU'_spec⟩ :=
    TauCeti.Semigroups.isInhomogeneousClassicalSolution_iff.mp hsol
  have hU_cont : ContinuousOn U (Set.Icc 0 T) := hsol.continuousOn.mono fun _ h => h.1
  have hU'_T : ContinuousOn U' (Set.Icc 0 T) := hU'_cont.mono fun _ h => h.1
  have hftc := integral_time_bilin_deriv hT hU_cont hU'_T
    (fun t ht => (hU'_spec t ht.1.le).choose_spec.1.hasDerivAt (Ici_mem_nhds ht.1)) T₂
  have hinner_T₂ : ∀ (g : L2Unit) (u : EnergyH1 α hα0 hα2),
      ⟪g, T₂ u⟫_ℝ = ∫ x in Set.Ioo a 1, g x * u.toH1.rep x * ρ' x := fun g u => by
    rw [hT₂_apply, inner_mulContL2]; refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub u.toH1.rep_ae_eq_val] with x hx
    rw [← hx]; ring
  have hM₂'_pt : ∀ t ∈ Set.Icc 0 T,
      ⟪WithLp.snd (U' t), T₂ (WithLp.fst (U t))⟫_ℝ + ⟪WithLp.snd (U t), T₂ (WithLp.fst (U' t))⟫_ℝ =
        (∫ x in Set.Ioo a 1, (WithLp.snd (U t) x) ^ 2 * ρ' x) -
          (∫ x in Set.Ioo a 1, ((WithLp.fst (U t)).toH1.wDeriv x) ^ 2 * ρ' x) -
          (∫ x in Set.Ioo a 1, x ^ (α / 2) * (WithLp.fst (U t)).toH1.wDeriv x *
            (WithLp.fst (U t)).toH1.rep x * ρ'' x) +
          (∫ x in Set.Ioo a 1, f t x * (WithLp.fst (U t)).toH1.rep x * ρ' x) := by
    intro t ht
    obtain ⟨hUt_dom, _, hUt_eq⟩ := hU'_spec t ht.1
    obtain ⟨hu_dom, w, hw_val⟩ := mem_waveGenerator_domain_iff.mp hUt_dom
    have hgen := waveGenerator_apply ⟨U t, hUt_dom⟩ hw_val
    have hterm1 : ⟪WithLp.snd (U' t), T₂ (WithLp.fst (U t))⟫_ℝ =
        -(∫ x in Set.Ioo a 1, opApply hα0 ⟨(WithLp.fst (U t)).toH1, hu_dom⟩ x *
          (ρ' x * (WithLp.fst (U t)).toH1.rep x)) +
        ∫ x in Set.Ioo a 1, f t x * (WithLp.fst (U t)).toH1.rep x * ρ' x := by
      rw [show WithLp.snd (U' t) = -opApply hα0 ⟨(WithLp.fst (U t)).toH1, hu_dom⟩ + f t by
        rw [hUt_eq, hgen]; simp, inner_add_left, inner_neg_left, hinner_T₂, hinner_T₂]
      congr 1; congr 1; exact setIntegral_congr_fun measurableSet_Ioo fun x _ => by ring
    have hterm2 : ⟪WithLp.snd (U t), T₂ (WithLp.fst (U' t))⟫_ℝ =
        ∫ x in Set.Ioo a 1, (WithLp.snd (U t) x) ^ 2 * ρ' x := by
      rw [show WithLp.fst (U' t) = ⟨w⟩ by rw [hUt_eq, hgen]; simp, hT₂_apply, hw_val,
        inner_mulContL2]
      exact setIntegral_congr_fun measurableSet_Ioo fun x _ => by ring
    rw [hterm1, hterm2, spatial_multiplier_identity_two hα0 hα2 ha0 ha1 hρ'0 hρ'_ac hρ'_deriv
      ⟨Mρ'', hMρ''⟩ ⟨(WithLp.fst (U t)).toH1, hu_dom⟩]; ring
  obtain ⟨hint_v2, hint_w2⟩ := integrableOn_sq_mul_rho' ha0 hρ'_cont hU_cont
  have hint_ρ'' : IntegrableOn (fun t => ∫ x in Set.Ioo a 1,
      x ^ (α / 2) * (WithLp.fst (U t)).toH1.wDeriv x * (WithLp.fst (U t)).toH1.rep x * ρ'' x)
      (timeIoo T) volume := by
    rw [show (fun t => ∫ x in Set.Ioo a 1,
        x ^ (α / 2) * (WithLp.fst (U t)).toH1.wDeriv x * (WithLp.fst (U t)).toH1.rep x * ρ'' x) =
        fun t => ⟪(WithLp.fst (U t)).toH1.wDeriv, Lρ'' (valE (WithLp.fst (U t)))⟫_ℝ by
      ext t; rw [hLρ'']; refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub
        (WithLp.fst (U t)).toH1.rep_ae_eq_val] with x hx
      have hve : valE (WithLp.fst (U t)) = (WithLp.fst (U t)).toH1.val := by
        simp only [valE, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
          EnergyH1.toWeightedH1CLE_apply, WeightedH1.valL_apply]
      rw [hve, ← hx]; ring]
    exact (((continuousOn_wDeriv_fst hU_cont).inner (((Lρ''.comp valE).comp
      (WithLp.fstL 2 ℝ _ _)).continuous.comp_continuousOn hU_cont)).integrableOn_compact
      isCompact_Icc).mono_set Set.Ioo_subset_Icc_self
  have hint_f : IntegrableOn
      (fun t => ∫ x in Set.Ioo a 1, f t x * (WithLp.fst (U t)).toH1.rep x * ρ' x)
      (timeIoo T) volume := by
    rw [show (fun t => ∫ x in Set.Ioo a 1, f t x * (WithLp.fst (U t)).toH1.rep x * ρ' x) =
        fun t => ⟪f t, T₂ (WithLp.fst (U t))⟫_ℝ from funext fun t => (hinner_T₂ _ _).symm]
    exact ((hf_cont.inner ((T₂.comp (WithLp.fstL 2 ℝ _ _)).continuous.comp_continuousOn
      hU_cont)).integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self
  rw [setIntegral_congr_fun measurableSet_Ioo fun t ht => hM₂'_pt t (Set.Ioo_subset_Icc_self ht)]
    at hftc
  have h1 := integral_add ((hint_v2.sub hint_w2).sub hint_ρ'') hint_f
  have h2 := integral_sub (hint_v2.sub hint_w2) hint_ρ''
  have h3 := integral_sub hint_v2 hint_w2
  simp only [Pi.sub_apply] at h1 h2 h3
  rw [integral_diff_mul_rho' ha0 hρ'_cont hU_cont, ← hinner_T₂ _ (WithLp.fst (U T)),
    ← hinner_T₂ _ (WithLp.fst (U 0))]; linarith

/-- Exact combined classical multiplier identity `\eqref{2.11}` (`arXiv:2209.02108`, lines 719-724,
with the exact coefficient `1` on the initial term `∫_a^1 v(0) u(0) ρ'`). -/
theorem classical_multiplier_identity_2_11 {α a T : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (ha0 : 0 < a) (ha1 : a < 1) (hT : 0 < T) {ρ ρ' ρ'' : ℝ → ℝ}
    (hρ0 : ∀ x ≤ a, ρ x = 0) (hρ'0 : ∀ x ≤ a, ρ' x = 0)
    (hρ_deriv : ∀ x, HasDerivAt ρ (ρ' x) x)
    (hρ'_ac : AbsolutelyContinuousOnInterval ρ' a 1)
    (hρ'_deriv : deriv ρ' =ᵐ[volume.restrict (Set.Ioo a 1)] ρ'')
    (hρ''_bdd : ∃ M, ∀ x ∈ Set.Ioo a 1, |ρ'' x| ≤ M)
    {U : ℝ → WaveState α hα0 hα2} {f : ℝ → L2Unit}
    (hf_cont : ContinuousOn f (Set.Icc 0 T))
    (hsol : TauCeti.Semigroups.IsInhomogeneousClassicalSolution
      (waveGenerator α hα0 hα2) (fun t => WithLp.toLp 2 (0, f t)) (U 0) U) :
    (∫ t in timeIoo T, ∫ x in Set.Ioo a 1,
        2 * ((WithLp.fst (U t)).toH1.wDeriv x) ^ 2 * ρ' x) +
      (∫ t in timeIoo T, ∫ x in Set.Ioo a 1,
        x ^ (α / 2) * (WithLp.fst (U t)).toH1.wDeriv x * (WithLp.fst (U t)).toH1.rep x * ρ'' x) =
      (∫ t in timeIoo T, (classicalBoundaryDeriv hsol t) ^ 2 * ρ 1) +
        (∫ t in timeIoo T, ∫ x in Set.Ioo a 1,
          α * x ^ (-1 : ℝ) * ((WithLp.fst (U t)).toH1.wDeriv x) ^ 2 * ρ x) +
        (∫ t in timeIoo T, ∫ x in Set.Ioo a 1,
          2 * f t x * (x ^ (-(α / 2)) * (WithLp.fst (U t)).toH1.wDeriv x) * ρ x) -
        (∫ x in Set.Ioo a 1,
          2 * WithLp.snd (U T) x * (x ^ (-(α / 2)) * (WithLp.fst (U T)).toH1.wDeriv x) * ρ x) +
        (∫ x in Set.Ioo a 1,
          2 * WithLp.snd (U 0) x * (x ^ (-(α / 2)) * (WithLp.fst (U 0)).toH1.wDeriv x) * ρ x) +
        (∫ t in timeIoo T, ∫ x in Set.Ioo a 1, f t x * (WithLp.fst (U t)).toH1.rep x * ρ' x) -
        (∫ x in Set.Ioo a 1, WithLp.snd (U T) x * (WithLp.fst (U T)).toH1.rep x * ρ' x) +
        (∫ x in Set.Ioo a 1, WithLp.snd (U 0) x * (WithLp.fst (U 0)).toH1.rep x * ρ' x) := by
  have hρ'_cont : ContinuousOn ρ' (Set.Icc a 1) := Set.uIcc_of_le ha1.le ▸ hρ'_ac.continuousOn
  linarith [classical_multiplier_identity_2_9 hα0 hα2 ha0 ha1 hT hρ0 hρ_deriv hρ'_cont hf_cont hsol,
    classical_multiplier_identity_2_10 hα0 hα2 ha0 ha1 hT hρ'0 hρ'_ac hρ'_deriv hρ''_bdd hf_cont
      hsol]


end Papers.arxiv_2209_02108
