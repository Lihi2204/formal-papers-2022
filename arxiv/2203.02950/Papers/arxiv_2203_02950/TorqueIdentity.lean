module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tere M-Seara, Mercè Ollé, Óscar Rodríguez,
   Jaume Soler, "Generalised analytical results on $n$-ejection-collision orbits in the RTBP.
   Analysis of bifurcations", arXiv:2203.02950, https://arxiv.org/abs/2203.02950, DOI:
   https://doi.org/10.1007/s00332-022-09873-y. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_02950.ScaledPerturbation

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Conservation-Torque Identity and Torque Bounds

Formalizes the modified-angular-momentum conservation-torque derivative identity along the scaled
RTBP and Hill flows, together with uniform pointwise closeness, Lipschitz, gradient, and
second-difference bounds on the torque integrands `rtbpTorqueW` and `hillTorqueW` on the disk
`u ^ 2 + v ^ 2 ≤ 4` for `|ξ| ≤ 1 / 5` uniformly in `μ ∈ (0, 1)` and `n ≥ 1` (Sections 5, 7–8 and
Appendix A of `arXiv:2203.02950v1`).

## Main declarations

- `Papers.arxiv_2203_02950.rtbpTorqueW`, `Papers.arxiv_2203_02950.hillTorqueW`,
  `Papers.arxiv_2203_02950.hasDerivWithinAt_modifiedAngularMomentum_rtbp`,
  `Papers.arxiv_2203_02950.hasDerivAt_modifiedAngularMomentum_rtbp`,
  `Papers.arxiv_2203_02950.hasDerivWithinAt_modifiedAngularMomentum_hill`,
  `Papers.arxiv_2203_02950.hasDerivAt_modifiedAngularMomentum_hill`.
- `Papers.arxiv_2203_02950.abs_rtbpTorqueW_sub_hillTorqueW_le`,
  `Papers.arxiv_2203_02950.abs_hillTorqueW_sub_hillTorqueW_le`,
  `Papers.arxiv_2203_02950.abs_rtbpTorqueW_sub_rtbpTorqueW_le`.
- `Papers.arxiv_2203_02950.rtbpTorqueGradU`, `Papers.arxiv_2203_02950.rtbpTorqueGradV`,
  `Papers.arxiv_2203_02950.hillTorqueGradU`, `Papers.arxiv_2203_02950.hillTorqueGradV`,
  `Papers.arxiv_2203_02950.abs_hillTorqueW_second_diff_le`,
  `Papers.arxiv_2203_02950.abs_rtbpTorqueW_second_diff_le`.

## Source correspondence

From `main.tex` (`arXiv:2203.02950v1`):
- Equations `\eqref{eq:noseriesxi}` (`main.tex:1100–1126`) and `\eqref{eq:sistemaHillCanvi1}`
  (`main.tex:1715–1724`): `rtbpTorqueW`, `hillTorqueW`,
  `hasDerivAt_modifiedAngularMomentum_rtbp`, `hasDerivAt_modifiedAngularMomentum_hill`,
  `abs_rtbpTorqueW_sub_hillTorqueW_le`, `abs_rtbpTorqueW_sub_rtbpTorqueW_le`,
  `abs_rtbpTorqueW_second_diff_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_02950

noncomputable section

/-! ### Exact conservation-torque identity and torque bounds -/

/-- Torque integrand of the modified angular momentum along the scaled RTBP flow. -/
@[expose] def rtbpTorqueW (μ : ℝ) (n : ℕ) (ξ u v : ℝ) : ℝ :=
  8 * (n : ℝ) ^ (2 / 3 : ℝ) / (1 - μ) ^ (1 / 3 : ℝ) * ξ ^ 4 * u * v * (u ^ 2 + v ^ 2) *
    (((scaledR2 μ n ξ u v)⁻¹) ^ 3 - 1)

theorem rtbpTorqueW_def (μ : ℝ) (n : ℕ) (ξ u v : ℝ) : rtbpTorqueW μ n ξ u v =
    8 * (n : ℝ) ^ (2 / 3 : ℝ) / (1 - μ) ^ (1 / 3 : ℝ) * ξ ^ 4 * u * v * (u ^ 2 + v ^ 2) *
      (((scaledR2 μ n ξ u v)⁻¹) ^ 3 - 1) := rfl
@[simp, grind =] theorem rtbpTorqueW_neg (μ : ℝ) (n : ℕ) (ξ u v : ℝ) :
    rtbpTorqueW μ n ξ (-u) (-v) = rtbpTorqueW μ n ξ u v := by
  simp only [rtbpTorqueW, scaledR2_neg_u, scaledR2_neg_v]; ring
@[simp, grind =] theorem rtbpTorqueW_zero_coords (μ : ℝ) (n : ℕ) (ξ : ℝ) :
    rtbpTorqueW μ n ξ 0 0 = 0 := by simp [rtbpTorqueW]

/-- Leading Hill torque integrand of the modified angular momentum. -/
@[expose] def hillTorqueW (ξ u v : ℝ) : ℝ := -48 * ξ ^ 6 * u * v * (u ^ 2 - v ^ 2) * (u ^ 2 + v ^ 2)

theorem hillTorqueW_def (ξ u v : ℝ) :
    hillTorqueW ξ u v = -48 * ξ ^ 6 * u * v * (u ^ 2 - v ^ 2) * (u ^ 2 + v ^ 2) := rfl
@[simp, grind =] theorem hillTorqueW_neg (ξ u v : ℝ) :
    hillTorqueW ξ (-u) (-v) = hillTorqueW ξ u v := by simp only [hillTorqueW]; ring
@[simp, grind =] theorem hillTorqueW_zero_coords (ξ : ℝ) : hillTorqueW ξ 0 0 = 0 := by
  simp [hillTorqueW]

private lemma hasDerivWithinAt_modifiedAngularMomentum_aux {ξ t u' v' f2 f3 w : ℝ} {n : ℕ}
    {s : Set ℝ} {u v ud vd : ℝ → ℝ}
    (hu : HasDerivWithinAt u u' s t) (hv : HasDerivWithinAt v v' s t)
    (hud : HasDerivWithinAt ud (-(n : ℝ) ^ 2 * u t + 8 * (u t ^ 2 + v t ^ 2) * vd t * ξ ^ 3 +
      12 * (u t ^ 2 + v t ^ 2) ^ 2 * u t * ξ ^ 6 + f2) s t)
    (hvd : HasDerivWithinAt vd (-(n : ℝ) ^ 2 * v t - 8 * (u t ^ 2 + v t ^ 2) * ud t * ξ ^ 3 +
      12 * (u t ^ 2 + v t ^ 2) ^ 2 * v t * ξ ^ 6 + f3) s t)
    (hud_eq : ud t = u') (hvd_eq : vd t = v') (hw : u t * f3 - v t * f2 = w) :
    HasDerivWithinAt (fun r ↦ u r * vd r - v r * ud r + 2 * ξ ^ 3 * (u r ^ 2 + v r ^ 2) ^ 2)
      w s t := by
  have hsq : HasDerivWithinAt (fun r ↦ u r ^ 2 + v r ^ 2) (2 * u t * u' + 2 * v t * v') s t := by
    convert (hu.pow 2).add (hv.pow 2) using 1; ring
  have hquart : HasDerivWithinAt (fun r ↦ 2 * ξ ^ 3 * (u r ^ 2 + v r ^ 2) ^ 2)
      (2 * ξ ^ 3 * (2 * (u t ^ 2 + v t ^ 2) * (2 * u t * u' + 2 * v t * v'))) s t := by
    convert (hsq.pow 2).const_mul (2 * ξ ^ 3) using 1; ring
  convert ((hu.mul hvd).sub (hv.mul hud)).add hquart using 1; rw [← hw, hud_eq, hvd_eq]; ring

/-- `HasDerivWithinAt` version of the conservation-torque identity for the RTBP. -/
theorem hasDerivWithinAt_modifiedAngularMomentum_rtbp {μ ξ t u' v' : ℝ} {n : ℕ}
    {s : Set ℝ} {u v ud vd : ℝ → ℝ}
    (hu : HasDerivWithinAt u u' s t) (hv : HasDerivWithinAt v v' s t)
    (hud : HasDerivWithinAt ud (-(n : ℝ) ^ 2 * u t + 8 * (u t ^ 2 + v t ^ 2) * vd t * ξ ^ 3 +
      12 * (u t ^ 2 + v t ^ 2) ^ 2 * u t * ξ ^ 6 + μ * scaledF1 μ n ξ (u t) (v t) 2) s t)
    (hvd : HasDerivWithinAt vd (-(n : ℝ) ^ 2 * v t - 8 * (u t ^ 2 + v t ^ 2) * ud t * ξ ^ 3 +
      12 * (u t ^ 2 + v t ^ 2) ^ 2 * v t * ξ ^ 6 + μ * scaledF1 μ n ξ (u t) (v t) 3) s t)
    (hud_eq : ud t = u') (hvd_eq : vd t = v')
    (hμ : μ ∈ Set.Ioo 0 1) (hr2 : 0 < scaledR2 μ n ξ (u t) (v t)) :
    HasDerivWithinAt (fun r ↦ u r * vd r - v r * ud r + 2 * ξ ^ 3 * (u r ^ 2 + v r ^ 2) ^ 2)
      (μ * rtbpTorqueW μ n ξ (u t) (v t)) s t := by
  refine hasDerivWithinAt_modifiedAngularMomentum_aux hu hv hud hvd hud_eq hvd_eq ?_
  have h1μ : (1 - μ) ^ (1 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (sub_pos.mpr hμ.2) _).ne'
  have hr2' : scaledR2 μ n ξ (u t) (v t) ≠ 0 := hr2.ne'
  simp only [scaledF1_apply_two, scaledF1_apply_three, rtbpTorqueW]; field_simp [h1μ, hr2']; ring

/-- Exact conservation-torque derivative identity for the modified angular momentum in the RTBP. -/
theorem hasDerivAt_modifiedAngularMomentum_rtbp {μ ξ t u' v' : ℝ} {n : ℕ}
    {u v ud vd : ℝ → ℝ} (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t)
    (hud : HasDerivAt ud (-(n : ℝ) ^ 2 * u t + 8 * (u t ^ 2 + v t ^ 2) * vd t * ξ ^ 3 +
      12 * (u t ^ 2 + v t ^ 2) ^ 2 * u t * ξ ^ 6 + μ * scaledF1 μ n ξ (u t) (v t) 2) t)
    (hvd : HasDerivAt vd (-(n : ℝ) ^ 2 * v t - 8 * (u t ^ 2 + v t ^ 2) * ud t * ξ ^ 3 +
      12 * (u t ^ 2 + v t ^ 2) ^ 2 * v t * ξ ^ 6 + μ * scaledF1 μ n ξ (u t) (v t) 3) t)
    (hud_eq : ud t = u') (hvd_eq : vd t = v')
    (hμ : μ ∈ Set.Ioo 0 1) (hr2 : 0 < scaledR2 μ n ξ (u t) (v t)) :
    HasDerivAt (fun s ↦ u s * vd s - v s * ud s + 2 * ξ ^ 3 * (u s ^ 2 + v s ^ 2) ^ 2)
      (μ * rtbpTorqueW μ n ξ (u t) (v t)) t :=
  hasDerivWithinAt_univ.mp (hasDerivWithinAt_modifiedAngularMomentum_rtbp
    hu.hasDerivWithinAt hv.hasDerivWithinAt hud.hasDerivWithinAt hvd.hasDerivWithinAt
    hud_eq hvd_eq hμ hr2)

/-- `HasDerivWithinAt` version of the conservation-torque identity for the Hill problem. -/
theorem hasDerivWithinAt_modifiedAngularMomentum_hill {ξ t u' v' : ℝ} {n : ℕ}
    {s : Set ℝ} {u v ud vd : ℝ → ℝ}
    (hu : HasDerivWithinAt u u' s t) (hv : HasDerivWithinAt v v' s t)
    (hud : HasDerivWithinAt ud (-(n : ℝ) ^ 2 * u t + 8 * (u t ^ 2 + v t ^ 2) * vd t * ξ ^ 3 +
      12 * (u t ^ 2 + v t ^ 2) ^ 2 * u t * ξ ^ 6 + leadF1 ξ (u t) (v t) 2) s t)
    (hvd : HasDerivWithinAt vd (-(n : ℝ) ^ 2 * v t - 8 * (u t ^ 2 + v t ^ 2) * ud t * ξ ^ 3 +
      12 * (u t ^ 2 + v t ^ 2) ^ 2 * v t * ξ ^ 6 + leadF1 ξ (u t) (v t) 3) s t)
    (hud_eq : ud t = u') (hvd_eq : vd t = v') :
    HasDerivWithinAt (fun r ↦ u r * vd r - v r * ud r + 2 * ξ ^ 3 * (u r ^ 2 + v r ^ 2) ^ 2)
      (hillTorqueW ξ (u t) (v t)) s t :=
  hasDerivWithinAt_modifiedAngularMomentum_aux hu hv hud hvd hud_eq hvd_eq
    (by simp only [leadF1_apply_two, leadF1_apply_three, hillTorqueW]; ring)

/-- Exact conservation-torque derivative identity for the modified angular momentum in the Hill
problem (replacing `scaledF1` by `leadF1`). -/
theorem hasDerivAt_modifiedAngularMomentum_hill {ξ t u' v' : ℝ} {n : ℕ}
    {u v ud vd : ℝ → ℝ} (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t)
    (hud : HasDerivAt ud (-(n : ℝ) ^ 2 * u t + 8 * (u t ^ 2 + v t ^ 2) * vd t * ξ ^ 3 +
      12 * (u t ^ 2 + v t ^ 2) ^ 2 * u t * ξ ^ 6 + leadF1 ξ (u t) (v t) 2) t)
    (hvd : HasDerivAt vd (-(n : ℝ) ^ 2 * v t - 8 * (u t ^ 2 + v t ^ 2) * ud t * ξ ^ 3 +
      12 * (u t ^ 2 + v t ^ 2) ^ 2 * v t * ξ ^ 6 + leadF1 ξ (u t) (v t) 3) t)
    (hud_eq : ud t = u') (hvd_eq : vd t = v') :
    HasDerivAt (fun s ↦ u s * vd s - v s * ud s + 2 * ξ ^ 3 * (u s ^ 2 + v s ^ 2) ^ 2)
      (hillTorqueW ξ (u t) (v t)) t :=
  hasDerivWithinAt_univ.mp (hasDerivWithinAt_modifiedAngularMomentum_hill
    hu.hasDerivWithinAt hv.hasDerivWithinAt hud.hasDerivWithinAt hvd.hasDerivWithinAt
    hud_eq hvd_eq)

/-- Rescaled remainder factor in `rtbpTorqueW - hillTorqueW`. -/
@[expose] def torqueRemFactor (μ : ℝ) (n : ℕ) (ξ u v : ℝ) : ℝ :=
  8 * u * v * (u ^ 2 + v ^ 2) * wRemBracket μ n ξ u v

theorem torqueRemFactor_def (μ : ℝ) (n : ℕ) (ξ u v : ℝ) :
    torqueRemFactor μ n ξ u v = 8 * u * v * (u ^ 2 + v ^ 2) * wRemBracket μ n ξ u v := rfl

/-- Exact algebraic factorization of `rtbpTorqueW - hillTorqueW` on `u ^ 2 + v ^ 2 ≤ 4`. -/
theorem rtbpTorqueW_sub_hillTorqueW_eq {μ ξ u v : ℝ} {n : ℕ} (hμ : μ ∈ Set.Ioo 0 1)
    (hn : 1 ≤ n) (huv : u ^ 2 + v ^ 2 ≤ 4) (hξ : |ξ| ≤ 1 / 5) :
    rtbpTorqueW μ n ξ u v - hillTorqueW ξ u v =
      pertKappa μ n * ξ ^ 8 * torqueRemFactor μ n ξ u v := by
  have h1μ : (1 - μ) ^ (1 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (sub_pos.mpr hμ.2) _).ne'
  have hn0 : (n : ℝ) ^ (2 / 3 : ℝ) ≠ 0 :=
    (Real.rpow_pos_of_pos (by exact_mod_cast Nat.pos_of_ne_zero (by omega)) _).ne'
  have hz3 := inv_scaledR2_cube_eq hμ hn huv hξ
  have h3 : ((scaledR2 μ n ξ u v)⁻¹) ^ 3 - 1 = -6 * pertKappa μ n * (u ^ 2 - v ^ 2) * ξ ^ 2 +
      (pertKappa μ n) ^ 2 * ξ ^ 4 * wRemBracket μ n ξ u v := by
    rw [pertKappa_def] at hz3 ⊢; linear_combination hz3
  rw [rtbpTorqueW, hillTorqueW, torqueRemFactor, h3, pertKappa_def]; field_simp [h1μ, hn0]; ring

/-- Uniform disk bound and Lipschitz estimate on `torqueRemFactor`. -/
theorem isDiskBoundLip_torqueRemFactor {μ ξ : ℝ} {n : ℕ} (hμ : μ ∈ Set.Ioo 0 1) (hn : 1 ≤ n)
    (hξ : |ξ| ≤ 1 / 5) : IsDiskBoundLip 1200000 30000000 (torqueRemFactor μ n ξ) :=
  ((((IsDiskBoundLip.coord_u.mul IsDiskBoundLip.coord_u.swap).mul isDiskBoundLip_sum_sq).mul
    (isDiskBoundLip_wRemBracket hμ hn hξ)).const_mul 8).congr (by norm_num) (by norm_num)
    (fun _ _ ↦ by simp [torqueRemFactor]; ring)

/-- Uniform closeness of `rtbpTorqueW` and `hillTorqueW` on `u ^ 2 + v ^ 2 ≤ 4`, `|ξ| ≤ 1 / 5`. -/
theorem abs_rtbpTorqueW_sub_hillTorqueW_le {μ ξ u v : ℝ} {n : ℕ} (hμ : μ ∈ Set.Ioo 0 1)
    (hn : 1 ≤ n) (huv : u ^ 2 + v ^ 2 ≤ 4) (hξ : |ξ| ≤ 1 / 5) :
    |rtbpTorqueW μ n ξ u v - hillTorqueW ξ u v| ≤ 1200000 * |ξ| ^ 8 / (n : ℝ) ^ (2 / 3 : ℝ) := by
  have hk0 := pertKappa_pos hμ hn
  have hk_le : pertKappa μ n ≤ 1 / (n : ℝ) ^ (2 / 3 : ℝ) := by
    rw [pertKappa_def]
    exact div_le_div_of_nonneg_right
      (Real.rpow_lt_one (by linarith [hμ.2]) (by linarith [hμ.1]) (by norm_num)).le
      (Real.rpow_pos_of_pos (by exact_mod_cast Nat.pos_of_ne_zero (by omega)) _).le
  rw [rtbpTorqueW_sub_hillTorqueW_eq hμ hn huv hξ, abs_mul, abs_mul, abs_of_pos hk0, abs_pow]
  exact (mul_le_mul (mul_le_mul_of_nonneg_right hk_le (by positivity))
    ((isDiskBoundLip_torqueRemFactor hμ hn hξ).bound huv) (abs_nonneg _) (by positivity)).trans_eq
    (by ring)

private lemma abs_hillTorqueW_sub_hillTorqueW_le_tight (ξ : ℝ) {u₁ v₁ u₂ v₂ : ℝ}
    (h₁ : u₁ ^ 2 + v₁ ^ 2 ≤ 4) (h₂ : u₂ ^ 2 + v₂ ^ 2 ≤ 4) :
    |hillTorqueW ξ u₁ v₁ - hillTorqueW ξ u₂ v₂| ≤ 9216 * |ξ| ^ 6 * (|u₁ - u₂| + |v₁ - v₂|) := by
  have hp : IsDiskBoundLip 3072 9216
      (fun u v ↦ -48 * u * v * (u ^ 2 - v ^ 2) * (u ^ 2 + v ^ 2)) :=
    ((((IsDiskBoundLip.coord_u.mul IsDiskBoundLip.coord_u.swap).mul isDiskBoundLip_diff_sq).mul
      isDiskBoundLip_sum_sq).const_mul (-48)).congr (by norm_num) (by norm_num) (fun _ _ ↦ by ring)
  have heq : ∀ u v : ℝ, hillTorqueW ξ u v =
      (-48 * u * v * (u ^ 2 - v ^ 2) * (u ^ 2 + v ^ 2)) * ξ ^ 6 := fun _ _ ↦ by
    rw [hillTorqueW]; ring
  rw [heq u₁ v₁, heq u₂ v₂, ← sub_mul, abs_mul, abs_pow]
  exact (mul_le_mul_of_nonneg_right (hp.lip h₁ h₂) (by positivity)).trans_eq (by ring)

/-- Pointwise `O(|ξ| ^ 6)` Lipschitz bound on `hillTorqueW`. -/
theorem abs_hillTorqueW_sub_hillTorqueW_le {ξ u₁ v₁ u₂ v₂ : ℝ} (h₁ : u₁ ^ 2 + v₁ ^ 2 ≤ 4)
    (h₂ : u₂ ^ 2 + v₂ ^ 2 ≤ 4) :
    |hillTorqueW ξ u₁ v₁ - hillTorqueW ξ u₂ v₂| ≤ 1250000 * |ξ| ^ 6 * (|u₁ - u₂| + |v₁ - v₂|) := by
  have h9216 := abs_hillTorqueW_sub_hillTorqueW_le_tight ξ h₁ h₂
  have hnonneg : 0 ≤ |ξ| ^ 6 * (|u₁ - u₂| + |v₁ - v₂|) := by positivity
  linarith

/-- Pointwise `O(|ξ| ^ 6)` Lipschitz bound on `rtbpTorqueW`. -/
theorem abs_rtbpTorqueW_sub_rtbpTorqueW_le {μ ξ u₁ v₁ u₂ v₂ : ℝ} {n : ℕ} (hμ : μ ∈ Set.Ioo 0 1)
    (hn : 1 ≤ n) (h₁ : u₁ ^ 2 + v₁ ^ 2 ≤ 4) (h₂ : u₂ ^ 2 + v₂ ^ 2 ≤ 4) (hξ : |ξ| ≤ 1 / 5) :
    |rtbpTorqueW μ n ξ u₁ v₁ - rtbpTorqueW μ n ξ u₂ v₂| ≤
      1250000 * |ξ| ^ 6 * (|u₁ - u₂| + |v₁ - v₂|) := by
  have hk0 := pertKappa_pos hμ hn; have hk1 := (pertKappa_lt_one hμ hn).le
  have hw := isDiskBoundLip_torqueRemFactor hμ hn hξ
  have hrem : |(rtbpTorqueW μ n ξ u₁ v₁ - hillTorqueW ξ u₁ v₁) -
      (rtbpTorqueW μ n ξ u₂ v₂ - hillTorqueW ξ u₂ v₂)| ≤
      30000000 * |ξ| ^ 8 * (|u₁ - u₂| + |v₁ - v₂|) := by
    rw [rtbpTorqueW_sub_hillTorqueW_eq hμ hn h₁ hξ, rtbpTorqueW_sub_hillTorqueW_eq hμ hn h₂ hξ,
      ← mul_sub, abs_mul, abs_mul, abs_of_pos hk0, abs_pow]
    exact (mul_le_mul (mul_le_mul_of_nonneg_right hk1 (by positivity)) (hw.lip h₁ h₂)
      (abs_nonneg _) (by positivity)).trans_eq (by ring)
  rw [show rtbpTorqueW μ n ξ u₁ v₁ - rtbpTorqueW μ n ξ u₂ v₂ =
    (hillTorqueW ξ u₁ v₁ - hillTorqueW ξ u₂ v₂) +
      ((rtbpTorqueW μ n ξ u₁ v₁ - hillTorqueW ξ u₁ v₁) -
        (rtbpTorqueW μ n ξ u₂ v₂ - hillTorqueW ξ u₂ v₂)) by ring]
  exact lip_combine_six_eight ξ u₁ v₁ u₂ v₂ hξ (by norm_num)
    (abs_hillTorqueW_sub_hillTorqueW_le_tight ξ h₁ h₂) hrem (by norm_num)

/-! ### Partial derivatives and second-difference bounds for torque integrands -/

/-- Rescaled `u`-partial derivative of `hillTorqueW` (`ξ ^ 6` factored out). -/
@[expose] def hillTorqueGradU (u v : ℝ) : ℝ := -48 * (5 * u ^ 4 * v - v ^ 5)

theorem hillTorqueGradU_def (u v : ℝ) : hillTorqueGradU u v = -48 * (5 * u ^ 4 * v - v ^ 5) := rfl

/-- Rescaled `v`-partial derivative of `hillTorqueW` (`ξ ^ 6` factored out). -/
@[expose] def hillTorqueGradV (u v : ℝ) : ℝ := -48 * (u ^ 5 - 5 * u * v ^ 4)

theorem hillTorqueGradV_def (u v : ℝ) : hillTorqueGradV u v = -48 * (u ^ 5 - 5 * u * v ^ 4) := rfl

/-- Chain-rule derivative of `hillTorqueW ξ (u s) (v s)`. -/
theorem hasDerivAt_hillTorqueW_comp (ξ : ℝ) {t u' v' : ℝ} {u v : ℝ → ℝ}
    (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ hillTorqueW ξ (u s) (v s))
      (ξ ^ 6 * (hillTorqueGradU (u t) (v t) * u' + hillTorqueGradV (u t) (v t) * v')) t := by
  have heq : (fun s ↦ hillTorqueW ξ (u s) (v s)) =
      fun s ↦ -48 * ξ ^ 6 * ((u s) ^ 5 * v s - u s * (v s) ^ 5) := by
    ext s; rw [hillTorqueW]; ring
  rw [heq]
  have hp := (((hu.pow 5).mul hv).sub (hu.mul (hv.pow 5))).const_mul (-48 * ξ ^ 6)
  convert hp using 1; simp only [hillTorqueGradU, hillTorqueGradV, Pi.pow_apply]; ring

/-- Uniform disk bound and Lipschitz estimates on `hillTorqueGradU` and `hillTorqueGradV`. -/
theorem isDiskBoundLip_hillTorqueGrad :
    IsDiskBoundLip 10000 40000 hillTorqueGradU ∧ IsDiskBoundLip 10000 40000 hillTorqueGradV := by
  have hu2 : IsDiskBoundLip 4 4 (fun u _ ↦ u ^ 2) :=
    (IsDiskBoundLip.coord_u.mul IsDiskBoundLip.coord_u).congr (by norm_num) (by norm_num)
      (fun _ _ ↦ by ring)
  have hu4 : IsDiskBoundLip 16 32 (fun u _ ↦ u ^ 4) :=
    (hu2.mul hu2).congr (by norm_num) (by norm_num) (fun _ _ ↦ by ring)
  have hgu : IsDiskBoundLip 10000 40000 hillTorqueGradU :=
    ((((hu4.const_mul 5).mul IsDiskBoundLip.coord_u.swap).sub
      (hu4.swap.mul IsDiskBoundLip.coord_u.swap)).const_mul (-48)).congr
      (by norm_num) (by norm_num) (fun _ _ ↦ by simp [hillTorqueGradU]; ring)
  exact ⟨hgu, hgu.swap.neg.congr le_rfl le_rfl
    (fun _ _ ↦ by simp [hillTorqueGradU, hillTorqueGradV]; ring)⟩

/-- Rescaled `u`-partial derivative of `rtbpTorqueW` (`ξ ^ 6` factored out). -/
@[expose] def rtbpTorqueGradU (μ : ℝ) (n : ℕ) (ξ u v : ℝ) : ℝ :=
  8 * (3 * u ^ 2 * v + v ^ 3) *
      (-6 * (u ^ 2 - v ^ 2) + pertKappa μ n * ξ ^ 2 * wRemBracket μ n ξ u v) -
    12 * u * v * (u ^ 2 + v ^ 2) * ((scaledR2 μ n ξ u v)⁻¹) ^ 5 *
      (8 * u + 16 * pertKappa μ n * ξ ^ 2 * u * (u ^ 2 + v ^ 2))

theorem rtbpTorqueGradU_def (μ : ℝ) (n : ℕ) (ξ u v : ℝ) :
    rtbpTorqueGradU μ n ξ u v =
      8 * (3 * u ^ 2 * v + v ^ 3) *
          (-6 * (u ^ 2 - v ^ 2) + pertKappa μ n * ξ ^ 2 * wRemBracket μ n ξ u v) -
        12 * u * v * (u ^ 2 + v ^ 2) * ((scaledR2 μ n ξ u v)⁻¹) ^ 5 *
          (8 * u + 16 * pertKappa μ n * ξ ^ 2 * u * (u ^ 2 + v ^ 2)) := rfl

/-- Rescaled `v`-partial derivative of `rtbpTorqueW` (`ξ ^ 6` factored out). -/
@[expose] def rtbpTorqueGradV (μ : ℝ) (n : ℕ) (ξ u v : ℝ) : ℝ :=
  8 * (u ^ 3 + 3 * u * v ^ 2) *
      (-6 * (u ^ 2 - v ^ 2) + pertKappa μ n * ξ ^ 2 * wRemBracket μ n ξ u v) -
    12 * u * v * (u ^ 2 + v ^ 2) * ((scaledR2 μ n ξ u v)⁻¹) ^ 5 *
      (-8 * v + 16 * pertKappa μ n * ξ ^ 2 * v * (u ^ 2 + v ^ 2))

theorem rtbpTorqueGradV_def (μ : ℝ) (n : ℕ) (ξ u v : ℝ) :
    rtbpTorqueGradV μ n ξ u v =
      8 * (u ^ 3 + 3 * u * v ^ 2) *
          (-6 * (u ^ 2 - v ^ 2) + pertKappa μ n * ξ ^ 2 * wRemBracket μ n ξ u v) -
        12 * u * v * (u ^ 2 + v ^ 2) * ((scaledR2 μ n ξ u v)⁻¹) ^ 5 *
          (-8 * v + 16 * pertKappa μ n * ξ ^ 2 * v * (u ^ 2 + v ^ 2)) := rfl

/-- Chain-rule derivative of `rtbpTorqueW μ n ξ (u s) (v s)` on `u t ^ 2 + v t ^ 2 ≤ 4`. -/
theorem hasDerivAt_rtbpTorqueW_comp {μ ξ t u' v' : ℝ} {n : ℕ} {u v : ℝ → ℝ}
    (hμ : μ ∈ Set.Ioo 0 1) (hn : 1 ≤ n) (huv : u t ^ 2 + v t ^ 2 ≤ 4) (hξ : |ξ| ≤ 1 / 5)
    (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ rtbpTorqueW μ n ξ (u s) (v s))
      (ξ ^ 6 * (rtbpTorqueGradU μ n ξ (u t) (v t) * u' +
        rtbpTorqueGradV μ n ξ (u t) (v t) * v')) t := by
  have hr2sq_pos : 0 < scaledR2Sq μ n ξ (u t) (v t) :=
    lt_of_lt_of_le (by norm_num) (scaledR2Sq_ge_quarter hμ hn huv hξ)
  have hr2_pos : 0 < scaledR2 μ n ξ (u t) (v t) := scaledR2_pos hμ hn huv hξ
  have hdsq := hasDerivAt_scaledR2Sq_comp (n := n) (ξ := ξ) hμ.2 hu hv
  have hdr2 : HasDerivAt (fun s ↦ scaledR2 μ n ξ (u s) (v s))
      ((pertKappa μ n * ξ ^ 2 *
        ((8 * u t + 16 * pertKappa μ n * ξ ^ 2 * u t * (u t ^ 2 + v t ^ 2)) * u' +
          (-8 * v t + 16 * pertKappa μ n * ξ ^ 2 * v t * (u t ^ 2 + v t ^ 2)) * v')) /
        (2 * scaledR2 μ n ξ (u t) (v t))) t := by
    simpa [scaledR2_def] using hdsq.sqrt hr2sq_pos.ne'
  have hdinv3 : HasDerivAt (fun s ↦ ((scaledR2 μ n ξ (u s) (v s))⁻¹) ^ 3 - 1)
      (3 * ((scaledR2 μ n ξ (u t) (v t))⁻¹) ^ 2 *
        (-((pertKappa μ n * ξ ^ 2 *
          ((8 * u t + 16 * pertKappa μ n * ξ ^ 2 * u t * (u t ^ 2 + v t ^ 2)) * u' +
            (-8 * v t + 16 * pertKappa μ n * ξ ^ 2 * v t * (u t ^ 2 + v t ^ 2)) * v')) /
          (2 * scaledR2 μ n ξ (u t) (v t))) / (scaledR2 μ n ξ (u t) (v t)) ^ 2)) t := by
    simpa using ((hdr2.inv hr2_pos.ne').pow 3).sub_const 1
  have hpoly : HasDerivAt (fun s ↦ u s * v s * ((u s) ^ 2 + (v s) ^ 2))
      ((3 * u t ^ 2 * v t + v t ^ 3) * u' + (u t ^ 3 + 3 * u t * v t ^ 2) * v') t := by
    convert ((hu.mul hv).mul ((hu.pow 2).add (hv.pow 2))) using 1
    simp only [Pi.mul_apply, Pi.add_apply, Pi.pow_apply]; ring
  have hprod := (hpoly.mul hdinv3).const_mul
    (8 * (n : ℝ) ^ (2 / 3 : ℝ) / (1 - μ) ^ (1 / 3 : ℝ) * ξ ^ 4)
  dsimp only [Pi.mul_apply] at hprod
  have heq_fn : (fun s ↦ 8 * (n : ℝ) ^ (2 / 3 : ℝ) / (1 - μ) ^ (1 / 3 : ℝ) * ξ ^ 4 *
      (u s * v s * (u s ^ 2 + v s ^ 2) * (((scaledR2 μ n ξ (u s) (v s))⁻¹) ^ 3 - 1))) =
      fun s ↦ rtbpTorqueW μ n ξ (u s) (v s) := by ext s; rw [rtbpTorqueW]; ring
  rw [heq_fn] at hprod
  convert hprod using 1
  have h1μ : (1 - μ) ^ (1 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (sub_pos.mpr hμ.2) _).ne'
  have hn0 : (n : ℝ) ^ (2 / 3 : ℝ) ≠ 0 :=
    (Real.rpow_pos_of_pos (by exact_mod_cast Nat.pos_of_ne_zero (by omega)) _).ne'
  have hr2_ne : scaledR2 μ n ξ (u t) (v t) ≠ 0 := hr2_pos.ne'
  have hz3 := inv_scaledR2_cube_eq hμ hn huv hξ
  have h3 : ((scaledR2 μ n ξ (u t) (v t))⁻¹) ^ 3 - 1 =
      pertKappa μ n * ξ ^ 2 *
        (-6 * (u t ^ 2 - v t ^ 2) + pertKappa μ n * ξ ^ 2 * wRemBracket μ n ξ (u t) (v t)) := by
    rw [pertKappa_def] at hz3 ⊢; linear_combination hz3
  rw [rtbpTorqueGradU, rtbpTorqueGradV, h3, pertKappa_def]
  field_simp [h1μ, hn0, hr2_ne]; ring

/-- Uniform disk bound and Lipschitz estimates on `rtbpTorqueGradU` and `rtbpTorqueGradV`. -/
theorem isDiskBoundLip_rtbpTorqueGrad {μ ξ : ℝ} {n : ℕ} (hμ : μ ∈ Set.Ioo 0 1) (hn : 1 ≤ n)
    (hξ : |ξ| ≤ 1 / 5) :
    IsDiskBoundLip 2000000 80000000 (rtbpTorqueGradU μ n ξ) ∧
      IsDiskBoundLip 2000000 80000000 (rtbpTorqueGradV μ n ξ) := by
  have hk0 := pertKappa_pos hμ hn; have hk1 := pertKappa_lt_one hμ hn
  have hξ2 : ξ ^ 2 ≤ 1 / 25 := by
    have h1 : |ξ| ^ 2 ≤ (1 / 5 : ℝ) ^ 2 := sq_le_sq.mpr (by simpa using hξ)
    rw [sq_abs] at h1; linarith
  have hc1 : |pertKappa μ n * ξ ^ 2| ≤ 1 / 25 := by
    rw [abs_of_nonneg (by positivity)]; nlinarith [sq_nonneg ξ]
  have hc16 : |16 * pertKappa μ n * ξ ^ 2| ≤ 16 / 25 := by
    rw [abs_of_nonneg (by positivity)]; nlinarith [sq_nonneg ξ]
  have hu := IsDiskBoundLip.coord_u; have hv := IsDiskBoundLip.coord_u.swap
  have hpU : IsDiskBoundLip 32 48 (fun u v ↦ 3 * u ^ 2 * v + v ^ 3) :=
    ((((hu.mul hu).mul hv).const_mul 3).add ((hv.mul hv).mul hv)).congr
      (by norm_num) (by norm_num) (fun _ _ ↦ by ring)
  have hpV : IsDiskBoundLip 32 48 (fun u v ↦ u ^ 3 + 3 * u * v ^ 2) :=
    hpU.swap.congr le_rfl le_rfl (fun _ _ ↦ by ring)
  have hbr : IsDiskBoundLip 400 9000
      (fun u v ↦ -6 * (u ^ 2 - v ^ 2) + pertKappa μ n * ξ ^ 2 * wRemBracket μ n ξ u v) :=
    ((isDiskBoundLip_diff_sq.const_mul (-6)).add
      (((isDiskBoundLip_wRemBracket hμ hn hξ).const_mul (pertKappa μ n * ξ ^ 2)).mono
        (mul_le_mul_of_nonneg_right hc1 (by norm_num))
        (mul_le_mul_of_nonneg_right hc1 (by norm_num)))).congr
      (by norm_num) (by norm_num) (fun _ _ ↦ rfl)
  have hr2inv : IsDiskBoundLip 2 4 (fun u v ↦ (scaledR2 μ n ξ u v)⁻¹) :=
    ((isDiskBoundLip_scaledR2 hμ hn hξ).inv (c := 1 / 2) (by norm_num)
      (fun huv ↦ scaledR2_ge_half hμ hn huv hξ)).congr (by norm_num) (by norm_num) (fun _ _ ↦ rfl)
  have hr2inv2 := hr2inv.mul hr2inv
  have hr2inv5 : IsDiskBoundLip 32 320 (fun u v ↦ ((scaledR2 μ n ξ u v)⁻¹) ^ 5) :=
    ((hr2inv2.mul hr2inv2).mul hr2inv).congr (by norm_num) (by norm_num) (fun _ _ ↦ by ring)
  have hp4 : IsDiskBoundLip 192 576 (fun u v ↦ 12 * u * v * (u ^ 2 + v ^ 2)) :=
    (((hu.mul hv).mul isDiskBoundLip_sum_sq).const_mul 12).congr
      (by norm_num) (by norm_num) (fun _ _ ↦ by ring)
  have hdu : IsDiskBoundLip 22 20
      (fun u v ↦ 8 * u + 16 * pertKappa μ n * ξ ^ 2 * u * (u ^ 2 + v ^ 2)) :=
    ((hu.const_mul 8).add (((hu.mul isDiskBoundLip_sum_sq).const_mul
      (16 * pertKappa μ n * ξ ^ 2)).mono (mul_le_mul_of_nonneg_right hc16 (by norm_num))
      (mul_le_mul_of_nonneg_right hc16 (by norm_num)))).congr
      (by norm_num) (by norm_num) (fun _ _ ↦ by ring)
  have hdv : IsDiskBoundLip 22 20
      (fun u v ↦ -8 * v + 16 * pertKappa μ n * ξ ^ 2 * v * (u ^ 2 + v ^ 2)) :=
    ((hv.const_mul (-8)).add (((hv.mul isDiskBoundLip_sum_sq).const_mul
      (16 * pertKappa μ n * ξ ^ 2)).mono (mul_le_mul_of_nonneg_right hc16 (by norm_num))
      (mul_le_mul_of_nonneg_right hc16 (by norm_num)))).congr
      (by norm_num) (by norm_num) (fun _ _ ↦ by ring)
  exact ⟨(((hpU.mul hbr).const_mul 8).sub ((hp4.mul hr2inv5).mul hdu)).congr
      (by norm_num) (by norm_num) (fun _ _ ↦ by simp [rtbpTorqueGradU]; ring),
    (((hpV.mul hbr).const_mul 8).sub ((hp4.mul hr2inv5).mul hdv)).congr
      (by norm_num) (by norm_num) (fun _ _ ↦ by simp [rtbpTorqueGradV]; ring)⟩

private lemma disk_segment_le_four {u v hu hv t : ℝ} (h0 : u ^ 2 + v ^ 2 ≤ 4)
    (h1 : (u + hu) ^ 2 + (v + hv) ^ 2 ≤ 4) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (u + t * hu) ^ 2 + (v + t * hv) ^ 2 ≤ 4 := by
  have ht0 := ht.1; have ht1 := ht.2
  have hconv : (u + t * hu) ^ 2 + (v + t * hv) ^ 2 =
      (1 - t) * (u ^ 2 + v ^ 2) + t * ((u + hu) ^ 2 + (v + hv) ^ 2) -
        t * (1 - t) * (hu ^ 2 + hv ^ 2) := by ring
  rw [hconv]
  nlinarith [mul_nonneg (mul_nonneg ht0 (sub_nonneg.mpr ht1))
    (add_nonneg (sq_nonneg hu) (sq_nonneg hv))]

private lemma second_diff_of_grad_lip {W Gu Gv : ℝ → ℝ → ℝ} {ξ B L u₁ v₁ u₂ v₂ hu hv : ℝ}
    (hGu : IsDiskBoundLip B L Gu) (hGv : IsDiskBoundLip B L Gv)
    (hd : ∀ {u v t : ℝ}, (u + t * hu) ^ 2 + (v + t * hv) ^ 2 ≤ 4 →
      HasDerivAt (fun s ↦ W (u + s * hu) (v + s * hv))
        (ξ ^ 6 * (Gu (u + t * hu) (v + t * hv) * hu + Gv (u + t * hu) (v + t * hv) * hv)) t)
    (h10 : u₁ ^ 2 + v₁ ^ 2 ≤ 4) (h11 : (u₁ + hu) ^ 2 + (v₁ + hv) ^ 2 ≤ 4)
    (h20 : u₂ ^ 2 + v₂ ^ 2 ≤ 4) (h21 : (u₂ + hu) ^ 2 + (v₂ + hv) ^ 2 ≤ 4) :
    |(W (u₁ + hu) (v₁ + hv) - W u₁ v₁) - (W (u₂ + hu) (v₂ + hv) - W u₂ v₂)| ≤
      L * |ξ| ^ 6 * (|u₁ - u₂| + |v₁ - v₂|) * (|hu| + |hv|) := by
  let g : ℝ → ℝ := fun t ↦ W (u₁ + t * hu) (v₁ + t * hv) - W (u₂ + t * hu) (v₂ + t * hv)
  let g' : ℝ → ℝ := fun t ↦ ξ ^ 6 *
    ((Gu (u₁ + t * hu) (v₁ + t * hv) - Gu (u₂ + t * hu) (v₂ + t * hv)) * hu +
      (Gv (u₁ + t * hu) (v₁ + t * hv) - Gv (u₂ + t * hu) (v₂ + t * hv)) * hv)
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt g (g' t) (Set.Icc 0 1) t := by
    intro t ht
    have hd1 := hd (disk_segment_le_four h10 h11 ht)
    have hd2 := hd (disk_segment_le_four h20 h21 ht)
    exact (by convert (hd1.sub hd2).hasDerivWithinAt using 1; dsimp [g']; ring)
  have hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖g' t‖ ≤
      L * |ξ| ^ 6 * (|u₁ - u₂| + |v₁ - v₂|) * (|hu| + |hv|) := by
    intro t ht
    have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
    have hc1 := disk_segment_le_four h10 h11 ht_icc
    have hc2 := disk_segment_le_four h20 h21 ht_icc
    have hlu := hGu.lip hc1 hc2; have hlv := hGv.lip hc1 hc2
    rw [show (u₁ + t * hu) - (u₂ + t * hu) = u₁ - u₂ by ring,
      show (v₁ + t * hv) - (v₂ + t * hv) = v₁ - v₂ by ring] at hlu hlv
    rw [Real.norm_eq_abs]; dsimp only [g']; rw [abs_mul, abs_pow]
    have hsum := abs_add_le
      ((Gu (u₁ + t * hu) (v₁ + t * hv) - Gu (u₂ + t * hu) (v₂ + t * hv)) * hu)
      ((Gv (u₁ + t * hu) (v₁ + t * hv) - Gv (u₂ + t * hu) (v₂ + t * hv)) * hv)
    rw [abs_mul, abs_mul] at hsum
    have hcomb : |Gu (u₁ + t * hu) (v₁ + t * hv) - Gu (u₂ + t * hu) (v₂ + t * hv)| * |hu| +
        |Gv (u₁ + t * hu) (v₁ + t * hv) - Gv (u₂ + t * hu) (v₂ + t * hv)| * |hv| ≤
        L * (|u₁ - u₂| + |v₁ - v₂|) * (|hu| + |hv|) :=
      (add_le_add (mul_le_mul_of_nonneg_right hlu (abs_nonneg _))
        (mul_le_mul_of_nonneg_right hlv (abs_nonneg _))).trans_eq (by ring)
    exact (mul_le_mul_of_nonneg_left (hsum.trans hcomb) (by positivity)).trans_eq (by ring)
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment_01' hderiv hbound
  rw [Real.norm_eq_abs, show g 1 - g 0 =
    (W (u₁ + hu) (v₁ + hv) - W u₁ v₁) - (W (u₂ + hu) (v₂ + hv) - W u₂ v₂) by simp only [g]; ring]
    at hmvt
  exact hmvt

/-- Second-difference bound for `hillTorqueW` on the disk `u ^ 2 + v ^ 2 ≤ 4`. -/
theorem abs_hillTorqueW_second_diff_le {ξ u₁ v₁ u₂ v₂ hu hv : ℝ}
    (h10 : u₁ ^ 2 + v₁ ^ 2 ≤ 4) (h11 : (u₁ + hu) ^ 2 + (v₁ + hv) ^ 2 ≤ 4)
    (h20 : u₂ ^ 2 + v₂ ^ 2 ≤ 4) (h21 : (u₂ + hu) ^ 2 + (v₂ + hv) ^ 2 ≤ 4) :
    |(hillTorqueW ξ (u₁ + hu) (v₁ + hv) - hillTorqueW ξ u₁ v₁) -
        (hillTorqueW ξ (u₂ + hu) (v₂ + hv) - hillTorqueW ξ u₂ v₂)| ≤
      80000000 * |ξ| ^ 6 * (|u₁ - u₂| + |v₁ - v₂|) * (|hu| + |hv|) := by
  have hg := isDiskBoundLip_hillTorqueGrad
  have h := second_diff_of_grad_lip (ξ := ξ) hg.1 hg.2
    (fun {u v t} _ ↦ by
      have hu' : HasDerivAt (fun s ↦ u + s * hu) hu t := by
        simpa [one_mul] using ((hasDerivAt_id t).mul_const hu).const_add u
      have hv' : HasDerivAt (fun s ↦ v + s * hv) hv t := by
        simpa [one_mul] using ((hasDerivAt_id t).mul_const hv).const_add v
      exact hasDerivAt_hillTorqueW_comp ξ hu' hv')
    h10 h11 h20 h21
  have hnonneg : 0 ≤ |ξ| ^ 6 * (|u₁ - u₂| + |v₁ - v₂|) * (|hu| + |hv|) := by positivity
  linarith

/-- Second-difference bound for `rtbpTorqueW` on the disk `u ^ 2 + v ^ 2 ≤ 4`, `|ξ| ≤ 1 / 5`. -/
theorem abs_rtbpTorqueW_second_diff_le {μ ξ u₁ v₁ u₂ v₂ hu hv : ℝ} {n : ℕ}
    (hμ : μ ∈ Set.Ioo 0 1) (hn : 1 ≤ n) (hξ : |ξ| ≤ 1 / 5)
    (h10 : u₁ ^ 2 + v₁ ^ 2 ≤ 4) (h11 : (u₁ + hu) ^ 2 + (v₁ + hv) ^ 2 ≤ 4)
    (h20 : u₂ ^ 2 + v₂ ^ 2 ≤ 4) (h21 : (u₂ + hu) ^ 2 + (v₂ + hv) ^ 2 ≤ 4) :
    |(rtbpTorqueW μ n ξ (u₁ + hu) (v₁ + hv) - rtbpTorqueW μ n ξ u₁ v₁) -
        (rtbpTorqueW μ n ξ (u₂ + hu) (v₂ + hv) - rtbpTorqueW μ n ξ u₂ v₂)| ≤
      80000000 * |ξ| ^ 6 * (|u₁ - u₂| + |v₁ - v₂|) * (|hu| + |hv|) := by
  have hg := isDiskBoundLip_rtbpTorqueGrad hμ hn hξ
  exact second_diff_of_grad_lip (ξ := ξ) hg.1 hg.2
    (fun {u v t} huv ↦ by
      have hu' : HasDerivAt (fun s ↦ u + s * hu) hu t := by
        simpa [one_mul] using ((hasDerivAt_id t).mul_const hu).const_add u
      have hv' : HasDerivAt (fun s ↦ v + s * hv) hv t := by
        simpa [one_mul] using ((hasDerivAt_id t).mul_const hv).const_add v
      exact hasDerivAt_rtbpTorqueW_comp hμ hn huv hξ hu' hv')
    h10 h11 h20 h21

end

end Papers.arxiv_2203_02950
