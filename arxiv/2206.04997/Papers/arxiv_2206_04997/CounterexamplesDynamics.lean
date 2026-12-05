module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. D. Anderson, "Dynamics of a Rotated
   Orthogonal Gravitational Wedge Billiard", arXiv:2206.04997 (v1),
   https://arxiv.org/abs/2206.04997, DOI: https://doi.org/10.1142/S0218127423501365. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_04997.PeriodicOrbits
public import Mathlib.NumberTheory.Real.Irrational

/-!
# Source Discrepancy Notes on Periodicity, Density, and Perturbations

Source discrepancy notes for the rotated orthogonal gravitational wedge billiard
(`arXiv:2206.04997` (v1)): formalizing counterexamples on the genuine configuration space `Plane`
and phase space `Plane × Plane` regarding irrational vs. rational `tan θ` versus period ratios,
non-density of positive-energy orbits in the Hill region, and persistence of periodicity under
fixed-energy perturbations away from the fixed point.
-/

public section

open scoped Real InnerProductSpace

namespace Papers.arxiv_2206_04997

section DynamicalDiscrepancy

private lemma periodic_nat_mul {α : Type*} {f : ℝ → α} {P : ℝ}
    (hf : ∀ t : ℝ, f (t + P) = f t) : ∀ (n : ℕ) (t : ℝ), f (t + (n : ℝ) * P) = f t
  | 0, t => by simp
  | n + 1, t => by
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc, hf, periodic_nat_mul hf n t]

private lemma bounceTrajW_periodic_of_commensurate {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2))
    {z₀ : Plane × Plane} (hHx : 0 < Hx θ z₀) (hHy : 0 < Hy θ z₀) (p q : ℕ)
    (hcomm : (q : ℝ) * bouncePeriod (Real.cos θ) (Hx θ z₀) =
      (p : ℝ) * bouncePeriod (Real.sin θ) (Hy θ z₀)) (t : ℝ) :
    bounceTrajW θ z₀ (t + (q : ℝ) * bouncePeriod (Real.cos θ) (Hx θ z₀)) =
      bounceTrajW θ z₀ t := by
  have hc := cos_pos_of_mem_Ioo_pi_div_two hθ
  have hs := sin_pos_of_mem_Ioo_pi_div_two hθ
  have hpx := periodic_nat_mul (bouncePos1D_add_period hc hHx (uTildeCoord θ z₀.2)) q t
  have hux := periodic_nat_mul (bounceVel1D_add_period hc hHx (uTildeCoord θ z₀.2)) q t
  have hpy := periodic_nat_mul (bouncePos1D_add_period hs hHy (wTildeCoord θ z₀.2)) p t
  have huy := periodic_nat_mul (bounceVel1D_add_period hs hHy (wTildeCoord θ z₀.2)) p t
  rw [bounceTrajW_def, bounceTrajW_def, hpx, hux, hcomm, hpy, huy]

/-- Source discrepancy notes: irrational `tan θ` can still yield a strictly periodic orbit. At
`θ = arctan √2` (`tan θ = √2` is irrational) and `z₀ = (0, √2 • erW θ + 2 • eθW θ)`, we have
`Hx = 1`, `Hy = 2`, equal bounce periods `τ_x = τ_y` (`τ_x / τ_y = 1 ≠ tan θ`), and
`bounceTrajW θ z₀` is strictly periodic with period `τ_x`. -/
theorem irrational_tan_periodic_orbit :
    let θ := Real.arctan (Real.sqrt 2)
    let z₀ : Plane × Plane := (0, Real.sqrt 2 • erW θ + (2 : ℝ) • eθW θ)
    let T := bouncePeriod (Real.cos θ) (Hx θ z₀)
    θ ∈ Set.Ioo 0 (Real.pi / 2) ∧ Irrational (Real.tan θ) ∧ z₀.1 ∈ allowedRegion θ ∧
    Hx θ z₀ = 1 ∧ Hy θ z₀ = 2 ∧
    0 < Hx θ z₀ ∧ 0 < Hy θ z₀ ∧
    0 < T ∧ T = bouncePeriod (Real.sin θ) (Hy θ z₀) ∧
    bouncePeriod (Real.cos θ) (Hx θ z₀) /
      bouncePeriod (Real.sin θ) (Hy θ z₀) = 1 ∧
    bouncePeriod (Real.cos θ) (Hx θ z₀) /
      bouncePeriod (Real.sin θ) (Hy θ z₀) ≠ Real.tan θ ∧
    bounceTrajW θ z₀ 0 = z₀ ∧
    ∀ t : ℝ, bounceTrajW θ z₀ (t + T) = bounceTrajW θ z₀ t := by
  intro θ z₀ T
  have hθ : θ ∈ Set.Ioo 0 (Real.pi / 2) :=
    ⟨Real.arctan_pos.2 (Real.sqrt_pos.2 (by norm_num)), Real.arctan_lt_pi_div_two _⟩
  have htan : Real.tan θ = Real.sqrt 2 := Real.tan_arctan _
  have hirr : Irrational (Real.tan θ) := by rw [htan]; exact irrational_sqrt_two
  have hz₀ : z₀.1 ∈ allowedRegion θ := zero_mem_allowedRegion θ
  have hu : uTildeCoord θ z₀.2 = Real.sqrt 2 := uTildeCoord_smul_erW_add_smul_eθW θ _ _
  have hw : wTildeCoord θ z₀.2 = 2 := wTildeCoord_smul_erW_add_smul_eθW θ _ _
  have hx0 : xTildeCoord θ z₀.1 = 0 := by simp [z₀, xTildeCoord_apply]
  have hy0 : yTildeCoord θ z₀.1 = 0 := by simp [z₀, yTildeCoord_apply]
  have hHx : Hx θ z₀ = 1 := by
    rw [Hx_def, hu, hx0, zero_mul, add_zero, Real.sq_sqrt (by norm_num)]; norm_num
  have hHy : Hy θ z₀ = 2 := by rw [Hy_def, hw, hy0, zero_mul, add_zero]; norm_num
  have hc := cos_pos_of_mem_Ioo_pi_div_two hθ
  have hsin_eq : Real.sin θ = Real.sqrt 2 * Real.cos θ := by
    rw [← htan, Real.tan_eq_sin_div_cos, div_mul_cancel₀ _ hc.ne']
  have hT_eq : T = bouncePeriod (Real.sin θ) (Hy θ z₀) := by
    dsimp [T]
    rw [bouncePeriod_def, bouncePeriod_def, hHx, hHy, hsin_eq, mul_one,
      show (2 : ℝ) * 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp [hc.ne', Real.sqrt_ne_zero'.2 (by norm_num : (0 : ℝ) < 2)]
    linarith [h2]
  have hTpos : 0 < T := bouncePeriod_pos hc (by rw [hHx]; norm_num)
  have hratio :
      bouncePeriod (Real.cos θ) (Hx θ z₀) /
        bouncePeriod (Real.sin θ) (Hy θ z₀) = 1 := by
    change T / bouncePeriod (Real.sin θ) (Hy θ z₀) = 1
    rw [← hT_eq, div_self hTpos.ne']
  have hratio_ne :
      bouncePeriod (Real.cos θ) (Hx θ z₀) /
        bouncePeriod (Real.sin θ) (Hy θ z₀) ≠ Real.tan θ := by
    rw [hratio]; exact hirr.ne_one.symm
  have hz_init : bounceTrajW θ z₀ 0 = z₀ :=
    bounceTrajW_zero_of_nonneg_vels hθ hz₀ (by rw [hu]; positivity) (by rw [hw]; norm_num)
  have hcomm : (1 : ℕ) * bouncePeriod (Real.cos θ) (Hx θ z₀) =
      (1 : ℕ) * bouncePeriod (Real.sin θ) (Hy θ z₀) := by simpa using hT_eq
  have hper : ∀ t : ℝ, bounceTrajW θ z₀ (t + T) = bounceTrajW θ z₀ t := fun t => by
    simpa [T] using bounceTrajW_periodic_of_commensurate hθ (by rw [hHx]; norm_num)
      (by rw [hHy]; norm_num) 1 1 hcomm t
  exact ⟨hθ, hirr, hz₀, hHx, hHy, by rw [hHx]; norm_num, by rw [hHy]; norm_num, hTpos, hT_eq,
    hratio, hratio_ne, hz_init, hper⟩

/-- Source discrepancy notes: rational `tan θ` can yield an irrational period ratio and a
non-periodic trajectory. At `θ = arctan (4 / 3)` (`tan θ = 4 / 3`) and
`z₀ = (0, 2 • erW θ + √2 • eθW θ)`, we have `Hx = 2`, `Hy = 1`, `τ_x / τ_y = √2 * (4 / 3)` is
irrational (not `tan θ`), and `bounceTrajW θ z₀` admits no positive period `T > 0`. -/
theorem rational_tan_irrational_period_ratio :
    let θ := Real.arctan (4 / 3)
    let z₀ : Plane × Plane := (0, (2 : ℝ) • erW θ + Real.sqrt 2 • eθW θ)
    θ ∈ Set.Ioo 0 (Real.pi / 2) ∧ Real.tan θ = (4 : ℝ) / 3 ∧ z₀.1 ∈ allowedRegion θ ∧
    Hx θ z₀ = 2 ∧ Hy θ z₀ = 1 ∧
    0 < Hx θ z₀ ∧ 0 < Hy θ z₀ ∧
    bouncePeriod (Real.cos θ) (Hx θ z₀) / bouncePeriod (Real.sin θ) (Hy θ z₀) =
      Real.sqrt 2 * ((4 / 3 : ℚ) : ℝ) ∧
    Irrational (bouncePeriod (Real.cos θ) (Hx θ z₀) / bouncePeriod (Real.sin θ) (Hy θ z₀)) ∧
    bouncePeriod (Real.cos θ) (Hx θ z₀) /
      bouncePeriod (Real.sin θ) (Hy θ z₀) ≠ Real.tan θ ∧
    bounceTrajW θ z₀ 0 = z₀ ∧
    ∀ T : ℝ, 0 < T → ¬ (∀ t : ℝ, bounceTrajW θ z₀ (t + T) = bounceTrajW θ z₀ t) := by
  intro θ z₀
  have hθ : θ ∈ Set.Ioo 0 (Real.pi / 2) :=
    ⟨Real.arctan_pos.2 (by norm_num), Real.arctan_lt_pi_div_two _⟩
  have htan : Real.tan θ = (4 : ℝ) / 3 := Real.tan_arctan _
  have hz₀ : z₀.1 ∈ allowedRegion θ := zero_mem_allowedRegion θ
  have hu : uTildeCoord θ z₀.2 = 2 := uTildeCoord_smul_erW_add_smul_eθW θ _ _
  have hw : wTildeCoord θ z₀.2 = Real.sqrt 2 := wTildeCoord_smul_erW_add_smul_eθW θ _ _
  have hx0 : xTildeCoord θ z₀.1 = 0 := by simp [z₀, xTildeCoord_apply]
  have hy0 : yTildeCoord θ z₀.1 = 0 := by simp [z₀, yTildeCoord_apply]
  have hHx : Hx θ z₀ = 2 := by
    rw [Hx_def, hu, hx0, zero_mul, add_zero]
    norm_num
  have hHy : Hy θ z₀ = 1 := by
    rw [Hy_def, hw, hy0, zero_mul, add_zero, Real.sq_sqrt (by norm_num)]
    norm_num
  have hHx_pos : 0 < Hx θ z₀ := by rw [hHx]; norm_num
  have hHy_pos : 0 < Hy θ z₀ := by rw [hHy]; norm_num
  have hc := cos_pos_of_mem_Ioo_pi_div_two hθ
  have hs := sin_pos_of_mem_Ioo_pi_div_two hθ
  have hratio :
      bouncePeriod (Real.cos θ) (Hx θ z₀) / bouncePeriod (Real.sin θ) (Hy θ z₀) =
        Real.sqrt 2 * ((4 / 3 : ℚ) : ℝ) := by
    rw [bouncePeriod_def, bouncePeriod_def, hHx, hHy,
      show (2 : ℝ) * 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num), mul_one]
    have htan_eq : Real.sin θ / Real.cos θ = (4 : ℝ) / 3 := by
      rw [← Real.tan_eq_sin_div_cos, htan]
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hsin_eq : Real.sin θ = (4 / 3 : ℝ) * Real.cos θ := by
      rw [← htan_eq, div_mul_cancel₀ _ hc.ne']
    rw [hsin_eq]
    push_cast
    field_simp [hc.ne', Real.sqrt_ne_zero'.2 (by norm_num : (0 : ℝ) < 2)]
    linarith [h2]
  have hirr : Irrational (bouncePeriod (Real.cos θ) (Hx θ z₀) /
      bouncePeriod (Real.sin θ) (Hy θ z₀)) := by
    rw [hratio]
    exact irrational_sqrt_two.mul_ratCast (by norm_num)
  have hratio_ne :
      bouncePeriod (Real.cos θ) (Hx θ z₀) /
        bouncePeriod (Real.sin θ) (Hy θ z₀) ≠ Real.tan θ := by
    rw [htan]
    exact hirr.ne_rational 4 3
  have hz_init : bounceTrajW θ z₀ 0 = z₀ :=
    bounceTrajW_zero_of_nonneg_vels hθ hz₀ (by rw [hu]; norm_num) (by rw [hw]; positivity)
  have hnot_per :
      ∀ T : ℝ, 0 < T → ¬ (∀ t : ℝ, bounceTrajW θ z₀ (t + T) = bounceTrajW θ z₀ t) := by
    intro T hT hper
    have hzero0 : (bounceTrajW θ z₀ 0).1 = 0 := bounceTrajW_zero_pos hθ hz₀
    have hzeroT : (bounceTrajW θ z₀ T).1 = 0 := by
      have h := hper 0
      rw [zero_add, hz_init] at h
      exact congrArg Prod.fst h
    have hB0 := (bounceTrajW_mem_wallB_iff hθ hz₀ hHx_pos 0).1
      (by rw [hzero0]; exact zero_mem_wallB θ)
    have hBT := (bounceTrajW_mem_wallB_iff hθ hz₀ hHx_pos T).1
      (by rw [hzeroT]; exact zero_mem_wallB θ)
    have hA0 := (bounceTrajW_mem_wallA_iff hθ hz₀ hHy_pos 0).1
      (by rw [hzero0]; exact zero_mem_wallA θ)
    have hAT := (bounceTrajW_mem_wallA_iff hθ hz₀ hHy_pos T).1
      (by rw [hzeroT]; exact zero_mem_wallA θ)
    rcases hB0 with ⟨kx0, hkx0⟩
    rcases hBT with ⟨kx1, hkx1⟩
    rcases hA0 with ⟨ky0, hky0⟩
    rcases hAT with ⟨ky1, hky1⟩
    have hTx : T = ((kx1 - kx0 : ℤ) : ℝ) * bouncePeriod (Real.cos θ) (Hx θ z₀) := by
      push_cast; linarith
    have hTy : T = ((ky1 - ky0 : ℤ) : ℝ) * bouncePeriod (Real.sin θ) (Hy θ z₀) := by
      push_cast; linarith
    have hkx_ne : kx1 - kx0 ≠ 0 := by
      intro h
      rw [h, Int.cast_zero, zero_mul] at hTx
      linarith
    have hτy_ne : bouncePeriod (Real.sin θ) (Hy θ z₀) ≠ 0 := (bouncePeriod_pos hs hHy_pos).ne'
    have hrat :
        bouncePeriod (Real.cos θ) (Hx θ z₀) / bouncePeriod (Real.sin θ) (Hy θ z₀) =
          ((ky1 - ky0 : ℤ) : ℝ) / ((kx1 - kx0 : ℤ) : ℝ) := by
      have hkx_r : ((kx1 - kx0 : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.2 hkx_ne
      rw [div_eq_div_iff hτy_ne hkx_r]
      linarith
    exact hirr.ne_rational (ky1 - ky0) (kx1 - kx0) hrat
  exact ⟨hθ, htan, hz₀, hHx, hHy, hHx_pos, hHy_pos, hratio, hirr, hratio_ne, hz_init, hnot_per⟩

/-- Source discrepancy notes: whenever `0 < Hy θ z₀` (equivalently `Hx θ z₀ < billiardH z₀`), the
trajectory `bounceTrajW θ z₀` stays bounded away by at least `Hy θ z₀ / cos θ > 0` from the
energy-accessible boundary point
`qTarget = (billiardH z₀ / cos θ) • erW θ ∈ {q ∈ allowedRegion θ | q 1 ≤ billiardH z₀}`, and
therefore is not dense in either `allowedRegion θ` or the sublevel Hill region. -/
theorem bounceTrajW_not_dense_of_Hy_pos {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2))
    {z₀ : Plane × Plane} (hz₀ : z₀.1 ∈ allowedRegion θ) (hHy : 0 < Hy θ z₀) :
    let E := billiardH z₀
    let qTarget : Plane := (E / Real.cos θ) • erW θ
    let r := Hy θ z₀ / Real.cos θ
    qTarget ∈ allowedRegion θ ∧ qTarget 1 = E ∧ qTarget 1 ≤ E ∧ 0 < r ∧
    (∀ t : ℝ, r ≤ dist (bounceTrajW θ z₀ t).1 qTarget) ∧
    qTarget ∉ closure (Set.range fun t => (bounceTrajW θ z₀ t).1) := by
  intro E qTarget r
  have hc := cos_pos_of_mem_Ioo_pi_div_two hθ
  have hEnn : 0 ≤ E := billiardH_nonneg_of_mem_allowedRegion hθ hz₀
  have hqTarget_mem : qTarget ∈ allowedRegion θ := by
    refine Or.inl (wallA_subset_regionQA θ ?_)
    exact (mem_wallA_iff_exists_nonneg_smul hθ qTarget).2
      ⟨E / Real.cos θ, div_nonneg hEnn hc.le, rfl⟩
  have hqTarget_y : qTarget 1 = E := by
    dsimp [qTarget, E]
    simp [div_mul_cancel₀ _ hc.ne']
  have hrpos : 0 < r := div_pos hHy hc
  have hdist : ∀ t : ℝ, r ≤ dist (bounceTrajW θ z₀ t).1 qTarget := by
    intro t
    have hx_bd := (xTildeCoord_bounceTrajW_bounds hθ hz₀ t).2.1
    have hx_target : xTildeCoord θ qTarget = E / Real.cos θ := by
      dsimp [qTarget]
      have h0 : (E / Real.cos θ) • erW θ =
          (E / Real.cos θ) • erW θ + (0 : ℝ) • eθW θ := by
        simp
      rw [h0, xTildeCoord_smul_erW_add_smul_eθW]
    have hE_eq : E = Hx θ z₀ + Hy θ z₀ := billiardH_eq_Hx_add_Hy θ z₀
    have hgap : r ≤ xTildeCoord θ qTarget - xTildeCoord θ (bounceTrajW θ z₀ t).1 := by
      dsimp [r]
      rw [hx_target, hE_eq, add_div]
      linarith
    have hinner : xTildeCoord θ qTarget - xTildeCoord θ (bounceTrajW θ z₀ t).1 =
        ⟪qTarget - (bounceTrajW θ z₀ t).1, erW θ⟫_ℝ := by
      rw [xTildeCoord_def, xTildeCoord_def, inner_sub_left]
    have hcs : |⟪qTarget - (bounceTrajW θ z₀ t).1, erW θ⟫_ℝ| ≤
        ‖qTarget - (bounceTrajW θ z₀ t).1‖ * ‖erW θ‖ := abs_real_inner_le_norm _ _
    rw [norm_erW, mul_one, ← dist_eq_norm, dist_comm] at hcs
    exact hgap.trans (by rw [hinner]; exact le_trans (le_abs_self _) hcs)
  have hnot_cl : qTarget ∉ closure (Set.range fun t => (bounceTrajW θ z₀ t).1) := by
    rw [Metric.mem_closure_iff]
    push Not
    refine ⟨r, hrpos, fun _ ⟨t, ht⟩ => ?_⟩
    rw [← ht, dist_comm]
    exact hdist t
  exact ⟨hqTarget_mem, hqTarget_y, hqTarget_y.le, hrpos, hdist, hnot_cl⟩

/-- Source discrepancy notes: symmetric obstruction when `0 < Hx θ z₀`. The trajectory stays
bounded away by at least `Hx θ z₀ / sin θ > 0` from
`(billiardH z₀ / sin θ) • eθW θ ∈ {q ∈ allowedRegion θ | q 1 ≤ billiardH z₀}`. -/
theorem bounceTrajW_not_dense_of_Hx_pos {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2))
    {z₀ : Plane × Plane} (hz₀ : z₀.1 ∈ allowedRegion θ) (hHx : 0 < Hx θ z₀) :
    let E := billiardH z₀
    let qTarget : Plane := (E / Real.sin θ) • eθW θ
    let r := Hx θ z₀ / Real.sin θ
    qTarget ∈ allowedRegion θ ∧ qTarget 1 = E ∧ qTarget 1 ≤ E ∧ 0 < r ∧
    (∀ t : ℝ, r ≤ dist (bounceTrajW θ z₀ t).1 qTarget) ∧
    qTarget ∉ closure (Set.range fun t => (bounceTrajW θ z₀ t).1) := by
  intro E qTarget r
  have hs := sin_pos_of_mem_Ioo_pi_div_two hθ
  have hEnn : 0 ≤ E := billiardH_nonneg_of_mem_allowedRegion hθ hz₀
  have hqTarget_mem : qTarget ∈ allowedRegion θ :=
    wallB_subset_allowedRegion hθ
      ((mem_wallB_iff_exists_nonneg_smul hθ qTarget).2
        ⟨E / Real.sin θ, div_nonneg hEnn hs.le, rfl⟩)
  have hqTarget_y : qTarget 1 = E := by
    dsimp [qTarget, E]
    simp [div_mul_cancel₀ _ hs.ne']
  have hrpos : 0 < r := div_pos hHx hs
  have hdist : ∀ t : ℝ, r ≤ dist (bounceTrajW θ z₀ t).1 qTarget := by
    intro t
    have hy_bd := (yTildeCoord_bounceTrajW_bounds hθ hz₀ t).2.1
    have hy_target : yTildeCoord θ qTarget = E / Real.sin θ := by
      dsimp [qTarget]
      have h0 : (E / Real.sin θ) • eθW θ =
          (0 : ℝ) • erW θ + (E / Real.sin θ) • eθW θ := by
        simp
      rw [h0, yTildeCoord_smul_erW_add_smul_eθW]
    have hE_eq : E = Hx θ z₀ + Hy θ z₀ := billiardH_eq_Hx_add_Hy θ z₀
    have hgap : r ≤ yTildeCoord θ qTarget - yTildeCoord θ (bounceTrajW θ z₀ t).1 := by
      dsimp [r]
      rw [hy_target, hE_eq, add_div]
      linarith
    have hinner : yTildeCoord θ qTarget - yTildeCoord θ (bounceTrajW θ z₀ t).1 =
        ⟪qTarget - (bounceTrajW θ z₀ t).1, eθW θ⟫_ℝ := by
      rw [yTildeCoord_def, yTildeCoord_def, inner_sub_left]
    have hcs : |⟪qTarget - (bounceTrajW θ z₀ t).1, eθW θ⟫_ℝ| ≤
        ‖qTarget - (bounceTrajW θ z₀ t).1‖ * ‖eθW θ‖ := abs_real_inner_le_norm _ _
    rw [norm_eθW, mul_one, ← dist_eq_norm, dist_comm] at hcs
    exact hgap.trans (by rw [hinner]; exact le_trans (le_abs_self _) hcs)
  have hnot_cl : qTarget ∉ closure (Set.range fun t => (bounceTrajW θ z₀ t).1) := by
    rw [Metric.mem_closure_iff]
    push Not
    refine ⟨r, hrpos, fun _ ⟨t, ht⟩ => ?_⟩
    rw [← ht, dist_comm]
    exact hdist t
  exact ⟨hqTarget_mem, hqTarget_y, hqTarget_y.le, hrpos, hdist, hnot_cl⟩

/-- Source discrepancy notes: no positive-energy trajectory `bounceTrajW θ z₀` is dense in the
energetically accessible configuration region `{q ∈ allowedRegion θ | q 1 ≤ billiardH z₀}` (and
hence none is dense in `allowedRegion θ`). -/
theorem bounceTrajW_not_dense_in_hill_region {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2))
    {z₀ : Plane × Plane} (hz₀ : z₀.1 ∈ allowedRegion θ) (hE : 0 < billiardH z₀) :
    ∃ qTarget ∈ allowedRegion θ, qTarget 1 ≤ billiardH z₀ ∧
      ∃ r > 0, (∀ t : ℝ, r ≤ dist (bounceTrajW θ z₀ t).1 qTarget) ∧
        qTarget ∉ closure (Set.range fun t => (bounceTrajW θ z₀ t).1) := by
  have hE_eq : billiardH z₀ = Hx θ z₀ + Hy θ z₀ := billiardH_eq_Hx_add_Hy θ z₀
  rcases lt_or_ge 0 (Hy θ z₀) with hHy | hHy_le
  · have res := bounceTrajW_not_dense_of_Hy_pos hθ hz₀ hHy
    exact ⟨_, res.1, res.2.2.1, _, res.2.2.2.1, res.2.2.2.2.1, res.2.2.2.2.2⟩
  · have hHx : 0 < Hx θ z₀ := by linarith
    have res := bounceTrajW_not_dense_of_Hx_pos hθ hz₀ hHx
    exact ⟨_, res.1, res.2.2.1, _, res.2.2.2.1, res.2.2.2.2.1, res.2.2.2.2.2⟩

/-- Source discrepancy notes: explicit irrational-period-ratio witness failing density in
`{q ∈ allowedRegion θ | q 1 ≤ 3}`. The non-periodic trajectory of
`rational_tan_irrational_period_ratio` at `θ = arctan (4 / 3)` never enters the ball of radius
`5 / 3` centered at `(3 / cos θ) • erW θ`. -/
theorem irrational_ratio_orbit_not_dense_in_hill_region :
    let θ := Real.arctan (4 / 3)
    let z₀ : Plane × Plane := (0, (2 : ℝ) • erW θ + Real.sqrt 2 • eθW θ)
    let qTarget : Plane := (3 / Real.cos θ) • erW θ
    billiardH z₀ = 3 ∧
    Irrational
      (bouncePeriod (Real.cos θ) (Hx θ z₀) / bouncePeriod (Real.sin θ) (Hy θ z₀)) ∧
    qTarget ∈ allowedRegion θ ∧ qTarget 1 = 3 ∧
    (∀ t : ℝ, (5 / 3 : ℝ) ≤ dist (bounceTrajW θ z₀ t).1 qTarget) ∧
    qTarget ∉ closure (Set.range fun t => (bounceTrajW θ z₀ t).1) := by
  intro θ z₀ qTarget
  have hrat := rational_tan_irrational_period_ratio
  have hθ : θ ∈ Set.Ioo 0 (Real.pi / 2) := hrat.1
  have hz₀ : z₀.1 ∈ allowedRegion θ := hrat.2.2.1
  have hHx : Hx θ z₀ = 2 := hrat.2.2.2.1
  have hHy : Hy θ z₀ = 1 := hrat.2.2.2.2.1
  have hE : billiardH z₀ = 3 := by
    rw [billiardH_eq_Hx_add_Hy θ z₀, hHx, hHy]
    norm_num
  have hnd := bounceTrajW_not_dense_of_Hy_pos hθ hz₀ hrat.2.2.2.2.2.2.1
  have hcos : Real.cos θ = 3 / 5 := by
    rw [show θ = Real.arctan (4 / 3) from rfl, Real.cos_arctan,
      show (1 : ℝ) + (4 / 3) ^ 2 = (5 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hr_eq : Hy θ z₀ / Real.cos θ = 5 / 3 := by
    rw [hHy, hcos]
    norm_num
  rcases hnd with ⟨h1, h2, _, _, h5, h6⟩
  have hq_eq : (billiardH z₀ / Real.cos θ) • erW θ = qTarget := by
    dsimp [qTarget]
    rw [hE]
  refine ⟨hE, hrat.2.2.2.2.2.2.2.2.1, ?_, ?_, ?_, ?_⟩
  · simpa only [hq_eq] using h1
  · simpa only [hq_eq, hE] using h2
  · intro t
    simpa only [hq_eq, hr_eq] using h5 t
  · simpa only [hq_eq] using h6

/-- Exact rational form of `(fpFB E (arctan (p / q))).1 = √E * (q - p) / (q + p)` for positive
natural numbers `p, q`. -/
lemma fpFB_arctan_rat (E : ℝ) {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    (fpFB E (Real.arctan ((p : ℝ) / q))).1 =
      Real.sqrt E * (((q : ℝ) - p) / (q + p)) := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.2 hq
  have _ := hp
  rw [fpFB_def]
  dsimp
  rw [Real.tan_arctan]
  have hden1 : 1 + (p : ℝ) / q ≠ 0 := by positivity
  have hden2 : (q : ℝ) + p ≠ 0 := by positivity
  congr 1
  field_simp [hq_pos.ne', hden1, hden2]

/-- Source discrepancy notes: fixed-energy perturbations `(u* + ε, √E)` on `wallA θ*` remain
strictly periodic. For every `E > 0`, `θ* = arctan (p / q)` with `p, q > 0`, and every perturbation
`ε` keeping `|u* + ε| ≤ √E` (which holds on a nontrivial open interval around `0`), the wall-`A`
initial state `zEps = (rEps • erW θ*, (u* + ε) • erW θ* + √E • eθW θ*)` has `Hx = Hy = E / 2`,
preserves the period ratio `p / q`, and is strictly periodic of period
`q * bouncePeriod (cos θ*) (E / 2)`. -/
theorem perturbation_at_fixed_energy_periodic {E : ℝ} (hE : 0 < E) {p q : ℕ}
    (hp : 0 < p) (hq : 0 < q) {ε : ℝ}
    (hε : |(fpFB E (Real.arctan ((p : ℝ) / q))).1 + ε| ≤ Real.sqrt E) :
    let θ := Real.arctan ((p : ℝ) / q)
    let uEps := (fpFB E θ).1 + ε
    let rEps := (E - uEps ^ 2) / (2 * Real.cos θ)
    let qEps : Plane := rEps • erW θ
    let pEps : Plane := uEps • erW θ + Real.sqrt E • eθW θ
    let zEps : Plane × Plane := (qEps, pEps)
    let T := (q : ℝ) * bouncePeriod (Real.cos θ) (E / 2)
    θ ∈ Set.Ioo 0 (Real.pi / 2) ∧ 0 ≤ rEps ∧ zEps.1 ∈ wallA θ ∧ zEps.1 ∈ allowedRegion θ ∧
    billiardH zEps = E ∧ Hx θ zEps = E / 2 ∧ Hy θ zEps = E / 2 ∧
    bouncePeriod (Real.cos θ) (Hx θ zEps) /
      bouncePeriod (Real.sin θ) (Hy θ zEps) = (p : ℝ) / q ∧
    0 < T ∧ (bounceTrajW θ zEps 0).1 = zEps.1 ∧
    (-Real.sqrt E < uEps → bounceTrajW θ zEps 0 = zEps) ∧
    ∀ t : ℝ, bounceTrajW θ zEps (t + T) = bounceTrajW θ zEps t := by
  intro θ uEps rEps qEps pEps zEps T
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.2 hp
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.2 hq
  have hθ : θ ∈ Set.Ioo 0 (Real.pi / 2) :=
    ⟨Real.arctan_pos.2 (div_pos hp_pos hq_pos), Real.arctan_lt_pi_div_two _⟩
  have hc := cos_pos_of_mem_Ioo_pi_div_two hθ
  have hs := sin_pos_of_mem_Ioo_pi_div_two hθ
  have hsq_le : uEps ^ 2 ≤ E := by
    have h1 : uEps ^ 2 ≤ (Real.sqrt E) ^ 2 :=
      sq_le_sq.2 (by simpa [abs_of_nonneg (Real.sqrt_nonneg _)] using hε)
    rwa [Real.sq_sqrt hE.le] at h1
  have hr_nonneg : 0 ≤ rEps := div_nonneg (sub_nonneg.2 hsq_le) (by linarith)
  have hq_wallA : zEps.1 ∈ wallA θ :=
    (mem_wallA_iff_exists_nonneg_smul hθ _).2 ⟨rEps, hr_nonneg, rfl⟩
  have hq_allowed : zEps.1 ∈ allowedRegion θ :=
    Or.inl (wallA_subset_regionQA θ hq_wallA)
  have hx0 : xTildeCoord θ zEps.1 = rEps := by
    dsimp [zEps, qEps]
    have h0 : rEps • erW θ = rEps • erW θ + (0 : ℝ) • eθW θ := by simp
    rw [h0, xTildeCoord_smul_erW_add_smul_eθW]
  have hy0 : yTildeCoord θ zEps.1 = 0 := by
    dsimp [zEps, qEps]
    have h0 : rEps • erW θ = rEps • erW θ + (0 : ℝ) • eθW θ := by simp
    rw [h0, yTildeCoord_smul_erW_add_smul_eθW]
  have hu0 : uTildeCoord θ zEps.2 = uEps := uTildeCoord_smul_erW_add_smul_eθW θ _ _
  have hw0 : wTildeCoord θ zEps.2 = Real.sqrt E := wTildeCoord_smul_erW_add_smul_eθW θ _ _
  have hHx : Hx θ zEps = E / 2 := by
    rw [Hx_def, hu0, hx0]
    dsimp [rEps]
    field_simp [hc.ne']
    ring
  have hHy : Hy θ zEps = E / 2 := by
    rw [Hy_def, hw0, hy0, zero_mul, add_zero, Real.sq_sqrt hE.le]
  have hH : billiardH zEps = E := by
    rw [billiardH_eq_Hx_add_Hy θ zEps, hHx, hHy]
    ring
  have htan : Real.tan θ = (p : ℝ) / q := Real.tan_arctan _
  have hratio :
      bouncePeriod (Real.cos θ) (Hx θ zEps) / bouncePeriod (Real.sin θ) (Hy θ zEps) =
        (p : ℝ) / q := by
    rw [hHx, hHy, bouncePeriod_def, bouncePeriod_def]
    have hsqrtE : Real.sqrt (2 * (E / 2)) ≠ 0 :=
      (Real.sqrt_pos.2 (by linarith)).ne'
    have hsin_div_cos : Real.sin θ / Real.cos θ = (p : ℝ) / q := by
      rw [← Real.tan_eq_sin_div_cos, htan]
    rw [div_div_div_comm, div_self (mul_ne_zero two_ne_zero hsqrtE), one_div_div, hsin_div_cos]
  have hτx_pos : 0 < bouncePeriod (Real.cos θ) (E / 2) :=
    bouncePeriod_pos hc (by linarith)
  have hτy_pos : 0 < bouncePeriod (Real.sin θ) (E / 2) :=
    bouncePeriod_pos hs (by linarith)
  have hTpos : 0 < T := mul_pos hq_pos hτx_pos
  have hcomm :
      (q : ℝ) * bouncePeriod (Real.cos θ) (Hx θ zEps) =
        (p : ℝ) * bouncePeriod (Real.sin θ) (Hy θ zEps) := by
    have h1 := hratio
    rw [div_eq_iff (by rw [hHy]; exact hτy_pos.ne')] at h1
    field_simp [hq_pos.ne'] at h1
    linarith
  have hz_pos : (bounceTrajW θ zEps 0).1 = zEps.1 := bounceTrajW_zero_pos hθ hq_allowed
  have hz_init : -Real.sqrt E < uEps → bounceTrajW θ zEps 0 = zEps := by
    intro hu_gt
    have hu_val : bounceVel1D (Real.cos θ) (Hx θ zEps) (uTildeCoord θ zEps.2) 0 =
        uTildeCoord θ zEps.2 := by
      refine bounceVel1D_zero_of_ne_neg_vmax hc (by rw [hHx]; linarith)
        (hx0.symm ▸ hr_nonneg) (by rw [Hx_def, mul_comm (xTildeCoord θ zEps.1)]) ?_
      rw [vmax_def, hHx, show 2 * (E / 2) = E by ring, hu0]
      exact hu_gt.ne'
    have hw_val : bounceVel1D (Real.sin θ) (Hy θ zEps) (wTildeCoord θ zEps.2) 0 =
        wTildeCoord θ zEps.2 :=
      bounceVel1D_zero_of_nonneg (z₀ := 0) hs le_rfl (by rw [hw0]; positivity)
        (by rw [Hy_def, hy0, zero_mul, mul_zero])
    refine Prod.ext hz_pos ?_
    rw [bounceTrajW_def, hu_val, hw_val, ← plane_eq_uTilde_wTilde]
  have hper : ∀ t : ℝ, bounceTrajW θ zEps (t + T) = bounceTrajW θ zEps t := by
    intro t
    have hper0 := bounceTrajW_periodic_of_commensurate hθ (by rw [hHx]; linarith)
      (by rw [hHy]; linarith) p q hcomm t
    simpa [T, hHx] using hper0
  exact ⟨hθ, hr_nonneg, hq_wallA, hq_allowed, hH, hHx, hHy, hratio, hTpos, hz_pos, hz_init, hper⟩

/-- Source discrepancy notes: explicit numerical witness for `perturbation_at_fixed_energy_periodic`
at `p = 1`, `q = 2`, `E = 9`, `u* = 1`, and perturbation `ε = 1 / 2`. The perturbed trajectory
starts on `wallA θ*` with energy `9`, `Hx = Hy = 9 / 2`, and stays strictly periodic of period
`2 * bouncePeriod (cos θ*) (9 / 2)`. -/
theorem perturbation_at_fixed_energy_witness :
    let θ := Real.arctan (1 / 2)
    let uStar := (fpFB 9 θ).1
    let ε := (1 / 2 : ℝ)
    let rEps := (9 - (uStar + ε) ^ 2) / (2 * Real.cos θ)
    let zEps : Plane × Plane := (rEps • erW θ, (uStar + ε) • erW θ + (3 : ℝ) • eθW θ)
    let T := (2 : ℝ) * bouncePeriod (Real.cos θ) (9 / 2)
    uStar = 1 ∧ |uStar + ε| ≤ Real.sqrt 9 ∧
    zEps.1 ∈ wallA θ ∧ billiardH zEps = 9 ∧ Hx θ zEps = 9 / 2 ∧ Hy θ zEps = 9 / 2 ∧
    0 < T ∧ bounceTrajW θ zEps 0 = zEps ∧
    ∀ t : ℝ, bounceTrajW θ zEps (t + T) = bounceTrajW θ zEps t := by
  intro θ uStar ε rEps zEps T
  have hsqrt9 : Real.sqrt 9 = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have huStar : uStar = 1 := by
    dsimp [uStar, θ]
    have h := fpFB_arctan_rat 9 (p := 1) (q := 2) (by norm_num) (by norm_num)
    push_cast at h
    rw [h, hsqrt9]
    norm_num
  have hε : |uStar + ε| ≤ Real.sqrt 9 := by
    rw [huStar, hsqrt9]
    norm_num [ε]
  have h12 : (((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) = 1 / 2 := by norm_num
  have hgen := perturbation_at_fixed_energy_periodic (E := 9) (by norm_num) (p := 1) (q := 2)
    (by norm_num) (by norm_num) (ε := ε) (by simpa [h12, θ, uStar] using hε)
  rcases hgen with ⟨_, _, hwallA, _, hH, hHx, hHy, _, hTpos, _, hinit_imp, hper⟩
  rw [h12, hsqrt9] at hwallA hH hHx hHy hinit_imp hper
  rw [h12, Nat.cast_ofNat] at hTpos
  rw [Nat.cast_ofNat] at hper
  have hlt : -Real.sqrt 9 < uStar + ε := by
    rw [huStar, hsqrt9]
    norm_num [ε]
  have hinit := hinit_imp (by simpa [hsqrt9, θ, uStar] using hlt)
  exact ⟨huStar, hε, hwallA, hH, hHx, hHy, hTpos, hinit, hper⟩

end DynamicalDiscrepancy

end Papers.arxiv_2206_04997
