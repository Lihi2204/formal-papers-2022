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
public import PaperLib.Dynamics.Torus.KroneckerContinuous
public import Mathlib.NumberTheory.Real.Irrational

import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Phase-Space Symmetry and Dense Orbits in the Invariant Rectangle

Formalization of parameter-space rotational symmetry, invariant-rectangle confinement, continuous
Kronecker density on the 2-torus, and periodic vs. dense perturbation results from
`arXiv:2206.04997` (v1), Sections 3.2 and 4 (`symTheta`, `symMap`, `symMap_fpFB_thetaCrit`,
`invariantRect`, `circleProfile`, `torusToWedge`, `dense_orbit_in_invariantRect`,
`closure_range_bounceTrajW_pos_eq_invariantRect`, `critOrbit_u_perturb_fixedE_periodic`,
`critOrbit_u_perturb_fixedE_not_dense`, `exists_dense_perturb_fixedE`,
`exists_dense_u_perturb_fixedPos`).

## Source discrepancy notes

- Abstract / Section 3.2 describe irrational-ratio orbits as dense in $\mathcal{Q}$. By
  conservation of $H_{\tilde{x}}$ and $H_{\tilde{y}}$, every trajectory remains in
  `invariantRect θ (Hx θ z₀) (Hy θ z₀)` (`bounceTrajW_mem_invariantRect`), a strict compact
  sub-rectangle of `allowedRegion θ` and the total-energy sublevel
  (`invariantRect_ssubset_allowedRegion`, `invariantRect_ssubset_energySublevel`), where
  Kronecker density holds (`dense_orbit_in_invariantRect`).
- Sections 3.2 and 4 state that perturbing $\bar{u}^* + \varepsilon$ from eq (17) yields dense
  orbits. Holding $E$ and $\bar{w}_0 = \sqrt{E}$ fixed on $\partial\mathcal{Q}_A$ (adjusting
  $\tilde{x}_0$) preserves $H_{\tilde{x}} = H_{\tilde{y}} = E / 2$, leaving the orbit periodic and
  non-dense (`critOrbit_u_perturb_fixedE_periodic`, `critOrbit_u_perturb_fixedE_not_dense`).
  Perturbations varying $H_{\tilde{x}} / H_{\tilde{y}}$ (`exists_dense_perturb_fixedE`,
  `exists_dense_u_perturb_fixedPos`) yield arbitrarily close dense orbits.
-/

@[expose] public section

open scoped Real InnerProductSpace Topology

namespace Papers.arxiv_2206_04997

section PhaseSymmetry

/-- Reflection of the wedge angle across $\pi / 4$: `symTheta θ = π / 2 - θ`. -/
noncomputable def symTheta (θ : ℝ) : ℝ := Real.pi / 2 - θ

/-- Rotational symmetry in $(\theta, \bar{u})$ parameter space centered at $(\pi / 4, 0)$. -/
noncomputable def symMap (θ u : ℝ) : ℝ × ℝ := (Real.pi / 2 - θ, -u)

/-- Definitional unfolding of `symTheta`. -/
lemma symTheta_def (θ : ℝ) : symTheta θ = Real.pi / 2 - θ := rfl

/-- Definitional unfolding of `symMap`. -/
lemma symMap_def (θ u : ℝ) : symMap θ u = (Real.pi / 2 - θ, -u) := rfl

/-- First coordinate of `symMap θ u`. -/
@[simp, grind =] lemma symMap_fst (θ u : ℝ) : (symMap θ u).1 = Real.pi / 2 - θ := rfl

/-- Second coordinate of `symMap θ u`. -/
@[simp, grind =] lemma symMap_snd (θ u : ℝ) : (symMap θ u).2 = -u := rfl

/-- `symTheta` is an involution. -/
@[simp] lemma symTheta_involutive (θ : ℝ) : symTheta (symTheta θ) = θ := by
  rw [symTheta_def, symTheta_def]; ring

/-- `symMap` is an involution. -/
lemma symMap_involutive (θ u : ℝ) : symMap (symMap θ u).1 (symMap θ u).2 = (θ, u) := by
  ext <;> simp [symMap_def]

/-- Fixed point of `symMap` is uniquely `(π / 4, 0)`. -/
lemma symMap_fixed_iff (θ u : ℝ) : symMap θ u = (θ, u) ↔ θ = Real.pi / 4 ∧ u = 0 := by
  rw [symMap_def, Prod.mk.injEq]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- `symTheta` preserves `(0, π / 2)`. -/
lemma symTheta_mem_Ioo_iff (θ : ℝ) :
    symTheta θ ∈ Set.Ioo 0 (Real.pi / 2) ↔ θ ∈ Set.Ioo 0 (Real.pi / 2) := by
  rw [symTheta_def, Set.mem_Ioo, Set.mem_Ioo]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- `symTheta` maps `(π / 4, π / 2)` bijectively onto `(0, π / 4)`. -/
lemma symTheta_Ioo_pi_div_four_iff (θ : ℝ) :
    θ ∈ Set.Ioo (Real.pi / 4) (Real.pi / 2) ↔ symTheta θ ∈ Set.Ioo 0 (Real.pi / 4) := by
  rw [symTheta_def, Set.mem_Ioo, Set.mem_Ioo]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Critical-angle duality under `(p, q) ↔ (q, p)`: `symTheta (thetaCrit p q) = thetaCrit q p`. -/
theorem symTheta_thetaCrit {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    symTheta (thetaCrit p q) = thetaCrit q p := by
  have hpos : 0 < (p : ℝ) / q := div_pos (Nat.cast_pos.2 hp) (Nat.cast_pos.2 hq)
  rw [symTheta_def, thetaCrit_def, thetaCrit_def,
    show (q : ℝ) / p = ((p : ℝ) / q)⁻¹ by rw [inv_div], Real.arctan_inv_of_pos hpos]

/-- Antisymmetry of `(fpFB E θ).1` under `θ ↦ π / 2 - θ`. -/
theorem fpFB_fst_symTheta (E : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    (fpFB E (symTheta θ)).1 = -(fpFB E θ).1 := by
  have htan := tan_pos_of_mem_Ioo_pi_div_two hθ
  rw [symTheta_def, fpFB_def, fpFB_def, Real.tan_pi_div_two_sub]; dsimp only
  have h1 : 1 + Real.tan θ ≠ 0 := by linarith
  have h2 : Real.tan θ + 1 ≠ 0 := by linarith
  field_simp [htan.ne', h1, h2]; ring

/-- Compatibility of `symMap` with `fpFB` on critical angles. -/
theorem symMap_fpFB_thetaCrit (E : ℝ) {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    symMap (thetaCrit p q) (fpFB E (thetaCrit p q)).1 =
      (thetaCrit q p, (fpFB E (thetaCrit q p)).1) := by
  have hθ := thetaCrit_mem_Ioo hp hq
  rw [symMap_def, ← symTheta_def (thetaCrit p q), symTheta_thetaCrit hp hq,
    ← symTheta_thetaCrit hp hq, fpFB_fst_symTheta E hθ]

end PhaseSymmetry

section DenseOrbits

/-- Invariant configuration-space rectangle determined by decoupled energies `(Ex, Ey)`. -/
noncomputable def invariantRect (θ Ex Ey : ℝ) : Set Plane :=
  {q | xTildeCoord θ q ∈ Set.Icc 0 (Ex / Real.cos θ) ∧
    yTildeCoord θ q ∈ Set.Icc 0 (Ey / Real.sin θ)}

/-- Definitional unfolding of `invariantRect`. -/
lemma invariantRect_def (θ Ex Ey : ℝ) :
    invariantRect θ Ex Ey =
      {q | xTildeCoord θ q ∈ Set.Icc 0 (Ex / Real.cos θ) ∧
        yTildeCoord θ q ∈ Set.Icc 0 (Ey / Real.sin θ)} := rfl

/-- Membership characterization for `invariantRect`. -/
@[simp, grind =] lemma mem_invariantRect_iff (θ Ex Ey : ℝ) (q : Plane) :
    q ∈ invariantRect θ Ex Ey ↔
      xTildeCoord θ q ∈ Set.Icc 0 (Ex / Real.cos θ) ∧
        yTildeCoord θ q ∈ Set.Icc 0 (Ey / Real.sin θ) := Iff.rfl

/-- `invariantRect θ Ex Ey` is closed in `Plane`. -/
lemma isClosed_invariantRect (θ Ex Ey : ℝ) : IsClosed (invariantRect θ Ex Ey) :=
  (isClosed_Icc.preimage ((show xTildeCoord θ = fun q => ⟪q, erW θ⟫_ℝ from
    funext (xTildeCoord_def θ)) ▸ continuous_id.inner continuous_const)).inter
    (isClosed_Icc.preimage ((show yTildeCoord θ = fun q => ⟪q, eθW θ⟫_ℝ from
      funext (yTildeCoord_def θ)) ▸ continuous_id.inner continuous_const))

/-- `invariantRect θ Ex Ey` is contained in `allowedRegion θ` for `θ ∈ (0, π / 2)`. -/
lemma invariantRect_subset_allowedRegion {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2))
    (Ex Ey : ℝ) : invariantRect θ Ex Ey ⊆ allowedRegion θ := by
  rintro q ⟨⟨hx0, _⟩, ⟨hy0, _⟩⟩; exact (mem_allowedRegion_iff_xTilde_yTilde hθ q).2 ⟨hx0, hy0⟩

/-- Every bouncing trajectory remains inside `invariantRect θ (Hx θ z₀) (Hy θ z₀)` for all time.
-/
theorem bounceTrajW_mem_invariantRect {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2))
    {z₀ : Plane × Plane} (hz₀ : z₀.1 ∈ allowedRegion θ) (t : ℝ) :
    (bounceTrajW θ z₀ t).1 ∈ invariantRect θ (Hx θ z₀) (Hy θ z₀) :=
  ⟨⟨(xTildeCoord_bounceTrajW_bounds hθ hz₀ t).1, (xTildeCoord_bounceTrajW_bounds hθ hz₀ t).2.1⟩,
   ⟨(yTildeCoord_bounceTrajW_bounds hθ hz₀ t).1, (yTildeCoord_bounceTrajW_bounds hθ hz₀ t).2.1⟩⟩

/-- `invariantRect θ Ex Ey` is a strict subset of `allowedRegion θ`. -/
theorem invariantRect_ssubset_allowedRegion {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2))
    (Ex Ey : ℝ) : invariantRect θ Ex Ey ⊂ allowedRegion θ := by
  refine ⟨invariantRect_subset_allowedRegion hθ Ex Ey, fun hsub => ?_⟩
  let r := max (Ex / Real.cos θ) 0 + 1
  have hx : xTildeCoord θ (r • erW θ) = r := by simpa using xTildeCoord_smul_erW_add_smul_eθW θ r 0
  have hy : yTildeCoord θ (r • erW θ) = 0 := by simpa using yTildeCoord_smul_erW_add_smul_eθW θ r 0
  have hr_mem : r • erW θ ∈ allowedRegion θ :=
    (mem_allowedRegion_iff_xTilde_yTilde hθ _).2 ⟨by rw [hx]; positivity, by rw [hy]⟩
  have hrect := (hsub hr_mem).1.2; rw [hx] at hrect; linarith [le_max_left (Ex / Real.cos θ) 0]

/-- When `0 < Ex` and `0 < Ey`, `invariantRect θ Ex Ey` is even a strict subset of the
total-energy sublevel `{q ∈ allowedRegion θ | q 1 ≤ Ex + Ey}`. -/
theorem invariantRect_ssubset_energySublevel {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2))
    {Ex Ey : ℝ} (hEx : 0 < Ex) (hEy : 0 < Ey) :
    invariantRect θ Ex Ey ⊂ {q ∈ allowedRegion θ | q 1 ≤ Ex + Ey} := by
  have hc := cos_pos_of_mem_Ioo_pi_div_two hθ; have hs := sin_pos_of_mem_Ioo_pi_div_two hθ
  constructor
  · rintro q ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
    refine ⟨(mem_allowedRegion_iff_xTilde_yTilde hθ q).2 ⟨hx0, hy0⟩, ?_⟩
    rw [plane_coord_one_eq_wedgeCoords θ q, ← xTildeCoord_def, ← yTildeCoord_def]
    linarith [(le_div_iff₀ hc).1 hx1, (le_div_iff₀ hs).1 hy1]
  · intro hsub
    let q : Plane := ((Ex + Ey / 2) / Real.cos θ) • erW θ
    have hx : xTildeCoord θ q = (Ex + Ey / 2) / Real.cos θ := by
      simpa [q] using xTildeCoord_smul_erW_add_smul_eθW θ ((Ex + Ey / 2) / Real.cos θ) 0
    have hy : yTildeCoord θ q = 0 := by
      simpa [q] using yTildeCoord_smul_erW_add_smul_eθW θ ((Ex + Ey / 2) / Real.cos θ) 0
    have hq_sub : q ∈ {q ∈ allowedRegion θ | q 1 ≤ Ex + Ey} := by
      refine ⟨(mem_allowedRegion_iff_xTilde_yTilde hθ q).2 ⟨by rw [hx]; positivity, hy.ge⟩, ?_⟩
      rw [plane_coord_one_eq_wedgeCoords θ q, ← xTildeCoord_def, ← yTildeCoord_def, hx, hy,
        zero_mul, add_zero, div_mul_cancel₀ _ hc.ne']; linarith
    have hrect := (hsub hq_sub).1.2; rw [hx, div_le_div_iff_of_pos_right hc] at hrect; linarith

/-- Parabolic profile `1 - (1 - 2 * ‖x‖)²` on `UnitAddCircle`, mapping onto `[0, 1]`. -/
noncomputable def circleProfile (x : UnitAddCircle) : ℝ := 1 - (1 - 2 * ‖x‖) ^ 2

/-- Definitional unfolding of `circleProfile`. -/
lemma circleProfile_def (x : UnitAddCircle) : circleProfile x = 1 - (1 - 2 * ‖x‖) ^ 2 := rfl

/-- `circleProfile` is continuous on `UnitAddCircle`. -/
lemma continuous_circleProfile : Continuous circleProfile :=
  continuous_const.sub ((continuous_const.sub (continuous_const.mul continuous_norm)).pow 2)

/-- `circleProfile` takes values in `[0, 1]`. -/
lemma circleProfile_mem_Icc (x : UnitAddCircle) : circleProfile x ∈ Set.Icc (0 : ℝ) 1 := by
  have hle : ‖x‖ ≤ 1 / 2 := by
    simpa using AddCircle.norm_le_half_period (1 : ℝ) one_ne_zero (x := x)
  have h0 : 0 ≤ ‖x‖ := norm_nonneg x
  rw [circleProfile_def, Set.mem_Icc]; constructor <;> nlinarith [sq_nonneg (1 - 2 * ‖x‖)]

/-- `circleProfile` maps `UnitAddCircle` surjectively onto `[0, 1]`. -/
lemma surjective_circleProfile_Icc {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ∃ x : UnitAddCircle, circleProfile x = s := by
  have hs0 : 0 ≤ 1 - s := sub_nonneg.2 hs.2
  have hsq1 : Real.sqrt (1 - s) ≤ 1 := by
    simpa using Real.sqrt_le_sqrt (by linarith [hs.1] : 1 - s ≤ 1 ^ 2)
  let r : ℝ := (1 - Real.sqrt (1 - s)) / 2
  have hr0 : 0 ≤ r := by dsimp [r]; linarith
  have hr_half : |r| ≤ |(1 : ℝ)| / 2 := by
    rw [abs_of_nonneg hr0, abs_one]; dsimp [r]; linarith [Real.sqrt_nonneg (1 - s)]
  refine ⟨(r : UnitAddCircle), ?_⟩
  rw [circleProfile_def, (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).2 hr_half,
    abs_of_nonneg hr0, show 1 - 2 * r = Real.sqrt (1 - s) by dsimp [r]; ring, Real.sq_sqrt hs0]
  ring

/-- `bouncePos1D` factored through `circleProfile` on `UnitAddCircle`. -/
lemma bouncePos1D_eq_circleProfile (g E v₀ t : ℝ) :
    bouncePos1D g E v₀ t =
      (E / g) * circleProfile
        (((t + bouncePhase0 g E v₀) / bouncePeriod g E : ℝ) : UnitAddCircle) := by
  rw [bouncePos1D_eq_unitAddCircle_norm, circleProfile_def]

/-- Continuous projection from the 2-torus `UnitAddTorus (Fin 2)` into `Plane`, matching the
decoupled 2D bouncing position coordinates inside `invariantRect θ Ex Ey`. -/
noncomputable def torusToWedge (θ Ex Ey : ℝ) (z : UnitAddTorus (Fin 2)) : Plane :=
  ((Ex / Real.cos θ) * circleProfile (z 0)) • erW θ +
    ((Ey / Real.sin θ) * circleProfile (z 1)) • eθW θ

/-- Definitional unfolding of `torusToWedge`. -/
lemma torusToWedge_def (θ Ex Ey : ℝ) (z : UnitAddTorus (Fin 2)) :
    torusToWedge θ Ex Ey z =
      ((Ex / Real.cos θ) * circleProfile (z 0)) • erW θ +
        ((Ey / Real.sin θ) * circleProfile (z 1)) • eθW θ := rfl

/-- `torusToWedge θ Ex Ey` is continuous on `UnitAddTorus (Fin 2)`. -/
lemma continuous_torusToWedge (θ Ex Ey : ℝ) : Continuous (torusToWedge θ Ex Ey) := by
  have h0 : Continuous (fun z : UnitAddTorus (Fin 2) => z 0) := continuous_apply 0
  have h1 : Continuous (fun z : UnitAddTorus (Fin 2) => z 1) := continuous_apply 1
  exact ((continuous_const.mul (continuous_circleProfile.comp h0)).smul continuous_const).add
    ((continuous_const.mul (continuous_circleProfile.comp h1)).smul continuous_const)

/-- Every point in the image of `torusToWedge θ Ex Ey` lies in `invariantRect θ Ex Ey`. -/
lemma torusToWedge_mem_invariantRect {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2))
    {Ex Ey : ℝ} (hEx : 0 ≤ Ex) (hEy : 0 ≤ Ey) (z : UnitAddTorus (Fin 2)) :
    torusToWedge θ Ex Ey z ∈ invariantRect θ Ex Ey := by
  have hx_bound : 0 ≤ Ex / Real.cos θ := div_nonneg hEx (cos_pos_of_mem_Ioo_pi_div_two hθ).le
  have hy_bound : 0 ≤ Ey / Real.sin θ := div_nonneg hEy (sin_pos_of_mem_Ioo_pi_div_two hθ).le
  have hx_prof := circleProfile_mem_Icc (z 0); have hy_prof := circleProfile_mem_Icc (z 1)
  rw [mem_invariantRect_iff, torusToWedge_def, xTildeCoord_smul_erW_add_smul_eθW,
    yTildeCoord_smul_erW_add_smul_eθW]
  exact ⟨⟨mul_nonneg hx_bound hx_prof.1, mul_le_of_le_one_right hx_bound hx_prof.2⟩,
    ⟨mul_nonneg hy_bound hy_prof.1, mul_le_of_le_one_right hy_bound hy_prof.2⟩⟩

/-- Exact surjectivity: `Set.range (torusToWedge θ Ex Ey) = invariantRect θ Ex Ey` when
`θ ∈ (0, π / 2)` and `0 ≤ Ex, 0 ≤ Ey`. -/
theorem range_torusToWedge {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2))
    {Ex Ey : ℝ} (hEx : 0 ≤ Ex) (hEy : 0 ≤ Ey) :
    Set.range (torusToWedge θ Ex Ey) = invariantRect θ Ex Ey := by
  have hc := cos_pos_of_mem_Ioo_pi_div_two hθ; have hs := sin_pos_of_mem_Ioo_pi_div_two hθ
  ext q
  refine ⟨fun ⟨z, hz⟩ => hz ▸ torusToWedge_mem_invariantRect hθ hEx hEy z,
    fun ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩ => ?_⟩
  obtain ⟨z0, hz0⟩ : ∃ z0 : UnitAddCircle, (Ex / Real.cos θ) * circleProfile z0 =
    xTildeCoord θ q := by
    rcases eq_or_lt_of_le hEx with rfl | hEx_pos
    · exact ⟨0, by rw [zero_div, zero_mul]; rw [zero_div] at hx1; exact (le_antisymm hx1 hx0).symm⟩
    · have hbx := div_pos hEx_pos hc
      obtain ⟨z0, hz0⟩ :=
        surjective_circleProfile_Icc ⟨div_nonneg hx0 hbx.le, (div_le_one hbx).2 hx1⟩
      exact ⟨z0, by rw [hz0, mul_div_cancel₀ _ hbx.ne']⟩
  obtain ⟨z1, hz1⟩ : ∃ z1 : UnitAddCircle, (Ey / Real.sin θ) * circleProfile z1 =
    yTildeCoord θ q := by
    rcases eq_or_lt_of_le hEy with rfl | hEy_pos
    · exact ⟨0, by rw [zero_div, zero_mul]; rw [zero_div] at hy1; exact (le_antisymm hy1 hy0).symm⟩
    · have hby := div_pos hEy_pos hs
      obtain ⟨z1, hz1⟩ :=
        surjective_circleProfile_Icc ⟨div_nonneg hy0 hby.le, (div_le_one hby).2 hy1⟩
      exact ⟨z1, by rw [hz1, mul_div_cancel₀ _ hby.ne']⟩
  refine ⟨![z0, z1], ?_⟩
  rw [torusToWedge_def, show (![z0, z1] : UnitAddTorus (Fin 2)) 0 = z0 from rfl,
    show (![z0, z1] : UnitAddTorus (Fin 2)) 1 = z1 from rfl, hz0, hz1]
  exact (plane_eq_xTilde_yTilde θ q).symm

/-- Along the linear torus flow `(αx + t / τx, αy + t / τy) mod ℤ²`, `torusToWedge` recovers
the spatial trajectory `(bounceTrajW θ z₀ t).1`. -/
lemma torusToWedge_phase_eq_bounceTrajW (θ : ℝ) (z₀ : Plane × Plane) (t : ℝ) :
    let τx := bouncePeriod (Real.cos θ) (Hx θ z₀)
    let τy := bouncePeriod (Real.sin θ) (Hy θ z₀)
    let αx := bouncePhase0 (Real.cos θ) (Hx θ z₀) (uTildeCoord θ z₀.2) / τx
    let αy := bouncePhase0 (Real.sin θ) (Hy θ z₀) (wTildeCoord θ z₀.2) / τy
    torusToWedge θ (Hx θ z₀) (Hy θ z₀)
        (UnitAddTorus.torusMk ![αx + t / τx, αy + t / τy]) =
      (bounceTrajW θ z₀ t).1 := by
  intro τx τy αx αy
  have h0 : (![αx + t / τx, αy + t / τy] : Fin 2 → ℝ) 0 =
      (t + bouncePhase0 (Real.cos θ) (Hx θ z₀) (uTildeCoord θ z₀.2)) / τx := by
    simp [αx, add_div, add_comm]
  have h1 : (![αx + t / τx, αy + t / τy] : Fin 2 → ℝ) 1 =
      (t + bouncePhase0 (Real.sin θ) (Hy θ z₀) (wTildeCoord θ z₀.2)) / τy := by
    simp [αy, add_div, add_comm]
  rw [torusToWedge_def, UnitAddTorus.torusMk_apply, UnitAddTorus.torusMk_apply, h0, h1,
    ← bouncePos1D_eq_circleProfile, ← bouncePos1D_eq_circleProfile, bounceTrajW_def]

private lemma denseRange_phase_torusMk {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2))
    {z₀ : Plane × Plane} (hHx : 0 < Hx θ z₀) (hHy : 0 < Hy θ z₀)
    (hirr : Irrational (Real.sqrt (Hx θ z₀ / Hy θ z₀) * Real.tan θ)) :
    let τx := bouncePeriod (Real.cos θ) (Hx θ z₀)
    let τy := bouncePeriod (Real.sin θ) (Hy θ z₀)
    let αx := bouncePhase0 (Real.cos θ) (Hx θ z₀) (uTildeCoord θ z₀.2) / τx
    let αy := bouncePhase0 (Real.sin θ) (Hy θ z₀) (wTildeCoord θ z₀.2) / τy
    DenseRange (fun t : Set.Ioi (0 : ℝ) =>
      UnitAddTorus.torusMk ![αx + (t : ℝ) / τx, αy + (t : ℝ) / τy]) := by
  intro τx τy αx αy
  have hτx := bouncePeriod_pos (cos_pos_of_mem_Ioo_pi_div_two hθ) hHx
  have hτy := bouncePeriod_pos (sin_pos_of_mem_Ioo_pi_div_two hθ) hHy
  have hs_li : LinearIndependent ℚ ![1 / τx, 1 / τy] := by
    rw [LinearIndependent.pair_iff' (one_div_ne_zero hτx.ne')]
    intro a ha
    have haR : (a : ℝ) * (1 / τx) = 1 / τy := by simpa [Rat.smul_def] using ha
    have hrat : τx / τy = (a : ℝ) := by
      dsimp [τx, τy] at haR ⊢
      have hτx' : bouncePeriod (Real.cos θ) (Hx θ z₀) ≠ 0 := hτx.ne'
      have hτy' : bouncePeriod (Real.sin θ) (Hy θ z₀) ≠ 0 := hτy.ne'
      field_simp [hτx', hτy'] at haR ⊢; linarith
    rw [bouncePeriod_cos_div_sin_traj hθ hHx hHy] at hrat; exact hirr.ne_rat a hrat
  have hdense0 := UnitAddTorus.denseRange_pos_smul_torusMk hs_li
  have hcont : Continuous (fun z : UnitAddTorus (Fin 2) => UnitAddTorus.torusMk ![αx, αy] + z) :=
    (Homeomorph.addLeft (UnitAddTorus.torusMk ![αx, αy])).continuous
  have hshift := ((add_left_surjective (UnitAddTorus.torusMk ![αx, αy])).denseRange).comp
    hdense0 hcont
  refine hshift.mono ?_; rintro y ⟨t, rfl⟩; refine ⟨t, ?_⟩
  simp only [Function.comp_apply, ← UnitAddTorus.torusMk_add]
  congr 1; ext i; fin_cases i <;> simp [div_eq_mul_inv]

/-- **Continuous Kronecker density on the invariant rectangle**:
whenever $\theta \in (0, \pi / 2)$, $H_{\tilde{x}}(z_0) > 0$, $H_{\tilde{y}}(z_0) > 0$, and
$\sqrt{H_{\tilde{x}} / H_{\tilde{y}}}\tan\theta \notin \mathbb{Q}$, the forward bouncing
trajectory $(q(t))_{t > 0}$ is dense in `invariantRect θ (Hx θ z₀) (Hy θ z₀)`. -/
theorem dense_orbit_in_invariantRect {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2))
    {z₀ : Plane × Plane} (hHx : 0 < Hx θ z₀) (hHy : 0 < Hy θ z₀)
    (hirr : Irrational (Real.sqrt (Hx θ z₀ / Hy θ z₀) * Real.tan θ))
    {q : Plane} (hq : q ∈ invariantRect θ (Hx θ z₀) (Hy θ z₀)) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ dist (bounceTrajW θ z₀ t).1 q < ε := by
  obtain ⟨z, hz⟩ := (range_torusToWedge hθ hHx.le hHy.le).symm.subset hq
  have hopen : IsOpen ((torusToWedge θ (Hx θ z₀) (Hy θ z₀)) ⁻¹' Metric.ball q ε) :=
    Metric.isOpen_ball.preimage (continuous_torusToWedge θ _ _)
  obtain ⟨⟨t, ht_pos⟩, ht_mem⟩ :=
    (denseRange_phase_torusMk hθ hHx hHy hirr).exists_mem_open hopen ⟨z, by simp [hz, hε]⟩
  refine ⟨t, ht_pos, ?_⟩
  change dist (torusToWedge θ (Hx θ z₀) (Hy θ z₀) (UnitAddTorus.torusMk _)) q < ε at ht_mem
  rwa [torusToWedge_phase_eq_bounceTrajW] at ht_mem

/-- Closure form of `dense_orbit_in_invariantRect`: the closure of `{q | ∃ t > 0,
(bounceTrajW θ z₀ t).1 = q}` equals `invariantRect θ (Hx θ z₀) (Hy θ z₀)`. -/
theorem closure_range_bounceTrajW_pos_eq_invariantRect {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) {z₀ : Plane × Plane} (hz₀ : z₀.1 ∈ allowedRegion θ)
    (hHx : 0 < Hx θ z₀) (hHy : 0 < Hy θ z₀)
    (hirr : Irrational (Real.sqrt (Hx θ z₀ / Hy θ z₀) * Real.tan θ)) :
    closure {q : Plane | ∃ t : ℝ, 0 < t ∧ (bounceTrajW θ z₀ t).1 = q} =
      invariantRect θ (Hx θ z₀) (Hy θ z₀) := by
  apply Set.Subset.antisymm
  · rw [(isClosed_invariantRect θ (Hx θ z₀) (Hy θ z₀)).closure_subset_iff]
    rintro q ⟨t, _, rfl⟩; exact bounceTrajW_mem_invariantRect hθ hz₀ t
  · intro q hq; rw [Metric.mem_closure_iff]; intro ε hε
    obtain ⟨t, ht_pos, hdist⟩ := dense_orbit_in_invariantRect hθ hHx hHy hirr hq hε
    exact ⟨(bounceTrajW θ z₀ t).1, ⟨t, ht_pos, rfl⟩, by rwa [dist_comm]⟩

/-- Equal-energy density corollary: when `Hx θ z₀ = Hy θ z₀ > 0` and `Irrational (Real.tan θ)`,
the forward orbit is dense in `invariantRect θ (Hx θ z₀) (Hy θ z₀)`. -/
theorem dense_orbit_in_invariantRect_of_irrational_tan {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) {z₀ : Plane × Plane}
    (hHx : 0 < Hx θ z₀) (heq : Hx θ z₀ = Hy θ z₀) (hirr : Irrational (Real.tan θ))
    {q : Plane} (hq : q ∈ invariantRect θ (Hx θ z₀) (Hy θ z₀)) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ dist (bounceTrajW θ z₀ t).1 q < ε :=
  dense_orbit_in_invariantRect hθ hHx (heq ▸ hHx)
    (by rwa [← heq, div_self hHx.ne', Real.sqrt_one, one_mul]) hq hε

/-- Irrational period ratio precludes any positive period `P` of `bounceTrajW θ z₀`. -/
theorem not_periodic_of_irrational_period_ratio {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2))
    {z₀ : Plane × Plane} (hHx : 0 < Hx θ z₀) (hHy : 0 < Hy θ z₀)
    (hirr : Irrational (Real.sqrt (Hx θ z₀ / Hy θ z₀) * Real.tan θ)) {P : ℝ} (hP : 0 < P) :
    ¬ ∀ t : ℝ, bounceTrajW θ z₀ (t + P) = bounceTrajW θ z₀ t := by
  intro hper
  obtain ⟨⟨k, hk⟩, ⟨m, hm⟩⟩ := (bounceTrajW_periodic_iff hθ hHx hHy P).1 hper
  have hτy := bouncePeriod_pos (sin_pos_of_mem_Ioo_pi_div_two hθ) hHy
  have hk_ne : k ≠ 0 := by rintro rfl; simp at hk; linarith
  have hratio : bouncePeriod (Real.cos θ) (Hx θ z₀) / bouncePeriod (Real.sin θ) (Hy θ z₀) =
      ((m / k : ℚ) : ℝ) := by
    push_cast; have hkR : (k : ℝ) ≠ 0 := Int.cast_ne_zero.2 hk_ne
    field_simp [hkR, hτy.ne']; linarith
  rw [bouncePeriod_cos_div_sin_traj hθ hHx hHy] at hratio; exact hirr.ne_rat (m / k) hratio

/-- Non-vacuity witness for `dense_orbit_in_invariantRect` at $\theta = \arctan(\sqrt{2})$. -/
theorem exists_dense_orbit_witness :
    let θ := Real.arctan (Real.sqrt 2)
    let z₀ : Plane × Plane := ((1 / Real.cos θ) • erW θ, Real.sqrt 2 • eθW θ)
    θ ∈ Set.Ioo 0 (Real.pi / 2) ∧ z₀.1 ∈ allowedRegion θ ∧
    Hx θ z₀ = 1 ∧ Hy θ z₀ = 1 ∧ Irrational (Real.sqrt (Hx θ z₀ / Hy θ z₀) * Real.tan θ) ∧
    closure {q : Plane | ∃ t : ℝ, 0 < t ∧ (bounceTrajW θ z₀ t).1 = q} = invariantRect θ 1 1 := by
  intro θ z₀
  have hθ : θ ∈ Set.Ioo 0 (Real.pi / 2) :=
    ⟨Real.arctan_pos.2 (Real.sqrt_pos.2 two_pos), Real.arctan_lt_pi_div_two _⟩
  have hc := cos_pos_of_mem_Ioo_pi_div_two hθ
  have hx : xTildeCoord θ z₀.1 = 1 / Real.cos θ := by
    simpa [z₀] using xTildeCoord_smul_erW_add_smul_eθW θ (1 / Real.cos θ) 0
  have hy : yTildeCoord θ z₀.1 = 0 := by
    simpa [z₀] using yTildeCoord_smul_erW_add_smul_eθW θ (1 / Real.cos θ) 0
  have hz₀ : z₀.1 ∈ allowedRegion θ :=
    (mem_allowedRegion_iff_xTilde_yTilde hθ _).2 ⟨by rw [hx]; positivity, hy.ge⟩
  have hHx : Hx θ z₀ = 1 := by
    rw [Hx_def, show uTildeCoord θ z₀.2 = 0 by
      simpa [z₀] using uTildeCoord_smul_erW_add_smul_eθW θ 0 (Real.sqrt 2),
      hx, sq, zero_mul, zero_div, zero_add, div_mul_cancel₀ _ hc.ne']
  have hHy : Hy θ z₀ = 1 := by
    rw [Hy_def, show wTildeCoord θ z₀.2 = Real.sqrt 2 by
      simpa [z₀] using wTildeCoord_smul_erW_add_smul_eθW θ 0 (Real.sqrt 2),
      hy, zero_mul, add_zero, Real.sq_sqrt (by norm_num)]; norm_num
  have hirr : Irrational (Real.sqrt (Hx θ z₀ / Hy θ z₀) * Real.tan θ) := by
    rw [hHx, hHy, div_one, Real.sqrt_one, one_mul,
      show Real.tan θ = Real.sqrt 2 from Real.tan_arctan _]; exact irrational_sqrt_two
  have hclos := closure_range_bounceTrajW_pos_eq_invariantRect hθ hz₀ (hHx ▸ one_pos)
    (hHy ▸ one_pos) hirr
  rw [hHx, hHy] at hclos; exact ⟨hθ, hz₀, hHx, hHy, hirr, hclos⟩

/-- Fixed-energy $\bar{u}^* + \varepsilon$ perturbation at fixed $\bar{w}^* = \sqrt{E}$ on
$\partial\mathcal{Q}_A$: adjusting $\tilde{x}_0$ preserves $H_{\tilde{x}} = H_{\tilde{y}} = E / 2$,
so the perturbed orbit remains periodic of period `critPeriod E p q`. -/
theorem critOrbit_u_perturb_fixedE_periodic {E : ℝ} (hE : 0 < E) {p q : ℕ} (hp : 0 < p)
    (hq : 0 < q) {ε : ℝ}
    (hε : (uTildeCoord (thetaCrit p q) (critOrbitVel E p q) + ε) ^ 2 ≤ E) :
    let θ := thetaCrit p q
    let uPert := uTildeCoord θ (critOrbitVel E p q) + ε
    let rPert := (E - uPert ^ 2) / (2 * Real.cos θ)
    let zPert : Plane × Plane := (rPert • erW θ, uPert • erW θ + Real.sqrt E • eθW θ)
    zPert.1 ∈ wallA θ ∧ Hx θ zPert = E / 2 ∧ Hy θ zPert = E / 2 ∧ billiardH zPert = E ∧
    (∀ t : ℝ, bounceTrajW θ zPert (t + critPeriod E p q) = bounceTrajW θ zPert t) := by
  intro θ uPert rPert zPert
  have hθ := thetaCrit_mem_Ioo hp hq; have hc : 0 < Real.cos θ := cos_pos_of_mem_Ioo_pi_div_two hθ
  have hwall : zPert.1 ∈ wallA θ := (mem_wallA_iff_exists_nonneg_smul hθ _).2
    ⟨rPert, div_nonneg (sub_nonneg.2 hε) (by positivity), rfl⟩
  have hx : xTildeCoord θ zPert.1 = rPert := by
    simpa [zPert] using xTildeCoord_smul_erW_add_smul_eθW θ rPert 0
  have hy : yTildeCoord θ zPert.1 = 0 := by
    simpa [zPert] using yTildeCoord_smul_erW_add_smul_eθW θ rPert 0
  have hHx : Hx θ zPert = E / 2 := by
    rw [Hx_def, uTildeCoord_smul_erW_add_smul_eθW θ uPert _, hx]; dsimp [rPert]
    field_simp [hc.ne']; ring
  have hHy : Hy θ zPert = E / 2 := by
    rw [Hy_def, wTildeCoord_smul_erW_add_smul_eθW θ _ _, hy, Real.sq_sqrt hE.le, zero_mul, add_zero]
  have hH : billiardH zPert = E := by rw [billiardH_eq_Hx_add_Hy θ, hHx, hHy]; ring
  exact ⟨hwall, hHx, hHy, hH, fun t => bounceTrajW_add_period hθ (hHx ▸ half_pos hE)
    (hHy ▸ half_pos hE) ⟨(q : ℤ), by rw [hHx, critPeriod_def]; simp⟩
    ⟨(p : ℤ), by rw [hHy, critPeriod_eq_mul_sin E hp hq]; simp⟩ t⟩

/-- Non-density of the fixed-energy $\bar{u}^* + \varepsilon$ perturbation with $\bar{w}^* =
\sqrt{E}$: its trajectory misses an open ball centered at a point of `invariantRect θ* (E / 2)
(E / 2)`. -/
theorem critOrbit_u_perturb_fixedE_not_dense {E : ℝ} (hE : 0 < E) {p q : ℕ} (hp : 0 < p)
    (hq : 0 < q) {ε : ℝ}
    (hε : (uTildeCoord (thetaCrit p q) (critOrbitVel E p q) + ε) ^ 2 ≤ E) :
    let θ := thetaCrit p q
    let uPert := uTildeCoord θ (critOrbitVel E p q) + ε
    let rPert := (E - uPert ^ 2) / (2 * Real.cos θ)
    let zPert : Plane × Plane := (rPert • erW θ, uPert • erW θ + Real.sqrt E • eθW θ)
    ∃ qMiss ∈ invariantRect θ (E / 2) (E / 2), ∃ δ > 0,
      ∀ t : ℝ, δ ≤ dist (bounceTrajW θ zPert t).1 qMiss := by
  intro θ uPert rPert zPert
  have hθ := thetaCrit_mem_Ioo hp hq
  have hc := cos_pos_of_mem_Ioo_pi_div_two hθ; have hs := sin_pos_of_mem_Ioo_pi_div_two hθ
  obtain ⟨hwall, hHx, hHy, _, _⟩ := critOrbit_u_perturb_fixedE_periodic hE hp hq hε
  have hreg : zPert.1 ∈ allowedRegion θ := Or.inl (wallA_subset_regionQA θ hwall)
  let T := critPeriod E p q; have hTpos := critPeriod_pos hE hp hq
  let τy := bouncePeriod (Real.sin θ) (E / 2)
  have hT_eq : T = (p : ℝ) * τy := critPeriod_eq_mul_sin E hp hq
  let S : Set Plane := Set.range (fun t : ℝ => (bounceTrajW θ zPert t).1)
  have hS_closed : IsClosed S := by
    have hS_eq : S = (fun t : ℝ => (bounceTrajW θ zPert t).1) '' Set.Icc 0 T := by
      apply Set.Subset.antisymm
      · rintro _ ⟨t, rfl⟩
        let m : ℤ := ⌊t / T⌋; let t' : ℝ := t - (m : ℝ) * T
        have hm1 : (m : ℝ) * T ≤ t := (le_div_iff₀ hTpos).1 (Int.floor_le (t / T))
        have hm2 : t < ((m : ℝ) + 1) * T := (div_lt_iff₀ hTpos).1 (Int.lt_floor_add_one (t / T))
        refine ⟨t', ⟨by dsimp [t']; linarith, by dsimp [t']; linarith⟩, congrArg Prod.fst ?_⟩
        have hshift := bounceTrajW_add_period hθ (hHx ▸ half_pos hE) (hHy ▸ half_pos hE)
          (T := (m : ℝ) * T)
          ⟨m * (q : ℤ), by rw [hHx, show T = _ from critPeriod_def E p q]; push_cast; ring⟩
          ⟨m * (p : ℤ), by rw [hHy, hT_eq]; push_cast; ring⟩ t'
        rw [show t' + (m : ℝ) * T = t by dsimp [t']; ring] at hshift; exact hshift.symm
      · exact Set.image_subset_range _ _
    rw [hS_eq]; exact (isCompact_Icc.image (continuous_bounceTrajW_pos θ zPert)).isClosed
  let wallHits : Finset Plane :=
    Finset.univ.image (fun j : Fin p => (bounceTrajW θ zPert ((j : ℕ) * τy)).1)
  have hφy : bouncePhase0 (Real.sin θ) (Hy θ zPert) (wTildeCoord θ zPert.2) = 0 := by
    rw [hHy, wTildeCoord_smul_erW_add_smul_eθW θ _ _, bouncePhase0_def,
      show 2 * (E / 2) = E by ring, sub_self, zero_div]
  have hsub_fin : S ∩ wallA θ ⊆ (wallHits : Set Plane) := by
    rintro _ ⟨⟨t, rfl⟩, htA⟩
    obtain ⟨m, hm⟩ := (bounceTrajW_mem_wallA_iff hθ hreg (hHy ▸ half_pos hE) t).1 htA
    rw [hφy, hHy, add_zero] at hm
    let rNat : ℕ := (m % (p : ℤ)).toNat; have hpZ : (0 : ℤ) < p := by exact_mod_cast hp
    have hr_lt : rNat < p := by have := Int.emod_lt_of_pos m hpZ; omega
    have hdivR : (rNat : ℝ) + ((m / (p : ℤ) : ℤ) : ℝ) * (p : ℝ) = (m : ℝ) := by
      exact_mod_cast (by rw [Int.toNat_of_nonneg (Int.emod_nonneg m hpZ.ne')]
                         linarith [Int.mul_ediv_add_emod m (p : ℤ)] :
        (rNat : ℤ) + (m / (p : ℤ)) * (p : ℤ) = m)
    have heq_hit : bounceTrajW θ zPert t = bounceTrajW θ zPert (((rNat : ℕ) : ℝ) * τy) := by
      rw [hm, show (m : ℝ) * τy = ((rNat : ℕ) : ℝ) * τy + ((m / (p : ℤ) : ℤ) : ℝ) * T by
        rw [hT_eq, ← hdivR]; ring]
      exact bounceTrajW_add_period hθ (hHx ▸ half_pos hE) (hHy ▸ half_pos hE)
        (T := ((m / (p : ℤ) : ℤ) : ℝ) * T)
        ⟨(m / (p : ℤ)) * (q : ℤ), by
          rw [hHx, show T = _ from critPeriod_def E p q]; push_cast; ring⟩
        ⟨(m / (p : ℤ)) * (p : ℤ), by rw [hHy, hT_eq]; push_cast; ring⟩ _
    dsimp only; rw [heq_hit]
    simp only [wallHits, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range]
    exact ⟨⟨rNat, hr_lt⟩, rfl⟩
  let f : ℕ → Plane := fun k => (((E / 2) / Real.cos θ) / ((k : ℝ) + 1)) • erW θ
  have hf_inj : Function.Injective f := fun i j hij => by
    have hxi : xTildeCoord θ (f i) = ((E / 2) / Real.cos θ) / ((i : ℝ) + 1) := by
      simpa [f] using xTildeCoord_smul_erW_add_smul_eθW θ _ 0
    have hxj : xTildeCoord θ (f j) = ((E / 2) / Real.cos θ) / ((j : ℝ) + 1) := by
      simpa [f] using xTildeCoord_smul_erW_add_smul_eθW θ _ 0
    have hEq : xTildeCoord θ (f i) = xTildeCoord θ (f j) := congrArg (xTildeCoord θ) hij
    rw [hxi, hxj] at hEq
    have hinv : ((i : ℝ) + 1)⁻¹ = ((j : ℝ) + 1)⁻¹ :=
      mul_left_cancel₀ (div_pos (half_pos hE) hc).ne' (by simpa only [div_eq_mul_inv] using hEq)
    exact_mod_cast add_right_cancel (inv_injective hinv)
  have hnot_sub : ¬ Set.range f ⊆ (wallHits : Set Plane) := fun h =>
    (Set.infinite_range_of_injective hf_inj) ((wallHits.finite_toSet).subset h)
  obtain ⟨_, ⟨k, rfl⟩, hq_not_hits⟩ := Set.not_subset.1 hnot_sub
  have hx : xTildeCoord θ (f k) = ((E / 2) / Real.cos θ) / ((k : ℝ) + 1) := by
    simpa [f] using xTildeCoord_smul_erW_add_smul_eθW θ _ 0
  have hy : yTildeCoord θ (f k) = 0 := by simpa [f] using yTildeCoord_smul_erW_add_smul_eθW θ _ 0
  have hq_rect : f k ∈ invariantRect θ (E / 2) (E / 2) := by
    rw [mem_invariantRect_iff, hx, hy]
    exact ⟨⟨by positivity, div_le_self (div_pos (half_pos hE) hc).le
      (by linarith [show (0 : ℝ) ≤ k from k.cast_nonneg])⟩, ⟨le_rfl, (div_pos (half_pos hE) hs).le⟩⟩
  have hq_wallA : f k ∈ wallA θ :=
    (mem_wallA_iff_xTilde_yTilde hθ _).2 ⟨by rw [hx]; positivity, hy⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (isOpen_compl_iff.2 hS_closed) (f k)
    fun hS => hq_not_hits (hsub_fin ⟨hS, hq_wallA⟩)
  refine ⟨f k, hq_rect, δ, hδ, fun t => ?_⟩
  by_contra hlt; push Not at hlt; exact hball hlt ⟨t, rfl⟩

private lemma irrational_sqrt_succ_div_mul_tan_thetaCrit {p q n : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hn : 1 ≤ n) {r : ℝ} (hr : r = ((n + 1 : ℕ) : ℝ) / n) :
    Irrational (Real.sqrt r * Real.tan (thetaCrit p q)) := by
  have hnot_sq : ¬ IsSquare (n * (n + 1)) := by
    rintro ⟨k, hk⟩
    rcases le_or_gt k n with hkn | hnk <;> have := Nat.mul_le_mul ‹_› ‹_› <;> nlinarith
  have hrat_ne : ((p : ℚ) / ((q : ℚ) * n)) ≠ 0 := div_ne_zero (Nat.cast_ne_zero.2 hp.ne')
    (mul_ne_zero (Nat.cast_ne_zero.2 hq.ne') (Nat.cast_ne_zero.2 (by omega)))
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hsqrt_eq : Real.sqrt (((n + 1 : ℕ) : ℝ) / n) =
      Real.sqrt ((n * (n + 1) : ℕ) : ℝ) / n := by
    rw [Real.sqrt_div (by positivity),
      show ((n * (n + 1) : ℕ) : ℝ) = (n : ℝ) * ((n + 1 : ℕ) : ℝ) by push_cast; ring,
      Real.sqrt_mul hnR.le]; field_simp [hnR.ne']; rw [Real.sq_sqrt hnR.le]
  rw [hr, hsqrt_eq, tan_thetaCrit,
    show Real.sqrt ((n * (n + 1) : ℕ) : ℝ) / n * ((p : ℝ) / q) =
      (((p : ℚ) / ((q : ℚ) * n) : ℚ) : ℝ) * Real.sqrt ((n * (n + 1) : ℕ) : ℝ) by
      push_cast; ring]
  exact (irrational_sqrt_natCast_iff.2 hnot_sq).ratCast_mul hrat_ne

/-- Arbitrarily close dense perturbations at fixed energy `E` on `wallA (thetaCrit p q)`:
modifying $\tilde{w}_0$ and $\tilde{x}_0$ slightly so $H_{\tilde{x}} / H_{\tilde{y}} = (n + 1) / n$
produces a dense orbit in its invariant rectangle within any tolerance `δ > 0`. -/
theorem exists_dense_perturb_fixedE {E : ℝ} (hE : 0 < E) {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    {δ : ℝ} (hδ : 0 < δ) :
    let θ := thetaCrit p q
    ∃ z' : Plane × Plane,
      z'.1 ∈ wallA θ ∧ billiardH z' = E ∧ 0 < Hx θ z' ∧ 0 < Hy θ z' ∧
      ‖z'.1 - critOrbitPos E p q‖ < δ ∧ ‖z'.2 - critOrbitVel E p q‖ < δ ∧
      closure {x : Plane | ∃ t : ℝ, 0 < t ∧ (bounceTrajW θ z' t).1 = x} =
        invariantRect θ (Hx θ z') (Hy θ z') := by
  intro θ
  have hθ := thetaCrit_mem_Ioo hp hq; have hc : 0 < Real.cos θ := cos_pos_of_mem_Ioo_pi_div_two hθ
  have hC : 0 < max (E / (2 * Real.cos θ)) (Real.sqrt E) := lt_max_of_lt_right (Real.sqrt_pos.2 hE)
  obtain ⟨n, hn⟩ := exists_nat_gt (max (E / (2 * Real.cos θ)) (Real.sqrt E) / δ)
  have hn1 : 1 ≤ n := by exact_mod_cast (by exact_mod_cast lt_trans (div_pos hC hδ) hn : 0 < n)
  have h2n1 : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
  have hC_lt : max (E / (2 * Real.cos θ)) (Real.sqrt E) / (2 * (n : ℝ) + 1) < δ :=
    (div_lt_iff₀ h2n1).2 (by linarith [(div_lt_iff₀ hδ).1 (lt_trans hn (by linarith :
      (n : ℝ) < 2 * (n : ℝ) + 1))])
  let Hy' := E * ((n : ℝ) / (2 * (n : ℝ) + 1)); let Hx' := E - Hy'
  have hHx'_eq : Hx' = E * (((n + 1 : ℕ) : ℝ) / (2 * (n : ℝ) + 1)) := by
    dsimp [Hx', Hy']; push_cast; field_simp [h2n1.ne']; ring
  let u0 := uTildeCoord θ (critOrbitVel E p q); let w' := Real.sqrt (2 * Hy')
  let r' := (Hx' - u0 ^ 2 / 2) / Real.cos θ; let rStar := xTildeCoord θ (critOrbitPos E p q)
  have hrStar_eq : rStar = (E / 2 - u0 ^ 2 / 2) / Real.cos θ := by
    have h1 := Hx_critOrbitInit hE.le hp hq; rw [Hx_def, critOrbitInit_def] at h1
    change u0 ^ 2 / 2 + rStar * Real.cos θ = E / 2 at h1; field_simp [hc.ne']; linarith
  have hHx'_gt : E / 2 < Hx' := by
    rw [hHx'_eq]; have hgt : (1 / 2 : ℝ) < ((n + 1 : ℕ) : ℝ) / (2 * (n : ℝ) + 1) := by
      rw [div_lt_div_iff₀ (by norm_num) h2n1]; push_cast; linarith
    nlinarith
  have hrStar_pos : 0 < rStar := by dsimp [rStar]; rw [xTildeCoord_critOrbitPos]; positivity
  have hr'_pos : 0 < r' := lt_trans hrStar_pos (by
    dsimp [r']; rw [hrStar_eq]; exact div_lt_div_of_pos_right (by linarith) hc)
  let z' : Plane × Plane := (r' • erW θ, u0 • erW θ + w' • eθW θ)
  have hwall : z'.1 ∈ wallA θ := (mem_wallA_iff_exists_nonneg_smul hθ _).2 ⟨r', hr'_pos.le, rfl⟩
  have hHx : Hx θ z' = Hx' := by
    rw [Hx_def, uTildeCoord_smul_erW_add_smul_eθW θ u0 w',
      show xTildeCoord θ z'.1 = r' by simpa [z'] using xTildeCoord_smul_erW_add_smul_eθW θ r' 0]
    dsimp [r']; field_simp [hc.ne']; ring
  have hHy : Hy θ z' = Hy' := by
    rw [Hy_def, wTildeCoord_smul_erW_add_smul_eθW θ u0 w',
      show yTildeCoord θ z'.1 = 0 by simpa [z'] using yTildeCoord_smul_erW_add_smul_eθW θ r' 0,
      zero_mul, add_zero]; dsimp [w']; rw [Real.sq_sqrt (by dsimp [Hy']; positivity)]; ring
  have hHy_pos : 0 < Hy θ z' := by rw [hHy]; dsimp [Hy']; positivity
  have hHx_pos : 0 < Hx θ z' := by rw [hHx]; linarith
  have hH : billiardH z' = E := by rw [billiardH_eq_Hx_add_Hy θ, hHx, hHy]; dsimp [Hx']; ring
  have hirr : Irrational (Real.sqrt (Hx θ z' / Hy θ z') * Real.tan θ) := by
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn1
    exact irrational_sqrt_succ_div_mul_tan_thetaCrit hp hq hn1
      (by rw [hHx, hHy, hHx'_eq]; dsimp [Hy']; field_simp [h2n1.ne', hE.ne', hnR.ne'])
  have hpos_dist : ‖z'.1 - critOrbitPos E p q‖ < δ := by
    have hq0 : critOrbitPos E p q = rStar • erW θ := by
      rw [plane_eq_xTilde_yTilde θ (critOrbitPos E p q)]
      dsimp [θ, rStar]; rw [yTildeCoord_critOrbitPos, zero_smul, add_zero]
    have hdiff_val : r' - rStar = E / (2 * Real.cos θ) / (2 * (n : ℝ) + 1) := by
      dsimp [r']; rw [hrStar_eq, hHx'_eq]; field_simp [hc.ne', h2n1.ne']; push_cast; ring
    rw [show z'.1 - critOrbitPos E p q = (r' - rStar) • erW θ by dsimp [z']; rw [hq0, sub_smul],
      norm_smul, norm_erW, mul_one, Real.norm_eq_abs, hdiff_val, abs_of_nonneg (by positivity)]
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right (le_max_left _ _) h2n1.le) hC_lt
  have hvel_dist : ‖z'.2 - critOrbitVel E p q‖ < δ := by
    have hv0 : critOrbitVel E p q = u0 • erW θ + Real.sqrt E • eθW θ := by
      rw [plane_eq_uTilde_wTilde θ (critOrbitVel E p q)]
      dsimp [θ, u0]; rw [wTildeCoord_critOrbitVel]
    have hw_lt : w' < Real.sqrt E := by
      dsimp [w', Hy']; refine Real.sqrt_lt_sqrt (by positivity) ?_
      have hlt : 2 * ((n : ℝ) / (2 * (n : ℝ) + 1)) < 1 := by
        rw [← mul_div_assoc, div_lt_one h2n1]; linarith
      nlinarith
    have hprod : (Real.sqrt E - w') * (Real.sqrt E + w') = E / (2 * (n : ℝ) + 1) := by
      rw [show (Real.sqrt E - w') * (Real.sqrt E + w') = Real.sqrt E ^ 2 - w' ^ 2 by ring,
        Real.sq_sqrt hE.le, Real.sq_sqrt (by dsimp [Hy']; positivity)]
      dsimp [Hy']; field_simp [h2n1.ne']; ring
    have hw_bound : Real.sqrt E - w' < Real.sqrt E / (2 * (n : ℝ) + 1) := by
      rw [lt_div_iff₀ h2n1]; refine lt_of_mul_lt_mul_right ?_ (Real.sqrt_pos.2 hE).le
      have hlt1 : (Real.sqrt E - w') * Real.sqrt E < E / (2 * (n : ℝ) + 1) :=
        hprod ▸ mul_lt_mul_of_pos_left (lt_add_of_pos_right _
          (Real.sqrt_pos.2 (by dsimp [Hy']; positivity))) (sub_pos.2 hw_lt)
      nlinarith [Real.mul_self_sqrt hE.le, (lt_div_iff₀ h2n1).1 hlt1]
    rw [show z'.2 - critOrbitVel E p q = (w' - Real.sqrt E) • eθW θ by dsimp [z']; rw [hv0]; module,
      norm_smul, norm_eθW, mul_one, Real.norm_eq_abs, abs_sub_comm, abs_of_pos (sub_pos.2 hw_lt)]
    exact lt_trans hw_bound
      (lt_of_le_of_lt (div_le_div_of_nonneg_right (le_max_right _ _) h2n1.le) hC_lt)
  exact ⟨z', hwall, hH, hHx_pos, hHy_pos, hpos_dist, hvel_dist,
    closure_range_bounceTrajW_pos_eq_invariantRect hθ (Or.inl (wallA_subset_regionQA θ hwall))
      hHx_pos hHy_pos hirr⟩

/-- Arbitrarily close dense perturbations of the tangential velocity $\bar{u}^* + \varepsilon$
at fixed initial position `critOrbitPos E p q` on `wallA (thetaCrit p q)` and fixed normal
velocity $\bar{w}^* = \sqrt{E}$: choosing $\varepsilon$ so that
$(\bar{u}^* + \varepsilon)^2 = (\bar{u}^*)^2 + E / n$ yields $H_{\tilde{x}} / H_{\tilde{y}} =
(n + 1) / n$ and a dense orbit in `invariantRect (thetaCrit p q) (Hx ...) (Hy ...)`. -/
theorem exists_dense_u_perturb_fixedPos {E : ℝ} (hE : 0 < E) {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    {δ : ℝ} (hδ : 0 < δ) :
    let θ := thetaCrit p q
    let uStar := uTildeCoord θ (critOrbitVel E p q)
    ∃ ε : ℝ, |ε| < δ ∧
      let z' : Plane × Plane :=
        (critOrbitPos E p q, (uStar + ε) • erW θ + Real.sqrt E • eθW θ)
      z'.1 ∈ wallA θ ∧ 0 < Hx θ z' ∧ 0 < Hy θ z' ∧
      ‖z'.2 - critOrbitVel E p q‖ < δ ∧
      closure {x : Plane | ∃ t : ℝ, 0 < t ∧ (bounceTrajW θ z' t).1 = x} =
        invariantRect θ (Hx θ z') (Hy θ z') := by
  intro θ uStar
  have hθ := thetaCrit_mem_Ioo hp hq; obtain ⟨n, hn⟩ := exists_nat_gt (E / δ ^ 2)
  have hn1 : 1 ≤ n := by
    exact_mod_cast (by exact_mod_cast lt_trans (div_pos hE (sq_pos_of_pos hδ)) hn : 0 < n)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn1
  have hEn_lt : E / n < δ ^ 2 :=
    (div_lt_iff₀ hnR).2 (by linarith [(div_lt_iff₀ (sq_pos_of_pos hδ)).1 hn])
  have hsqrt_lt : Real.sqrt (E / n) < δ := by
    rw [← Real.sqrt_sq hδ.le]; exact Real.sqrt_lt_sqrt (by positivity) hEn_lt
  let s : ℝ := Real.sqrt (uStar ^ 2 + E / n)
  let u' : ℝ := if 0 ≤ uStar then s else -s
  let ε : ℝ := u' - uStar
  have hu'_sq : u' ^ 2 = uStar ^ 2 + E / n := by
    dsimp [u']; split_ifs <;> simp [s, Real.sq_sqrt (by positivity : 0 ≤ uStar ^ 2 + E / n)]
  have hε_le : |ε| ≤ Real.sqrt (E / n) := by
    have hs_bound : s ≤ |uStar| + Real.sqrt (E / n) := by
      rw [show s = Real.sqrt (uStar ^ 2 + E / n) from rfl, Real.sqrt_le_iff]
      have hsq : Real.sqrt (E / n) ^ 2 = E / n := Real.sq_sqrt (by positivity)
      exact ⟨by positivity, by nlinarith [abs_nonneg uStar, sq_abs uStar, Real.sqrt_nonneg (E / n)]⟩
    have habs_le_s : |uStar| ≤ s := by
      rw [← Real.sqrt_sq (abs_nonneg uStar), sq_abs]
      exact Real.sqrt_le_sqrt (by linarith [div_nonneg hE.le hnR.le])
    dsimp [ε, u']; split_ifs with hu
    · rw [abs_of_nonneg (sub_nonneg.2 (abs_of_nonneg hu ▸ habs_le_s))]; linarith [abs_of_nonneg hu]
    · have hu_lt : uStar < 0 := lt_of_not_ge hu
      rw [show -s - uStar = -(s + uStar) by ring, abs_neg,
        abs_of_nonneg (by linarith [abs_of_neg hu_lt])]
      linarith [abs_of_neg hu_lt]
  refine ⟨ε, lt_of_le_of_lt hε_le hsqrt_lt, ?_⟩
  let z' : Plane × Plane := (critOrbitPos E p q, (uStar + ε) • erW θ + Real.sqrt E • eθW θ)
  have hwall : z'.1 ∈ wallA θ := critOrbitPos_mem_wallA hE.le hp hq
  have hu' : uTildeCoord θ z'.2 = u' := by
    dsimp [z']; rw [show uStar + ε = u' by dsimp [ε]; ring]
    exact uTildeCoord_smul_erW_add_smul_eθW θ u' (Real.sqrt E)
  have hHx : Hx θ z' = (E / 2) * (((n + 1 : ℕ) : ℝ) / n) := by
    have hHx0 := Hx_critOrbitInit hE.le hp hq; rw [Hx_def, critOrbitInit_def] at hHx0
    rw [Hx_def, hu', hu'_sq]
    change (uStar ^ 2 + E / n) / 2 + xTildeCoord θ (critOrbitPos E p q) * Real.cos θ = _
    change uStar ^ 2 / 2 + xTildeCoord θ (critOrbitPos E p q) * Real.cos θ = E / 2 at hHx0
    have hsum : (uStar ^ 2 + E / n) / 2 + xTildeCoord θ (critOrbitPos E p q) * Real.cos θ =
        E / 2 + (E / 2) / n := by linear_combination hHx0
    rw [hsum]; push_cast; field_simp [hnR.ne']
  have hHy : Hy θ z' = E / 2 := by
    rw [Hy_def, wTildeCoord_smul_erW_add_smul_eθW θ (uStar + ε) (Real.sqrt E)]
    change Real.sqrt E ^ 2 / 2 + yTildeCoord θ (critOrbitPos E p q) * Real.sin θ = E / 2
    rw [yTildeCoord_critOrbitPos, Real.sq_sqrt hE.le, zero_mul, add_zero]
  have hHx_pos : 0 < Hx θ z' := by rw [hHx]; positivity
  have hHy_pos : 0 < Hy θ z' := by rw [hHy]; positivity
  have hvel_dist : ‖z'.2 - critOrbitVel E p q‖ < δ := by
    have hv0 : critOrbitVel E p q = uStar • erW θ + Real.sqrt E • eθW θ := by
      rw [plane_eq_uTilde_wTilde θ (critOrbitVel E p q)]
      dsimp [θ, uStar]; rw [wTildeCoord_critOrbitVel]
    have hdiff : z'.2 - critOrbitVel E p q = ε • erW θ := by dsimp [z']; rw [hv0]; module
    rw [hdiff, norm_smul, norm_erW, mul_one, Real.norm_eq_abs]; exact lt_of_le_of_lt hε_le hsqrt_lt
  have hirr : Irrational (Real.sqrt (Hx θ z' / Hy θ z') * Real.tan θ) :=
    irrational_sqrt_succ_div_mul_tan_thetaCrit hp hq hn1
      (by rw [hHx, hHy]; field_simp [hE.ne', hnR.ne'])
  exact ⟨hwall, hHx_pos, hHy_pos, hvel_dist,
    closure_range_bounceTrajW_pos_eq_invariantRect hθ (Or.inl (wallA_subset_regionQA θ hwall))
      hHx_pos hHy_pos hirr⟩

end DenseOrbits

end Papers.arxiv_2206_04997
