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

public import Papers.arxiv_2206_04997.FixedPoints
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Bounce Period Ratio and Coprime `(p, q)` Periodic Orbits

Formalization of Section 3.2 (eqs (13)–(17)) and Section 4 periodic-orbit results of
`arXiv:2206.04997` (v1): 1D bounce period ratios and wall collision timestamps
(`bouncePeriod_cos_div_sin`, `wallB_collision_step`, `wallA_collision_step`,
`bounceTrajW_periodic_iff`), critical angles $\theta^* = \arctan(p/q)$ and coprime $(p, q)$
periodic orbits (`thetaCrit`, `fpFB_thetaCrit`, `critOrbitInit`, `critPeriod`,
`critOrbit_periodic`, `critOrbit_ne_zero`, `critOrbit_wallA_hits_ncard`,
`critOrbit_wallB_hits_ncard`, `critOrbit_wedge_hits_ncard`, `critOrbit_minimal_period`,
`critOrbit_first_hit_wallB`, `critOrbit_coprime_one_two_witness`), and the $(1, 1)$ perpendicular
period-2 orbit (`critOrbitInit_one_one`, `Hx_perpBounce_eq_Hy_iff`, `perpBounce_traj_periodic`).
-/

@[expose] public section

open scoped Real InnerProductSpace Topology

namespace Papers.arxiv_2206_04997

section PeriodRatio

/-- Exact ratio of 1D bounce periods $\tau_x / \tau_y = \sqrt{E_x / E_y}\tan\theta$. -/
theorem bouncePeriod_cos_div_sin {θ Ex Ey : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2))
    (hEx : 0 < Ex) (hEy : 0 < Ey) :
    bouncePeriod (Real.cos θ) Ex / bouncePeriod (Real.sin θ) Ey =
      Real.sqrt (Ex / Ey) * Real.tan θ := by
  have hc := (cos_pos_of_mem_Ioo_pi_div_two hθ).ne'
  have hs := (sin_pos_of_mem_Ioo_pi_div_two hθ).ne'
  have hsqy : Real.sqrt (2 * Ey) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  rw [bouncePeriod_def, bouncePeriod_def, Real.tan_eq_sin_div_cos,
    show (2 * Real.sqrt (2 * Ex) / Real.cos θ) / (2 * Real.sqrt (2 * Ey) / Real.sin θ) =
      (Real.sqrt (2 * Ex) / Real.sqrt (2 * Ey)) * (Real.sin θ / Real.cos θ) by
      field_simp [hc, hs, hsqy], ← Real.sqrt_div (by positivity),
    show (2 * Ex) / (2 * Ey) = Ex / Ey by ring]

/-- Equal-energy specialization ($E_x = E_y = E > 0$): bounce period ratio equals $\tan\theta$. -/
theorem bouncePeriod_cos_div_sin_eq_tan {θ E : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2))
    (hE : 0 < E) :
    bouncePeriod (Real.cos θ) E / bouncePeriod (Real.sin θ) E = Real.tan θ := by
  rw [bouncePeriod_cos_div_sin hθ hE hE, div_self hE.ne', Real.sqrt_one, one_mul]

/-- Bounce period ratio for a phase-space state `z₀` with `0 < Hx θ z₀` and `0 < Hy θ z₀`. -/
theorem bouncePeriod_cos_div_sin_traj {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2))
    {z₀ : Plane × Plane} (hHx : 0 < Hx θ z₀) (hHy : 0 < Hy θ z₀) :
    bouncePeriod (Real.cos θ) (Hx θ z₀) / bouncePeriod (Real.sin θ) (Hy θ z₀) =
      Real.sqrt (Hx θ z₀ / Hy θ z₀) * Real.tan θ :=
  bouncePeriod_cos_div_sin hθ hHx hHy

/-- Half bounce period $T_A = \tilde{u}_0 / \cos\theta$ when launching from `wallB θ`. -/
lemma halfBouncePeriod_cos_of_mem_wallB {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2))
    {z₀ : Plane × Plane} (hz₀ : z₀.1 ∈ wallB θ) (hu : 0 ≤ uTildeCoord θ z₀.2) :
    bouncePeriod (Real.cos θ) (Hx θ z₀) / 2 = uTildeCoord θ z₀.2 / Real.cos θ := by
  rw [bouncePeriod_cos_of_mem_wallB hθ hz₀ hu]; ring

/-- Half bounce period $T_B = \tilde{w}_0 / \sin\theta$ when launching from `wallA θ`. -/
lemma halfBouncePeriod_sin_of_mem_wallA {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2))
    {z₀ : Plane × Plane} (hz₀ : z₀.1 ∈ wallA θ) (hw : 0 ≤ wTildeCoord θ z₀.2) :
    bouncePeriod (Real.sin θ) (Hy θ z₀) / 2 = wTildeCoord θ z₀.2 / Real.sin θ := by
  rw [bouncePeriod_sin_of_mem_wallA hθ hz₀ hw]; ring

/-- Wall-velocity bounce period ratio $T_A / T_B = (\tilde{u}_0 / \tilde{w}_0)\tan\theta$. -/
theorem bouncePeriod_cos_div_sin_of_mem_walls {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2))
    {zA zB : Plane × Plane} (hzA : zA.1 ∈ wallB θ) (hu : 0 ≤ uTildeCoord θ zA.2)
    (hzB : zB.1 ∈ wallA θ) (hw : 0 < wTildeCoord θ zB.2) :
    bouncePeriod (Real.cos θ) (Hx θ zA) / bouncePeriod (Real.sin θ) (Hy θ zB) =
      (uTildeCoord θ zA.2 / wTildeCoord θ zB.2) * Real.tan θ := by
  have hc := cos_pos_of_mem_Ioo_pi_div_two hθ; have hs := sin_pos_of_mem_Ioo_pi_div_two hθ
  rw [bouncePeriod_cos_of_mem_wallB hθ hzA hu, bouncePeriod_sin_of_mem_wallA hθ hzB hw.le,
    Real.tan_eq_sin_div_cos]; field_simp [hc.ne', hs.ne', hw.ne']

/-- Shifting time by an integer multiple of `bouncePeriod g E` preserves `bouncePos1D`. -/
lemma bouncePos1D_add_intCast_mul_period {g E : ℝ} (hg : 0 < g) (hE : 0 < E) (v₀ t : ℝ) (k : ℤ) :
    bouncePos1D g E v₀ (t + (k : ℝ) * bouncePeriod g E) = bouncePos1D g E v₀ t := by
  rw [bouncePos1D_def, bouncePos1D_def, show (t + (k : ℝ) * bouncePeriod g E +
    bouncePhase0 g E v₀) / bouncePeriod g E = (t + bouncePhase0 g E v₀) / bouncePeriod g E +
    (k : ℝ) by have := (bouncePeriod_pos hg hE).ne'; field_simp; ring, Int.fract_add_intCast]

/-- Shifting time by an integer multiple of `bouncePeriod g E` preserves `bounceVel1D`. -/
lemma bounceVel1D_add_intCast_mul_period {g E : ℝ} (hg : 0 < g) (hE : 0 < E) (v₀ t : ℝ) (k : ℤ) :
    bounceVel1D g E v₀ (t + (k : ℝ) * bouncePeriod g E) = bounceVel1D g E v₀ t := by
  rw [bounceVel1D_def, bounceVel1D_def, show (t + (k : ℝ) * bouncePeriod g E +
    bouncePhase0 g E v₀) / bouncePeriod g E = (t + bouncePhase0 g E v₀) / bouncePeriod g E +
    (k : ℝ) by have := (bouncePeriod_pos hg hE).ne'; field_simp; ring, Int.fract_add_intCast]

private lemma collision_step_1d {g v₀ : ℝ} (hg : 0 < g) (hv₀ : 0 < v₀) :
    let E := v₀ ^ 2 / 2
    let T := v₀ / g
    let t : ℕ → ℝ := fun j => (j : ℝ) * (2 * T)
    ∀ j : ℕ,
      bouncePos1D g E v₀ (t j) = 0 ∧ bounceVel1D g E v₀ (t j) = v₀ ∧
      t (j + 1) - t j = 2 * bounceVel1D g E v₀ (t j) / g ∧
      2 * bounceVel1D g E v₀ (t j) / g = bouncePeriod g E := by
  intro E T t j
  have hE : 0 < E := by dsimp [E]; positivity
  have hper : bouncePeriod g E = 2 * T := by
    rw [bouncePeriod_def, show 2 * E = v₀ ^ 2 by dsimp [E]; ring, Real.sqrt_sq hv₀.le]
    dsimp [T]; ring
  have ht_eq : t j = 0 + ((j : ℤ) : ℝ) * bouncePeriod g E := by
    dsimp [t]; rw [hper, Int.cast_natCast, zero_add]
  have hpos : bouncePos1D g E v₀ (t j) = 0 := by
    rw [ht_eq, bouncePos1D_add_intCast_mul_period hg hE]
    exact bouncePos1D_zero hg le_rfl (by dsimp [E]; ring)
  have hvel : bounceVel1D g E v₀ (t j) = v₀ := by
    rw [ht_eq, bounceVel1D_add_intCast_mul_period hg hE]
    exact bounceVel1D_zero_of_nonneg hg le_rfl hv₀.le (by dsimp [E]; ring)
  exact ⟨hpos, hvel, by rw [hvel]; dsimp [t, T]; push_cast; ring,
    by rw [hvel, hper]; dsimp [T]; ring⟩

/-- Collision-timestamp step lemma on `wallB θ` matching eq (13). -/
theorem wallB_collision_step {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2))
    {z₀ : Plane × Plane} (hz₀ : z₀.1 ∈ wallB θ) (hu : 0 < uTildeCoord θ z₀.2) :
    let TA := uTildeCoord θ z₀.2 / Real.cos θ
    let t : ℕ → ℝ := fun j => (j : ℝ) * (2 * TA)
    ∀ j : ℕ,
      (bounceTrajW θ z₀ (t j)).1 ∈ wallB θ ∧
      uTildeCoord θ (bounceTrajW θ z₀ (t j)).2 = uTildeCoord θ z₀.2 ∧
      t (j + 1) - t j = 2 * uTildeCoord θ (bounceTrajW θ z₀ (t j)).2 / Real.cos θ ∧
      2 * uTildeCoord θ (bounceTrajW θ z₀ (t j)).2 / Real.cos θ =
        bouncePeriod (Real.cos θ) (Hx θ z₀) := by
  intro TA t j
  have hHx : Hx θ z₀ = uTildeCoord θ z₀.2 ^ 2 / 2 := by
    rw [Hx_def, ((mem_wallB_iff_xTilde_yTilde hθ z₀.1).1 hz₀).1, zero_mul, add_zero]
  obtain ⟨hpos, hvel, hstep, hper⟩ := collision_step_1d (cos_pos_of_mem_Ioo_pi_div_two hθ) hu j
  rw [← hHx] at hpos hvel hstep hper
  exact ⟨(mem_wallB_iff_xTilde_yTilde hθ _).2 ⟨by rw [xTildeCoord_bounceTrajW, hpos],
      ((mem_allowedRegion_iff_xTilde_yTilde hθ _).1
        (bounceTrajW_mem_allowedRegion hθ (wallB_subset_allowedRegion hθ hz₀) (t j))).2⟩,
    by rw [uTildeCoord_bounceTrajW, hvel], by rw [uTildeCoord_bounceTrajW]; exact hstep,
    by rw [uTildeCoord_bounceTrajW]; exact hper⟩

/-- Collision-timestamp step lemma on `wallA θ` matching eq (14). -/
theorem wallA_collision_step {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2))
    {z₀ : Plane × Plane} (hz₀ : z₀.1 ∈ wallA θ) (hw : 0 < wTildeCoord θ z₀.2) :
    let TB := wTildeCoord θ z₀.2 / Real.sin θ
    let t : ℕ → ℝ := fun k => (k : ℝ) * (2 * TB)
    ∀ k : ℕ,
      (bounceTrajW θ z₀ (t k)).1 ∈ wallA θ ∧
      wTildeCoord θ (bounceTrajW θ z₀ (t k)).2 = wTildeCoord θ z₀.2 ∧
      t (k + 1) - t k = 2 * wTildeCoord θ (bounceTrajW θ z₀ (t k)).2 / Real.sin θ ∧
      2 * wTildeCoord θ (bounceTrajW θ z₀ (t k)).2 / Real.sin θ =
        bouncePeriod (Real.sin θ) (Hy θ z₀) := by
  intro TB t k
  have hHy : Hy θ z₀ = wTildeCoord θ z₀.2 ^ 2 / 2 := by
    rw [Hy_def, ((mem_wallA_iff_xTilde_yTilde hθ z₀.1).1 hz₀).2, zero_mul, add_zero]
  obtain ⟨hpos, hvel, hstep, hper⟩ := collision_step_1d (sin_pos_of_mem_Ioo_pi_div_two hθ) hw k
  rw [← hHy] at hpos hvel hstep hper
  exact ⟨(mem_wallA_iff_xTilde_yTilde hθ _).2 ⟨((mem_allowedRegion_iff_xTilde_yTilde hθ _).1
      (bounceTrajW_mem_allowedRegion hθ (Or.inl (wallA_subset_regionQA θ hz₀)) (t k))).1,
      by rw [yTildeCoord_bounceTrajW, hpos]⟩,
    by rw [wTildeCoord_bounceTrajW, hvel], by rw [wTildeCoord_bounceTrajW]; exact hstep,
    by rw [wTildeCoord_bounceTrajW]; exact hper⟩

/-- Common integer multiple `T` of both bounce periods is a global period of `bounceTrajW`. -/
theorem bounceTrajW_add_period {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) {z₀ : Plane × Plane}
    (hHx : 0 < Hx θ z₀) (hHy : 0 < Hy θ z₀) {T : ℝ}
    (hx : ∃ k : ℤ, T = (k : ℝ) * bouncePeriod (Real.cos θ) (Hx θ z₀))
    (hy : ∃ m : ℤ, T = (m : ℝ) * bouncePeriod (Real.sin θ) (Hy θ z₀)) (t : ℝ) :
    bounceTrajW θ z₀ (t + T) = bounceTrajW θ z₀ t := by
  rcases hx with ⟨k, rfl⟩; rcases hy with ⟨m, hm⟩
  have hc := cos_pos_of_mem_Ioo_pi_div_two hθ; have hs := sin_pos_of_mem_Ioo_pi_div_two hθ
  rw [bounceTrajW_def, bounceTrajW_def, bouncePos1D_add_intCast_mul_period hc hHx,
    bounceVel1D_add_intCast_mul_period hc hHx, hm,
    bouncePos1D_add_intCast_mul_period hs hHy, bounceVel1D_add_intCast_mul_period hs hHy]

/-- Exact characterization of all periods `T : ℝ` of `bounceTrajW θ z₀` for `0 < Hx, 0 < Hy`. -/
theorem bounceTrajW_periodic_iff {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) {z₀ : Plane × Plane}
    (hHx : 0 < Hx θ z₀) (hHy : 0 < Hy θ z₀) (T : ℝ) :
    (∀ t : ℝ, bounceTrajW θ z₀ (t + T) = bounceTrajW θ z₀ t) ↔
      (∃ k : ℤ, T = (k : ℝ) * bouncePeriod (Real.cos θ) (Hx θ z₀)) ∧
        (∃ m : ℤ, T = (m : ℝ) * bouncePeriod (Real.sin θ) (Hy θ z₀)) := by
  have hc := cos_pos_of_mem_Ioo_pi_div_two hθ; have hs := sin_pos_of_mem_Ioo_pi_div_two hθ
  refine ⟨fun hper => ⟨?_, ?_⟩, fun ⟨hx, hy⟩ t => bounceTrajW_add_period hθ hHx hHy hx hy t⟩
  · obtain ⟨k, hk⟩ := (bouncePos1D_eq_zero_iff hc hHx _ _).1 (by
      rw [← xTildeCoord_bounceTrajW, hper (-bouncePhase0 (Real.cos θ) (Hx θ z₀)
        (uTildeCoord θ z₀.2)), xTildeCoord_bounceTrajW, bouncePos1D_eq_zero_iff hc hHx]
      exact ⟨0, by simp⟩)
    exact ⟨k, by linarith⟩
  · obtain ⟨m, hm⟩ := (bouncePos1D_eq_zero_iff hs hHy _ _).1 (by
      rw [← yTildeCoord_bounceTrajW, hper (-bouncePhase0 (Real.sin θ) (Hy θ z₀)
        (wTildeCoord θ z₀.2)), yTildeCoord_bounceTrajW, bouncePos1D_eq_zero_iff hs hHy]
      exact ⟨0, by simp⟩)
    exact ⟨m, by linarith⟩

end PeriodRatio

section CriticalPeriodicOrbits

/-- Critical wedge angle $\theta^*(p, q) = \arctan(p / q)$ yielding period-ratio $p / q$. -/
noncomputable def thetaCrit (p q : ℕ) : ℝ := Real.arctan ((p : ℝ) / q)

/-- Definitional unfolding of `thetaCrit`. -/
lemma thetaCrit_def (p q : ℕ) : thetaCrit p q = Real.arctan ((p : ℝ) / q) := rfl

/-- For `0 < p` and `0 < q`, `thetaCrit p q ∈ (0, π / 2)`. -/
lemma thetaCrit_mem_Ioo {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    thetaCrit p q ∈ Set.Ioo 0 (Real.pi / 2) :=
  ⟨Real.arctan_pos.2 (div_pos (Nat.cast_pos.2 hp) (Nat.cast_pos.2 hq)),
    Real.arctan_lt_pi_div_two _⟩

/-- `Real.tan (thetaCrit p q) = p / q`. -/
@[simp, grind =]
lemma tan_thetaCrit (p q : ℕ) : Real.tan (thetaCrit p q) = (p : ℝ) / q := by
  rw [thetaCrit_def, Real.tan_arctan]

/-- Exact cosine `Real.cos (thetaCrit p q) = q / √(p² + q²)` for `0 < q`. -/
lemma cos_thetaCrit {p q : ℕ} (hq : 0 < q) :
    Real.cos (thetaCrit p q) = (q : ℝ) / Real.sqrt ((p : ℝ) ^ 2 + q ^ 2) := by
  have hqR : (0 : ℝ) < q := Nat.cast_pos.2 hq
  rw [thetaCrit_def, Real.cos_arctan, show 1 + ((p : ℝ) / q) ^ 2 = ((p : ℝ) ^ 2 + q ^ 2) / q ^ 2
    by field_simp [hqR.ne']; ring, Real.sqrt_div (by positivity), Real.sqrt_sq hqR.le, one_div_div]

/-- Exact sine `Real.sin (thetaCrit p q) = p / √(p² + q²)` for `0 < q`. -/
lemma sin_thetaCrit {p q : ℕ} (hq : 0 < q) :
    Real.sin (thetaCrit p q) = (p : ℝ) / Real.sqrt ((p : ℝ) ^ 2 + q ^ 2) := by
  have hqR : (0 : ℝ) < q := Nat.cast_pos.2 hq
  rw [thetaCrit_def, Real.sin_arctan, show 1 + ((p : ℝ) / q) ^ 2 = ((p : ℝ) ^ 2 + q ^ 2) / q ^ 2
    by field_simp [hqR.ne']; ring, Real.sqrt_div (by positivity), Real.sqrt_sq hqR.le,
    div_div_div_cancel_right₀ hqR.ne']

/-- Symmetric case `p = q > 0`: `thetaCrit p p = π / 4`. -/
lemma thetaCrit_self {p : ℕ} (hp : 0 < p) : thetaCrit p p = Real.pi / 4 := by
  rw [thetaCrit_def, div_self (Nat.cast_ne_zero.2 hp.ne'), Real.arctan_one]

/-- Ordering below $\pi / 4$: `thetaCrit p q < π / 4 ↔ p < q` for `0 < q`. -/
lemma thetaCrit_lt_pi_div_four_iff (p : ℕ) {q : ℕ} (hq : 0 < q) :
    thetaCrit p q < Real.pi / 4 ↔ p < q := by
  rw [thetaCrit_def, ← Real.arctan_one, Real.arctan_lt_arctan_iff, div_lt_one (Nat.cast_pos.2 hq),
    Nat.cast_lt]

/-- Ordering above $\pi / 4$: `π / 4 < thetaCrit p q ↔ q < p` for `0 < q`. -/
lemma pi_div_four_lt_thetaCrit_iff (p : ℕ) {q : ℕ} (hq : 0 < q) :
    Real.pi / 4 < thetaCrit p q ↔ q < p := by
  rw [thetaCrit_def, ← Real.arctan_one, Real.arctan_lt_arctan_iff, one_lt_div (Nat.cast_pos.2 hq),
    Nat.cast_lt]

/-- Evaluation of `fpFB E` at the critical angle $\theta^* = \arctan(p / q)$. -/
theorem fpFB_thetaCrit (E : ℝ) (p : ℕ) {q : ℕ} (hq : 0 < q) :
    fpFB E (thetaCrit p q) = (Real.sqrt E * (((q : ℝ) - p) / (q + p)), Real.sqrt E) := by
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hq.ne'
  have hden : (q : ℝ) + p ≠ 0 := by positivity
  rw [fpFB_def, tan_thetaCrit]; congr 1; field_simp [hqR, hden]

/-- Initial position on $\partial\mathcal{Q}_A$ for the `(p, q)`-periodic orbit at energy `E`. -/
noncomputable def critOrbitPos (E : ℝ) (p q : ℕ) : Plane :=
  (2 * E * (p : ℝ) * (q : ℝ) / (Real.cos (thetaCrit p q) * ((p : ℝ) + q) ^ 2)) •
    erW (thetaCrit p q)

/-- Initial velocity on $\partial\mathcal{Q}_A$ for the `(p, q)`-periodic orbit at energy `E`. -/
noncomputable def critOrbitVel (E : ℝ) (p q : ℕ) : Plane :=
  (Real.sqrt E * (((q : ℝ) - p) / (q + p))) • erW (thetaCrit p q) +
    Real.sqrt E • eθW (thetaCrit p q)

/-- Combined phase-space initial state `(critOrbitPos E p q, critOrbitVel E p q)`. -/
noncomputable def critOrbitInit (E : ℝ) (p q : ℕ) : Plane × Plane :=
  (critOrbitPos E p q, critOrbitVel E p q)

/-- Definitional unfolding of `critOrbitPos`. -/
lemma critOrbitPos_def (E : ℝ) (p q : ℕ) : critOrbitPos E p q =
    (2 * E * (p : ℝ) * (q : ℝ) / (Real.cos (thetaCrit p q) * ((p : ℝ) + q) ^ 2)) •
      erW (thetaCrit p q) := rfl

/-- Definitional unfolding of `critOrbitVel`. -/
lemma critOrbitVel_def (E : ℝ) (p q : ℕ) : critOrbitVel E p q =
    (Real.sqrt E * (((q : ℝ) - p) / (q + p))) • erW (thetaCrit p q) +
      Real.sqrt E • eθW (thetaCrit p q) := rfl

/-- Definitional unfolding of `critOrbitInit`. -/
lemma critOrbitInit_def (E : ℝ) (p q : ℕ) :
    critOrbitInit E p q = (critOrbitPos E p q, critOrbitVel E p q) := rfl

/-- `critOrbitVel E p q` matches the fixed point `fpFB E (thetaCrit p q)` in $\mathcal{B}_W$. -/
lemma critOrbitVel_eq_fpFB (E : ℝ) (p : ℕ) {q : ℕ} (hq : 0 < q) : critOrbitVel E p q =
    (fpFB E (thetaCrit p q)).1 • erW (thetaCrit p q) +
      (fpFB E (thetaCrit p q)).2 • eθW (thetaCrit p q) := by
  rw [fpFB_thetaCrit E p hq, critOrbitVel_def]

/-- First $\mathcal{B}_W(\theta^*)$ position coordinate of `critOrbitPos E p q`. -/
lemma xTildeCoord_critOrbitPos (E : ℝ) (p q : ℕ) :
    xTildeCoord (thetaCrit p q) (critOrbitPos E p q) =
      2 * E * (p : ℝ) * (q : ℝ) / (Real.cos (thetaCrit p q) * ((p : ℝ) + q) ^ 2) := by
  simpa [critOrbitPos_def] using xTildeCoord_smul_erW_add_smul_eθW (thetaCrit p q) _ 0

/-- Second $\mathcal{B}_W(\theta^*)$ position coordinate of `critOrbitPos E p q` is `0`. -/
lemma yTildeCoord_critOrbitPos (E : ℝ) (p q : ℕ) :
    yTildeCoord (thetaCrit p q) (critOrbitPos E p q) = 0 := by
  simpa [critOrbitPos_def] using yTildeCoord_smul_erW_add_smul_eθW (thetaCrit p q) _ 0

/-- First $\mathcal{B}_W(\theta^*)$ momentum coordinate of `critOrbitVel E p q`. -/
lemma uTildeCoord_critOrbitVel (E : ℝ) (p q : ℕ) :
    uTildeCoord (thetaCrit p q) (critOrbitVel E p q) = Real.sqrt E * (((q : ℝ) - p) / (q + p)) :=
  uTildeCoord_smul_erW_add_smul_eθW (thetaCrit p q) _ _

/-- Second $\mathcal{B}_W(\theta^*)$ momentum coordinate of `critOrbitVel E p q` is `√E`. -/
lemma wTildeCoord_critOrbitVel (E : ℝ) (p q : ℕ) :
    wTildeCoord (thetaCrit p q) (critOrbitVel E p q) = Real.sqrt E :=
  wTildeCoord_smul_erW_add_smul_eθW (thetaCrit p q) _ _

/-- `critOrbitPos E p q` lies on `wallA (thetaCrit p q)` whenever `0 ≤ E`, `0 < p`, `0 < q`. -/
lemma critOrbitPos_mem_wallA {E : ℝ} (hE : 0 ≤ E) {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    critOrbitPos E p q ∈ wallA (thetaCrit p q) := by
  have hθ := thetaCrit_mem_Ioo hp hq; have hc := cos_pos_of_mem_Ioo_pi_div_two hθ
  rw [mem_wallA_iff_xTilde_yTilde hθ, xTildeCoord_critOrbitPos, yTildeCoord_critOrbitPos]
  exact ⟨by positivity, rfl⟩

/-- `critOrbitPos E p q` lies in `allowedRegion (thetaCrit p q)`. -/
lemma critOrbitPos_mem_allowedRegion {E : ℝ} (hE : 0 ≤ E) {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    critOrbitPos E p q ∈ allowedRegion (thetaCrit p q) :=
  Or.inl (wallA_subset_regionQA _ (critOrbitPos_mem_wallA hE hp hq))

/-- Equal energy split: `Hx (thetaCrit p q) (critOrbitInit E p q) = E / 2`. -/
theorem Hx_critOrbitInit {E : ℝ} (hE : 0 ≤ E) {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    Hx (thetaCrit p q) (critOrbitInit E p q) = E / 2 := by
  have hc := (cos_pos_of_mem_Ioo_pi_div_two (thetaCrit_mem_Ioo hp hq)).ne'
  have hden : (p : ℝ) + q ≠ 0 := by positivity
  rw [Hx_def, critOrbitInit_def, uTildeCoord_critOrbitVel, xTildeCoord_critOrbitPos, mul_pow,
    Real.sq_sqrt hE]; field_simp [hc, hden]; ring

/-- Equal energy split: `Hy (thetaCrit p q) (critOrbitInit E p q) = E / 2`. -/
theorem Hy_critOrbitInit {E : ℝ} (hE : 0 ≤ E) (p q : ℕ) :
    Hy (thetaCrit p q) (critOrbitInit E p q) = E / 2 := by
  rw [Hy_def, critOrbitInit_def, wTildeCoord_critOrbitVel, yTildeCoord_critOrbitPos,
    Real.sq_sqrt hE, zero_mul, add_zero]

/-- Total energy: `billiardH (critOrbitInit E p q) = E`. -/
theorem billiardH_critOrbitInit {E : ℝ} (hE : 0 ≤ E) {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    billiardH (critOrbitInit E p q) = E := by
  rw [billiardH_eq_Hx_add_Hy (thetaCrit p q), Hx_critOrbitInit hE hp hq, Hy_critOrbitInit hE]; ring

/-- At `t = 0`, `bounceTrajW (thetaCrit p q) (critOrbitInit E p q) 0` recovers `critOrbitInit`. -/
theorem bounceTrajW_critOrbitInit_zero {E : ℝ} (hE : 0 < E) {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    bounceTrajW (thetaCrit p q) (critOrbitInit E p q) 0 = critOrbitInit E p q := by
  have hθ := thetaCrit_mem_Ioo hp hq
  have hc := cos_pos_of_mem_Ioo_pi_div_two hθ; have hs := sin_pos_of_mem_Ioo_pi_div_two hθ
  refine Prod.ext (bounceTrajW_zero_pos hθ (critOrbitPos_mem_allowedRegion hE.le hp hq)) ?_
  rw [bounceTrajW_def, bounceVel1D_zero_of_pos hc
      (z₀ := xTildeCoord (thetaCrit p q) (critOrbitInit E p q).1)
      (by rw [critOrbitInit_def, xTildeCoord_critOrbitPos]; positivity)
      (by rw [Hx_def, mul_comm (Real.cos _)]),
    bounceVel1D_zero_of_nonneg hs
      (z₀ := yTildeCoord (thetaCrit p q) (critOrbitInit E p q).1)
      (by rw [critOrbitInit_def, yTildeCoord_critOrbitPos])
      (by rw [critOrbitInit_def, wTildeCoord_critOrbitVel]; exact Real.sqrt_nonneg E)
      (by rw [Hy_def, mul_comm (Real.sin _)]), ← plane_eq_uTilde_wTilde]

/-- Period of the `(p, q)`-periodic orbit at energy `E`: $T = q \tau_x = 2\sqrt{E(p^2 + q^2)}$. -/
noncomputable def critPeriod (E : ℝ) (p q : ℕ) : ℝ :=
  (q : ℝ) * bouncePeriod (Real.cos (thetaCrit p q)) (E / 2)

/-- Definitional unfolding of `critPeriod`. -/
lemma critPeriod_def (E : ℝ) (p q : ℕ) :
    critPeriod E p q = (q : ℝ) * bouncePeriod (Real.cos (thetaCrit p q)) (E / 2) := rfl

/-- Positivity of `critPeriod E p q` when `0 < E`, `0 < p`, `0 < q`. -/
lemma critPeriod_pos {E : ℝ} (hE : 0 < E) {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    0 < critPeriod E p q :=
  mul_pos (Nat.cast_pos.2 hq)
    (bouncePeriod_pos (cos_pos_of_mem_Ioo_pi_div_two (thetaCrit_mem_Ioo hp hq)) (half_pos hE))

/-- Commensurability $q \tau_x = p \tau_y$: `critPeriod E p q` equals `p` times `τ_y`. -/
lemma critPeriod_eq_mul_sin (E : ℝ) {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    critPeriod E p q = (p : ℝ) * bouncePeriod (Real.sin (thetaCrit p q)) (E / 2) := by
  have hθ := thetaCrit_mem_Ioo hp hq
  have hc := (cos_pos_of_mem_Ioo_pi_div_two hθ).ne'
  have hs := (sin_pos_of_mem_Ioo_pi_div_two hθ).ne'
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hq.ne'
  have hcross : (q : ℝ) * Real.sin (thetaCrit p q) = (p : ℝ) * Real.cos (thetaCrit p q) := by
    have htan : Real.sin (thetaCrit p q) / Real.cos (thetaCrit p q) = (p : ℝ) / q := by
      rw [← Real.tan_eq_sin_div_cos, tan_thetaCrit]
    field_simp [hc, hqR] at htan; linarith
  rw [critPeriod_def, bouncePeriod_def, bouncePeriod_def, show 2 * (E / 2) = E by ring]
  field_simp [hc, hs]; linear_combination Real.sqrt E * hcross

/-- Explicit closed form `critPeriod E p q = 2 * √E * √(p² + q²)` for `0 < q`. -/
lemma critPeriod_eq (E : ℝ) (p : ℕ) {q : ℕ} (hq : 0 < q) :
    critPeriod E p q = 2 * Real.sqrt E * Real.sqrt ((p : ℝ) ^ 2 + q ^ 2) := by
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hq.ne'
  have hsq : Real.sqrt ((p : ℝ) ^ 2 + q ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  rw [critPeriod_def, bouncePeriod_def, show 2 * (E / 2) = E by ring, cos_thetaCrit hq]
  field_simp [hqR, hsq]

/-- Periodicity of the `(p, q)` orbit for all `t : ℝ`. -/
theorem critOrbit_periodic {E : ℝ} (hE : 0 < E) {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (t : ℝ) :
    bounceTrajW (thetaCrit p q) (critOrbitInit E p q) (t + critPeriod E p q) =
      bounceTrajW (thetaCrit p q) (critOrbitInit E p q) t := by
  have hHx := Hx_critOrbitInit hE.le hp hq; have hHy := Hy_critOrbitInit hE.le p q
  refine bounceTrajW_add_period (thetaCrit_mem_Ioo hp hq) (hHx ▸ half_pos hE) (hHy ▸ half_pos hE)
    ⟨(q : ℤ), by rw [hHx, critPeriod_def]; simp⟩
    ⟨(p : ℤ), by rw [hHy, critPeriod_eq_mul_sin E hp hq]; simp⟩ t

/-- Initial $\tilde{y}$-bounce phase offset of `critOrbitInit` is `0`. -/
lemma bouncePhase0_critOrbit_y {E : ℝ} (hE : 0 ≤ E) (p q : ℕ) :
    bouncePhase0 (Real.sin (thetaCrit p q)) (Hy (thetaCrit p q) (critOrbitInit E p q))
      (wTildeCoord (thetaCrit p q) (critOrbitInit E p q).2) = 0 := by
  rw [Hy_critOrbitInit hE, critOrbitInit_def, wTildeCoord_critOrbitVel, bouncePhase0_def,
    show 2 * (E / 2) = E by ring, sub_self, zero_div]

/-- Initial $\tilde{x}$-bounce phase offset of `critOrbitInit` is `(p / (p + q)) * τ_x`. -/
lemma bouncePhase0_critOrbit_x {E : ℝ} (hE : 0 ≤ E) {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    bouncePhase0 (Real.cos (thetaCrit p q)) (Hx (thetaCrit p q) (critOrbitInit E p q))
      (uTildeCoord (thetaCrit p q) (critOrbitInit E p q).2) =
      ((p : ℝ) / (p + q)) * bouncePeriod (Real.cos (thetaCrit p q)) (E / 2) := by
  have hc := (cos_pos_of_mem_Ioo_pi_div_two (thetaCrit_mem_Ioo hp hq)).ne'
  have hden : (p : ℝ) + q ≠ 0 := by positivity
  rw [Hx_critOrbitInit hE hp hq, critOrbitInit_def, uTildeCoord_critOrbitVel, bouncePhase0_def,
    bouncePeriod_def, show 2 * (E / 2) = E by ring]
  field_simp [hc, hden]; ring

/-- Times at which `critOrbitInit` hits `wallA (thetaCrit p q)`: integer multiples of `τ_y`. -/
theorem critOrbit_mem_wallA_iff {E : ℝ} (hE : 0 < E) {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (t : ℝ) :
    (bounceTrajW (thetaCrit p q) (critOrbitInit E p q) t).1 ∈ wallA (thetaCrit p q) ↔
      ∃ m : ℤ, t = (m : ℝ) * bouncePeriod (Real.sin (thetaCrit p q)) (E / 2) := by
  have hHy := Hy_critOrbitInit hE.le p q
  rw [bounceTrajW_mem_wallA_iff (thetaCrit_mem_Ioo hp hq)
      (critOrbitPos_mem_allowedRegion hE.le hp hq) (hHy ▸ half_pos hE),
    bouncePhase0_critOrbit_y hE.le, add_zero, hHy]

/-- Times at which `critOrbitInit` hits `wallB (thetaCrit p q)`: `(k - p / (p + q)) * τ_x`. -/
theorem critOrbit_mem_wallB_iff {E : ℝ} (hE : 0 < E) {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (t : ℝ) :
    (bounceTrajW (thetaCrit p q) (critOrbitInit E p q) t).1 ∈ wallB (thetaCrit p q) ↔
      ∃ k : ℤ,
        t = ((k : ℝ) - (p : ℝ) / (p + q)) * bouncePeriod (Real.cos (thetaCrit p q)) (E / 2) := by
  have hHx := Hx_critOrbitInit hE.le hp hq
  rw [bounceTrajW_mem_wallB_iff (thetaCrit_mem_Ioo hp hq)
      (critOrbitPos_mem_allowedRegion hE.le hp hq) (hHx ▸ half_pos hE),
    bouncePhase0_critOrbit_x hE.le hp hq, hHx]
  constructor <;> rintro ⟨k, hk⟩ <;> exact ⟨k, by linarith⟩

private lemma bouncePeriod_cos_thetaCrit_eq (E : ℝ) (p : ℕ) {q : ℕ} (hq : 0 < q) :
    bouncePeriod (Real.cos (thetaCrit p q)) (E / 2) = critPeriod E p q / q := by
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hq.ne'
  rw [critPeriod_def]; field_simp [hqR]

private lemma bouncePeriod_sin_thetaCrit_eq (E : ℝ) {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    bouncePeriod (Real.sin (thetaCrit p q)) (E / 2) = critPeriod E p q / p := by
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne'
  rw [critPeriod_eq_mul_sin E hp hq]; field_simp [hpR]

/-- Vertex avoidance: when `Nat.Coprime p q`, `0 < p`, `0 < q`, `0 < E`, the `(p, q)`-periodic
orbit never touches the wedge vertex `0`. -/
theorem critOrbit_ne_zero {E : ℝ} (hE : 0 < E) {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hcop : Nat.Coprime p q) (t : ℝ) :
    (bounceTrajW (thetaCrit p q) (critOrbitInit E p q) t).1 ≠ 0 := by
  intro ht0
  obtain ⟨m, hm⟩ := (critOrbit_mem_wallA_iff hE hp hq t).1 (ht0 ▸ zero_mem_wallA _)
  obtain ⟨k, hk⟩ := (critOrbit_mem_wallB_iff hE hp hq t).1 (ht0 ▸ zero_mem_wallB _)
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne'
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hq.ne'; have hpqR : (p : ℝ) + q ≠ 0 := by positivity
  have heqR : (m : ℝ) / p = ((k : ℝ) - (p : ℝ) / (p + q)) / q := by
    apply mul_right_cancel₀ (critPeriod_pos hE hp hq).ne'
    calc ((m : ℝ) / p) * critPeriod E p q = (m : ℝ) * (critPeriod E p q / p) := by ring
      _ = ((k : ℝ) - (p : ℝ) / (p + q)) * (critPeriod E p q / q) := by
          rw [← bouncePeriod_sin_thetaCrit_eq E hp hq, ← bouncePeriod_cos_thetaCrit_eq E p hq,
            ← hm, hk]
      _ = (((k : ℝ) - (p : ℝ) / (p + q)) / q) * critPeriod E p q := by ring
  have hZ : (k * (p : ℤ) - m * (q : ℤ)) * ((p + q : ℕ) : ℤ) = ((p ^ 2 : ℕ) : ℤ) := by
    exact_mod_cast (by push_cast; field_simp [hpR, hqR, hpqR] at heqR; linarith :
      ((k * (p : ℤ) - m * (q : ℤ)) * ((p + q : ℕ) : ℤ) : ℝ) = ((p ^ 2 : ℕ) : ℝ))
  have hdvd : p + q ∣ p ^ 2 := ⟨(k * (p : ℤ) - m * (q : ℤ)).natAbs, by
    have habs := congrArg Int.natAbs hZ
    rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast, mul_comm] at habs; exact habs.symm⟩
  have h1 : p + q = 1 := (Nat.gcd_eq_left hdvd).symm.trans
    ((by simpa [add_comm] using Nat.coprime_add_self_left.2 hcop.symm :
      Nat.Coprime (p + q) p).pow_right 2).gcd_eq_one
  omega

/-- Exact characterization of `wallA` hit times in `(0, critPeriod E p q]`. -/
theorem critOrbit_wallA_hits_Ioc {E : ℝ} (hE : 0 < E) {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    {t ∈ Set.Ioc 0 (critPeriod E p q) |
        (bounceTrajW (thetaCrit p q) (critOrbitInit E p q) t).1 ∈ wallA (thetaCrit p q)} =
      Set.range (fun j : Fin p =>
        (((j : ℕ) + 1 : ℕ) : ℝ) * bouncePeriod (Real.sin (thetaCrit p q)) (E / 2)) := by
  have hτy := bouncePeriod_pos (sin_pos_of_mem_Ioo_pi_div_two (thetaCrit_mem_Ioo hp hq))
    (half_pos hE)
  ext t; simp only [Set.mem_ofPred_eq, Set.mem_Ioc, Set.mem_range,
    critOrbit_mem_wallA_iff hE hp hq, critPeriod_eq_mul_sin E hp hq]
  constructor
  · rintro ⟨⟨ht0, htT⟩, m, rfl⟩
    have hm_pos : 0 < m := by exact_mod_cast (by nlinarith : (0 : ℝ) < m)
    have hm_le : m ≤ p := by exact_mod_cast (mul_le_mul_iff_left₀ hτy).1 htT
    exact ⟨⟨(m - 1).toNat, by omega⟩,
      congrArg (· * _) (by exact_mod_cast (by omega : (m - 1).toNat + 1 = m))⟩
  · rintro ⟨j, rfl⟩
    exact ⟨⟨mul_pos (Nat.cast_pos.2 (Nat.succ_pos _)) hτy,
      mul_le_mul_of_nonneg_right (by exact_mod_cast j.isLt) hτy.le⟩, ((j : ℕ) + 1 : ℤ), rfl⟩

/-- Exact characterization of `wallB` hit times in `(0, critPeriod E p q]`. -/
theorem critOrbit_wallB_hits_Ioc {E : ℝ} (hE : 0 < E) {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    {t ∈ Set.Ioc 0 (critPeriod E p q) |
        (bounceTrajW (thetaCrit p q) (critOrbitInit E p q) t).1 ∈ wallB (thetaCrit p q)} =
      Set.range (fun j : Fin q =>
        ((((j : ℕ) + 1 : ℕ) : ℝ) - (p : ℝ) / (p + q)) *
          bouncePeriod (Real.cos (thetaCrit p q)) (E / 2)) := by
  have hτx := bouncePeriod_pos (cos_pos_of_mem_Ioo_pi_div_two (thetaCrit_mem_Ioo hp hq))
    (half_pos hE)
  set r : ℝ := (p : ℝ) / (p + q)
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have hr_lt : r < 1 := by
    dsimp [r]; rw [div_lt_one (by positivity)]; linarith [show (0 : ℝ) < q from Nat.cast_pos.2 hq]
  ext t; simp only [Set.mem_ofPred_eq, Set.mem_Ioc, Set.mem_range,
    critOrbit_mem_wallB_iff hE hp hq, critPeriod_def]
  constructor
  · rintro ⟨⟨ht0, htT⟩, k, rfl⟩
    have hkr : r < (k : ℝ) := by
      by_contra hle; push Not at hle
      have := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hle) hτx.le; linarith
    have hk0 : (0 : ℤ) < k := by exact_mod_cast lt_trans hr_pos hkr
    have hk_le : k ≤ q := Int.lt_add_one_iff.1 (by exact_mod_cast
      (by push_cast; linarith [(mul_le_mul_iff_left₀ hτx).1 htT] : (k : ℝ) < ((q + 1 : ℤ) : ℝ)))
    exact ⟨⟨(k - 1).toNat, by omega⟩,
      congrArg (fun x : ℝ => (x - r) * _) (by exact_mod_cast (by omega : (k - 1).toNat + 1 = k))⟩
  · rintro ⟨j, rfl⟩
    have hj1 : (1 : ℝ) ≤ (((j : ℕ) + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (j : ℕ)
    have hjq : (((j : ℕ) + 1 : ℕ) : ℝ) ≤ q := by exact_mod_cast j.isLt
    exact ⟨⟨mul_pos (by linarith) hτx, mul_le_mul_of_nonneg_right (by linarith) hτx.le⟩, _, rfl⟩

/-- Exact number of collisions on `wallA` in `(0, critPeriod E p q]` equals `p`. -/
theorem critOrbit_wallA_hits_ncard {E : ℝ} (hE : 0 < E) {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    {t ∈ Set.Ioc 0 (critPeriod E p q) |
      (bounceTrajW (thetaCrit p q) (critOrbitInit E p q) t).1 ∈ wallA (thetaCrit p q)}.ncard =
      p := by
  have hτy := bouncePeriod_pos (sin_pos_of_mem_Ioo_pi_div_two (thetaCrit_mem_Ioo hp hq))
    (half_pos hE)
  rw [critOrbit_wallA_hits_Ioc hE hp hq, Set.ncard_range_of_injective (fun i j hij =>
    Fin.ext (Nat.succ.inj (by exact_mod_cast mul_right_cancel₀ hτy.ne' hij))), Nat.card_fin]

/-- Exact number of collisions on `wallB` in `(0, critPeriod E p q]` equals `q`. -/
theorem critOrbit_wallB_hits_ncard {E : ℝ} (hE : 0 < E) {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    {t ∈ Set.Ioc 0 (critPeriod E p q) |
      (bounceTrajW (thetaCrit p q) (critOrbitInit E p q) t).1 ∈ wallB (thetaCrit p q)}.ncard =
      q := by
  have hτx := bouncePeriod_pos (cos_pos_of_mem_Ioo_pi_div_two (thetaCrit_mem_Ioo hp hq))
    (half_pos hE)
  rw [critOrbit_wallB_hits_Ioc hE hp hq, Set.ncard_range_of_injective (fun i j hij =>
    Fin.ext (Nat.succ.inj (by exact_mod_cast (by linarith [mul_right_cancel₀ hτx.ne' hij] :
      (((i : ℕ) + 1 : ℕ) : ℝ) = (((j : ℕ) + 1 : ℕ) : ℝ))))), Nat.card_fin]

/-- Total number of wall collisions on `wedge (thetaCrit p q)` in `(0, critPeriod E p q]` is
`p + q`. -/
theorem critOrbit_wedge_hits_ncard {E : ℝ} (hE : 0 < E) {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hcop : Nat.Coprime p q) :
    {t ∈ Set.Ioc 0 (critPeriod E p q) |
      (bounceTrajW (thetaCrit p q) (critOrbitInit E p q) t).1 ∈ wedge (thetaCrit p q)}.ncard =
      p + q := by
  have hθ := thetaCrit_mem_Ioo hp hq
  let A : Set ℝ := {t ∈ Set.Ioc 0 (critPeriod E p q) |
    (bounceTrajW (thetaCrit p q) (critOrbitInit E p q) t).1 ∈ wallA (thetaCrit p q)}
  let B : Set ℝ := {t ∈ Set.Ioc 0 (critPeriod E p q) |
    (bounceTrajW (thetaCrit p q) (critOrbitInit E p q) t).1 ∈ wallB (thetaCrit p q)}
  have hAB : {t ∈ Set.Ioc 0 (critPeriod E p q) |
      (bounceTrajW (thetaCrit p q) (critOrbitInit E p q) t).1 ∈ wedge (thetaCrit p q)} = A ∪ B := by
    ext t; simp only [A, B, Set.mem_union, Set.mem_ofPred_eq, mem_wedge_iff]; tauto
  have hdisj : Disjoint A B := Set.disjoint_iff.2 fun t ⟨⟨_, htA⟩, ⟨_, htB⟩⟩ => by
    have hmem : (bounceTrajW (thetaCrit p q) (critOrbitInit E p q) t).1 ∈
        wallA (thetaCrit p q) ∩ wallB (thetaCrit p q) := ⟨htA, htB⟩
    rw [wallA_inter_wallB hθ, Set.mem_singleton_iff] at hmem
    exact critOrbit_ne_zero hE hp hq hcop t hmem
  rw [hAB, Set.ncard_union_eq hdisj
      (by dsimp [A]; rw [critOrbit_wallA_hits_Ioc hE hp hq]; exact Set.finite_range _)
      (by dsimp [B]; rw [critOrbit_wallB_hits_Ioc hE hp hq]; exact Set.finite_range _),
    critOrbit_wallA_hits_ncard hE hp hq, critOrbit_wallB_hits_ncard hE hp hq]

/-- Period minimality: when `Nat.Coprime p q`, every positive period `P` is a multiple of
`critPeriod E p q`. -/
theorem critOrbit_minimal_period {E : ℝ} (hE : 0 < E) {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hcop : Nat.Coprime p q) {P : ℝ} (hP : 0 < P)
    (hper : ∀ t : ℝ, bounceTrajW (thetaCrit p q) (critOrbitInit E p q) (t + P) =
      bounceTrajW (thetaCrit p q) (critOrbitInit E p q) t) :
    (∃ n : ℕ, 1 ≤ n ∧ P = (n : ℝ) * critPeriod E p q) ∧ critPeriod E p q ≤ P := by
  have hθ := thetaCrit_mem_Ioo hp hq
  have hHx := Hx_critOrbitInit hE.le hp hq; have hHy := Hy_critOrbitInit hE.le p q
  obtain ⟨⟨k, hk⟩, ⟨m, hm⟩⟩ :=
    (bounceTrajW_periodic_iff hθ (hHx ▸ half_pos hE) (hHy ▸ half_pos hE) P).1 hper
  rw [hHx] at hk; rw [hHy] at hm
  have hτx := bouncePeriod_pos (cos_pos_of_mem_Ioo_pi_div_two hθ) (half_pos hE)
  have hτy := bouncePeriod_pos (sin_pos_of_mem_Ioo_pi_div_two hθ) (half_pos hE)
  have hk_pos : 0 < k := by exact_mod_cast (by nlinarith : (0 : ℝ) < k)
  have hm_pos : 0 < m := by exact_mod_cast (by nlinarith : (0 : ℝ) < m)
  have hk_nat : (k.natAbs : ℝ) = k := by rw [← Int.cast_natCast, Int.natAbs_of_nonneg hk_pos.le]
  have hm_nat : (m.natAbs : ℝ) = m := by rw [← Int.cast_natCast, Int.natAbs_of_nonneg hm_pos.le]
  have hTpos := critPeriod_pos hE hp hq
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne'
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hq.ne'
  have hkp_mq : k.natAbs * p = m.natAbs * q := by
    have hmul_T : ((k : ℝ) / q) * critPeriod E p q = ((m : ℝ) / p) * critPeriod E p q := by
      calc ((k : ℝ) / q) * critPeriod E p q = (k : ℝ) * (critPeriod E p q / q) := by ring
        _ = (m : ℝ) * (critPeriod E p q / p) := by
            rw [← bouncePeriod_cos_thetaCrit_eq E p hq, ← bouncePeriod_sin_thetaCrit_eq E hp hq,
              ← hk, ← hm]
        _ = ((m : ℝ) / p) * critPeriod E p q := by ring
    have hR : (k : ℝ) * p = (m : ℝ) * q := by
      have h2 := mul_right_cancel₀ hTpos.ne' hmul_T; field_simp [hpR, hqR] at h2; linarith
    rw [← hk_nat, ← hm_nat] at hR; exact_mod_cast hR
  obtain ⟨n, hn⟩ := hcop.symm.dvd_of_dvd_mul_right ⟨m.natAbs, by rw [hkp_mq, mul_comm]⟩
  have hn_pos : 1 ≤ n := Nat.pos_of_ne_zero (right_ne_zero_of_mul (by rw [← hn]; omega))
  have hP_eq : P = (n : ℝ) * critPeriod E p q := by
    rw [hk, ← hk_nat, hn, critPeriod_def]; push_cast; ring
  exact ⟨⟨n, hn_pos, hP_eq⟩, hP_eq ▸ le_mul_of_one_le_left hTpos.le (by exact_mod_cast hn_pos)⟩

/-- First cross-wall hit of `critOrbitInit E p q` on `wallB (thetaCrit p q)`. -/
theorem critOrbit_first_hit_wallB {E : ℝ} (hE : 0 < E) {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    let θ := thetaCrit p q
    let t₁ := flightTimeFB E θ (critOrbitVel E p q)
    0 < t₁ ∧
    t₁ = ((q : ℝ) / (p + q)) * bouncePeriod (Real.cos θ) (E / 2) ∧
    t₁ ∈ Set.Ioc 0 (critPeriod E p q) ∧
    (bounceTrajW θ (critOrbitInit E p q) t₁).1 ∈ wallB θ ∧
    (bounceTrajW θ (critOrbitInit E p q) t₁).1 ≠ 0 := by
  intro θ t₁
  have hθ := thetaCrit_mem_Ioo hp hq; have hc := cos_pos_of_mem_Ioo_pi_div_two hθ
  have hτx := bouncePeriod_pos hc (half_pos hE)
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne'
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hq.ne'; have hpqR : (p : ℝ) + q ≠ 0 := by positivity
  have hp_repr := basisW_repr_smul_erW_add_smul_eθW θ
    (Real.sqrt E * (((q : ℝ) - p) / (q + p))) (Real.sqrt E)
  have ht₁_eq : t₁ = ((q : ℝ) / (p + q)) * bouncePeriod (Real.cos θ) (E / 2) := by
    dsimp [t₁, θ, critOrbitVel_def]
    rw [flightTimeFB_def, hp_repr.1, hp_repr.2,
      show 2 * E - Real.sqrt E ^ 2 = E by rw [Real.sq_sqrt hE.le]; ring,
      bouncePeriod_def, show 2 * (E / 2) = E by ring]; field_simp [hc.ne', hpqR]; ring
  have ht₁_le : t₁ ≤ critPeriod E p q := by
    rw [ht₁_eq, critPeriod_def]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).2
      (le_mul_of_one_le_right (Nat.cast_nonneg q) (by exact_mod_cast (by omega : 1 ≤
        p + q)))) hτx.le
  have hwallB : (bounceTrajW θ (critOrbitInit E p q) t₁).1 ∈ wallB θ :=
    (critOrbit_mem_wallB_iff hE hp hq t₁).2
      ⟨1, by rw [ht₁_eq]; congr 1; push_cast; field_simp [hpqR]; ring⟩
  have hne0 : (bounceTrajW θ (critOrbitInit E p q) t₁).1 ≠ 0 := by
    intro ht0
    obtain ⟨m, hm⟩ := (critOrbit_mem_wallA_iff hE hp hq t₁).1 (ht0 ▸ zero_mem_wallA _)
    have heqR : (m : ℝ) / p = 1 / ((p : ℝ) + q) := by
      apply mul_right_cancel₀ (critPeriod_pos hE hp hq).ne'
      calc ((m : ℝ) / p) * critPeriod E p q = (m : ℝ) * (critPeriod E p q / p) := by ring
        _ = t₁ := by rw [← bouncePeriod_sin_thetaCrit_eq E hp hq, ← hm]
        _ = ((q : ℝ) / (p + q)) * (critPeriod E p q / q) := by
            rw [ht₁_eq, ← bouncePeriod_cos_thetaCrit_eq E p hq]
        _ = (1 / ((p : ℝ) + q)) * critPeriod E p q := by field_simp [hqR, hpqR]
    have hZ : m * ((p : ℤ) + q) = p := by exact_mod_cast
      (by push_cast; field_simp [hpR, hpqR] at heqR; linarith : ((m * ((p : ℤ) + q) : ℤ) : ℝ) = p)
    rcases le_or_gt m 0 with hm0 | hm1 <;> nlinarith
  exact ⟨by rw [ht₁_eq]; positivity, ht₁_eq, ⟨by rw [ht₁_eq]; positivity, ht₁_le⟩, hwallB, hne0⟩

/-- Explicit non-vacuity witness for the coprime `(1, 2)` periodic orbit at `E = 1`. -/
theorem critOrbit_coprime_one_two_witness :
    let θ := thetaCrit 1 2
    let z₀ := critOrbitInit 1 1 2
    let T := critPeriod 1 1 2
    θ ∈ Set.Ioo 0 (Real.pi / 2) ∧ z₀.1 ∈ wallA θ ∧ T = 2 * Real.sqrt 5 ∧
    (∀ t : ℝ, bounceTrajW θ z₀ (t + T) = bounceTrajW θ z₀ t) ∧
    (∀ t : ℝ, (bounceTrajW θ z₀ t).1 ≠ 0) ∧
    {t ∈ Set.Ioc 0 T | (bounceTrajW θ z₀ t).1 ∈ wallA θ}.ncard = 1 ∧
    {t ∈ Set.Ioc 0 T | (bounceTrajW θ z₀ t).1 ∈ wallB θ}.ncard = 2 ∧
    {t ∈ Set.Ioc 0 T | (bounceTrajW θ z₀ t).1 ∈ wedge θ}.ncard = 3 ∧
    (∀ P : ℝ, 0 < P → (∀ t : ℝ, bounceTrajW θ z₀ (t + P) = bounceTrajW θ z₀ t) →
      (∃ n : ℕ, 1 ≤ n ∧ P = (n : ℝ) * T) ∧ T ≤ P) := by
  intro θ z₀ T; have hcop : Nat.Coprime 1 2 := by decide
  exact ⟨thetaCrit_mem_Ioo one_pos two_pos, critOrbitPos_mem_wallA zero_le_one one_pos two_pos,
    by dsimp [T]; rw [critPeriod_eq 1 1 two_pos]; norm_num,
    critOrbit_periodic one_pos one_pos two_pos, critOrbit_ne_zero one_pos one_pos two_pos hcop,
    critOrbit_wallA_hits_ncard one_pos one_pos two_pos,
    critOrbit_wallB_hits_ncard one_pos one_pos two_pos,
    critOrbit_wedge_hits_ncard one_pos one_pos two_pos hcop,
    fun P hP hper => critOrbit_minimal_period one_pos one_pos two_pos hcop hP hper⟩

/-- For `p = 1, q = 1`, `critOrbitInit E 1 1` matches the perpendicular period-2 initial state. -/
theorem critOrbitInit_one_one (E : ℝ) :
    critOrbitInit E 1 1 =
      (perpBounceInitPos E (Real.pi / 4), perpBounceInitVel E (Real.pi / 4)) := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [critOrbitInit_def, critOrbitPos_def, critOrbitVel_def, perpBounceInitPos_def,
    perpBounceInitVel_def, thetaCrit_self one_pos]
  simp only [Nat.cast_one, sub_self, zero_div, mul_zero, zero_smul, zero_add]
  refine Prod.ext (congrArg (· • erW (Real.pi / 4)) ?_) (congrArg (· • eθW (Real.pi / 4)) ?_)
  · rw [Real.cos_pi_div_four]; field_simp; rw [h2]; ring
  · rw [Real.sin_pi_div_four, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    calc Real.sqrt E = Real.sqrt E * Real.sqrt 2 ^ 2 / 2 := by rw [h2]; ring
      _ = Real.sqrt 2 * Real.sqrt E * (Real.sqrt 2 / 2) := by ring

/-- `Hx` energy of `(perpBounceInitPos E θ, perpBounceInitVel E θ)` is `E cos² θ`. -/
lemma Hx_perpBounce (E θ : ℝ) :
    Hx θ (perpBounceInitPos E θ, perpBounceInitVel E θ) = E * Real.cos θ ^ 2 := by
  rw [Hx_def, perpBounceInitPos_def, perpBounceInitVel_def,
    show uTildeCoord θ ((Real.sqrt (2 * E) * Real.sin θ) • eθW θ) = 0 by
      simpa using uTildeCoord_smul_erW_add_smul_eθW θ 0 _,
    show xTildeCoord θ ((E * Real.cos θ) • erW θ) = E * Real.cos θ by
      simpa using xTildeCoord_smul_erW_add_smul_eθW θ _ 0]; ring

/-- `Hy` energy of `(perpBounceInitPos E θ, perpBounceInitVel E θ)` is `E sin² θ`. -/
lemma Hy_perpBounce {E : ℝ} (hE : 0 ≤ E) (θ : ℝ) :
    Hy θ (perpBounceInitPos E θ, perpBounceInitVel E θ) = E * Real.sin θ ^ 2 := by
  rw [Hy_def, perpBounceInitPos_def, perpBounceInitVel_def,
    show wTildeCoord θ ((Real.sqrt (2 * E) * Real.sin θ) • eθW θ) =
      Real.sqrt (2 * E) * Real.sin θ by simpa using wTildeCoord_smul_erW_add_smul_eθW θ 0 _,
    show yTildeCoord θ ((E * Real.cos θ) • erW θ) = 0 by
      simpa using yTildeCoord_smul_erW_add_smul_eθW θ _ 0, mul_pow, Real.sq_sqrt (by linarith)]
  ring

/-- Decoupled energy equipartition `Hx = Hy` on the perpendicular period-2 orbit iff `θ = π / 4`. -/
theorem Hx_perpBounce_eq_Hy_iff {E : ℝ} (hE : 0 < E) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    Hx θ (perpBounceInitPos E θ, perpBounceInitVel E θ) =
      Hy θ (perpBounceInitPos E θ, perpBounceInitVel E θ) ↔ θ = Real.pi / 4 := by
  rw [Hx_perpBounce, Hy_perpBounce hE.le, mul_right_inj' hE.ne',
    sq_eq_sq₀ (cos_pos_of_mem_Ioo_pi_div_two hθ).le (sin_pos_of_mem_Ioo_pi_div_two hθ).le,
    eq_comm, sin_eq_cos_iff_eq_pi_div_four hθ]

private lemma perpBounce_period_and_phase {g s E : ℝ} (hs : 0 ≤ s) (hE : 0 ≤ E) :
    bouncePeriod g (E * s ^ 2) = 2 * Real.sqrt (2 * E) * (s / g) ∧
    bouncePhase0 g (E * s ^ 2) (Real.sqrt (2 * E) * s) = 0 ∧
    bouncePhase0 g (E * s ^ 2) 0 = Real.sqrt (2 * E) * (s / g) := by
  have hsq : Real.sqrt (2 * (E * s ^ 2)) = Real.sqrt (2 * E) * s := by
    rw [← mul_assoc, Real.sqrt_mul (by positivity), Real.sqrt_sq hs]
  exact ⟨by rw [bouncePeriod_def, hsq]; ring, by rw [bouncePhase0_def, hsq, sub_self, zero_div],
    by rw [bouncePhase0_def, hsq, sub_zero]; ring⟩

/-- Across all `θ ∈ (0, π / 2)`, the perpendicular orbit has period `2 √(2E)` and avoids `0`. -/
theorem perpBounce_traj_periodic {E : ℝ} (hE : 0 < E) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    let zP := (perpBounceInitPos E θ, perpBounceInitVel E θ)
    bouncePeriod (Real.cos θ) (Hx θ zP) = 2 * Real.sqrt (2 * E) ∧
    bouncePeriod (Real.sin θ) (Hy θ zP) = 2 * Real.sqrt (2 * E) ∧
    (∀ t : ℝ, bounceTrajW θ zP (t + 2 * Real.sqrt (2 * E)) = bounceTrajW θ zP t) ∧
    (∀ t : ℝ, (bounceTrajW θ zP t).1 ≠ 0) := by
  intro zP
  have hc := cos_pos_of_mem_Ioo_pi_div_two hθ; have hs := sin_pos_of_mem_Ioo_pi_div_two hθ
  have hHx := Hx_perpBounce E θ; have hHy := Hy_perpBounce hE.le θ
  obtain ⟨hτx0, _, hφx0⟩ := perpBounce_period_and_phase hc.le hE.le
  obtain ⟨hτy0, hφy0, _⟩ := perpBounce_period_and_phase hs.le hE.le
  have hτx : bouncePeriod (Real.cos θ) (Hx θ zP) = 2 * Real.sqrt (2 * E) := by
    rw [hHx, hτx0, div_self hc.ne', mul_one]
  have hτy : bouncePeriod (Real.sin θ) (Hy θ zP) = 2 * Real.sqrt (2 * E) := by
    rw [hHy, hτy0, div_self hs.ne', mul_one]
  have hHx_pos : 0 < Hx θ zP := by rw [hHx]; positivity
  have hHy_pos : 0 < Hy θ zP := by rw [hHy]; positivity
  refine ⟨hτx, hτy, fun t => bounceTrajW_add_period hθ hHx_pos hHy_pos
    ⟨1, by rw [hτx, Int.cast_one, one_mul]⟩ ⟨1, by rw [hτy, Int.cast_one, one_mul]⟩ t, ?_⟩
  intro t ht0
  have hx : xTildeCoord θ zP.1 = E * Real.cos θ :=
    by simpa [zP, perpBounceInitPos_def] using xTildeCoord_smul_erW_add_smul_eθW θ _ 0
  have hy : yTildeCoord θ zP.1 = 0 :=
    by simpa [zP, perpBounceInitPos_def] using yTildeCoord_smul_erW_add_smul_eθW θ _ 0
  have hreg : zP.1 ∈ allowedRegion θ :=
    (mem_allowedRegion_iff_xTilde_yTilde hθ _).2 ⟨by rw [hx]; positivity, hy.ge⟩
  obtain ⟨m, hm⟩ := (bounceTrajW_mem_wallA_iff hθ hreg hHy_pos t).1 (ht0 ▸ zero_mem_wallA _)
  obtain ⟨k, hk⟩ := (bounceTrajW_mem_wallB_iff hθ hreg hHx_pos t).1 (ht0 ▸ zero_mem_wallB _)
  rw [hHy, show wTildeCoord θ zP.2 = Real.sqrt (2 * E) * Real.sin θ by
      simpa [zP, perpBounceInitVel_def] using wTildeCoord_smul_erW_add_smul_eθW θ 0 _,
    hφy0, ← hHy, hτy, add_zero] at hm
  rw [hHx, show uTildeCoord θ zP.2 = 0 by
      simpa [zP, perpBounceInitVel_def] using uTildeCoord_smul_erW_add_smul_eθW θ 0 _,
    hφx0, div_self hc.ne', mul_one, ← hHx, hτx] at hk
  have heqZ : (m : ℤ) * 2 = 2 * k - 1 := by exact_mod_cast
    (mul_right_cancel₀ (Real.sqrt_pos.2 (by positivity) : 0 < Real.sqrt (2 * E)).ne'
      (by linarith) : (m : ℝ) * 2 = 2 * (k : ℝ) - 1)
  omega

end CriticalPeriodicOrbits

end Papers.arxiv_2206_04997
