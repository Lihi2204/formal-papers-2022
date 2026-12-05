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

public import Papers.arxiv_2206_04997.CollisionMaps
public import Papers.arxiv_2206_04997.BouncingFlow

/-!
# Fixed Points, Sliding-Wall Motion, and Perpendicular Period-2 Orbits

Fixed-point analysis of the same-wall and cross-wall collision maps, sliding-wall trajectories on
$\partial\mathcal{Q}_A$ and $\partial\mathcal{Q}_B$, characterization of the symmetric angle
$\theta = \pi / 4$ where the two cross-wall fixed points coalesce into a period-1 trajectory, and
the full phase-space perpendicular period-2 orbit for all $\theta \in (0, \pi / 2)$.

## Main declarations

- `basisW_repr_smul_erW_add_smul_eθW`, `basisBInward_repr_smul_eθW_add_smul_erW`: frame
  coordinate projections on wall-aligned linear combinations.
- `freeFlight_mapGA_witness`: explicit `Plane × Plane` realization witness for `freeFlight_mapGA`.
- `mapFA_fixed_iff`, `mapGAInward_fixed_iff`, `mapGAStrictR_fixed_iff`: same-wall fixed-point
  families `(c, 0)` corresponding to sliding along a wall.
- `fpFB`, `fpGBInward`, `fpPrintedGB`, `mapFBInward_fixed_iff`, `mapGBInward_fixed_iff`,
  `printedGB_fixed_iff`, `fpFB_realization`, `fpGBInward_realization`: unique cross-wall fixed
  points and their physical phase-space realizations.
- `slidingWallA_bounceTrajW`, `slidingWallB_bounceTrajW`, `slidingWallA_bounceTrajW_motion`,
  `slidingWallB_bounceTrajW_motion`: upward and downward sliding-wall trajectories along
  $\partial\mathcal{Q}_A$ and $\partial\mathcal{Q}_B$.
- `fpFB_fst_eq_zero_iff`, `fpFB_reversal_iff`, `fpGBInward_eq_fpFB_iff`,
  `mapGBInward_comp_mapFBInward_apply`, `mapGBInward_comp_mapFBInward_eq_self_iff`,
  `mapGBInward_comp_mapFBInward_sqrt_eq_self_iff`, `perpBounce_period_two`: $\theta = \pi / 4$
  period-1 characterization and perpendicular period-2 self-retracing orbits.

## Source correspondence

Corresponds to `manuscript_rowb_arxiv.tex` (`arXiv:2206.04997`),
Section 3.1 (–, lines 458–496).

## Source notes

- Comparing `mapGBInward` (physical inward-normal cross-wall map from $\partial\mathcal{Q}_B$ to
  $\partial\mathcal{Q}_A$) with the paper's `printedGB` shows `fpPrintedGB E θ = fpFB E θ`
  identically for all $\theta \in (0, \pi / 2)$, whereas the true physical fixed points satisfy
  `fpGBInward E θ = (-(fpFB E θ).1, (fpFB E θ).2)` and coincide if and only if
  $\theta = \pi / 4$.
-/

@[expose] public section

open scoped Real InnerProductSpace

namespace Papers.arxiv_2206_04997

section FrameHelpersAndWitness

private lemma plane_ext_basisW {θ : ℝ} {u v : Plane}
    (h0 : (basisW θ).repr u 0 = (basisW θ).repr v 0)
    (h1 : (basisW θ).repr u 1 = (basisW θ).repr v 1) : u = v := by
  apply (basisW θ).repr.injective
  ext i
  fin_cases i <;> assumption

private lemma mem_interior_of_basisW_pos {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) {q : Plane}
    (hx : 0 < (basisW θ).repr q 0) (hy : 0 < (basisW θ).repr q 1) :
    q ∈ allowedRegion θ \ wedge θ := by
  rw [← xTildeCoord_eq_basisW_repr_zero] at hx
  rw [← yTildeCoord_eq_basisW_repr_one] at hy
  rw [Set.mem_sdiff, mem_allowedRegion_iff_xTilde_yTilde hθ, mem_wedge_iff_xTilde_yTilde hθ]
  exact ⟨⟨hx.le, hy.le⟩, fun ⟨_, _, h⟩ => h.elim hx.ne' hy.ne'⟩

/-- Coordinate extraction in `basisW θ` on linear combinations of `erW θ` and `eθW θ`. -/
lemma basisW_repr_smul_erW_add_smul_eθW (θ a b : ℝ) :
    (basisW θ).repr (a • erW θ + b • eθW θ) 0 = a ∧
      (basisW θ).repr (a • erW θ + b • eθW θ) 1 = b := by
  rw [← xTildeCoord_eq_basisW_repr_zero, ← yTildeCoord_eq_basisW_repr_one]
  exact ⟨xTildeCoord_smul_erW_add_smul_eθW θ a b, yTildeCoord_smul_erW_add_smul_eθW θ a b⟩

/-- Coordinate extraction in `basisBInward θ` on linear combinations of `eθW θ` and `erW θ`. -/
lemma basisBInward_repr_smul_eθW_add_smul_erW (θ a b : ℝ) :
    (basisBInward θ).repr (a • eθW θ + b • erW θ) 0 = a ∧
      (basisBInward θ).repr (a • eθW θ + b • erW θ) 1 = b := by
  have h := basisW_repr_smul_erW_add_smul_eθW θ b a
  rw [add_comm (b • erW θ) (a • eθW θ)] at h
  exact ⟨by rw [basisBInward_repr_zero]; exact h.2, by rw [basisBInward_repr_one]; exact h.1⟩

/-- Non-degenerate phase-space witness on `Plane × Plane` instantiating `freeFlight_mapGA`
at `θ = π / 4`, `q₀ = 2 • eθW (π / 4)`, and `p₀ = 3 • eθW (π / 4) + erW (π / 4)`. -/
theorem freeFlight_mapGA_witness :
    ∃ (θ : ℝ) (q₀ p₀ : Plane),
      θ ∈ Set.Ioo 0 (Real.pi / 2) ∧ q₀ ∈ wallB θ ∧ q₀ ≠ 0 ∧
      0 < (basisBInward θ).repr p₀ 1 ∧
      ((basisBInward θ).repr p₀ 0 - 2 * (basisBInward θ).repr p₀ 1 * Real.tan θ) ^ 2 ≤
        2 * energy q₀ p₀ - (basisBInward θ).repr p₀ 1 ^ 2 ∧
      let T := flightTimeGA θ p₀
      0 < T ∧ (∀ t ∈ Set.Ioo 0 T, freeFlightPos q₀ p₀ t ∈ allowedRegion θ \ wedge θ) ∧
      freeFlightPos q₀ p₀ T ∈ wallB θ ∧
      ((basisBInward θ).repr (reflectWallB θ (freeFlightVel p₀ T)) 0,
        (basisBInward θ).repr (reflectWallB θ (freeFlightVel p₀ T)) 1) =
        mapGAInward θ ((basisBInward θ).repr p₀ 0, (basisBInward θ).repr p₀ 1) ∧
      ((basisR (Real.pi - θ)).repr (reflectWallB θ (freeFlightVel p₀ T)) 0,
        (basisR (Real.pi - θ)).repr (reflectWallB θ (freeFlightVel p₀ T)) 1) =
        mapGAStrictR θ ((basisR (Real.pi - θ)).repr p₀ 0, (basisR (Real.pi - θ)).repr p₀ 1) ∧
      energy (freeFlightPos q₀ p₀ T) (reflectWallB θ (freeFlightVel p₀ T)) = energy q₀ p₀ := by
  let θ := Real.pi / 4
  let q₀ : Plane := (2 : ℝ) • eθW θ
  let p₀ : Plane := (3 : ℝ) • eθW θ + (1 : ℝ) • erW θ
  have hθ : θ ∈ Set.Ioo 0 (Real.pi / 2) :=
    ⟨by dsimp [θ]; positivity, by dsimp [θ]; linarith [Real.pi_pos]⟩
  have hq₀ : q₀ ∈ wallB θ := (mem_wallB_iff_exists_nonneg_smul hθ _).2 ⟨2, by norm_num, rfl⟩
  have hq₀_repr : (basisBInward θ).repr q₀ 0 = 2 ∧ (basisBInward θ).repr q₀ 1 = 0 := by
    simpa [q₀, zero_smul, add_zero] using basisBInward_repr_smul_eθW_add_smul_erW θ 2 0
  have hp₀_repr : (basisBInward θ).repr p₀ 0 = 3 ∧ (basisBInward θ).repr p₀ 1 = 1 :=
    basisBInward_repr_smul_eθW_add_smul_erW θ 3 1
  have hw₀ : 0 < (basisBInward θ).repr p₀ 1 := by rw [hp₀_repr.2]; exact one_pos
  have htan : Real.tan θ = 1 := by
    rw [Real.tan_eq_sin_div_cos, show θ = Real.pi / 4 from rfl,
      Real.sin_pi_div_four, Real.cos_pi_div_four, div_self (by positivity)]
  have hcond : ((basisBInward θ).repr p₀ 0 - 2 * (basisBInward θ).repr p₀ 1 * Real.tan θ) ^ 2 ≤
      2 * energy q₀ p₀ - (basisBInward θ).repr p₀ 1 ^ 2 := by
    rw [two_mul_energy_sub_sq_eq_of_mem_wallB hθ hq₀ p₀, hp₀_repr.1, hp₀_repr.2, hq₀_repr.1,
      htan]
    nlinarith [(sin_pos_of_mem_Ioo_pi_div_two hθ).le]
  exact ⟨θ, q₀, p₀, hθ, hq₀, smul_ne_zero two_ne_zero (eθW_ne_zero θ), hw₀, hcond,
    freeFlight_mapGA hθ hq₀ hw₀ hcond⟩

end FrameHelpersAndWitness

section FixedPointsAndPeriodOne

private lemma same_wall_fixed_iff_aux {k : ℝ} (hk : k ≠ 0) (uw : ℝ × ℝ) :
    (uw.1 - 2 * uw.2 * k, uw.2) = uw ↔ uw.2 = 0 := by
  rcases uw with ⟨u, w⟩
  simp only [Prod.mk.injEq, and_true]
  constructor
  · intro h
    rcases mul_eq_zero.mp (by linarith : 2 * w * k = 0) with hw | hkz
    · linarith
    · exact absurd hkz hk
  · rintro rfl
    ring

/-- On `(0, π / 2)`, fixed points of `mapFA θ` are precisely pairs `uw` with `uw.2 = 0`. -/
lemma mapFA_fixed_iff {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) (uw : ℝ × ℝ) :
    mapFA θ uw = uw ↔ uw.2 = 0 :=
  same_wall_fixed_iff_aux (cot_pos_of_mem_Ioo_pi_div_two hθ).ne' uw

/-- On `(0, π / 2)`, fixed points of `mapGAInward θ` are precisely pairs `uw` with `uw.2 = 0`. -/
lemma mapGAInward_fixed_iff {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) (uw : ℝ × ℝ) :
    mapGAInward θ uw = uw ↔ uw.2 = 0 :=
  same_wall_fixed_iff_aux (tan_pos_of_mem_Ioo_pi_div_two hθ).ne' uw

/-- On `(0, π / 2)`, fixed points of `mapGAStrictR θ` are precisely pairs `uw` with `uw.2 = 0`. -/
lemma mapGAStrictR_fixed_iff {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) (uw : ℝ × ℝ) :
    mapGAStrictR θ uw = uw ↔ uw.2 = 0 := by
  rcases uw with ⟨u, w⟩
  simpa [mapGAStrictR_def, sub_eq_add_neg, neg_mul, mul_neg] using
    same_wall_fixed_iff_aux (neg_ne_zero.mpr (tan_pos_of_mem_Ioo_pi_div_two hθ).ne') (u, w)

/-- Fixed point of `mapFBInward E θ`: `(\sqrt{E}(1 - \tan\theta)/(1 + \tan\theta), \sqrt{E})`. -/
noncomputable def fpFB (E θ : ℝ) : ℝ × ℝ :=
  (Real.sqrt E * ((1 - Real.tan θ) / (1 + Real.tan θ)), Real.sqrt E)

/-- Fixed point of `mapGBInward E θ`: `(\sqrt{E}(1 - \cot\theta)/(1 + \cot\theta), \sqrt{E})`. -/
noncomputable def fpGBInward (E θ : ℝ) : ℝ × ℝ :=
  (Real.sqrt E * ((1 - Real.cot θ) / (1 + Real.cot θ)), Real.sqrt E)

/-- Fixed point of `printedGB E θ`: `(\sqrt{E}(\cot\theta - 1)/(\cot\theta + 1), \sqrt{E})`. -/
noncomputable def fpPrintedGB (E θ : ℝ) : ℝ × ℝ :=
  (Real.sqrt E * ((Real.cot θ - 1) / (Real.cot θ + 1)), Real.sqrt E)

lemma fpFB_def (E θ : ℝ) :
    fpFB E θ = (Real.sqrt E * ((1 - Real.tan θ) / (1 + Real.tan θ)), Real.sqrt E) := rfl

lemma fpGBInward_def (E θ : ℝ) :
    fpGBInward E θ = (Real.sqrt E * ((1 - Real.cot θ) / (1 + Real.cot θ)), Real.sqrt E) := rfl

lemma fpPrintedGB_def (E θ : ℝ) :
    fpPrintedGB E θ = (Real.sqrt E * ((Real.cot θ - 1) / (Real.cot θ + 1)), Real.sqrt E) := rfl

/-- On `(0, π / 2)`, `fpPrintedGB E θ` equals `fpFB E θ` identically. -/
lemma fpPrintedGB_eq_fpFB (E : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    fpPrintedGB E θ = fpFB E θ := by
  have htan : 0 < Real.tan θ := tan_pos_of_mem_Ioo_pi_div_two hθ
  have hcot : 0 < Real.cot θ := cot_pos_of_mem_Ioo_pi_div_two hθ
  have hmul : Real.tan θ * Real.cot θ = 1 := tan_mul_cot_of_mem_Ioo_pi_div_two hθ
  have hden1 : Real.cot θ + 1 ≠ 0 := by linarith
  have hden2 : 1 + Real.tan θ ≠ 0 := by linarith
  rw [fpPrintedGB_def, fpFB_def]
  congr 1
  field_simp [hden1, hden2]
  linear_combination 2 * Real.sqrt E * hmul

/-- On `(0, π / 2)`, `fpGBInward E θ` has negated first component relative to `fpFB E θ`. -/
lemma fpGBInward_eq_neg_fst_fpFB (E : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    fpGBInward E θ = (-(fpFB E θ).1, (fpFB E θ).2) := by
  rw [← fpPrintedGB_eq_fpFB E hθ, fpGBInward_def, fpPrintedGB_def]
  ext
  · dsimp; ring
  · rfl

private lemma cross_fixed_sqrt_aux {E w : ℝ} (hw : 0 ≤ w) (hwE : w ^ 2 ≤ 2 * E)
    (hw_eq : Real.sqrt (2 * E - w ^ 2) = w) : w = Real.sqrt E := by
  have h1 : Real.sqrt (2 * E - w ^ 2) ^ 2 = w ^ 2 := by rw [hw_eq]
  rw [Real.sq_sqrt (sub_nonneg.mpr hwE)] at h1
  rw [show E = w ^ 2 by linarith, Real.sqrt_sq hw]

/-- `fpFB E θ` is a fixed point of `mapFBInward E θ`. -/
lemma mapFBInward_fpFB {E : ℝ} (hE : 0 ≤ E) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    mapFBInward E θ (fpFB E θ) = fpFB E θ := by
  have htan : 0 < Real.tan θ := tan_pos_of_mem_Ioo_pi_div_two hθ
  have hden : 1 + Real.tan θ ≠ 0 := by linarith
  have hsq : 2 * E - Real.sqrt E ^ 2 = E := by rw [Real.sq_sqrt hE]; ring
  rw [fpFB_def, mapFBInward_def, hsq]
  ext
  · dsimp; field_simp [hden]; ring
  · rfl

/-- Uniqueness of the fixed point of `mapFBInward E θ` on `0 ≤ uw.2`, `uw.2 ^ 2 ≤ 2 * E`. -/
theorem mapFBInward_fixed_iff {E : ℝ} (hE : 0 ≤ E) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2))
    {uw : ℝ × ℝ} (hw : 0 ≤ uw.2) (hwE : uw.2 ^ 2 ≤ 2 * E) :
    mapFBInward E θ uw = uw ↔ uw = fpFB E θ := by
  rcases uw with ⟨u, w⟩
  dsimp only at hw hwE
  have htan : 0 < Real.tan θ := tan_pos_of_mem_Ioo_pi_div_two hθ
  have hden : 1 + Real.tan θ ≠ 0 := by linarith
  constructor
  · intro h
    rw [mapFBInward_def, Prod.mk.injEq] at h
    have hw_val := cross_fixed_sqrt_aux hw hwE h.2
    have hu_val : u = Real.sqrt E * ((1 - Real.tan θ) / (1 + Real.tan θ)) := by
      have hu := h.1
      rw [h.2, hw_val] at hu
      field_simp [hden]
      linarith
    exact Prod.ext hu_val hw_val
  · intro h
    rw [h]
    exact mapFBInward_fpFB hE hθ

/-- `fpGBInward E θ` is a fixed point of `mapGBInward E θ`. -/
lemma mapGBInward_fpGBInward {E : ℝ} (hE : 0 ≤ E) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    mapGBInward E θ (fpGBInward E θ) = fpGBInward E θ := by
  have hcot : 0 < Real.cot θ := cot_pos_of_mem_Ioo_pi_div_two hθ
  have hden : 1 + Real.cot θ ≠ 0 := by linarith
  have hsq : 2 * E - Real.sqrt E ^ 2 = E := by rw [Real.sq_sqrt hE]; ring
  rw [fpGBInward_def, mapGBInward_def, hsq]
  ext
  · dsimp; field_simp [hden]; ring
  · rfl

/-- Uniqueness of the fixed point of `mapGBInward E θ` on `0 ≤ uw.2`, `uw.2 ^ 2 ≤ 2 * E`. -/
theorem mapGBInward_fixed_iff {E : ℝ} (hE : 0 ≤ E) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2))
    {uw : ℝ × ℝ} (hw : 0 ≤ uw.2) (hwE : uw.2 ^ 2 ≤ 2 * E) :
    mapGBInward E θ uw = uw ↔ uw = fpGBInward E θ := by
  rcases uw with ⟨u, w⟩
  dsimp only at hw hwE
  have hcot : 0 < Real.cot θ := cot_pos_of_mem_Ioo_pi_div_two hθ
  have hden : 1 + Real.cot θ ≠ 0 := by linarith
  constructor
  · intro h
    rw [mapGBInward_def, Prod.mk.injEq] at h
    have hw_val := cross_fixed_sqrt_aux hw hwE h.2
    have hu_val : u = Real.sqrt E * ((1 - Real.cot θ) / (1 + Real.cot θ)) := by
      have hu := h.1
      rw [h.2, hw_val] at hu
      field_simp [hden]
      linarith
    exact Prod.ext hu_val hw_val
  · intro h
    rw [h]
    exact mapGBInward_fpGBInward hE hθ

/-- `fpPrintedGB E θ` is a fixed point of `printedGB E θ`. -/
lemma printedGB_fpPrintedGB {E : ℝ} (hE : 0 ≤ E) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    printedGB E θ (fpPrintedGB E θ) = fpPrintedGB E θ := by
  have hcot : 0 < Real.cot θ := cot_pos_of_mem_Ioo_pi_div_two hθ
  have hden : Real.cot θ + 1 ≠ 0 := by linarith
  have hsq : 2 * E - Real.sqrt E ^ 2 = E := by rw [Real.sq_sqrt hE]; ring
  rw [fpPrintedGB_def, printedGB_def, hsq]
  ext
  · dsimp; field_simp [hden]; ring
  · rfl

/-- Uniqueness of the fixed point of `printedGB E θ` on `0 ≤ uw.2`, `uw.2 ^ 2 ≤ 2 * E`. -/
theorem printedGB_fixed_iff {E : ℝ} (hE : 0 ≤ E) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2))
    {uw : ℝ × ℝ} (hw : 0 ≤ uw.2) (hwE : uw.2 ^ 2 ≤ 2 * E) :
    printedGB E θ uw = uw ↔ uw = fpPrintedGB E θ := by
  rcases uw with ⟨u, w⟩
  dsimp only at hw hwE
  have hcot : 0 < Real.cot θ := cot_pos_of_mem_Ioo_pi_div_two hθ
  have hden : Real.cot θ + 1 ≠ 0 := by linarith
  constructor
  · intro h
    rw [printedGB_def, Prod.mk.injEq] at h
    have hw_val := cross_fixed_sqrt_aux hw hwE h.2
    have hu_val : u = Real.sqrt E * ((Real.cot θ - 1) / (Real.cot θ + 1)) := by
      have hu := h.1
      rw [h.2, hw_val] at hu
      field_simp [hden]
      linarith
    exact Prod.ext hu_val hw_val
  · intro h
    rw [h]
    exact printedGB_fpPrintedGB hE hθ

/-- Physical realization of `fpFB E θ` on `Plane × Plane`: for `0 < E` and `θ ∈ (0, π / 2)`,
launching from `wallA θ` at `fpFB E θ` hits `wallB θ` before returning to `wallA θ`, landing
with `basisBInward θ` momentum `fpFB E θ`. -/
theorem fpFB_realization {E : ℝ} (hE : 0 < E) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    let rStar := 2 * E * Real.tan θ / (Real.cos θ * (1 + Real.tan θ) ^ 2)
    let q₀ : Plane := rStar • erW θ
    let p₀ : Plane := (fpFB E θ).1 • erW θ + (fpFB E θ).2 • eθW θ
    let T := flightTimeFB E θ p₀
    0 < rStar ∧ q₀ ∈ wallA θ ∧ energy q₀ p₀ = E ∧ 0 < T ∧ T < flightTimeFA θ p₀ ∧
    freeFlightPos q₀ p₀ T ∈ wallB θ ∧
    ((basisBInward θ).repr (reflectWallB θ (freeFlightVel p₀ T)) 0,
      (basisBInward θ).repr (reflectWallB θ (freeFlightVel p₀ T)) 1) = fpFB E θ := by
  intro rStar q₀ p₀ T
  have hs : 0 < Real.sin θ := sin_pos_of_mem_Ioo_pi_div_two hθ
  have hc : 0 < Real.cos θ := cos_pos_of_mem_Ioo_pi_div_two hθ
  have htan : 0 < Real.tan θ := tan_pos_of_mem_Ioo_pi_div_two hθ
  have hden : 1 + Real.tan θ ≠ 0 := by linarith
  have hrpos : 0 < rStar := by dsimp [rStar]; positivity
  have hq₀ : q₀ ∈ wallA θ := (mem_wallA_iff_exists_nonneg_smul hθ _).mpr ⟨rStar, hrpos.le, rfl⟩
  have hp_repr : (basisW θ).repr p₀ 0 = (fpFB E θ).1 ∧ (basisW θ).repr p₀ 1 = (fpFB E θ).2 :=
    basisW_repr_smul_erW_add_smul_eθW θ (fpFB E θ).1 (fpFB E θ).2
  have hq_repr : (basisW θ).repr q₀ 0 = rStar ∧ (basisW θ).repr q₀ 1 = 0 := by
    simpa only [q₀, zero_smul, add_zero] using basisW_repr_smul_erW_add_smul_eθW θ rStar 0
  have hEnergy : energy q₀ p₀ = E := by
    rw [energy_eq_basisW θ q₀ p₀, hp_repr.1, hp_repr.2, hq_repr.1, hq_repr.2, fpFB_def]
    dsimp [rStar]; field_simp [hc.ne', hden]; rw [Real.sq_sqrt hE.le]; ring
  have hsqrtE : 0 < Real.sqrt E := Real.sqrt_pos.mpr hE
  have hT_eq : T = 2 * Real.sqrt E / ((1 + Real.tan θ) * Real.cos θ) := by
    dsimp [T]; rw [flightTimeFB_def, hp_repr.1, hp_repr.2, fpFB_def]; dsimp
    rw [show 2 * E - Real.sqrt E ^ 2 = Real.sqrt E ^ 2 by rw [Real.sq_sqrt hE.le]; ring,
      Real.sqrt_sq hsqrtE.le]
    field_simp [hc.ne', hden]; ring
  have hTlt : T < flightTimeFA θ p₀ := by
    rw [hT_eq, flightTimeFA_def, hp_repr.2, fpFB_def]
    have htan_eq : Real.tan θ * Real.cos θ = Real.sin θ := by
      rw [Real.tan_eq_sin_div_cos, div_mul_cancel₀ _ hc.ne']
    exact (div_lt_div_iff₀ (by positivity) hs).mpr (by nlinarith [htan_eq, hc, hsqrtE])
  have hFB := freeFlight_mapFB hθ hq₀ (p₀ := p₀) (Or.inl (by rw [hq_repr.1]; exact hrpos))
    (by simpa [hEnergy] using hTlt.le)
  have hpost : ((basisBInward θ).repr (reflectWallB θ (freeFlightVel p₀ T)) 0,
      (basisBInward θ).repr (reflectWallB θ (freeFlightVel p₀ T)) 1) = fpFB E θ := by
    have h1 := hFB.2.2.2.1; simp only [hEnergy, hp_repr.1, hp_repr.2] at h1
    rw [h1, mapFBInward_fpFB hE.le hθ]
  exact ⟨hrpos, hq₀, hEnergy, by rw [hT_eq]; positivity, hTlt,
    by simpa [hEnergy] using hFB.2.2.1, hpost⟩

/-- Physical realization of `fpGBInward E θ` on `Plane × Plane`: for `0 < E` and `θ ∈ (0, π / 2)`,
launching from `wallB θ` at `fpGBInward E θ` hits `wallA θ` before returning to `wallB θ`,
landing with `basisW θ` momentum `fpGBInward E θ`. -/
theorem fpGBInward_realization {E : ℝ} (hE : 0 < E) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    let sStar := 2 * E * Real.cot θ / (Real.sin θ * (1 + Real.cot θ) ^ 2)
    let q₀ : Plane := sStar • eθW θ
    let p₀ : Plane := (fpGBInward E θ).1 • eθW θ + (fpGBInward E θ).2 • erW θ
    let T := flightTimeGB E θ p₀
    0 < sStar ∧ q₀ ∈ wallB θ ∧ energy q₀ p₀ = E ∧ 0 < T ∧ T < flightTimeGA θ p₀ ∧
    freeFlightPos q₀ p₀ T ∈ wallA θ ∧
    ((basisW θ).repr (reflectWallA θ (freeFlightVel p₀ T)) 0,
      (basisW θ).repr (reflectWallA θ (freeFlightVel p₀ T)) 1) = fpGBInward E θ := by
  intro sStar q₀ p₀ T
  have hs : 0 < Real.sin θ := sin_pos_of_mem_Ioo_pi_div_two hθ
  have hc : 0 < Real.cos θ := cos_pos_of_mem_Ioo_pi_div_two hθ
  have hcot : 0 < Real.cot θ := cot_pos_of_mem_Ioo_pi_div_two hθ
  have hden : 1 + Real.cot θ ≠ 0 := by linarith
  have hspos : 0 < sStar := by dsimp [sStar]; positivity
  have hq₀ : q₀ ∈ wallB θ := (mem_wallB_iff_exists_nonneg_smul hθ _).mpr ⟨sStar, hspos.le, rfl⟩
  have hp_repr : (basisBInward θ).repr p₀ 0 = (fpGBInward E θ).1 ∧
      (basisBInward θ).repr p₀ 1 = (fpGBInward E θ).2 :=
    basisBInward_repr_smul_eθW_add_smul_erW θ (fpGBInward E θ).1 (fpGBInward E θ).2
  have hq_repr : (basisBInward θ).repr q₀ 0 = sStar ∧ (basisBInward θ).repr q₀ 1 = 0 := by
    simpa only [q₀, zero_smul, add_zero] using
      basisBInward_repr_smul_eθW_add_smul_erW θ sStar 0
  have hEnergy : energy q₀ p₀ = E := by
    rw [energy_eq_basisBInward θ q₀ p₀, hp_repr.1, hp_repr.2, hq_repr.1, hq_repr.2, fpGBInward_def]
    dsimp [sStar]; field_simp [hs.ne', hden]; rw [Real.sq_sqrt hE.le]; ring
  have hsqrtE : 0 < Real.sqrt E := Real.sqrt_pos.mpr hE
  have hT_eq : T = 2 * Real.sqrt E / ((1 + Real.cot θ) * Real.sin θ) := by
    dsimp [T]; rw [flightTimeGB_def, hp_repr.1, hp_repr.2, fpGBInward_def]; dsimp
    rw [show 2 * E - Real.sqrt E ^ 2 = Real.sqrt E ^ 2 by rw [Real.sq_sqrt hE.le]; ring,
      Real.sqrt_sq hsqrtE.le]
    field_simp [hs.ne', hden]; ring
  have hTlt : T < flightTimeGA θ p₀ := by
    rw [hT_eq, flightTimeGA_def, hp_repr.2, fpGBInward_def]
    have hcot_eq : Real.cot θ * Real.sin θ = Real.cos θ := by
      rw [Real.cot_eq_cos_div_sin, div_mul_cancel₀ _ hs.ne']
    exact (div_lt_div_iff₀ (by positivity) hc).mpr (by nlinarith [hcot_eq, hs, hsqrtE])
  have hGB := freeFlight_mapGB hθ hq₀ (p₀ := p₀) (Or.inl (by rw [hq_repr.1]; exact hspos))
    (by simpa [hEnergy] using hTlt.le)
  have hpost : ((basisW θ).repr (reflectWallA θ (freeFlightVel p₀ T)) 0,
      (basisW θ).repr (reflectWallA θ (freeFlightVel p₀ T)) 1) = fpGBInward E θ := by
    have h1 := hGB.2.2.2.1; simp only [hEnergy, hp_repr.1, hp_repr.2] at h1
    rw [h1, mapGBInward_fpGBInward hE.le hθ]
  exact ⟨hspos, hq₀, hEnergy, by rw [hT_eq]; positivity, hTlt,
    by simpa [hEnergy] using hGB.2.2.1, hpost⟩

end FixedPointsAndPeriodOne

section SlidingWallMotion

/-- Under the global bouncing flow `bounceTrajW`, an initial state `(r₀ • erW θ, c • erW θ)`
on `wallA θ` with zero normal velocity has `Hy θ z₀ = 0` and stays on `wallA θ` for all `t`. -/
theorem slidingWallA_bounceTrajW {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) {r₀ c : ℝ}
    (hr₀ : 0 ≤ r₀) (t : ℝ) :
    let z₀ : Plane × Plane := (r₀ • erW θ, c • erW θ)
    Hy θ z₀ = 0 ∧ (bounceTrajW θ z₀ t).1 ∈ wallA θ ∧
    wTildeCoord θ (bounceTrajW θ z₀ t).2 = 0 := by
  intro z₀
  have hHy : Hy θ z₀ = 0 := by
    have hy0 : yTildeCoord θ z₀.1 = 0 := by
      simpa only [z₀, zero_smul, add_zero] using yTildeCoord_smul_erW_add_smul_eθW θ r₀ 0
    have hw0 : wTildeCoord θ z₀.2 = 0 := by
      simpa only [z₀, zero_smul, add_zero] using wTildeCoord_smul_erW_add_smul_eθW θ c 0
    rw [Hy_def, hy0, hw0]
    ring
  have hz₀ : z₀.1 ∈ allowedRegion θ :=
    Or.inl (wallA_subset_regionQA θ ((mem_wallA_iff_exists_nonneg_smul hθ _).2 ⟨r₀, hr₀, rfl⟩))
  have hx_nn : 0 ≤ xTildeCoord θ (bounceTrajW θ z₀ t).1 :=
    ((mem_allowedRegion_iff_xTilde_yTilde hθ _).1 (bounceTrajW_mem_allowedRegion hθ hz₀ t)).1
  have hy_zero : yTildeCoord θ (bounceTrajW θ z₀ t).1 = 0 := by
    rw [yTildeCoord_bounceTrajW, hHy, bouncePos1D_zero_energy]
  have hw_zero : wTildeCoord θ (bounceTrajW θ z₀ t).2 = 0 := by
    rw [wTildeCoord_bounceTrajW, hHy, bounceVel1D_zero_energy]
  exact ⟨hHy, (mem_wallA_iff_xTilde_yTilde hθ _).2 ⟨hx_nn, hy_zero⟩, hw_zero⟩

/-- Under the global bouncing flow `bounceTrajW`, an initial state `(s₀ • eθW θ, c • eθW θ)`
on `wallB θ` with zero normal velocity has `Hx θ z₀ = 0` and stays on `wallB θ` for all `t`. -/
theorem slidingWallB_bounceTrajW {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) {s₀ c : ℝ}
    (hs₀ : 0 ≤ s₀) (t : ℝ) :
    let z₀ : Plane × Plane := (s₀ • eθW θ, c • eθW θ)
    Hx θ z₀ = 0 ∧ (bounceTrajW θ z₀ t).1 ∈ wallB θ ∧
    uTildeCoord θ (bounceTrajW θ z₀ t).2 = 0 := by
  intro z₀
  have hHx : Hx θ z₀ = 0 := by
    have hx0 : xTildeCoord θ z₀.1 = 0 := by
      simpa only [z₀, zero_smul, zero_add] using xTildeCoord_smul_erW_add_smul_eθW θ 0 s₀
    have hu0 : uTildeCoord θ z₀.2 = 0 := by
      simpa only [z₀, zero_smul, zero_add] using uTildeCoord_smul_erW_add_smul_eθW θ 0 c
    rw [Hx_def, hx0, hu0]
    ring
  have hz₀ : z₀.1 ∈ allowedRegion θ :=
    wallB_subset_allowedRegion hθ ((mem_wallB_iff_exists_nonneg_smul hθ _).2 ⟨s₀, hs₀, rfl⟩)
  have hy_nn : 0 ≤ yTildeCoord θ (bounceTrajW θ z₀ t).1 :=
    ((mem_allowedRegion_iff_xTilde_yTilde hθ _).1 (bounceTrajW_mem_allowedRegion hθ hz₀ t)).2
  have hx_zero : xTildeCoord θ (bounceTrajW θ z₀ t).1 = 0 := by
    rw [xTildeCoord_bounceTrajW, hHx, bouncePos1D_zero_energy]
  have hu_zero : uTildeCoord θ (bounceTrajW θ z₀ t).2 = 0 := by
    rw [uTildeCoord_bounceTrajW, hHx, bounceVel1D_zero_energy]
  exact ⟨hHx, (mem_wallB_iff_xTilde_yTilde hθ _).2 ⟨hx_zero, hy_nn⟩, hu_zero⟩

private lemma sliding_1d_parabola_Ico {g r₀ c t : ℝ} (hg : 0 < g) (hr₀ : 0 ≤ r₀)
    (hE : 0 < c ^ 2 / 2 + g * r₀)
    (ht0 : 0 ≤ t) (ht1 : t < (c + Real.sqrt (c ^ 2 + 2 * r₀ * g)) / g) :
    let E := c ^ 2 / 2 + g * r₀
    bouncePos1D g E c t = r₀ + c * t - t ^ 2 * g / 2 ∧
    bounceVel1D g E c t = c - t * g := by
  intro E
  have h2E : 2 * E = c ^ 2 + 2 * r₀ * g := by dsimp [E]; ring
  have hsqrt_ge : |c| ≤ Real.sqrt (2 * E) := by
    rw [← Real.sqrt_sq_eq_abs c]
    exact Real.sqrt_le_sqrt (by rw [h2E]; nlinarith [mul_nonneg hg.le hr₀])
  have hphase_nn : 0 ≤ bouncePhase0 g E c := by
    rw [bouncePhase0_def]; exact div_nonneg (sub_nonneg.2 ((le_abs_self c).trans hsqrt_ge)) hg.le
  have hlo : ((0 : ℤ) : ℝ) * bouncePeriod g E - bouncePhase0 g E c ≤ t := by
    rw [Int.cast_zero, zero_mul, zero_sub]; linarith
  have hhi : t < (((0 : ℤ) : ℝ) + 1) * bouncePeriod g E - bouncePhase0 g E c := by
    rw [Int.cast_zero, zero_add, one_mul, bouncePeriod_def, bouncePhase0_def]
    have hdiff : 2 * Real.sqrt (2 * E) / g - (Real.sqrt (2 * E) - c) / g =
        (c + Real.sqrt (2 * E)) / g := by ring
    rw [hdiff, h2E]
    exact ht1
  rw [bouncePos1D_eq_parabola_on_Ico hg hE c 0 ⟨hlo, hhi⟩,
    bounceVel1D_eq_linear_on_Ico hg hE c 0 ⟨hlo, hhi⟩, Int.cast_zero, zero_mul, zero_sub,
    sub_neg_eq_add]
  have hsq : Real.sqrt (2 * E) ^ 2 = 2 * E := Real.sq_sqrt (by linarith)
  have hphase_mul : g * bouncePhase0 g E c = Real.sqrt (2 * E) - c := by
    rw [bouncePhase0_def]; field_simp [hg.ne']
  constructor
  · have hphase_sq : Real.sqrt (2 * E) * bouncePhase0 g E c -
        g / 2 * bouncePhase0 g E c ^ 2 = r₀ := by
      have h1 : (2 * g) * (Real.sqrt (2 * E) * bouncePhase0 g E c -
          g / 2 * bouncePhase0 g E c ^ 2 - r₀) = 0 := by
        rw [bouncePhase0_def]; field_simp [hg.ne']; linear_combination hsq - h2E
      linarith [(mul_eq_zero.mp h1).resolve_left (by linarith)]
    dsimp only [E] at hphase_sq hphase_mul
    linear_combination hphase_sq - t * hphase_mul
  · dsimp only [E] at hphase_mul
    linear_combination -hphase_mul

private lemma sliding_1d_parabola_Icc {g r₀ c t : ℝ} (hg : 0 < g) (hr₀ : 0 ≤ r₀)
    (hE : 0 < c ^ 2 / 2 + g * r₀)
    (ht0 : 0 ≤ t) (ht1 : t ≤ (c + Real.sqrt (c ^ 2 + 2 * r₀ * g)) / g) :
    bouncePos1D g (c ^ 2 / 2 + g * r₀) c t = r₀ + c * t - t ^ 2 * g / 2 := by
  rcases lt_or_eq_of_le ht1 with hlt | rfl
  · exact (sliding_1d_parabola_Ico hg hr₀ hE ht0 hlt).1
  · set E := c ^ 2 / 2 + g * r₀
    have h2E : 2 * E = c ^ 2 + 2 * r₀ * g := by dsimp [E]; ring
    have hsq : Real.sqrt (c ^ 2 + 2 * r₀ * g) ^ 2 = c ^ 2 + 2 * r₀ * g :=
      Real.sq_sqrt (by linarith)
    have ht_eq : (c + Real.sqrt (c ^ 2 + 2 * r₀ * g)) / g =
        ((1 : ℤ) : ℝ) * bouncePeriod g E - bouncePhase0 g E c := by
      rw [Int.cast_one, one_mul, bouncePeriod_def, bouncePhase0_def, h2E]; ring
    have h1 : bouncePos1D g E c ((c + Real.sqrt (c ^ 2 + 2 * r₀ * g)) / g) = 0 := by
      rw [ht_eq]; exact bouncePos1D_at_bounceTime hg hE c 1
    have h2 : r₀ + c * ((c + Real.sqrt (c ^ 2 + 2 * r₀ * g)) / g) -
        ((c + Real.sqrt (c ^ 2 + 2 * r₀ * g)) / g) ^ 2 * g / 2 = 0 := by
      have hmul : (2 * g) * (r₀ + c * ((c + Real.sqrt (c ^ 2 + 2 * r₀ * g)) / g) -
          ((c + Real.sqrt (c ^ 2 + 2 * r₀ * g)) / g) ^ 2 * g / 2) = 0 := by
        field_simp [hg.ne']
        rw [show (c + Real.sqrt (c ^ 2 + 2 * g * r₀)) ^ 2 =
          c ^ 2 + 2 * c * Real.sqrt (c ^ 2 + 2 * g * r₀) +
            Real.sqrt (c ^ 2 + 2 * g * r₀) ^ 2 by ring,
          show c ^ 2 + 2 * g * r₀ = c ^ 2 + 2 * r₀ * g by ring, hsq]
        ring
      exact (mul_eq_zero.mp hmul).resolve_left (by linarith)
    rw [h1, h2]

/-- Sliding-wall kinematics along `wallA θ` under `bounceTrajW` corresponding to the fixed-point
family `(c, 0)` of `mapFA θ`: for `r₀ ≥ 0` and `0 < c^2 / 2 + r₀ cos θ`, on `[0, tHit)` before
the vertex hit `tHit = (c + √(c² + 2 r₀ cos θ)) / cos θ` the trajectory moves parabolically along
`wallA θ` with `wTilde = 0`, sliding strictly upward on `[0, c / cos θ]` when `c > 0` and
strictly downward on `[0, tHit]` when `c < 0`. -/
theorem slidingWallA_bounceTrajW_motion {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) {r₀ c : ℝ}
    (hr₀ : 0 ≤ r₀) (hpos : 0 < c ^ 2 / 2 + Real.cos θ * r₀) :
    let z₀ : Plane × Plane := (r₀ • erW θ, c • erW θ)
    let tHit := (c + Real.sqrt (c ^ 2 + 2 * r₀ * Real.cos θ)) / Real.cos θ
    (∀ t ∈ Set.Ico 0 tHit,
      xTildeCoord θ (bounceTrajW θ z₀ t).1 = r₀ + c * t - t ^ 2 * Real.cos θ / 2 ∧
      uTildeCoord θ (bounceTrajW θ z₀ t).2 = c - t * Real.cos θ) ∧
    (0 < c → StrictMonoOn (fun τ => xTildeCoord θ (bounceTrajW θ z₀ τ).1)
      (Set.Icc 0 (c / Real.cos θ))) ∧
    (c < 0 → StrictAntiOn (fun τ => xTildeCoord θ (bounceTrajW θ z₀ τ).1)
      (Set.Icc 0 tHit)) := by
  intro z₀ tHit
  have hc := cos_pos_of_mem_Ioo_pi_div_two hθ
  have hx0 : xTildeCoord θ z₀.1 = r₀ := by
    simpa only [z₀, zero_smul, add_zero] using xTildeCoord_smul_erW_add_smul_eθW θ r₀ 0
  have hu0 : uTildeCoord θ z₀.2 = c := by
    simpa only [z₀, zero_smul, add_zero] using uTildeCoord_smul_erW_add_smul_eθW θ c 0
  have hHx : Hx θ z₀ = c ^ 2 / 2 + Real.cos θ * r₀ := by
    rw [Hx_def, hx0, hu0]; ring
  have hform : ∀ t ∈ Set.Ico 0 tHit,
      xTildeCoord θ (bounceTrajW θ z₀ t).1 = r₀ + c * t - t ^ 2 * Real.cos θ / 2 ∧
      uTildeCoord θ (bounceTrajW θ z₀ t).2 = c - t * Real.cos θ := by
    intro t ht
    rw [xTildeCoord_bounceTrajW, uTildeCoord_bounceTrajW, hHx, hu0]
    exact sliding_1d_parabola_Ico hc hr₀ hpos ht.1 ht.2
  refine ⟨hform, ?_, ?_⟩
  · intro hc_pos t₁ ht₁ t₂ ht₂ hlt
    have htHit : c / Real.cos θ < tHit := by
      dsimp [tHit]
      exact div_lt_div_of_pos_right (lt_add_of_pos_right _ (Real.sqrt_pos.2 (by nlinarith))) hc
    dsimp only
    rw [(hform t₁ ⟨ht₁.1, lt_of_le_of_lt ht₁.2 htHit⟩).1,
      (hform t₂ ⟨ht₂.1, lt_of_le_of_lt ht₂.2 htHit⟩).1]
    have hsum : (t₁ + t₂) * Real.cos θ < 2 * c := by
      have ht₁_le : t₁ * Real.cos θ ≤ c := (le_div_iff₀ hc).mp ht₁.2
      have ht₂_le : t₂ * Real.cos θ ≤ c := (le_div_iff₀ hc).mp ht₂.2
      have hdiff : t₁ * Real.cos θ < t₂ * Real.cos θ := mul_lt_mul_of_pos_right hlt hc
      linarith
    have hid : (r₀ + c * t₂ - t₂ ^ 2 * Real.cos θ / 2) -
        (r₀ + c * t₁ - t₁ ^ 2 * Real.cos θ / 2) =
        (t₂ - t₁) * (2 * c - (t₁ + t₂) * Real.cos θ) / 2 := by ring
    linarith [div_pos (mul_pos (sub_pos.mpr hlt) (sub_pos.mpr hsum)) (by norm_num : (0 : ℝ) < 2)]
  · intro hc_neg t₁ ht₁ t₂ ht₂ hlt
    have hx_eq : ∀ τ ∈ Set.Icc 0 tHit,
        xTildeCoord θ (bounceTrajW θ z₀ τ).1 = r₀ + c * τ - τ ^ 2 * Real.cos θ / 2 := by
      intro τ hτ
      rw [xTildeCoord_bounceTrajW, hHx, hu0]
      exact sliding_1d_parabola_Icc hc hr₀ hpos hτ.1 hτ.2
    dsimp only
    rw [hx_eq t₁ ht₁, hx_eq t₂ ht₂]
    have hsum_nn : 0 < (t₁ + t₂) * Real.cos θ :=
      mul_pos (add_pos_of_nonneg_of_pos ht₁.1 (lt_of_le_of_lt ht₁.1 hlt)) hc
    have hid : (r₀ + c * t₁ - t₁ ^ 2 * Real.cos θ / 2) -
        (r₀ + c * t₂ - t₂ ^ 2 * Real.cos θ / 2) =
        (t₂ - t₁) * ((t₁ + t₂) * Real.cos θ - 2 * c) / 2 := by ring
    linarith [div_pos (mul_pos (sub_pos.mpr hlt) (by linarith : 0 < (t₁ + t₂) * Real.cos θ - 2 * c))
      (by norm_num : (0 : ℝ) < 2)]

/-- Sliding-wall kinematics along `wallB θ` under `bounceTrajW` corresponding to the fixed-point
family `(c, 0)` of `mapGAInward θ`: for `s₀ ≥ 0` and `0 < c^2 / 2 + s₀ sin θ`, on `[0, tHit)`
before the vertex hit `tHit = (c + √(c² + 2 s₀ sin θ)) / sin θ` the trajectory moves parabolically
along `wallB θ` with `uTilde = 0`, sliding strictly upward on `[0, c / sin θ]` when `c > 0` and
strictly downward on `[0, tHit]` when `c < 0`. -/
theorem slidingWallB_bounceTrajW_motion {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) {s₀ c : ℝ}
    (hs₀ : 0 ≤ s₀) (hpos : 0 < c ^ 2 / 2 + Real.sin θ * s₀) :
    let z₀ : Plane × Plane := (s₀ • eθW θ, c • eθW θ)
    let tHit := (c + Real.sqrt (c ^ 2 + 2 * s₀ * Real.sin θ)) / Real.sin θ
    (∀ t ∈ Set.Ico 0 tHit,
      yTildeCoord θ (bounceTrajW θ z₀ t).1 = s₀ + c * t - t ^ 2 * Real.sin θ / 2 ∧
      wTildeCoord θ (bounceTrajW θ z₀ t).2 = c - t * Real.sin θ) ∧
    (0 < c → StrictMonoOn (fun τ => yTildeCoord θ (bounceTrajW θ z₀ τ).1)
      (Set.Icc 0 (c / Real.sin θ))) ∧
    (c < 0 → StrictAntiOn (fun τ => yTildeCoord θ (bounceTrajW θ z₀ τ).1)
      (Set.Icc 0 tHit)) := by
  intro z₀ tHit
  have hs := sin_pos_of_mem_Ioo_pi_div_two hθ
  have hHy : Hy θ z₀ = c ^ 2 / 2 + Real.sin θ * s₀ := by
    have hy0 : yTildeCoord θ z₀.1 = s₀ := by
      simpa only [z₀, zero_smul, zero_add] using yTildeCoord_smul_erW_add_smul_eθW θ 0 s₀
    have hw0 : wTildeCoord θ z₀.2 = c := by
      simpa only [z₀, zero_smul, zero_add] using wTildeCoord_smul_erW_add_smul_eθW θ 0 c
    rw [Hy_def, hy0, hw0]; ring
  have hw0 : wTildeCoord θ z₀.2 = c := by
    simpa only [z₀, zero_smul, zero_add] using wTildeCoord_smul_erW_add_smul_eθW θ 0 c
  have hform : ∀ t ∈ Set.Ico 0 tHit,
      yTildeCoord θ (bounceTrajW θ z₀ t).1 = s₀ + c * t - t ^ 2 * Real.sin θ / 2 ∧
      wTildeCoord θ (bounceTrajW θ z₀ t).2 = c - t * Real.sin θ := by
    intro t ht
    rw [yTildeCoord_bounceTrajW, wTildeCoord_bounceTrajW, hHy, hw0]
    exact sliding_1d_parabola_Ico hs hs₀ hpos ht.1 ht.2
  refine ⟨hform, ?_, ?_⟩
  · intro hc_pos t₁ ht₁ t₂ ht₂ hlt
    have htHit : c / Real.sin θ < tHit := by
      dsimp [tHit]
      exact div_lt_div_of_pos_right (lt_add_of_pos_right _ (Real.sqrt_pos.2 (by nlinarith))) hs
    dsimp only
    rw [(hform t₁ ⟨ht₁.1, lt_of_le_of_lt ht₁.2 htHit⟩).1,
      (hform t₂ ⟨ht₂.1, lt_of_le_of_lt ht₂.2 htHit⟩).1]
    have hsum : (t₁ + t₂) * Real.sin θ < 2 * c := by
      have ht₁_le : t₁ * Real.sin θ ≤ c := (le_div_iff₀ hs).mp ht₁.2
      have ht₂_le : t₂ * Real.sin θ ≤ c := (le_div_iff₀ hs).mp ht₂.2
      have hdiff : t₁ * Real.sin θ < t₂ * Real.sin θ := mul_lt_mul_of_pos_right hlt hs
      linarith
    have hid : (s₀ + c * t₂ - t₂ ^ 2 * Real.sin θ / 2) -
        (s₀ + c * t₁ - t₁ ^ 2 * Real.sin θ / 2) =
        (t₂ - t₁) * (2 * c - (t₁ + t₂) * Real.sin θ) / 2 := by ring
    linarith [div_pos (mul_pos (sub_pos.mpr hlt) (sub_pos.mpr hsum)) (by norm_num : (0 : ℝ) < 2)]
  · intro hc_neg t₁ ht₁ t₂ ht₂ hlt
    have hy_eq : ∀ τ ∈ Set.Icc 0 tHit,
        yTildeCoord θ (bounceTrajW θ z₀ τ).1 = s₀ + c * τ - τ ^ 2 * Real.sin θ / 2 := by
      intro τ hτ
      rw [yTildeCoord_bounceTrajW, hHy, hw0]
      exact sliding_1d_parabola_Icc hs hs₀ hpos hτ.1 hτ.2
    dsimp only
    rw [hy_eq t₁ ht₁, hy_eq t₂ ht₂]
    have hsum_nn : 0 < (t₁ + t₂) * Real.sin θ :=
      mul_pos (add_pos_of_nonneg_of_pos ht₁.1 (lt_of_le_of_lt ht₁.1 hlt)) hs
    have hid : (s₀ + c * t₁ - t₁ ^ 2 * Real.sin θ / 2) -
        (s₀ + c * t₂ - t₂ ^ 2 * Real.sin θ / 2) =
        (t₂ - t₁) * ((t₁ + t₂) * Real.sin θ - 2 * c) / 2 := by ring
    linarith [div_pos (mul_pos (sub_pos.mpr hlt) (by linarith : 0 < (t₁ + t₂) * Real.sin θ - 2 * c))
      (by norm_num : (0 : ℝ) < 2)]

end SlidingWallMotion

section SymmetricAngleAndPerpBounce

/-- On `(0, π / 2)`, `sin θ = cos θ` holds if and only if `θ = π / 4`. -/
lemma sin_eq_cos_iff_eq_pi_div_four {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    Real.sin θ = Real.cos θ ↔ θ = Real.pi / 4 := by
  constructor
  · intro h
    have hsub : Real.sin (θ - Real.pi / 4) = 0 := by
      rw [Real.sin_sub, Real.sin_pi_div_four, Real.cos_pi_div_four, h]; ring
    have hmem1 : θ - Real.pi / 4 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
    have hmem2 : (0 : ℝ) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    linarith [Real.strictMonoOn_sin.injOn hmem1 hmem2 (by simpa [Real.sin_zero] using hsub)]
  · rintro rfl; rw [Real.sin_pi_div_four, Real.cos_pi_div_four]

/-- On `(0, π / 2)`, `tan θ = 1` holds if and only if `θ = π / 4`. -/
lemma tan_eq_one_iff_eq_pi_div_four {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    Real.tan θ = 1 ↔ θ = Real.pi / 4 := by
  rw [Real.tan_eq_sin_div_cos, div_eq_one_iff_eq (cos_ne_zero_of_mem_Ioo_pi_div_two hθ),
    sin_eq_cos_iff_eq_pi_div_four hθ]

/-- On `(0, π / 2)`, `cot θ = 1` holds if and only if `θ = π / 4`. -/
lemma cot_eq_one_iff_eq_pi_div_four {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    Real.cot θ = 1 ↔ θ = Real.pi / 4 := by
  rw [Real.cot_eq_cos_div_sin, div_eq_one_iff_eq (sin_ne_zero_of_mem_Ioo_pi_div_two hθ),
    eq_comm, sin_eq_cos_iff_eq_pi_div_four hθ]

/-- Fixed-point tangential vanishing: `(fpFB E θ).1 = 0` iff `θ = π / 4`. -/
theorem fpFB_fst_eq_zero_iff {E : ℝ} (hE : 0 < E) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    (fpFB E θ).1 = 0 ↔ θ = Real.pi / 4 := by
  have hsqrtE : Real.sqrt E ≠ 0 := (Real.sqrt_pos.mpr hE).ne'
  have htan : 0 < Real.tan θ := tan_pos_of_mem_Ioo_pi_div_two hθ
  rw [fpFB_def]; dsimp
  rw [mul_eq_zero, or_iff_right hsqrtE, div_eq_zero_iff,
    or_iff_left (by linarith : 1 + Real.tan θ ≠ 0), sub_eq_zero, eq_comm,
    tan_eq_one_iff_eq_pi_div_four hθ]

/-- Tangential momentum-reversal characterization: `(-(fpFB E θ).1, (fpFB E θ).2) = fpFB E θ`
holds if and only if `θ = π / 4`. -/
theorem fpFB_reversal_iff {E : ℝ} (hE : 0 < E) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    (-(fpFB E θ).1, (fpFB E θ).2) = fpFB E θ ↔ θ = Real.pi / 4 := by
  rw [Prod.mk.injEq, eq_self_iff_true, and_true, ← fpFB_fst_eq_zero_iff hE hθ]
  constructor <;> intro h <;> linarith

/-- Equivalence of the two cross-wall physical fixed points: `fpGBInward E θ = fpFB E θ` iff
`θ = π / 4`. -/
theorem fpGBInward_eq_fpFB_iff {E : ℝ} (hE : 0 < E) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    fpGBInward E θ = fpFB E θ ↔ θ = Real.pi / 4 := by
  rw [fpGBInward_eq_neg_fst_fpFB E hθ, fpFB_reversal_iff hE hθ]

/-- Closed-form two-bounce composition `mapGBInward E θ ∘ mapFBInward E θ` on `0 ≤ uw.2`,
`uw.2 ^ 2 ≤ 2 * E`. -/
lemma mapGBInward_comp_mapFBInward_apply {E : ℝ} {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2))
    {uw : ℝ × ℝ} (hw : 0 ≤ uw.2) (hwE : uw.2 ^ 2 ≤ 2 * E) :
    mapGBInward E θ (mapFBInward E θ uw) =
      (uw.1 + 2 * (Real.sqrt (2 * E - uw.2 ^ 2) - uw.2 * Real.cot θ), uw.2) := by
  rcases uw with ⟨u, w⟩
  dsimp only at hw hwE ⊢
  have hmul : Real.tan θ * Real.cot θ = 1 := tan_mul_cot_of_mem_Ioo_pi_div_two hθ
  have hsq1 : Real.sqrt (2 * E - w ^ 2) ^ 2 = 2 * E - w ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hwE)
  have hsq2 : Real.sqrt (2 * E - Real.sqrt (2 * E - w ^ 2) ^ 2) = w := by
    rw [hsq1, show 2 * E - (2 * E - w ^ 2) = w ^ 2 by ring, Real.sqrt_sq hw]
  rw [mapFBInward_def, mapGBInward_def, hsq2]
  ext
  · dsimp; linear_combination (u + Real.sqrt (2 * E - w ^ 2)) * hmul
  · rfl

/-- Classification of all two-bounce fixed points of `mapGBInward E θ ∘ mapFBInward E θ`:
`uw` is fixed if and only if `uw.2 = √(2E) sin θ`. -/
theorem mapGBInward_comp_mapFBInward_eq_self_iff {E : ℝ} (hE : 0 ≤ E) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) {uw : ℝ × ℝ} (hw : 0 ≤ uw.2)
    (hwE : uw.2 ^ 2 ≤ 2 * E) :
    mapGBInward E θ (mapFBInward E θ uw) = uw ↔
      uw.2 = Real.sqrt (2 * E) * Real.sin θ := by
  rcases uw with ⟨u, w⟩
  dsimp only at hw hwE ⊢
  have hs : 0 < Real.sin θ := sin_pos_of_mem_Ioo_pi_div_two hθ
  have hc : 0 < Real.cos θ := cos_pos_of_mem_Ioo_pi_div_two hθ
  rw [mapGBInward_comp_mapFBInward_apply hθ hw hwE, Prod.mk.injEq, eq_self_iff_true, and_true]
  constructor
  · intro h
    have heq : Real.sqrt (2 * E - w ^ 2) = w * Real.cot θ := by linarith
    have hsq : 2 * E - w ^ 2 = (w * Real.cot θ) ^ 2 := by
      rw [← heq, Real.sq_sqrt (sub_nonneg.mpr hwE)]
    have hw_sq : w ^ 2 = (Real.sqrt (2 * E) * Real.sin θ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]
      have hid : 1 + Real.cot θ ^ 2 = 1 / Real.sin θ ^ 2 := by
        rw [Real.cot_eq_cos_div_sin]; field_simp [hs.ne']
        linear_combination Real.sin_sq_add_cos_sq θ
      have h1 : w ^ 2 * (1 + Real.cot θ ^ 2) = 2 * E := by linarith
      rw [hid] at h1; field_simp [hs.ne'] at h1 ⊢; linarith
    exact (sq_eq_sq₀ hw (mul_nonneg (Real.sqrt_nonneg _) hs.le)).mp hw_sq
  · intro hw_val
    have hsq_sin : w ^ 2 = 2 * E * Real.sin θ ^ 2 := by
      rw [hw_val, mul_pow, Real.sq_sqrt (by linarith)]
    have hrad : 2 * E - w ^ 2 = (Real.sqrt (2 * E) * Real.cos θ) ^ 2 := by
      rw [hsq_sin, mul_pow, Real.sq_sqrt (by linarith)]
      linear_combination -2 * E * Real.sin_sq_add_cos_sq θ
    have hsqrt : Real.sqrt (2 * E - w ^ 2) = Real.sqrt (2 * E) * Real.cos θ := by
      rw [hrad, Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) hc.le)]
    have hcot_sin : w * Real.cot θ = Real.sqrt (2 * E) * Real.cos θ := by
      rw [hw_val, Real.cot_eq_cos_div_sin]; field_simp [hs.ne']
    rw [hsqrt, hcot_sin]; ring

/-- Equal-normal alternating bounce characterization: for `0 < E` and `θ ∈ (0, π / 2)`,
`(u, √E)` is fixed under `mapGBInward E θ ∘ mapFBInward E θ` iff `θ = π / 4`. -/
theorem mapGBInward_comp_mapFBInward_sqrt_eq_self_iff {E : ℝ} (hE : 0 < E) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) (u : ℝ) :
    mapGBInward E θ (mapFBInward E θ (u, Real.sqrt E)) = (u, Real.sqrt E) ↔
      θ = Real.pi / 4 := by
  have hsqrtE : 0 < Real.sqrt E := Real.sqrt_pos.mpr hE
  rw [mapGBInward_comp_mapFBInward_eq_self_iff hE.le hθ (Real.sqrt_nonneg _)
    (by rw [Real.sq_sqrt hE.le]; linarith), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  constructor
  · intro h
    have hsin : Real.sin θ = 1 / Real.sqrt 2 := by
      have h1 : Real.sqrt 2 * Real.sin θ = 1 :=
        mul_left_cancel₀ hsqrtE.ne'
          (by linarith : Real.sqrt E * (Real.sqrt 2 * Real.sin θ) = Real.sqrt E * 1)
      exact (eq_div_iff (by positivity : Real.sqrt 2 ≠ 0)).mpr (by linarith)
    have hcos : Real.cos θ = 1 / Real.sqrt 2 := by
      have hc : 0 < Real.cos θ := cos_pos_of_mem_Ioo_pi_div_two hθ
      have hcsq : Real.cos θ ^ 2 = (1 / Real.sqrt 2) ^ 2 := by
        have hid := Real.sin_sq_add_cos_sq θ; rw [hsin] at hid; norm_num at hid ⊢; linarith
      exact (sq_eq_sq₀ hc.le (by positivity)).mp hcsq
    exact (sin_eq_cos_iff_eq_pi_div_four hθ).mp (by rw [hsin, hcos])
  · rintro rfl
    rw [Real.sin_pi_div_four]
    have h2 : Real.sqrt 2 ^ 2 = 2 := by norm_num
    field_simp; nlinarith [h2]

/-- Initial position on $\partial\mathcal{Q}_A$ of the perpendicular period-2 orbit. -/
noncomputable def perpBounceInitPos (E θ : ℝ) : Plane := (E * Real.cos θ) • erW θ

/-- Initial velocity (normal to $\partial\mathcal{Q}_A$) of the perpendicular period-2 orbit. -/
noncomputable def perpBounceInitVel (E θ : ℝ) : Plane := (Real.sqrt (2 * E) * Real.sin θ) • eθW θ

/-- Hit position on $\partial\mathcal{Q}_B$ of the perpendicular period-2 orbit. -/
noncomputable def perpBounceHitPos (E θ : ℝ) : Plane := (E * Real.sin θ) • eθW θ

/-- Post-reflection velocity (normal to $\partial\mathcal{Q}_B$) of the perpendicular orbit. -/
noncomputable def perpBounceHitPostVel (E θ : ℝ) : Plane := (Real.sqrt (2 * E) * Real.cos θ) • erW θ

lemma perpBounceInitPos_def (E θ : ℝ) : perpBounceInitPos E θ = (E * Real.cos θ) • erW θ := rfl

lemma perpBounceInitVel_def (E θ : ℝ) :
    perpBounceInitVel E θ = (Real.sqrt (2 * E) * Real.sin θ) • eθW θ := rfl

lemma perpBounceHitPos_def (E θ : ℝ) : perpBounceHitPos E θ = (E * Real.sin θ) • eθW θ := rfl

lemma perpBounceHitPostVel_def (E θ : ℝ) :
    perpBounceHitPostVel E θ = (Real.sqrt (2 * E) * Real.cos θ) • erW θ := rfl

/-- Full phase-space self-retracing perpendicular period-2 orbit on `Plane × Plane`: for every
`0 < E` and `θ ∈ (0, π / 2)`, launching perpendicularly from `perpBounceInitPos E θ ∈ wallA θ`
hits `perpBounceHitPos E θ ∈ wallB θ` perpendicularly at `T = √(2E)` and returns along the
exact time-reversed parabola to `(perpBounceInitPos E θ, perpBounceInitVel E θ)` in period
`2 * √(2E)`. The two normal speeds coincide (at `fpFB E θ = (0, √E)`) iff `θ = π / 4`. -/
theorem perpBounce_period_two {E : ℝ} (hE : 0 < E) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    let T := Real.sqrt (2 * E)
    let qA := perpBounceInitPos E θ
    let pA := perpBounceInitVel E θ
    let qB := perpBounceHitPos E θ
    let pB := perpBounceHitPostVel E θ
    qA ∈ wallA θ ∧ qB ∈ wallB θ ∧ energy qA pA = E ∧ energy qB pB = E ∧
    (∀ t ∈ Set.Ioo 0 T, freeFlightPos qA pA t ∈ allowedRegion θ \ wedge θ) ∧
    freeFlightPos qA pA T = qB ∧ reflectWallB θ (freeFlightVel pA T) = pB ∧
    (∀ t ∈ Set.Ioo 0 T, freeFlightPos qB pB t ∈ allowedRegion θ \ wedge θ) ∧
    freeFlightPos qB pB T = qA ∧ reflectWallA θ (freeFlightVel pB T) = pA ∧
    (∀ t : ℝ, freeFlightPos qB pB t = freeFlightPos qA pA (T - t) ∧
      freeFlightVel pB t = -freeFlightVel pA (T - t)) ∧
    ((basisW θ).repr pA 1 = (basisBInward θ).repr pB 1 ↔ θ = Real.pi / 4) := by
  intro T qA pA qB pB
  have hs : 0 < Real.sin θ := sin_pos_of_mem_Ioo_pi_div_two hθ
  have hc : 0 < Real.cos θ := cos_pos_of_mem_Ioo_pi_div_two hθ
  have hTpos : 0 < T := Real.sqrt_pos.mpr (by linarith)
  have hTsq : T ^ 2 = 2 * E := Real.sq_sqrt (by linarith)
  have hqA_mem : qA ∈ wallA θ :=
    (mem_wallA_iff_exists_nonneg_smul hθ _).mpr ⟨E * Real.cos θ, mul_nonneg hE.le hc.le, rfl⟩
  have hqB_mem : qB ∈ wallB θ :=
    (mem_wallB_iff_exists_nonneg_smul hθ _).mpr ⟨E * Real.sin θ, mul_nonneg hE.le hs.le, rfl⟩
  have hqA : (basisW θ).repr qA 0 = E * Real.cos θ ∧ (basisW θ).repr qA 1 = 0 := by
    simpa only [qA, perpBounceInitPos_def, zero_smul, add_zero] using
      basisW_repr_smul_erW_add_smul_eθW θ (E * Real.cos θ) 0
  have hpA : (basisW θ).repr pA 0 = 0 ∧ (basisW θ).repr pA 1 = T * Real.sin θ := by
    simpa only [pA, perpBounceInitVel_def, zero_smul, zero_add] using
      basisW_repr_smul_erW_add_smul_eθW θ 0 (T * Real.sin θ)
  have hqB : (basisW θ).repr qB 0 = 0 ∧ (basisW θ).repr qB 1 = E * Real.sin θ := by
    simpa only [qB, perpBounceHitPos_def, zero_smul, zero_add] using
      basisW_repr_smul_erW_add_smul_eθW θ 0 (E * Real.sin θ)
  have hpB : (basisW θ).repr pB 0 = T * Real.cos θ ∧ (basisW θ).repr pB 1 = 0 := by
    simpa only [pB, perpBounceHitPostVel_def, zero_smul, add_zero] using
      basisW_repr_smul_erW_add_smul_eθW θ (T * Real.cos θ) 0
  have hEnergyA : energy qA pA = E := by
    rw [energy_eq_basisW θ qA pA, hqA.1, hqA.2, hpA.1, hpA.2]
    rw [show (0 ^ 2 + (T * Real.sin θ) ^ 2) / 2 + (E * Real.cos θ * Real.cos θ + 0 * Real.sin θ) =
      E * (Real.sin θ ^ 2 + Real.cos θ ^ 2) by rw [mul_pow, hTsq]; ring,
      Real.sin_sq_add_cos_sq, mul_one]
  have hEnergyB : energy qB pB = E := by
    rw [energy_eq_basisW θ qB pB, hqB.1, hqB.2, hpB.1, hpB.2]
    rw [show ((T * Real.cos θ) ^ 2 + 0 ^ 2) / 2 + (0 * Real.cos θ + E * Real.sin θ * Real.sin θ) =
      E * (Real.cos θ ^ 2 + Real.sin θ ^ 2) by rw [mul_pow, hTsq]; ring,
      Real.cos_sq_add_sin_sq, mul_one]
  have hhitPos : freeFlightPos qA pA T = qB := plane_ext_basisW
    (by rw [basisW_repr_freeFlightPos_zero, hqA.1, hpA.1, hqB.1]
        linear_combination -Real.cos θ * hTsq / 2)
    (by rw [basisW_repr_freeFlightPos_one, hqA.2, hpA.2, hqB.2]
        linear_combination Real.sin θ * hTsq / 2)
  have hpreVelA : freeFlightVel pA T = -pB := plane_ext_basisW
    (by rw [basisW_repr_freeFlightVel_zero, hpA.1, map_neg, PiLp.neg_apply, hpB.1]; ring)
    (by rw [basisW_repr_freeFlightVel_one, hpA.2, map_neg, PiLp.neg_apply, hpB.2]; ring)
  have hreflB : reflectWallB θ (freeFlightVel pA T) = pB := by
    rw [hpreVelA]
    exact plane_ext_basisW
      (by rw [basisW_repr_reflectWallB_zero, map_neg, PiLp.neg_apply, neg_neg])
      (by rw [basisW_repr_reflectWallB_one, map_neg, PiLp.neg_apply, hpB.2, neg_zero])
  have htimeRev : ∀ t : ℝ, freeFlightPos qB pB t = freeFlightPos qA pA (T - t) ∧
      freeFlightVel pB t = -freeFlightVel pA (T - t) := by
    intro t
    have hpB_eq : pB = -(pA + T • gravityC) := by rw [← freeFlightVel_def, hpreVelA, neg_neg]
    constructor
    · rw [← hhitPos, freeFlightPos_def, freeFlightPos_def, freeFlightPos_def, hpB_eq]
      ext i; fin_cases i <;> simp <;> ring
    · rw [freeFlightVel_def, freeFlightVel_def, hpB_eq]
      ext i; fin_cases i <;> simp; ring
  have hintA : ∀ t ∈ Set.Ioo 0 T, freeFlightPos qA pA t ∈ allowedRegion θ \ wedge θ := by
    intro t ht
    apply mem_interior_of_basisW_pos hθ
    · rw [basisW_repr_freeFlightPos_zero, hqA.1, hpA.1,
        show E * Real.cos θ + t * 0 - t ^ 2 / 2 * Real.cos θ =
          ((T ^ 2 - t ^ 2) / 2) * Real.cos θ by rw [hTsq]; ring]
      exact mul_pos (div_pos (sub_pos.mpr (by nlinarith [ht.1, ht.2])) (by norm_num)) hc
    · rw [basisW_repr_freeFlightPos_one, hqA.2, hpA.2,
        show 0 + t * (T * Real.sin θ) - t ^ 2 / 2 * Real.sin θ =
          (t * (T - t / 2)) * Real.sin θ by ring]
      exact mul_pos (mul_pos ht.1 (by linarith [ht.2])) hs
  have hintB : ∀ t ∈ Set.Ioo 0 T, freeFlightPos qB pB t ∈ allowedRegion θ \ wedge θ := fun t ht =>
    by rw [(htimeRev t).1]; exact hintA (T - t) ⟨sub_pos.mpr ht.2, by linarith [ht.1]⟩
  have hretPos : freeFlightPos qB pB T = qA := by
    rw [(htimeRev T).1, sub_self, freeFlightPos_zero]
  have hreflA : reflectWallA θ (freeFlightVel pB T) = pA := by
    rw [(htimeRev T).2, sub_self, freeFlightVel_zero]
    exact plane_ext_basisW
      (by rw [basisW_repr_reflectWallA_zero, map_neg, PiLp.neg_apply, hpA.1, neg_zero])
      (by rw [basisW_repr_reflectWallA_one, map_neg, PiLp.neg_apply, neg_neg])
  have hnormal_iff : (basisW θ).repr pA 1 = (basisBInward θ).repr pB 1 ↔ θ = Real.pi / 4 := by
    rw [basisBInward_repr_one, hpA.2, hpB.1, mul_right_inj' hTpos.ne',
      sin_eq_cos_iff_eq_pi_div_four hθ]
  exact ⟨hqA_mem, hqB_mem, hEnergyA, hEnergyB, hintA, hhitPos, hreflB, hintB, hretPos, hreflA,
    htimeRev, hnormal_iff⟩

end SymmetricAngleAndPerpBounce

end Papers.arxiv_2206_04997
