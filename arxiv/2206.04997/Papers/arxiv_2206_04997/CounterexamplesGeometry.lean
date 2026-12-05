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
# Geometry, Collision-Map Sign, and Equation Counterexamples

Lean 4 counterexamples, proved under standard Lean axioms on configuration space `Plane` and phase
space `Plane × Plane`, documenting compiled-source sign and equation discrepancies in
`manuscript_rowb_arxiv.tex` (`arXiv:2206.04997` v1), Sections
2.1, 2.2, 2.3, and 3.1.

## Main declarations

- Section 2.1: `printedWallB`, `printedWallB_at_pi_div_four_collapses`,
  `printedWallB_not_orthogonal`.
- Section 2.2 (–):
  `no_sign_chart_GA_FB`, `no_sign_chart_FA_GB`, `no_consistent_sign_chart_for_printed_maps`,
  `printedGB_ne_physical`, `printedGA_ne_physical_inward`.
- Sections 2.3 & 3.1:
  `freeFlight_uTilde_ne_cos_phi`, `theta_pi_div_three_fpGB_ne_fpFB`,
  `theta_pi_div_three_perpBounce_normal_ne`, `printed_collision_maps_discrepancy_summary`.

## Source discrepancy notes

See `Papers/arxiv_2206_04997/README.md` (`## Formalization Notes`) for full discussion of these
compiled-source sign and equation discrepancies.
-/

public section

open scoped Real InnerProductSpace

namespace Papers.arxiv_2206_04997

section GeometrySignDiscrepancy

/-- The printed left-hand wall candidate `{(x, y) : x ≤ 0 ∧ y = x * tan θ}` in `Plane`. -/
@[expose] noncomputable def printedWallB (θ : ℝ) : Set Plane :=
  {q | q 0 ≤ 0 ∧ q 1 = q 0 * Real.tan θ}

/-- Definitional unfolding of `printedWallB`. -/
lemma printedWallB_def (θ : ℝ) :
    printedWallB θ = {q | q 0 ≤ 0 ∧ q 1 = q 0 * Real.tan θ} := rfl

/-- Membership characterization for `printedWallB`. -/
@[simp, grind =]
lemma mem_printedWallB_iff (θ : ℝ) (q : Plane) :
    q ∈ printedWallB θ ↔ q 0 ≤ 0 ∧ q 1 = q 0 * Real.tan θ := Iff.rfl

/-- At `θ = π / 4`, the printed left-hand wall intersects the upper half-plane `{q | 0 ≤ q 1}`
only at the origin, while `mkPlane (-1) (-1)` lies on `printedWallB (π / 4)` and on the ray
opposite `erW (π / 4)` in the lower half-plane outside `allowedRegion (π / 4)`. -/
theorem printedWallB_at_pi_div_four_collapses :
    let θ := Real.pi / 4
    let q := mkPlane (-1) (-1)
    printedWallB θ ∩ {p : Plane | 0 ≤ p 1} = ({0} : Set Plane) ∧
    q ∈ printedWallB θ ∧ q 1 = -1 ∧ q 1 < 0 ∧
    q = (-Real.sqrt 2) • erW θ ∧
    (-erW θ) ∈ printedWallB θ ∧
    q ∉ allowedRegion θ ∧
    billiardH (q, 0) < 0 := by
  intro θ q
  have hθ : θ ∈ Set.Ioo 0 (Real.pi / 2) :=
    ⟨by positivity, by dsimp [θ]; linarith [Real.pi_pos]⟩
  have htan : Real.tan θ = 1 := Real.tan_pi_div_four
  have hinter : printedWallB θ ∩ {p : Plane | 0 ≤ p 1} = ({0} : Set Plane) := by
    ext p
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff,
      mem_printedWallB_iff, htan, mul_one]
    constructor
    · rintro ⟨⟨hx, hy⟩, hy0⟩
      rw [← mkPlane_eta p, show p 0 = 0 by linarith, show p 1 = 0 by linarith, mkPlane_zero_zero]
    · rintro rfl; simp
  have hq_mem : q ∈ printedWallB θ := by
    rw [mem_printedWallB_iff, htan]; simp only [q, mkPlane_zero, mkPlane_one]; norm_num
  have hq_y : q 1 = -1 := by simp only [q, mkPlane_one]
  have hq_ray : q = (-Real.sqrt 2) • erW θ := by
    ext i
    fin_cases i
    · dsimp [θ]; simp only [q, mkPlane_zero, Real.sin_pi_div_four]; ring_nf; norm_num
    · dsimp [θ]; simp only [q, mkPlane_one, Real.cos_pi_div_four]; ring_nf; norm_num
  have hneg_er : (-erW θ) ∈ printedWallB θ := by
    rw [mem_printedWallB_iff, htan, mul_one]; dsimp [θ]
    refine ⟨neg_nonpos.mpr (by rw [Real.sin_pi_div_four]; positivity),
      by simp only [Real.sin_pi_div_four, Real.cos_pi_div_four]⟩
  have hq_not : q ∉ allowedRegion θ := by
    rw [mem_allowedRegion_iff_wedgeCoords hθ]
    rintro ⟨hr, _⟩
    have hinner : ⟪q, erW θ⟫_ℝ = -Real.sqrt 2 := by
      dsimp [θ]; rw [inner_plane, erW_zero, erW_one, Real.sin_pi_div_four, Real.cos_pi_div_four]
      simp only [q, mkPlane_zero, mkPlane_one]; ring
    linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
  have hH : billiardH (q, 0) < 0 := by
    rw [billiardH_def]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      zero_add, q, mkPlane_one]; norm_num
  exact ⟨hinter, hq_mem, hq_y, by linarith, hq_ray, hneg_er, hq_not, hH⟩

/-- For every `θ ∈ (0, π / 2)`, `qA = erW θ ∈ wallA θ` and `qB_printed = mkPlane (-cos θ)
(-sin θ) ∈ printedWallB θ` are nonzero vectors with strictly negative inner product `-sin (2 * θ)`,
forming an obtuse angle `π / 2 + 2 * θ` rather than orthogonality, whereas `eθW θ ∈ wallB θ` is
orthogonal to `erW θ`. -/
theorem printedWallB_not_orthogonal {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    let qA := erW θ
    let qB_printed := mkPlane (-Real.cos θ) (-Real.sin θ)
    let qB := eθW θ
    qA ∈ wallA θ ∧ qA ≠ 0 ∧
    qB_printed ∈ printedWallB θ ∧ qB_printed ≠ 0 ∧
    ⟪qA, qB_printed⟫_ℝ = -Real.sin (2 * θ) ∧
    ⟪qA, qB_printed⟫_ℝ = Real.cos (Real.pi / 2 + 2 * θ) ∧
    ⟪qA, qB_printed⟫_ℝ < 0 ∧ ⟪qA, qB_printed⟫_ℝ ≠ 0 ∧
    qB ∈ wallB θ ∧ qB ≠ 0 ∧ ⟪qA, qB⟫_ℝ = 0 := by
  intro qA qB_printed qB
  have hc : 0 < Real.cos θ := cos_pos_of_mem_Ioo_pi_div_two hθ
  have hqA_mem : qA ∈ wallA θ :=
    (mem_wallA_iff_wedgeCoords hθ qA).2 (by simp only [qA, inner_erW_self, zero_le_one,
      inner_erW_eθW, and_self])
  have hqA_ne : qA ≠ 0 := erW_ne_zero θ
  have hqBp_mem : qB_printed ∈ printedWallB θ := by
    rw [mem_printedWallB_iff]
    simp only [qB_printed, mkPlane_zero, mkPlane_one, neg_nonpos]
    refine ⟨hc.le, ?_⟩
    rw [Real.tan_eq_sin_div_cos]; field_simp [hc.ne']
  have hqBp_ne : qB_printed ≠ 0 := by
    intro h
    have hnorm := congrArg (fun p : Plane => ‖p‖ ^ 2) h
    simp only [qB_printed, norm_sq_mkPlane, neg_sq, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, Real.cos_sq_add_sin_sq] at hnorm
    linarith
  have hinner : ⟪qA, qB_printed⟫_ℝ = -Real.sin (2 * θ) := by
    rw [inner_plane]
    simp only [qA, qB_printed, erW_zero, erW_one, mkPlane_zero, mkPlane_one, Real.sin_two_mul]
    ring
  have hcos : ⟪qA, qB_printed⟫_ℝ = Real.cos (Real.pi / 2 + 2 * θ) := by
    rw [hinner, Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
  have hsin2 : 0 < Real.sin (2 * θ) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2])
  have hlt : ⟪qA, qB_printed⟫_ℝ < 0 := by linarith
  have hqB_mem : qB ∈ wallB θ :=
    (mem_wallB_iff_wedgeCoords hθ qB).2 (by simp only [qB, inner_eθW_erW, inner_eθW_self,
      zero_le_one, and_self])
  exact ⟨hqA_mem, hqA_ne, hqBp_mem, hqBp_ne, hinner, hcos, hlt, hlt.ne, hqB_mem,
    eθW_ne_zero θ, inner_erW_eθW θ⟩

end GeometrySignDiscrepancy

section SignDiscrepancy

/-- Matching physical inward-normal `mapGAInward` and `mapFBInward` to `mapGAStrictR` and
`mapFBInward` under any signed wall-coordinate chart `(aA, sA, aB, sB)` with `sB ^ 2 = 1` is
impossible: `mapGAInward` forces `aB * sB = -1` while `mapFBInward` forces `aB * sB = 1`. -/
lemma no_sign_chart_GA_FB {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) (aA sA aB sB : ℝ)
    (hsB : sB ^ 2 = 1) :
    ¬ ((∀ u w : ℝ, 0 < w →
          aB * (mapGAInward θ (u, w)).1 = aB * u + 2 * (sB * w) * Real.tan θ) ∧
       (∀ E u w : ℝ, 0 < w → w ^ 2 ≤ 2 * E →
          aB * (mapFBInward E θ (u, w)).1 =
            sA * w - (aA * u + sB * (mapFBInward E θ (u, w)).2) * Real.tan θ)) := by
  rintro ⟨hGA, hFB⟩
  have htan : Real.tan θ ≠ 0 := (tan_pos_of_mem_Ioo_pi_div_two hθ).ne'
  have hGA0 := hGA 0 1 one_pos
  rw [mapGAInward_fst] at hGA0
  have haBsB_neg : aB * sB = -1 := by
    have hab : aB + sB = 0 :=
      (mul_eq_zero.mp (by linarith : (aB + sB) * Real.tan θ = 0)).resolve_right htan
    linear_combination sB * hab - hsB
  have hFB1 := hFB 1 0 1 one_pos (by norm_num)
  have hFB2 := hFB (5 / 2) 0 1 one_pos (by norm_num)
  rw [mapFBInward_fst, mapFBInward_snd] at hFB1 hFB2
  rw [show Real.sqrt (2 * 1 - 1 ^ 2) = 1 by norm_num] at hFB1
  rw [show Real.sqrt (2 * (5 / 2) - 1 ^ 2) = 2 by
    rw [show (2 : ℝ) * (5 / 2) - 1 ^ 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at hFB2
  have hab_eq : aB = sB :=
    sub_eq_zero.mp ((mul_eq_zero.mp (by linarith : (aB - sB) * Real.tan θ = 0)).resolve_right htan)
  have haBsB_pos : aB * sB = 1 := by rw [hab_eq, ← sq, hsB]
  linarith

/-- Matching physical inward-normal `mapFA` and `mapGBInward` to `mapFA` and `printedGB` under
any signed wall-coordinate chart `(aA, sA, aB, sB)` with `sA ^ 2 = 1` is impossible: `mapFA`
forces `aA * sA = 1` while `printedGB` forces `aA * sA = -1`. -/
lemma no_sign_chart_FA_GB {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) (aA sA aB sB : ℝ)
    (hsA : sA ^ 2 = 1) :
    ¬ ((∀ u w : ℝ, 0 < w →
          aA * (mapFA θ (u, w)).1 = aA * u - 2 * (sA * w) * Real.cot θ) ∧
       (∀ E u w : ℝ, 0 < w → w ^ 2 ≤ 2 * E →
          aA * (mapGBInward E θ (u, w)).1 =
            -(sB * w) - (aB * u - sA * (mapGBInward E θ (u, w)).2) * Real.cot θ)) := by
  rintro ⟨hFA, hGB⟩
  have hcot : Real.cot θ ≠ 0 := (cot_pos_of_mem_Ioo_pi_div_two hθ).ne'
  have hFA0 := hFA 0 1 one_pos
  rw [mapFA_fst] at hFA0
  have haAsA_pos : aA * sA = 1 := by
    have hmul : (aA - sA) * Real.cot θ = 0 := by linarith
    have has : aA = sA := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hcot)
    rw [has, ← sq, hsA]
  have hGB1 := hGB 1 0 1 one_pos (by norm_num)
  have hGB2 := hGB (5 / 2) 0 1 one_pos (by norm_num)
  rw [mapGBInward_fst, mapGBInward_snd] at hGB1 hGB2
  rw [show Real.sqrt (2 * 1 - 1 ^ 2) = 1 by norm_num] at hGB1
  rw [show Real.sqrt (2 * (5 / 2) - 1 ^ 2) = 2 by
    rw [show (2 : ℝ) * (5 / 2) - 1 ^ 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at hGB2
  have has : aA + sA = 0 :=
    (mul_eq_zero.mp (by linarith : (aA + sA) * Real.cot θ = 0)).resolve_right hcot
  have haAsA_neg : aA * sA = -1 := by linear_combination sA * has - hsA
  linarith

/-- Sign-chart impossibility theorem: no choice of coordinate signs `(aA, sA, aB, sB)` with
`sB ^ 2 = 1` transforms the physical inward-normal collision maps (`mapFA`, `mapGAInward`,
`mapFBInward`, `mapGBInward`) simultaneously into `mapFA`, `mapGAStrictR`, `mapFBInward`, and
`printedGB`. -/
theorem no_consistent_sign_chart_for_printed_maps {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) (aA sA aB sB : ℝ) (hsB : sB ^ 2 = 1) :
    ¬ ((∀ u w : ℝ, 0 < w →
          aA * (mapFA θ (u, w)).1 = aA * u - 2 * (sA * w) * Real.cot θ) ∧
       (∀ u w : ℝ, 0 < w →
          aB * (mapGAInward θ (u, w)).1 = aB * u + 2 * (sB * w) * Real.tan θ) ∧
       (∀ E u w : ℝ, 0 < w → w ^ 2 ≤ 2 * E →
          aB * (mapFBInward E θ (u, w)).1 =
            sA * w - (aA * u + sB * (mapFBInward E θ (u, w)).2) * Real.tan θ) ∧
       (∀ E u w : ℝ, 0 < w → w ^ 2 ≤ 2 * E →
          aA * (mapGBInward E θ (u, w)).1 =
            -(sB * w) - (aB * u - sA * (mapGBInward E θ (u, w)).2) * Real.cot θ)) := by
  rintro ⟨_, hGA, hFB, _⟩
  exact no_sign_chart_GA_FB hθ aA sA aB sB hsB ⟨hGA, hFB⟩

private lemma pi_div_four_mem_Ioo : Real.pi / 4 ∈ Set.Ioo 0 (Real.pi / 2) :=
  ⟨by positivity, by linarith [Real.pi_pos]⟩

private lemma cot_pi_div_four : Real.cot (Real.pi / 4) = 1 := by
  rw [Real.cot_eq_cos_div_sin, Real.cos_pi_div_four, Real.sin_pi_div_four, div_self (by positivity)]

/-- Concrete phase-space counterexample at $\theta = \pi / 4$: parabolic free flight from
`wallB (π / 4)` to `wallA (π / 4)` yields post-collision $\mathcal{B}_W$ coordinates `(-1, 4)`,
whereas `printedGB` gives `(1, 4)` under the inward-normal sign `w = 3` and `(7, 4)` under the
strict $\mathcal{B}_R(\pi - \theta)$ sign `w = -3`. -/
theorem printedGB_ne_physical :
    let θ := Real.pi / 4
    let q₀ : Plane := (8 * Real.sqrt 2) • eθW θ
    let p₀ : Plane := (3 : ℝ) • erW θ
    let E := energy q₀ p₀
    let T := flightTimeGB E θ p₀
    q₀ ∈ wallB θ ∧ E = 25 / 2 ∧ T = 4 * Real.sqrt 2 ∧ 0 < T ∧ T ≤ flightTimeGA θ p₀ ∧
    freeFlightPos q₀ p₀ T ∈ wallA θ ∧
    ((basisW θ).repr (reflectWallA θ (freeFlightVel p₀ T)) 0,
      (basisW θ).repr (reflectWallA θ (freeFlightVel p₀ T)) 1) = (-1, 4) ∧
    printedGB E θ ((basisBInward θ).repr p₀ 0, (basisBInward θ).repr p₀ 1) ≠ (-1, 4) ∧
    printedGB E θ ((basisR (Real.pi - θ)).repr p₀ 0, (basisR (Real.pi - θ)).repr p₀ 1) ≠
      (-1, 4) := by
  intro θ q₀ p₀ E T
  have hθ : θ ∈ Set.Ioo 0 (Real.pi / 2) := pi_div_four_mem_Ioo
  have hq₀ : q₀ ∈ wallB θ :=
    (mem_wallB_iff_exists_nonneg_smul hθ _).mpr ⟨8 * Real.sqrt 2, by positivity, rfl⟩
  have hqB_coords : (basisBInward θ).repr q₀ 0 = 8 * Real.sqrt 2 ∧
      (basisBInward θ).repr q₀ 1 = 0 := by
    simpa [q₀] using basisBInward_repr_smul_eθW_add_smul_erW θ (8 * Real.sqrt 2) 0
  have hpB_coords : (basisBInward θ).repr p₀ 0 = 0 ∧ (basisBInward θ).repr p₀ 1 = 3 := by
    simpa [p₀] using basisBInward_repr_smul_eθW_add_smul_erW θ 0 3
  have hpR_coords : (basisR (Real.pi - θ)).repr p₀ 0 = 0 ∧
      (basisR (Real.pi - θ)).repr p₀ 1 = -3 := by
    rw [basisR_pi_sub_repr_zero, basisR_pi_sub_repr_one, ← basisBInward_repr_zero,
      ← basisBInward_repr_one, hpB_coords.1, hpB_coords.2]; norm_num
  have hE : E = 25 / 2 := by
    dsimp [E]
    rw [energy_eq_basisBInward θ q₀ p₀, hpB_coords.1, hpB_coords.2, hqB_coords.1, hqB_coords.2,
      show θ = Real.pi / 4 from rfl, Real.sin_pi_div_four]
    ring_nf; norm_num
  have hsqrt16 : Real.sqrt (2 * (25 / 2) - 3 ^ 2) = 4 := by
    rw [show (2 : ℝ) * (25 / 2) - 3 ^ 2 = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt16' : Real.sqrt (2 * (25 / 2) - (-3 : ℝ) ^ 2) = 4 := by
    rw [show (2 : ℝ) * (25 / 2) - (-3 : ℝ) ^ 2 = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hT : T = 4 * Real.sqrt 2 := by
    dsimp [T]; rw [flightTimeGB_def, hE, hpB_coords.1, hpB_coords.2, hsqrt16,
      show θ = Real.pi / 4 from rfl, Real.sin_pi_div_four]; field_simp; norm_num
  have hTGA : flightTimeGA θ p₀ = 6 * Real.sqrt 2 := by
    rw [flightTimeGA_def, hpB_coords.2, show θ = Real.pi / 4 from rfl, Real.cos_pi_div_four]
    field_simp; norm_num
  have hTpos : 0 < T := by rw [hT]; positivity
  have hTle : T ≤ flightTimeGA θ p₀ := by
    rw [hT, hTGA]; linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
  have hGB := freeFlight_mapGB hθ hq₀ (Or.inl (by rw [hqB_coords.1]; positivity)) hTle
  have hpost : ((basisW θ).repr (reflectWallA θ (freeFlightVel p₀ T)) 0,
      (basisW θ).repr (reflectWallA θ (freeFlightVel p₀ T)) 1) = (-1, 4) := by
    rw [hGB.2.2.2.1, show energy q₀ p₀ = E from rfl, hE, hpB_coords.1, hpB_coords.2,
      mapGBInward_def, hsqrt16, show θ = Real.pi / 4 from rfl, cot_pi_div_four]; norm_num
  have hne1 : printedGB E θ ((basisBInward θ).repr p₀ 0, (basisBInward θ).repr p₀ 1) ≠ (-1, 4) := by
    rw [hpB_coords.1, hpB_coords.2, printedGB_def, hE, hsqrt16,
      show θ = Real.pi / 4 from rfl, cot_pi_div_four]; norm_num
  have hne2 : printedGB E θ ((basisR (Real.pi - θ)).repr p₀ 0,
      (basisR (Real.pi - θ)).repr p₀ 1) ≠ (-1, 4) := by
    rw [hpR_coords.1, hpR_coords.2, printedGB_def, hE, hsqrt16',
      show θ = Real.pi / 4 from rfl, cot_pi_div_four]; norm_num
  exact ⟨hq₀, hE, hT, hTpos, hTle, hGB.2.2.1, hpost, hne1, hne2⟩

/-- Concrete phase-space discrepancy for `G_A` under inward-normal coordinates: starting at
`0 ∈ wallB (π / 4)` with `(u₀, w₀) = (4, 1)` in `basisBInward`, the particle bounces back to
`wallB (π / 4)` with inward coordinates `(2, 1)`, whereas `mapGAStrictR (π / 4) (4, 1) = (6, 1)
≠ (2, 1)`. -/
theorem printedGA_ne_physical_inward :
    let θ := Real.pi / 4
    let q₀ : Plane := 0
    let p₀ : Plane := (4 : ℝ) • eθW θ + (1 : ℝ) • erW θ
    let T := flightTimeGA θ p₀
    q₀ ∈ wallB θ ∧ 0 < T ∧ freeFlightPos q₀ p₀ T ∈ wallB θ ∧
    ((basisBInward θ).repr (reflectWallB θ (freeFlightVel p₀ T)) 0,
      (basisBInward θ).repr (reflectWallB θ (freeFlightVel p₀ T)) 1) = (2, 1) ∧
    mapGAStrictR θ ((basisBInward θ).repr p₀ 0, (basisBInward θ).repr p₀ 1) ≠ (2, 1) := by
  intro θ q₀ p₀ T
  have hθ : θ ∈ Set.Ioo 0 (Real.pi / 2) := pi_div_four_mem_Ioo
  have hq₀ : q₀ ∈ wallB θ := zero_mem_wallB θ
  have hpB : (basisBInward θ).repr p₀ 0 = 4 ∧ (basisBInward θ).repr p₀ 1 = 1 :=
    basisBInward_repr_smul_eθW_add_smul_erW θ 4 1
  have hE : energy q₀ p₀ = 17 / 2 := by
    rw [energy_eq_basisBInward θ q₀ p₀, hpB.1, hpB.2]
    dsimp [q₀]; rw [map_zero, PiLp.zero_apply]; norm_num
  have hcond : ((basisBInward θ).repr p₀ 0 - 2 * (basisBInward θ).repr p₀ 1 * Real.tan θ) ^ 2 ≤
      2 * energy q₀ p₀ - (basisBInward θ).repr p₀ 1 ^ 2 := by
    rw [hpB.1, hpB.2, hE, show θ = Real.pi / 4 from rfl, Real.tan_pi_div_four]; norm_num
  have hGA := freeFlight_mapGA hθ hq₀ (by rw [hpB.2]; norm_num) hcond
  have hpost : ((basisBInward θ).repr (reflectWallB θ (freeFlightVel p₀ T)) 0,
      (basisBInward θ).repr (reflectWallB θ (freeFlightVel p₀ T)) 1) = (2, 1) := by
    rw [hGA.2.2.2.1, hpB.1, hpB.2, mapGAInward_def, show θ = Real.pi / 4 from rfl,
      Real.tan_pi_div_four]; norm_num
  have hne : mapGAStrictR θ ((basisBInward θ).repr p₀ 0, (basisBInward θ).repr p₀ 1) ≠ (2, 1) := by
    rw [hpB.1, hpB.2, mapGAStrictR_def, show θ = Real.pi / 4 from rfl, Real.tan_pi_div_four]
    norm_num
  exact ⟨hq₀, hGA.1, hGA.2.2.1, hpost, hne⟩

end SignDiscrepancy

section EquationMisprints

/-- At `θ = π / 4`, starting from `q₀ = mkPlane 0 1 ∈ allowedRegion θ \ wedge θ` (polar angle
`φ = π / 2`) with `p₀ = 0`, free flight at `t = 1` gives `uTildeCoord θ p(1) = -cos (π / 4) ≠ 0`,
whereas substituting `cos φ` yields `0`. -/
theorem freeFlight_uTilde_ne_cos_phi :
    let θ := Real.pi / 4
    let φ := Real.pi / 2
    let q₀ := mkPlane 0 1
    let p₀ : Plane := 0
    q₀ ∈ allowedRegion θ \ wedge θ ∧
    q₀ = basisR φ 0 ∧
    uTildeCoord θ (freeFlight 1 q₀ p₀).2 = -Real.cos θ ∧
    uTildeCoord θ p₀ - 1 * Real.cos φ = 0 ∧
    uTildeCoord θ (freeFlight 1 q₀ p₀).2 ≠ uTildeCoord θ p₀ - 1 * Real.cos φ := by
  intro θ φ q₀ p₀
  have hθ : θ ∈ Set.Ioo 0 (Real.pi / 2) := pi_div_four_mem_Ioo
  have hq_in : q₀ ∈ allowedRegion θ \ wedge θ := by
    rw [Set.mem_sdiff, mem_allowedRegion_iff_wedgeCoords hθ, mem_wedge_iff_wedgeCoords hθ]
    have h1 : ⟪q₀, erW θ⟫_ℝ = Real.cos θ := by
      simp only [q₀, inner_plane, mkPlane_zero, mkPlane_one, erW_zero, erW_one]; ring
    have h2 : ⟪q₀, eθW θ⟫_ℝ = Real.sin θ := by
      simp only [q₀, inner_plane, mkPlane_zero, mkPlane_one, eθW_zero, eθW_one]; ring
    have hs : 0 < Real.sin θ := sin_pos_of_mem_Ioo_pi_div_two hθ
    have hc : 0 < Real.cos θ := cos_pos_of_mem_Ioo_pi_div_two hθ
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    rintro ⟨_, _, hz | hz⟩ <;> linarith
  have hq_basis : q₀ = basisR φ 0 := by
    rw [basisR_zero]; simp only [q₀, φ, Real.cos_pi_div_two, Real.sin_pi_div_two]
  have hu_true : uTildeCoord θ (freeFlight 1 q₀ p₀).2 = -Real.cos θ := by
    rw [uTildeCoord_freeFlight, uTildeCoord_apply]
    simp only [p₀, PiLp.zero_apply, zero_mul, add_zero, zero_sub, one_mul]
  have hu_printed : uTildeCoord θ p₀ - 1 * Real.cos φ = 0 := by
    rw [uTildeCoord_apply]
    simp only [p₀, φ, PiLp.zero_apply, zero_mul, add_zero, Real.cos_pi_div_two, mul_zero,
      sub_zero]
  have hc : 0 < Real.cos θ := cos_pos_of_mem_Ioo_pi_div_two hθ
  refine ⟨hq_in, hq_basis, hu_true, hu_printed, ?_⟩
  rw [hu_true, hu_printed]; linarith

/-- Concrete divergence at `θ = π / 3` and `E = 1`: `fpPrintedGB 1 (π / 3) = fpFB 1 (π / 3)`
has negative first coordinate while `fpGBInward 1 (π / 3)` has positive first coordinate, and
the genuine `Plane × Plane` launch from `wallB (π / 3)` reflects at `wallA (π / 3)` into
`fpGBInward 1 (π / 3)` rather than `printedGB 1 (π / 3)`. -/
theorem theta_pi_div_three_fpGB_ne_fpFB :
    let θ := Real.pi / 3
    let E := (1 : ℝ)
    θ ∈ Set.Ioo 0 (Real.pi / 2) ∧ θ ≠ Real.pi / 4 ∧
    fpPrintedGB E θ = fpFB E θ ∧
    fpGBInward E θ ≠ fpFB E θ ∧
    (fpFB E θ).1 < 0 ∧ 0 < (fpGBInward E θ).1 ∧
    ∃ q₀ p₀ : Plane,
      q₀ ∈ wallB θ ∧ energy q₀ p₀ = E ∧ 0 < flightTimeGB E θ p₀ ∧
      flightTimeGB E θ p₀ < flightTimeGA θ p₀ ∧
      freeFlightPos q₀ p₀ (flightTimeGB E θ p₀) ∈ wallA θ ∧
      ((basisW θ).repr (reflectWallA θ (freeFlightVel p₀ (flightTimeGB E θ p₀))) 0,
        (basisW θ).repr (reflectWallA θ (freeFlightVel p₀ (flightTimeGB E θ p₀))) 1) =
        fpGBInward E θ ∧
      printedGB E θ ((basisBInward θ).repr p₀ 0, (basisBInward θ).repr p₀ 1) ≠
        fpGBInward E θ := by
  intro θ E
  have hθ : θ ∈ Set.Ioo 0 (Real.pi / 2) :=
    ⟨by positivity, by dsimp [θ]; linarith [Real.pi_pos]⟩
  have hne_pi4 : θ ≠ Real.pi / 4 := by intro h; dsimp [θ] at h; linarith [Real.pi_pos]
  have hpr : fpPrintedGB E θ = fpFB E θ := fpPrintedGB_eq_fpFB E hθ
  have hneq : fpGBInward E θ ≠ fpFB E θ :=
    (fpGBInward_eq_fpFB_iff one_pos hθ).not.mpr hne_pi4
  have hsqrt3 : 1 < Real.sqrt 3 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have htan : Real.tan θ = Real.sqrt 3 := Real.tan_pi_div_three
  have hcot : Real.cot θ = 1 / Real.sqrt 3 := by
    rw [Real.cot_eq_cos_div_sin, show θ = Real.pi / 3 from rfl, Real.cos_pi_div_three,
      Real.sin_pi_div_three]; field_simp
  have hfpFB_neg : (fpFB E θ).1 < 0 := by
    rw [fpFB_def]; dsimp; rw [Real.sqrt_one, one_mul, htan]
    exact div_neg_of_neg_of_pos (by linarith) (by linarith)
  have hfpGB_pos : 0 < (fpGBInward E θ).1 := by
    rw [fpGBInward_def]; dsimp; rw [Real.sqrt_one, one_mul, hcot]
    have hcot_lt : 1 / Real.sqrt 3 < 1 := (div_lt_one (by positivity)).2 hsqrt3
    exact div_pos (by linarith) (by positivity)
  have hreal := fpGBInward_realization (E := E) one_pos hθ
  set sStar := 2 * E * Real.cot θ / (Real.sin θ * (1 + Real.cot θ) ^ 2)
  set q₀ : Plane := sStar • eθW θ
  set p₀ : Plane := (fpGBInward E θ).1 • eθW θ + (fpGBInward E θ).2 • erW θ
  have hp_repr : ((basisBInward θ).repr p₀ 0, (basisBInward θ).repr p₀ 1) = fpGBInward E θ := by
    have h := basisBInward_repr_smul_eθW_add_smul_erW θ (fpGBInward E θ).1 (fpGBInward E θ).2
    exact Prod.ext h.1 h.2
  have hprinted_ne :
      printedGB E θ ((basisBInward θ).repr p₀ 0, (basisBInward θ).repr p₀ 1) ≠
        fpGBInward E θ := by
    rw [hp_repr]
    intro heq
    have hw_nn : 0 ≤ (fpGBInward E θ).2 := by rw [fpGBInward_def]; exact Real.sqrt_nonneg _
    have hw_sq : (fpGBInward E θ).2 ^ 2 ≤ 2 * E := by
      rw [fpGBInward_def]; dsimp [E]; norm_num
    have hfix := (printedGB_fixed_iff zero_le_one hθ hw_nn hw_sq).1 heq
    rw [hpr] at hfix; exact hneq hfix
  exact ⟨hθ, hne_pi4, hpr, hneq, hfpFB_neg, hfpGB_pos, q₀, p₀, hreal.2.1, hreal.2.2.1,
    hreal.2.2.2.1, hreal.2.2.2.2.1, hreal.2.2.2.2.2.1, hreal.2.2.2.2.2.2, hprinted_ne⟩

/-- At `θ = π / 3` and `E = 1`, the perpendicular period-2 orbit of `perpBounce_period_two` has
unequal normal collision speeds on the two walls, illustrating that equal-normal alternating
bounce solutions `(u, √E)` occur solely at `θ = π / 4`. -/
theorem theta_pi_div_three_perpBounce_normal_ne :
    let θ := Real.pi / 3
    let E := (1 : ℝ)
    θ ∈ Set.Ioo 0 (Real.pi / 2) ∧
    (basisW θ).repr (perpBounceInitVel E θ) 1 ≠
      (basisBInward θ).repr (perpBounceHitPostVel E θ) 1 ∧
    ((basisW θ).repr (perpBounceInitVel E θ) 1 =
      (basisBInward θ).repr (perpBounceHitPostVel E θ) 1 ↔ θ = Real.pi / 4) := by
  intro θ E
  have hθ : θ ∈ Set.Ioo 0 (Real.pi / 2) :=
    ⟨by positivity, by dsimp [θ]; linarith [Real.pi_pos]⟩
  have hperp := (perpBounce_period_two (E := E) one_pos hθ).2.2.2.2.2.2.2.2.2.2.2
  have hne_pi4 : θ ≠ Real.pi / 4 := by intro h; dsimp [θ] at h; linarith [Real.pi_pos]
  exact ⟨hθ, hperp.not.mpr hne_pi4, hperp⟩

/-- Combined summary of the collision-map sign discrepancy: no sign assignment reconciles all
four printed collision maps simultaneously, and concrete `Plane × Plane` trajectories falsify both
`printedGB` and `mapGAStrictR` in the uniform inward-normal chart. -/
theorem printed_collision_maps_discrepancy_summary {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) (aA sA aB sB : ℝ) (hsB : sB ^ 2 = 1) :
    ¬ ((∀ u w : ℝ, 0 < w →
          aA * (mapFA θ (u, w)).1 = aA * u - 2 * (sA * w) * Real.cot θ) ∧
       (∀ u w : ℝ, 0 < w →
          aB * (mapGAInward θ (u, w)).1 = aB * u + 2 * (sB * w) * Real.tan θ) ∧
       (∀ E u w : ℝ, 0 < w → w ^ 2 ≤ 2 * E →
          aB * (mapFBInward E θ (u, w)).1 =
            sA * w - (aA * u + sB * (mapFBInward E θ (u, w)).2) * Real.tan θ) ∧
       (∀ E u w : ℝ, 0 < w → w ^ 2 ≤ 2 * E →
          aA * (mapGBInward E θ (u, w)).1 =
            -(sB * w) - (aB * u - sA * (mapGBInward E θ (u, w)).2) * Real.cot θ)) ∧
    (∃ q₀ p₀ : Plane,
      q₀ ∈ wallB (Real.pi / 4) ∧
      freeFlightPos q₀ p₀ (flightTimeGB (energy q₀ p₀) (Real.pi / 4) p₀) ∈ wallA (Real.pi / 4) ∧
      printedGB (energy q₀ p₀) (Real.pi / 4)
        ((basisBInward (Real.pi / 4)).repr p₀ 0, (basisBInward (Real.pi / 4)).repr p₀ 1) ≠
        ((basisW (Real.pi / 4)).repr
          (reflectWallA (Real.pi / 4)
            (freeFlightVel p₀ (flightTimeGB (energy q₀ p₀) (Real.pi / 4) p₀))) 0,
         (basisW (Real.pi / 4)).repr
          (reflectWallA (Real.pi / 4)
            (freeFlightVel p₀ (flightTimeGB (energy q₀ p₀) (Real.pi / 4) p₀))) 1)) ∧
    (∃ q₀ p₀ : Plane,
      q₀ ∈ wallB (Real.pi / 4) ∧
      freeFlightPos q₀ p₀ (flightTimeGA (Real.pi / 4) p₀) ∈ wallB (Real.pi / 4) ∧
      mapGAStrictR (Real.pi / 4)
        ((basisBInward (Real.pi / 4)).repr p₀ 0, (basisBInward (Real.pi / 4)).repr p₀ 1) ≠
        ((basisBInward (Real.pi / 4)).repr
          (reflectWallB (Real.pi / 4)
            (freeFlightVel p₀ (flightTimeGA (Real.pi / 4) p₀))) 0,
         (basisBInward (Real.pi / 4)).repr
          (reflectWallB (Real.pi / 4)
            (freeFlightVel p₀ (flightTimeGA (Real.pi / 4) p₀))) 1)) := by
  refine ⟨no_consistent_sign_chart_for_printed_maps hθ aA sA aB sB hsB, ?_, ?_⟩
  · have hGB := printedGB_ne_physical
    refine ⟨(8 * Real.sqrt 2) • eθW (Real.pi / 4), (3 : ℝ) • erW (Real.pi / 4), hGB.1,
      hGB.2.2.2.2.2.1, ?_⟩
    rw [hGB.2.2.2.2.2.2.1]
    exact hGB.2.2.2.2.2.2.2.1
  · have hGA := printedGA_ne_physical_inward
    refine ⟨0, (4 : ℝ) • eθW (Real.pi / 4) + (1 : ℝ) • erW (Real.pi / 4), hGA.1, hGA.2.2.1, ?_⟩
    rw [hGA.2.2.2.1]
    exact hGA.2.2.2.2

end EquationMisprints

end Papers.arxiv_2206_04997
