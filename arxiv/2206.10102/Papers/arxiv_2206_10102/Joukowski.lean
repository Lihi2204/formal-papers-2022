module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Suzanne Boyd and Alexander J. Mitchell,
"The Boundedness Locus and baby Mandelbrot sets for some generalized McMullen maps",
arXiv:2206.10102 (v3), https://arxiv.org/abs/2206.10102, DOI: 10.1142/S0218127423501079.
Original paper copyright (c) 2022-2023 Suzanne Boyd and Alexander J. Mitchell, licensed under CC
BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Data.Set.Card
public import Papers.arxiv_2206_10102.PolarSector
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The Joukowski Map and the Standard Right Half-Ellipse

This module develops the complex-analytic, geometric, and topological properties of the Joukowski
map $w \mapsto w + w^{-1}$ on the open right half-annulus and the resulting standard right
half-ellipse used in the polynomial-like domain constructions for generalized McMullen maps
$R_{n,a,c}(z) = z^n + a / z^n + c$.

## Main declarations

- `Papers.arxiv_2206_10102.joukowski`: the Joukowski map $w \mapsto w + w^{-1}$ on $\mathbb{C}$.
- `Papers.arxiv_2206_10102.rightHalfAnnulus`, `Papers.arxiv_2206_10102.stdEllipse`,
  `Papers.arxiv_2206_10102.stdHalfEllipse`: open right half-annulus, standard open ellipse, and
  standard open right half-ellipse with Cartesian equation (`mem_stdEllipse_iff_quad`), closure
  characterization (`closure_stdHalfEllipse_eq`), Jordan domain (`isJordanDomain_stdHalfEllipse`),
  and simple connectivity (`isSimplyConnected_stdHalfEllipse`).
- `Papers.arxiv_2206_10102.image_joukowski_rightHalfAnnulus`,
  `Papers.arxiv_2206_10102.joukowski_fiber_two`,
  `Papers.arxiv_2206_10102.joukowski_fiber_ncard_eq_two`,
  `Papers.arxiv_2206_10102.joukowski_deriv_eq_zero_iff`,
  `Papers.arxiv_2206_10102.mapsTo_joukowski_frontier`: branched two-to-one structure and boundary
  properness.

## Source correspondence

Corresponds to `Boyd_Mitchell_arxiv_June_2023.tex` (`arXiv:2206.10102v3`): Joukowski half-ellipse
geometry and focal-sum characterization in Lemma 3.4, Equations (3)–(5), and Lemma 3.5.
-/

public section

namespace Papers.arxiv_2206_10102

open Complex Filter Metric Set Topology

/-! ### The Joukowski map and the standard right half-ellipse -/

/-- The Joukowski map `w ↦ w + w⁻¹` on `ℂ`. -/
noncomputable def joukowski (w : ℂ) : ℂ :=
  w + w⁻¹

/-- Unfolding identity for `joukowski`. -/
theorem joukowski_def (w : ℂ) : joukowski w = w + w⁻¹ := by
  rfl

@[simp, grind =]
theorem joukowski_zero : joukowski 0 = 0 := by
  simp [joukowski_def]

@[simp, grind =]
theorem joukowski_one : joukowski 1 = 2 := by
  norm_num [joukowski_def]

/-- Evaluation of `joukowski` at `-1`. -/
theorem joukowski_neg_one : joukowski (-1) = -2 := by
  norm_num [joukowski_def]

@[simp, grind =]
theorem joukowski_inv (w : ℂ) : joukowski w⁻¹ = joukowski w := by
  rw [joukowski_def, joukowski_def, inv_inv, add_comm]

@[simp, grind =]
theorem joukowski_neg (w : ℂ) : joukowski (-w) = -joukowski w := by
  rw [joukowski_def, joukowski_def, inv_neg]
  ring

@[simp, grind =]
theorem joukowski_conj (w : ℂ) :
    joukowski (starRingEnd ℂ w) = starRingEnd ℂ (joukowski w) := by
  simp [joukowski_def]

/-- `joukowski` has complex derivative `1 - (w ^ 2)⁻¹` at every nonzero `w : ℂ`. -/
theorem hasDerivAt_joukowski {w : ℂ} (hw : w ≠ 0) :
    HasDerivAt joukowski (1 - (w ^ 2)⁻¹) w := by
  have h : HasDerivAt (fun z : ℂ ↦ z + z⁻¹) (1 - (w ^ 2)⁻¹) w := by
    simpa only [id_eq, sub_eq_add_neg] using (hasDerivAt_id w).fun_add (hasDerivAt_inv hw)
  exact h

theorem differentiableAt_joukowski {w : ℂ} (hw : w ≠ 0) :
    DifferentiableAt ℂ joukowski w :=
  (hasDerivAt_joukowski hw).differentiableAt

theorem analyticAt_joukowski {w : ℂ} (hw : w ≠ 0) :
    AnalyticAt ℂ joukowski w :=
  analyticAt_id.add (analyticAt_inv hw)

theorem deriv_joukowski {w : ℂ} (hw : w ≠ 0) :
    deriv joukowski w = 1 - (w ^ 2)⁻¹ :=
  (hasDerivAt_joukowski hw).deriv

/-- The open right half-annulus `{w : ℂ | ρ⁻¹ < ‖w‖ ∧ ‖w‖ < ρ ∧ 0 < w.re}`. -/
def rightHalfAnnulus (ρ : ℝ) : Set ℂ :=
  {w : ℂ | ρ⁻¹ < ‖w‖ ∧ ‖w‖ < ρ ∧ 0 < w.re}

/-- Unfolding identity for `rightHalfAnnulus`. -/
theorem rightHalfAnnulus_def (ρ : ℝ) :
    rightHalfAnnulus ρ = {w : ℂ | ρ⁻¹ < ‖w‖ ∧ ‖w‖ < ρ ∧ 0 < w.re} := by
  rfl

@[simp, grind =]
theorem mem_rightHalfAnnulus_iff {ρ : ℝ} {w : ℂ} :
    w ∈ rightHalfAnnulus ρ ↔ ρ⁻¹ < ‖w‖ ∧ ‖w‖ < ρ ∧ 0 < w.re := by
  rfl

/-- The open standard ellipse `{u : ℂ | ‖u - 2‖ + ‖u + 2‖ < 2 * (ρ + ρ⁻¹)}` with foci `±2`. -/
def stdEllipse (ρ : ℝ) : Set ℂ :=
  {u : ℂ | ‖u - 2‖ + ‖u + 2‖ < 2 * (ρ + ρ⁻¹)}

/-- Unfolding identity for `stdEllipse`. -/
theorem stdEllipse_def (ρ : ℝ) :
    stdEllipse ρ = {u : ℂ | ‖u - 2‖ + ‖u + 2‖ < 2 * (ρ + ρ⁻¹)} := by
  rfl

@[simp, grind =]
theorem mem_stdEllipse_iff {ρ : ℝ} {u : ℂ} :
    u ∈ stdEllipse ρ ↔ ‖u - 2‖ + ‖u + 2‖ < 2 * (ρ + ρ⁻¹) := by
  rfl

/-- The open standard right half-ellipse `stdEllipse ρ ∩ {u : ℂ | 0 < u.re}`. -/
def stdHalfEllipse (ρ : ℝ) : Set ℂ :=
  stdEllipse ρ ∩ {u : ℂ | 0 < u.re}

/-- Unfolding identity for `stdHalfEllipse`. -/
theorem stdHalfEllipse_def (ρ : ℝ) :
    stdHalfEllipse ρ = stdEllipse ρ ∩ {u : ℂ | 0 < u.re} := by
  rfl

@[simp, grind =]
theorem mem_stdHalfEllipse_iff {ρ : ℝ} {u : ℂ} :
    u ∈ stdHalfEllipse ρ ↔ ‖u - 2‖ + ‖u + 2‖ < 2 * (ρ + ρ⁻¹) ∧ 0 < u.re := by
  rfl

/-- `rightHalfAnnulus ρ` is open in `ℂ`. -/
theorem isOpen_rightHalfAnnulus {ρ : ℝ} : IsOpen (rightHalfAnnulus ρ) :=
  (isOpen_Ioi.preimage continuous_norm).inter
    ((isOpen_Iio.preimage continuous_norm).inter (isOpen_Ioi.preimage Complex.continuous_re))

/-- `rightHalfAnnulus ρ` is bounded in `ℂ`. -/
theorem isBounded_rightHalfAnnulus {ρ : ℝ} : Bornology.IsBounded (rightHalfAnnulus ρ) :=
  (isBounded_ball (x := (0 : ℂ)) (r := ρ)).subset fun _ hw ↦ mem_ball_zero_iff.mpr hw.2.1

theorem ne_zero_of_mem_rightHalfAnnulus {ρ : ℝ} {w : ℂ} (hw : w ∈ rightHalfAnnulus ρ) :
    w ≠ 0 := by
  rintro rfl
  exact lt_irrefl 0 hw.2.2

/-- For `0 < ρ`, `rightHalfAnnulus ρ` equals `polarSector ρ⁻¹ ρ (-(π / 2)) (π / 2)`. -/
theorem rightHalfAnnulus_eq_polarSector {ρ : ℝ} (hρ : 0 < ρ) :
    rightHalfAnnulus ρ = polarSector ρ⁻¹ ρ (-(Real.pi / 2)) (Real.pi / 2) := by
  ext w
  rw [mem_polarSector_iff_norm_arg (inv_nonneg.mpr hρ.le) (by linarith [Real.pi_pos])
    (by linarith [Real.pi_pos]), mem_rightHalfAnnulus_iff]
  constructor
  · rintro ⟨h1, h2, hre⟩
    have harg := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
    exact ⟨h1, h2, (abs_lt.mp harg).1, (abs_lt.mp harg).2⟩
  · rintro ⟨h1, h2, ha1, ha2⟩
    have hw0 : w ≠ 0 := norm_ne_zero_iff.mp ((inv_pos.mpr hρ).trans h1).ne'
    have hcos : 0 < Real.cos w.arg := Real.cos_pos_of_mem_Ioo ⟨ha1, ha2⟩
    rw [Complex.cos_arg hw0] at hcos
    have hre : 0 < w.re := (div_pos_iff_of_pos_right (norm_pos_iff.mpr hw0)).mp hcos
    exact ⟨h1, h2, hre⟩

/-- For `1 < ρ`, `rightHalfAnnulus ρ` is a Jordan domain in `ℂ`. -/
theorem isJordanDomain_rightHalfAnnulus {ρ : ℝ} (hρ : 1 < ρ) :
    TauCeti.IsJordanDomain (rightHalfAnnulus ρ) := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  rw [rightHalfAnnulus_eq_polarSector hρ0]
  exact isJordanDomain_polarSector (inv_pos.mpr hρ0)
    ((inv_lt_one_of_one_lt₀ hρ).trans hρ) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])

/-- **Focal-sum identity for the Joukowski map.** For every `w ≠ 0`, the sum of distances from
`joukowski w` to the foci `2` and `-2` equals `2 * (‖w‖ + ‖w‖⁻¹)`. -/
theorem norm_joukowski_sub_two_add_add_two {w : ℂ} (hw : w ≠ 0) :
    ‖joukowski w - 2‖ + ‖joukowski w + 2‖ = 2 * (‖w‖ + ‖w‖⁻¹) := by
  have hw_norm : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  have hsub : joukowski w - 2 = (w - 1) ^ 2 / w := by
    rw [joukowski_def]; field_simp [hw]; ring
  have hadd : joukowski w + 2 = (w + 1) ^ 2 / w := by
    rw [joukowski_def]; field_simp [hw]; ring
  have hpar : ‖w - 1‖ ^ 2 + ‖w + 1‖ ^ 2 = 2 * (‖w‖ ^ 2 + 1) := by
    simp only [Complex.sq_norm, Complex.normSq_apply]
    simp
    ring
  rw [hsub, hadd, norm_div, norm_div, norm_pow, norm_pow, ← add_div, hpar]
  field_simp [hw_norm]

/-- Algebraic equivalence between the focal-sum bound and the Cartesian quadratic inequality for the
standard ellipse with parameter `ρ > 1`. -/
private lemma focal_sum_poly_id {ρ : ℝ} (hρ : 1 < ρ) (u : ℂ) :
    let A : ℝ := ρ + ρ⁻¹
    let B : ℝ := ρ - ρ⁻¹
    0 < (2 * A) ^ 2 - (‖u - 2‖ - ‖u + 2‖) ^ 2 ∧
      ((2 * A) ^ 2 - (‖u - 2‖ + ‖u + 2‖) ^ 2) * ((2 * A) ^ 2 - (‖u - 2‖ - ‖u + 2‖) ^ 2) =
        16 * (A ^ 2 * B ^ 2 - (B ^ 2 * u.re ^ 2 + A ^ 2 * u.im ^ 2)) := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  intro A B
  have hA_gt2 : 2 < A := by
    have : 0 < (ρ - 1) ^ 2 / ρ := div_pos (sq_pos_of_pos (sub_pos.mpr hρ)) hρ0
    have heq : A - 2 = (ρ - 1) ^ 2 / ρ := by dsimp [A]; field_simp [hρ0.ne']; ring
    linarith
  have hAB : A ^ 2 - B ^ 2 = 4 := by dsimp [A, B]; field_simp [hρ0.ne']; ring
  let d₁ : ℝ := ‖u - 2‖
  let d₂ : ℝ := ‖u + 2‖
  have hd₁_sq : d₁ ^ 2 = (u.re - 2) ^ 2 + u.im ^ 2 := by
    dsimp [d₁]; rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
  have hd₂_sq : d₂ ^ 2 = (u.re + 2) ^ 2 + u.im ^ 2 := by
    dsimp [d₂]; rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
  have hdiff_le : |d₁ - d₂| ≤ 4 := by
    have htri := abs_norm_sub_norm_le (u - 2) (u + 2)
    have h4 : ‖(u - 2) - (u + 2)‖ = 4 := by
      rw [show (u - 2) - (u + 2) = (-4 : ℂ) by ring]
      norm_num
    simpa [d₁, d₂, h4] using htri
  constructor
  · have habs : |d₁ - d₂| < 2 * A := by linarith
    have hsq : |d₁ - d₂| ^ 2 < (2 * A) ^ 2 :=
      pow_lt_pow_left₀ habs (abs_nonneg _) two_ne_zero
    rw [sq_abs] at hsq
    linarith
  · have hB2 : B ^ 2 = A ^ 2 - 4 := by linarith
    calc ((2 * A) ^ 2 - (d₁ + d₂) ^ 2) * ((2 * A) ^ 2 - (d₁ - d₂) ^ 2)
        = (4 * A ^ 2 - (d₁ ^ 2 + d₂ ^ 2)) ^ 2 - 4 * d₁ ^ 2 * d₂ ^ 2 := by ring
      _ = (4 * A ^ 2 - (((u.re - 2) ^ 2 + u.im ^ 2) + ((u.re + 2) ^ 2 + u.im ^ 2))) ^ 2 -
            4 * ((u.re - 2) ^ 2 + u.im ^ 2) * ((u.re + 2) ^ 2 + u.im ^ 2) := by
          rw [hd₁_sq, hd₂_sq]
      _ = 16 * (A ^ 2 * (A ^ 2 - 4) - (A ^ 2 - 4) * u.re ^ 2 - A ^ 2 * u.im ^ 2) := by ring
      _ = 16 * (A ^ 2 * B ^ 2 - (B ^ 2 * u.re ^ 2 + A ^ 2 * u.im ^ 2)) := by rw [hB2]; ring

/-- **Cartesian equation of the standard ellipse.** For `1 < ρ`, `u` belongs to `stdEllipse ρ` if
and only if `(u.re / (ρ + ρ⁻¹)) ^ 2 + (u.im / (ρ - ρ⁻¹)) ^ 2 < 1`. -/
theorem mem_stdEllipse_iff_quad {ρ : ℝ} (hρ : 1 < ρ) (u : ℂ) :
    u ∈ stdEllipse ρ ↔ (u.re / (ρ + ρ⁻¹)) ^ 2 + (u.im / (ρ - ρ⁻¹)) ^ 2 < 1 := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  let A : ℝ := ρ + ρ⁻¹
  let B : ℝ := ρ - ρ⁻¹
  have hB_pos : 0 < B := by
    have : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ
    dsimp [B]; linarith
  have hA_pos : 0 < A := by dsimp [A]; positivity
  obtain ⟨hfac2_pos, hpoly⟩ := focal_sum_poly_id hρ u
  have hquad_iff : (u.re / A) ^ 2 + (u.im / B) ^ 2 < 1 ↔
      0 < A ^ 2 * B ^ 2 - (B ^ 2 * u.re ^ 2 + A ^ 2 * u.im ^ 2) := by
    have hAB_pos : 0 < A ^ 2 * B ^ 2 := by positivity
    rw [div_pow, div_pow, div_add_div _ _ (by positivity) (by positivity), div_lt_one hAB_pos]
    constructor <;> intro h <;> linarith
  rw [mem_stdEllipse_iff]
  change ‖u - 2‖ + ‖u + 2‖ < 2 * A ↔ (u.re / A) ^ 2 + (u.im / B) ^ 2 < 1
  rw [hquad_iff]
  have hd_nn : 0 ≤ ‖u - 2‖ + ‖u + 2‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
  constructor
  · intro hlt
    have hfac1_pos : 0 < (2 * A) ^ 2 - (‖u - 2‖ + ‖u + 2‖) ^ 2 := by nlinarith
    have hprod_pos :
        0 < ((2 * A) ^ 2 - (‖u - 2‖ + ‖u + 2‖) ^ 2) * ((2 * A) ^ 2 - (‖u - 2‖ - ‖u + 2‖) ^ 2) :=
      mul_pos hfac1_pos hfac2_pos
    linarith [hpoly]
  · intro hpos
    have hprod_pos :
        0 < ((2 * A) ^ 2 - (‖u - 2‖ + ‖u + 2‖) ^ 2) * ((2 * A) ^ 2 - (‖u - 2‖ - ‖u + 2‖) ^ 2) := by
      linarith [hpoly]
    have hfac1_pos : 0 < (2 * A) ^ 2 - (‖u - 2‖ + ‖u + 2‖) ^ 2 :=
      pos_of_mul_pos_left hprod_pos hfac2_pos.le
    nlinarith

/-- Non-strict Cartesian equation of the closed standard ellipse for `1 < ρ`. -/
theorem focal_sum_le_iff_quad_le {ρ : ℝ} (hρ : 1 < ρ) (u : ℂ) :
    ‖u - 2‖ + ‖u + 2‖ ≤ 2 * (ρ + ρ⁻¹) ↔
      (u.re / (ρ + ρ⁻¹)) ^ 2 + (u.im / (ρ - ρ⁻¹)) ^ 2 ≤ 1 := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  let A : ℝ := ρ + ρ⁻¹
  let B : ℝ := ρ - ρ⁻¹
  have hB_pos : 0 < B := by
    have : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ
    dsimp [B]; linarith
  have hA_pos : 0 < A := by dsimp [A]; positivity
  obtain ⟨hfac2_pos, hpoly⟩ := focal_sum_poly_id hρ u
  have hquad_iff : (u.re / A) ^ 2 + (u.im / B) ^ 2 ≤ 1 ↔
      0 ≤ A ^ 2 * B ^ 2 - (B ^ 2 * u.re ^ 2 + A ^ 2 * u.im ^ 2) := by
    have hAB_pos : 0 < A ^ 2 * B ^ 2 := by positivity
    rw [div_pow, div_pow, div_add_div _ _ (by positivity) (by positivity), div_le_one hAB_pos]
    constructor <;> intro h <;> linarith
  change ‖u - 2‖ + ‖u + 2‖ ≤ 2 * A ↔ (u.re / A) ^ 2 + (u.im / B) ^ 2 ≤ 1
  rw [hquad_iff]
  have hd_nn : 0 ≤ ‖u - 2‖ + ‖u + 2‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
  constructor
  · intro hle
    have hfac1_nn : 0 ≤ (2 * A) ^ 2 - (‖u - 2‖ + ‖u + 2‖) ^ 2 := by nlinarith
    have hprod_nn :
        0 ≤ ((2 * A) ^ 2 - (‖u - 2‖ + ‖u + 2‖) ^ 2) * ((2 * A) ^ 2 - (‖u - 2‖ - ‖u + 2‖) ^ 2) :=
      mul_nonneg hfac1_nn hfac2_pos.le
    linarith [hpoly]
  · intro hnn
    have hprod_nn :
        0 ≤ ((2 * A) ^ 2 - (‖u - 2‖ + ‖u + 2‖) ^ 2) * ((2 * A) ^ 2 - (‖u - 2‖ - ‖u + 2‖) ^ 2) := by
      linarith [hpoly]
    have hfac1_nn : 0 ≤ (2 * A) ^ 2 - (‖u - 2‖ + ‖u + 2‖) ^ 2 :=
      nonneg_of_mul_nonneg_left hprod_nn hfac2_pos
    nlinarith

/-- `stdEllipse ρ` is open in `ℂ`. -/
theorem isOpen_stdEllipse {ρ : ℝ} : IsOpen (stdEllipse ρ) := by
  have hc : Continuous (fun u : ℂ ↦ ‖u - 2‖ + ‖u + 2‖) := by fun_prop
  exact isOpen_Iio.preimage hc

/-- `stdHalfEllipse ρ` is open in `ℂ`. -/
theorem isOpen_stdHalfEllipse {ρ : ℝ} : IsOpen (stdHalfEllipse ρ) :=
  isOpen_stdEllipse.inter (isOpen_Ioi.preimage Complex.continuous_re)

/-- `stdEllipse ρ` is bounded in `ℂ`. -/
theorem isBounded_stdEllipse {ρ : ℝ} : Bornology.IsBounded (stdEllipse ρ) := by
  refine (isBounded_ball (x := (0 : ℂ)) (r := ρ + ρ⁻¹)).subset fun u hu ↦ mem_ball_zero_iff.mpr ?_
  have htri : 2 * ‖u‖ ≤ ‖u - 2‖ + ‖u + 2‖ := by
    calc 2 * ‖u‖ = ‖(2 : ℝ) • u‖ := by rw [norm_smul, Real.norm_of_nonneg zero_le_two]
      _ = ‖(u - 2) + (u + 2)‖ := by congr 1; simp [Complex.real_smul]; ring
      _ ≤ ‖u - 2‖ + ‖u + 2‖ := norm_add_le _ _
  linarith [mem_stdEllipse_iff.mp hu]

/-- `stdHalfEllipse ρ` is bounded in `ℂ`. -/
theorem isBounded_stdHalfEllipse {ρ : ℝ} : Bornology.IsBounded (stdHalfEllipse ρ) :=
  isBounded_stdEllipse.subset inter_subset_left

/-- `stdEllipse ρ` is convex over `ℝ`. -/
theorem convex_stdEllipse {ρ : ℝ} : Convex ℝ (stdEllipse ρ) := by
  intro u hu v hv a b ha hb hab
  rw [mem_stdEllipse_iff] at hu hv ⊢
  have hab' : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
  have h1 : a • u + b • v - 2 = a • (u - 2) + b • (v - 2) := by
    simp only [Complex.real_smul]
    linear_combination 2 * hab'
  have h2 : a • u + b • v + 2 = a • (u + 2) + b • (v + 2) := by
    simp only [Complex.real_smul]
    linear_combination -2 * hab'
  have hn1 : ‖a • u + b • v - 2‖ ≤ a * ‖u - 2‖ + b * ‖v - 2‖ := by
    rw [h1]
    exact (norm_add_le _ _).trans
      (by rw [norm_smul_of_nonneg ha, norm_smul_of_nonneg hb])
  have hn2 : ‖a • u + b • v + 2‖ ≤ a * ‖u + 2‖ + b * ‖v + 2‖ := by
    rw [h2]
    exact (norm_add_le _ _).trans
      (by rw [norm_smul_of_nonneg ha, norm_smul_of_nonneg hb])
  rcases ha.eq_or_lt with rfl | ha_pos
  · simp only [zero_add] at hab
    subst hab
    linarith
  · have hcomb : a * (‖u - 2‖ + ‖u + 2‖) + b * (‖v - 2‖ + ‖v + 2‖) <
        (a + b) * (2 * (ρ + ρ⁻¹)) := by
      nlinarith
    rw [hab, one_mul] at hcomb
    linarith

/-- `stdHalfEllipse ρ` is convex over `ℝ`. -/
theorem convex_stdHalfEllipse {ρ : ℝ} : Convex ℝ (stdHalfEllipse ρ) :=
  convex_stdEllipse.inter ((convex_Ioi 0).linear_preimage Complex.reLm)

/-- For `1 < ρ`, `2 ∈ stdHalfEllipse ρ`, so `stdHalfEllipse ρ` is nonempty. -/
theorem two_mem_stdHalfEllipse {ρ : ℝ} (hρ : 1 < ρ) : (2 : ℂ) ∈ stdHalfEllipse ρ := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have hA : 2 < ρ + ρ⁻¹ := by
    have : 0 < (ρ - 1) ^ 2 / ρ := div_pos (sq_pos_of_pos (sub_pos.mpr hρ)) hρ0
    have heq : ρ + ρ⁻¹ - 2 = (ρ - 1) ^ 2 / ρ := by field_simp [hρ0.ne']; ring
    linarith
  rw [mem_stdHalfEllipse_iff]
  refine ⟨?_, by norm_num⟩
  norm_num
  linarith

theorem nonempty_stdHalfEllipse {ρ : ℝ} (hρ : 1 < ρ) : (stdHalfEllipse ρ).Nonempty :=
  ⟨2, two_mem_stdHalfEllipse hρ⟩

/-- For `1 < ρ`, `stdHalfEllipse ρ` is a Jordan domain in `ℂ`. -/
theorem isJordanDomain_stdHalfEllipse {ρ : ℝ} (hρ : 1 < ρ) :
    TauCeti.IsJordanDomain (stdHalfEllipse ρ) :=
  TauCeti.isJordanDomain_of_convex convex_stdHalfEllipse isOpen_stdHalfEllipse
    (nonempty_stdHalfEllipse hρ) isBounded_stdHalfEllipse

/-- For `1 < ρ`, `stdHalfEllipse ρ` is simply connected. -/
theorem isSimplyConnected_stdHalfEllipse {ρ : ℝ} (hρ : 1 < ρ) :
    IsSimplyConnected (stdHalfEllipse ρ) :=
  (isJordanDomain_stdHalfEllipse hρ).isSimplyConnected

/-- **Closure of the standard right half-ellipse.** For `1 < ρ`, the closure of `stdHalfEllipse ρ`
equals `{u : ℂ | ‖u - 2‖ + ‖u + 2‖ ≤ 2 * (ρ + ρ⁻¹) ∧ 0 ≤ u.re}`. -/
theorem closure_stdHalfEllipse_eq {ρ : ℝ} (hρ : 1 < ρ) :
    closure (stdHalfEllipse ρ) =
      {u : ℂ | ‖u - 2‖ + ‖u + 2‖ ≤ 2 * (ρ + ρ⁻¹) ∧ 0 ≤ u.re} := by
  let S : Set ℂ := {u : ℂ | ‖u - 2‖ + ‖u + 2‖ ≤ 2 * (ρ + ρ⁻¹) ∧ 0 ≤ u.re}
  have hS_closed : IsClosed S := by
    have hc : Continuous (fun u : ℂ ↦ ‖u - 2‖ + ‖u + 2‖) := by fun_prop
    exact (isClosed_Iic.preimage hc).inter (isClosed_Ici.preimage Complex.continuous_re)
  refine subset_antisymm (closure_minimal (fun u hu ↦ ⟨hu.1.le, hu.2.le⟩) hS_closed) ?_
  intro u hu
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have h2 : (2 : ℂ) ∈ stdHalfEllipse ρ := two_mem_stdHalfEllipse hρ
  have hdist_nn : 0 ≤ ‖u - 2‖ := norm_nonneg _
  let t : ℝ := min (1 / 2) (ε / (2 * (‖u - 2‖ + 1)))
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hε (by linarith))
  have ht_lt1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let v : ℂ := (1 - t) • u + t • (2 : ℂ)
  refine ⟨v, ?_, ?_⟩
  · have h1m : 0 ≤ 1 - t := by linarith
    have hab : (1 - t : ℂ) + (t : ℂ) = 1 := by ring
    have hv1 : v - 2 = (1 - t) • (u - 2) := by
      simp only [v, Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]
      ring
    have hv2 : v + 2 = (1 - t) • (u + 2) + t • (4 : ℂ) := by
      simp only [v, Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]
      ring
    have hn1 : ‖v - 2‖ = (1 - t) * ‖u - 2‖ := by
      rw [hv1, norm_smul_of_nonneg h1m]
    have hn2 : ‖v + 2‖ ≤ (1 - t) * ‖u + 2‖ + t * 4 := by
      rw [hv2]
      calc ‖(1 - t) • (u + 2) + t • (4 : ℂ)‖
          ≤ ‖(1 - t) • (u + 2)‖ + ‖t • (4 : ℂ)‖ := norm_add_le _ _
        _ = (1 - t) * ‖u + 2‖ + t * 4 := by
            rw [norm_smul_of_nonneg h1m, norm_smul_of_nonneg ht_pos.le]
            norm_num
    have h4lt : (4 : ℝ) < 2 * (ρ + ρ⁻¹) := by
      have : ‖(2 : ℂ) - 2‖ + ‖(2 : ℂ) + 2‖ < 2 * (ρ + ρ⁻¹) := h2.1
      norm_num at this
      linarith
    have hre : 0 < v.re := by
      have hv_re : v.re = (1 - t) * u.re + 2 * t := by
        simp [v, Complex.real_smul]; ring
      rw [hv_re]
      nlinarith [hu.2]
    rw [mem_stdHalfEllipse_iff]
    exact ⟨by nlinarith [hu.1], hre⟩
  · rw [dist_eq_norm]
    have hdiff : u - v = t • (u - 2) := by
      simp only [v, Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]
      ring
    rw [hdiff, norm_smul_of_nonneg ht_pos.le]
    have ht_le : t ≤ ε / (2 * (‖u - 2‖ + 1)) := min_le_right _ _
    have hmul : t * (‖u - 2‖ + 1) ≤ ε / 2 := by
      calc t * (‖u - 2‖ + 1) ≤ ε / (2 * (‖u - 2‖ + 1)) * (‖u - 2‖ + 1) :=
            mul_le_mul_of_nonneg_right ht_le (by linarith)
        _ = ε / 2 := by field_simp [show (‖u - 2‖ + 1 : ℝ) ≠ 0 by linarith]
    nlinarith

/-- Sign preservation for the real part of `joukowski w` when `w ≠ 0`. -/
private lemma joukowski_re_pos_iff {w : ℂ} (hw : w ≠ 0) :
    0 < (joukowski w).re ↔ 0 < w.re := by
  have hns : 0 < Complex.normSq w := Complex.normSq_pos.mpr hw
  have hre : (joukowski w).re = w.re * (1 + (Complex.normSq w)⁻¹) := by
    rw [joukowski_def, Complex.add_re, Complex.inv_re, div_eq_mul_inv]
    ring
  rw [hre, mul_pos_iff_of_pos_right (by positivity)]

/-- For `1 < ρ` and any `w : ℂ`, `joukowski w ∈ stdHalfEllipse ρ ↔ w ∈ rightHalfAnnulus ρ`. -/
theorem joukowski_mem_stdHalfEllipse_iff {ρ : ℝ} (hρ : 1 < ρ) {w : ℂ} :
    joukowski w ∈ stdHalfEllipse ρ ↔ w ∈ rightHalfAnnulus ρ := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  by_cases hw : w = 0
  · subst hw
    simp
  · have hr_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hfac : (ρ + ρ⁻¹) - (‖w‖ + ‖w‖⁻¹) = (ρ - ‖w‖) * (‖w‖ - ρ⁻¹) / ‖w‖ := by
      field_simp [hρ0.ne', hr_pos.ne']
      ring
    rw [mem_stdHalfEllipse_iff, norm_joukowski_sub_two_add_add_two hw, joukowski_re_pos_iff hw,
      mem_rightHalfAnnulus_iff]
    constructor
    · rintro ⟨hlt, hre⟩
      have hpos : 0 < (ρ - ‖w‖) * (‖w‖ - ρ⁻¹) := by
        have hdiv : 0 < (ρ - ‖w‖) * (‖w‖ - ρ⁻¹) / ‖w‖ := by linarith
        exact (div_pos_iff_of_pos_right hr_pos).mp hdiv
      have hρ_inv_lt : ρ⁻¹ < ρ := (inv_lt_one_of_one_lt₀ hρ).trans hρ
      refine ⟨?_, ?_, hre⟩
      · by_contra hle
        have h1 : ‖w‖ - ρ⁻¹ ≤ 0 := by linarith
        have h2 : 0 < ρ - ‖w‖ := by linarith
        nlinarith
      · by_contra hge
        have h1 : ρ - ‖w‖ ≤ 0 := by linarith
        have h2 : 0 < ‖w‖ - ρ⁻¹ := by linarith
        nlinarith
    · rintro ⟨h1, h2, hre⟩
      have hdiv : 0 < (ρ - ‖w‖) * (‖w‖ - ρ⁻¹) / ‖w‖ :=
        div_pos (mul_pos (sub_pos.mpr h2) (sub_pos.mpr h1)) hr_pos
      exact ⟨by linarith, hre⟩

/-- **Surjectivity onto the standard right half-ellipse.** For `1 < ρ`, `joukowski` maps
`rightHalfAnnulus ρ` onto `stdHalfEllipse ρ`. -/
theorem image_joukowski_rightHalfAnnulus {ρ : ℝ} (hρ : 1 < ρ) :
    joukowski '' rightHalfAnnulus ρ = stdHalfEllipse ρ := by
  ext u
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact (joukowski_mem_stdHalfEllipse_iff hρ).mpr hw
  · intro hu
    obtain ⟨d, hd⟩ := IsAlgClosed.isSquare (u ^ 2 - 4)
    let w₁ : ℂ := (u + d) / 2
    let w₂ : ℂ := (u - d) / 2
    have hmul : w₁ * w₂ = 1 := by
      dsimp [w₁, w₂]
      calc ((u + d) / 2) * ((u - d) / 2) = (u ^ 2 - d * d) / 4 := by ring
        _ = (u ^ 2 - (u ^ 2 - 4)) / 4 := by rw [← hd]
        _ = 1 := by ring
    have hw₁_inv : w₁⁻¹ = w₂ := inv_eq_of_mul_eq_one_right hmul
    have hjw₁ : joukowski w₁ = u := by
      rw [joukowski_def, hw₁_inv]
      dsimp [w₁, w₂]
      ring
    exact ⟨w₁, (joukowski_mem_stdHalfEllipse_iff hρ).mp (hjw₁ ▸ hu), hjw₁⟩

/-- **Fiber over the critical value `2`.** For `1 < ρ`, the unique preimage of `2` in
`rightHalfAnnulus ρ` under `joukowski` is `1`. -/
theorem joukowski_fiber_two {ρ : ℝ} (hρ : 1 < ρ) :
    rightHalfAnnulus ρ ∩ joukowski ⁻¹' {2} = {1} := by
  ext w
  simp only [mem_inter_iff, mem_preimage, mem_singleton_iff]
  constructor
  · rintro ⟨hw, hj⟩
    have hw0 : w ≠ 0 := ne_zero_of_mem_rightHalfAnnulus hw
    have hsq : (w - 1) ^ 2 = 0 := by
      rw [joukowski_def] at hj
      have hmul : (w + w⁻¹ - 2) * w = 0 := by rw [sub_eq_zero.mpr hj, zero_mul]
      calc (w - 1) ^ 2 = (w + w⁻¹ - 2) * w := by field_simp [hw0]; ring
        _ = 0 := hmul
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsq)
  · rintro rfl
    refine ⟨?_, joukowski_one⟩
    rw [mem_rightHalfAnnulus_iff, norm_one]
    exact ⟨inv_lt_one_of_one_lt₀ hρ, hρ, by norm_num⟩

/-- **Degree-two fibers away from the critical value `2`.** For `1 < ρ` and every
`u ∈ stdHalfEllipse ρ` with `u ≠ 2`, `joukowski` has exactly `2` preimages in
`rightHalfAnnulus ρ`. -/
theorem joukowski_fiber_ncard_eq_two {ρ : ℝ} (hρ : 1 < ρ) {u : ℂ}
    (hu : u ∈ stdHalfEllipse ρ) (hu2 : u ≠ 2) :
    (rightHalfAnnulus ρ ∩ joukowski ⁻¹' {u}).ncard = 2 := by
  have hu_re : 0 < u.re := (mem_stdHalfEllipse_iff.mp hu).2
  have hu_neg2 : u ≠ -2 := by
    intro h
    rw [h] at hu_re
    norm_num at hu_re
  obtain ⟨d, hd⟩ := IsAlgClosed.isSquare (u ^ 2 - 4)
  let w₁ : ℂ := (u + d) / 2
  let w₂ : ℂ := (u - d) / 2
  have hmul : w₁ * w₂ = 1 := by
    dsimp [w₁, w₂]
    calc ((u + d) / 2) * ((u - d) / 2) = (u ^ 2 - d * d) / 4 := by ring
      _ = (u ^ 2 - (u ^ 2 - 4)) / 4 := by rw [← hd]
      _ = 1 := by ring
  have hw₁_inv : w₁⁻¹ = w₂ := inv_eq_of_mul_eq_one_right hmul
  have hjw₁ : joukowski w₁ = u := by
    rw [joukowski_def, hw₁_inv]
    dsimp [w₁, w₂]; ring
  have hjw₂ : joukowski w₂ = u := by
    rw [← hw₁_inv, joukowski_inv, hjw₁]
  have hw₁_mem : w₁ ∈ rightHalfAnnulus ρ :=
    (joukowski_mem_stdHalfEllipse_iff hρ).mp (hjw₁ ▸ hu)
  have hw₂_mem : w₂ ∈ rightHalfAnnulus ρ :=
    (joukowski_mem_stdHalfEllipse_iff hρ).mp (hjw₂ ▸ hu)
  have hd0 : d ≠ 0 := by
    rintro rfl
    have h4 : u ^ 2 - 4 = 0 := by simpa using hd
    have hfac : (u - 2) * (u + 2) = 0 := by linear_combination h4
    rcases mul_eq_zero.mp hfac with h | h
    · exact hu2 (sub_eq_zero.mp h)
    · exact hu_neg2 (eq_neg_of_add_eq_zero_left h)
  have hw_ne : w₁ ≠ w₂ := by
    intro heq
    apply hd0
    dsimp [w₁, w₂] at heq
    linear_combination heq
  have hset : rightHalfAnnulus ρ ∩ joukowski ⁻¹' {u} = {w₁, w₂} := by
    ext w
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_insert_iff]
    constructor
    · rintro ⟨hw, hj⟩
      have hw0 : w ≠ 0 := ne_zero_of_mem_rightHalfAnnulus hw
      have hquad : (w - w₁) * (w - w₂) = 0 := by
        rw [joukowski_def] at hj
        have hsum : w₁ + w₂ = u := by dsimp [w₁, w₂]; ring
        calc (w - w₁) * (w - w₂) = w ^ 2 - (w₁ + w₂) * w + w₁ * w₂ := by ring
          _ = w ^ 2 - u * w + 1 := by rw [hsum, hmul]
          _ = (w + w⁻¹ - u) * w := by field_simp [hw0]; ring
          _ = 0 := by rw [sub_eq_zero.mpr hj, zero_mul]
      exact (mul_eq_zero.mp hquad).imp sub_eq_zero.mp sub_eq_zero.mp
    · rintro (rfl | rfl)
      · exact ⟨hw₁_mem, hjw₁⟩
      · exact ⟨hw₂_mem, hjw₂⟩
  rw [hset, Set.ncard_pair hw_ne]

/-- **Unique critical point in `rightHalfAnnulus ρ`.** For `w ∈ rightHalfAnnulus ρ`,
`deriv joukowski w = 0` if and only if `w = 1`. -/
theorem joukowski_deriv_eq_zero_iff {ρ : ℝ} {w : ℂ} (hw : w ∈ rightHalfAnnulus ρ) :
    deriv joukowski w = 0 ↔ w = 1 := by
  have hw0 : w ≠ 0 := ne_zero_of_mem_rightHalfAnnulus hw
  rw [deriv_joukowski hw0, sub_eq_zero, eq_comm, inv_eq_one, sq_eq_one_iff]
  refine ⟨fun h ↦ h.resolve_right fun hneg ↦ ?_, Or.inl⟩
  have hre := hw.2.2
  rw [hneg] at hre
  norm_num at hre

/-- **Boundary properness of the Joukowski map.** `joukowski` carries the frontier of
`rightHalfAnnulus ρ` into the complement of `stdHalfEllipse ρ`. -/
theorem mapsTo_joukowski_frontier {ρ : ℝ} :
    MapsTo joukowski (frontier (rightHalfAnnulus ρ)) (stdHalfEllipse ρ)ᶜ := by
  rcases lt_or_ge 1 ρ with hρ | hρ
  · intro w hw hmem
    have hw_not : w ∉ rightHalfAnnulus ρ := (isOpen_rightHalfAnnulus.frontier_eq ▸ hw).2
    exact hw_not ((joukowski_mem_stdHalfEllipse_iff hρ).mp hmem)
  · have hemp : rightHalfAnnulus ρ = ∅ := by
      ext w
      simp only [mem_rightHalfAnnulus_iff, mem_empty_iff_false, iff_false, not_and]
      intro h1 h2 _
      rcases le_or_gt ρ 0 with hρ0 | hρ0
      · linarith [norm_nonneg w]
      · have : 1 ≤ ρ⁻¹ := one_le_inv₀ hρ0 |>.mpr hρ
        linarith
    rw [hemp, frontier_empty]
    exact mapsTo_empty _ _


end Papers.arxiv_2206_10102

end
