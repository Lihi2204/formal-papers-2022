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

public import Papers.arxiv_2206_10102.PolarSector

/-!
# Continuous Disk-to-Sector Tubular Trivializations

This module constructs the radial homeomorphism `diskToSquare` from the closed unit disk to
$[-1, 1]^2$ and the jointly continuous family `polarSectorTriv` trivializing open and closed polar
sectors over parameter domains, used to verify the continuous tubular trivialization condition of
Douady–Hubbard Mandelbrot-like families for generalized McMullen maps.

## Main declarations

- `Papers.arxiv_2206_10102.diskToSquare`: continuous radial bijection $\mathbb{C} \to
  \mathbb{R}^2$ mapping `ball 0 1` onto `(-1, 1) × (-1, 1)` and `closedBall 0 1` onto
  `[-1, 1] × [-1, 1]`.
- `Papers.arxiv_2206_10102.polarSectorTriv`: jointly continuous trivialization mapping
  `ball 0 1` onto `polarSector r₁ r₂ θ₁ θ₂` and `closedBall 0 1` injectively onto
  `closedPolarSector r₁ r₂ θ₁ θ₂`.

## Source correspondence

Corresponds to `Boyd_Mitchell_arxiv_June_2023.tex` (`arXiv:2206.10102v3`): continuous boundary
variation of sector domains $\mathbf{U}'_{n,a}$, $\mathbf{U}'_{n,k,a}$, and $\mathcal{U}'_{n,a}$ in
Theorem 2.3, Theorem 3.11, Theorem 4.7, and Theorem 5.7.
-/

public section

namespace Papers.arxiv_2206_10102

open Complex Filter Metric Set Topology

/-! ### Continuous disk-to-sector trivializations -/

/-- Radial homeomorphism from `ℂ` to `ℝ × ℝ` sending `0 ↦ (0, 0)` and
`z ↦ (‖z‖ / max |z.re| |z.im|) • (z.re, z.im)` for `z ≠ 0`, carrying `ball 0 1` onto
`(-1, 1) × (-1, 1)` and `closedBall 0 1` onto `[-1, 1] × [-1, 1]`. -/
noncomputable def diskToSquare (z : ℂ) : ℝ × ℝ :=
  if z = 0 then (0, 0)
  else
    let m := max |z.re| |z.im|
    (‖z‖ / m * z.re, ‖z‖ / m * z.im)

/-- Unfolding identity for `diskToSquare`. -/
theorem diskToSquare_def (z : ℂ) :
    diskToSquare z =
      if z = 0 then (0, 0)
      else (‖z‖ / max |z.re| |z.im| * z.re, ‖z‖ / max |z.re| |z.im| * z.im) := by
  rfl

@[simp, grind =]
theorem diskToSquare_zero : diskToSquare 0 = (0, 0) := by
  simp [diskToSquare_def]

private lemma max_abs_re_im_pos {z : ℂ} (hz : z ≠ 0) : 0 < max |z.re| |z.im| := by
  by_contra hle; push Not at hle
  exact hz (Complex.ext (abs_nonpos_iff.mp ((le_max_left _ _).trans hle))
    (abs_nonpos_iff.mp ((le_max_right _ _).trans hle)))

private lemma max_abs_diskToSquare (z : ℂ) :
    max |(diskToSquare z).1| |(diskToSquare z).2| = ‖z‖ := by
  by_cases hz : z = 0
  · simp [hz]
  · have hm : 0 < max |z.re| |z.im| := max_abs_re_im_pos hz
    have hq : 0 ≤ ‖z‖ / max |z.re| |z.im| := div_nonneg (norm_nonneg z) hm.le
    rw [diskToSquare_def, ite_eq_right hz]
    simp only [abs_mul, abs_of_nonneg hq, ← mul_max_of_nonneg _ _ hq]
    exact div_mul_cancel₀ ‖z‖ hm.ne'

/-- Explicit radial preimage of `(x, y)` under `diskToSquare` with norm `max |x| |y|`. -/
private lemma exists_diskToSquare_eq (x y : ℝ) :
    ∃ z : ℂ, ‖z‖ = max |x| |y| ∧ diskToSquare z = (x, y) := by
  by_cases h0 : x = 0 ∧ y = 0
  · exact ⟨0, by simp [h0.1, h0.2], by simp [h0.1, h0.2]⟩
  · let w : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
    have hw0 : w ≠ 0 := fun h ↦
      h0 ⟨by simpa [w] using congrArg Complex.re h, by simpa [w] using congrArg Complex.im h⟩
    have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    let m : ℝ := max |x| |y|
    have hm_pos : 0 < m := (show max |w.re| |w.im| = m by simp [w, m]) ▸ max_abs_re_im_pos hw0
    let z : ℂ := (m / ‖w‖ : ℝ) • w
    have hz_norm : ‖z‖ = m := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hm_pos.le hwn.le), div_mul_cancel₀ _ hwn.ne']
    have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (hz_norm ▸ hm_pos.ne')
    refine ⟨z, hz_norm, ?_⟩
    have hzre : z.re = (m / ‖w‖) * x := by simp [z, w, Complex.real_smul]
    have hzim : z.im = (m / ‖w‖) * y := by simp [z, w, Complex.real_smul]
    have hzmax : max |z.re| |z.im| = m / ‖w‖ * m := by
      have hq : 0 ≤ m / ‖w‖ := div_nonneg hm_pos.le hwn.le
      rw [hzre, hzim, abs_mul, abs_mul, abs_of_nonneg hq, ← mul_max_of_nonneg _ _ hq]
    rw [diskToSquare_def, ite_eq_right hz0, hz_norm, hzmax, hzre, hzim]
    ext <;> dsimp only <;> field_simp [hm_pos.ne', hwn.ne']

/-- `diskToSquare` is continuous on `ℂ`. -/
theorem continuous_diskToSquare : Continuous diskToSquare := by
  rw [continuous_iff_continuousAt]
  intro z₀
  by_cases hz₀ : z₀ = 0
  · subst hz₀
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε, hε, fun z hz ↦ ?_⟩
    rw [dist_zero_right] at hz
    rw [diskToSquare_zero, Prod.dist_eq]
    simpa only [Real.dist_eq, sub_zero, max_abs_diskToSquare z] using hz
  · have hm_pos : 0 < max |z₀.re| |z₀.im| := max_abs_re_im_pos hz₀
    have hcont_m : Continuous (fun z : ℂ ↦ max |z.re| |z.im|) := by fun_prop
    have hcont_f : ContinuousAt
        (fun z : ℂ ↦ (‖z‖ / max |z.re| |z.im| * z.re, ‖z‖ / max |z.re| |z.im| * z.im)) z₀ :=
      ((continuous_norm.continuousAt.div hcont_m.continuousAt hm_pos.ne').mul
        Complex.continuous_re.continuousAt).prodMk
        ((continuous_norm.continuousAt.div hcont_m.continuousAt hm_pos.ne').mul
          Complex.continuous_im.continuousAt)
    refine hcont_f.congr ?_
    filter_upwards [isOpen_ne.mem_nhds hz₀] with z hz
    rw [diskToSquare_def, ite_eq_right hz]

/-- `diskToSquare` is injective on `ℂ`. -/
theorem injective_diskToSquare : Function.Injective diskToSquare := by
  intro z₁ z₂ heq
  have hnorm : ‖z₁‖ = ‖z₂‖ := by rw [← max_abs_diskToSquare z₁, ← max_abs_diskToSquare z₂, heq]
  by_cases hz₁ : z₁ = 0
  · subst hz₁; exact (norm_eq_zero.mp (by rw [← hnorm, norm_zero])).symm
  · have hz₂ : z₂ ≠ 0 := fun h ↦ hz₁ (norm_eq_zero.mp (by rw [hnorm, h, norm_zero]))
    have hm₁ : 0 < max |z₁.re| |z₁.im| := max_abs_re_im_pos hz₁
    have hm₂ : 0 < max |z₂.re| |z₂.im| := max_abs_re_im_pos hz₂
    have hn₁ : 0 < ‖z₁‖ := norm_pos_iff.mpr hz₁
    have hn₂ : 0 < ‖z₂‖ := norm_pos_iff.mpr hz₂
    rw [diskToSquare_def, ite_eq_right hz₁, diskToSquare_def, ite_eq_right hz₂] at heq
    have hre : ‖z₁‖ / max |z₁.re| |z₁.im| * z₁.re = ‖z₂‖ / max |z₂.re| |z₂.im| * z₂.re :=
      congrArg Prod.fst heq
    have him : ‖z₁‖ / max |z₁.re| |z₁.im| * z₁.im = ‖z₂‖ / max |z₂.re| |z₂.im| * z₂.im :=
      congrArg Prod.snd heq
    have hsc1 : z₁.re / max |z₁.re| |z₁.im| = z₂.re / max |z₂.re| |z₂.im| :=
      mul_left_cancel₀ hn₁.ne' (by
        calc ‖z₁‖ * (z₁.re / max |z₁.re| |z₁.im|) = ‖z₁‖ / max |z₁.re| |z₁.im| * z₁.re := by ring
          _ = ‖z₂‖ / max |z₂.re| |z₂.im| * z₂.re := hre
          _ = ‖z₁‖ * (z₂.re / max |z₂.re| |z₂.im|) := by rw [hnorm]; ring)
    have hsc2 : z₁.im / max |z₁.re| |z₁.im| = z₂.im / max |z₂.re| |z₂.im| :=
      mul_left_cancel₀ hn₁.ne' (by
        calc ‖z₁‖ * (z₁.im / max |z₁.re| |z₁.im|) = ‖z₁‖ / max |z₁.re| |z₁.im| * z₁.im := by ring
          _ = ‖z₂‖ / max |z₂.re| |z₂.im| * z₂.im := him
          _ = ‖z₁‖ * (z₂.im / max |z₂.re| |z₂.im|) := by rw [hnorm]; ring)
    have hnsq : (‖z₁‖ / max |z₁.re| |z₁.im|) ^ 2 = (‖z₂‖ / max |z₂.re| |z₂.im|) ^ 2 := by
      have h1 : (‖z₁‖ / max |z₁.re| |z₁.im|) ^ 2 =
          (z₁.re / max |z₁.re| |z₁.im|) ^ 2 + (z₁.im / max |z₁.re| |z₁.im|) ^ 2 := by
        rw [div_pow, div_pow, div_pow, ← add_div, Complex.sq_norm, Complex.normSq_apply]; ring
      have h2 : (‖z₂‖ / max |z₂.re| |z₂.im|) ^ 2 =
          (z₂.re / max |z₂.re| |z₂.im|) ^ 2 + (z₂.im / max |z₂.re| |z₂.im|) ^ 2 := by
        rw [div_pow, div_pow, div_pow, ← add_div, Complex.sq_norm, Complex.normSq_apply]; ring
      rw [h1, h2, hsc1, hsc2]
    have hq_eq : ‖z₁‖ / max |z₁.re| |z₁.im| = ‖z₂‖ / max |z₂.re| |z₂.im| :=
      (sq_eq_sq₀ (div_nonneg hn₁.le hm₁.le) (div_nonneg hn₂.le hm₂.le)).mp hnsq
    have hq_pos : 0 < ‖z₁‖ / max |z₁.re| |z₁.im| := div_pos hn₁ hm₁
    exact Complex.ext (mul_left_cancel₀ hq_pos.ne' (hre.trans (by rw [hq_eq])))
      (mul_left_cancel₀ hq_pos.ne' (him.trans (by rw [hq_eq])))

/-- `diskToSquare` maps `ball 0 1` onto `Ioo (-1) 1 ×ˢ Ioo (-1) 1`. -/
theorem image_diskToSquare_ball :
    diskToSquare '' ball 0 1 = Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 := by
  ext ⟨x, y⟩
  simp only [mem_image, mem_ball_zero_iff, mem_prod, mem_Ioo]
  constructor
  · rintro ⟨z, hz, h⟩
    have hmax : max |x| |y| = ‖z‖ := by
      have hm := max_abs_diskToSquare z; rwa [h] at hm
    exact ⟨abs_lt.mp ((le_max_left _ _).trans_lt (hmax.trans_lt hz)),
      abs_lt.mp ((le_max_right _ _).trans_lt (hmax.trans_lt hz))⟩
  · rintro ⟨hx, hy⟩
    obtain ⟨z, hzn, hdz⟩ := exists_diskToSquare_eq x y
    exact ⟨z, hzn ▸ max_lt (abs_lt.mpr hx) (abs_lt.mpr hy), hdz⟩

/-- `diskToSquare` maps `closedBall 0 1` onto `Icc (-1) 1 ×ˢ Icc (-1) 1`. -/
theorem image_diskToSquare_closedBall :
    diskToSquare '' closedBall 0 1 = Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := by
  ext ⟨x, y⟩
  simp only [mem_image, mem_closedBall_zero_iff, mem_prod, mem_Icc]
  constructor
  · rintro ⟨z, hz, h⟩
    have hmax : max |x| |y| = ‖z‖ := by
      have hm := max_abs_diskToSquare z; rwa [h] at hm
    exact ⟨abs_le.mp ((le_max_left _ _).trans (hmax.trans_le hz)),
      abs_le.mp ((le_max_right _ _).trans (hmax.trans_le hz))⟩
  · rintro ⟨hx, hy⟩
    obtain ⟨z, hzn, hdz⟩ := exists_diskToSquare_eq x y
    exact ⟨z, hzn ▸ max_le (abs_le.mpr hx) (abs_le.mpr hy), hdz⟩

/-- Continuous trivialization mapping `ball 0 1` onto `polarSector r₁ r₂ θ₁ θ₂` and
`closedBall 0 1` injectively onto `closedPolarSector r₁ r₂ θ₁ θ₂`, depending continuously on all
parameters `(r₁, r₂, θ₁, θ₂, z)`. -/
noncomputable def polarSectorTriv (r₁ r₂ θ₁ θ₂ : ℝ) (z : ℂ) : ℂ :=
  let q := diskToSquare z
  polarMap ((r₁ + r₂) / 2 + (r₂ - r₁) / 2 * q.1, (θ₁ + θ₂) / 2 + (θ₂ - θ₁) / 2 * q.2)

/-- Unfolding identity for `polarSectorTriv`. -/
theorem polarSectorTriv_def (r₁ r₂ θ₁ θ₂ : ℝ) (z : ℂ) :
    polarSectorTriv r₁ r₂ θ₁ θ₂ z =
      polarMap ((r₁ + r₂) / 2 + (r₂ - r₁) / 2 * (diskToSquare z).1,
        (θ₁ + θ₂) / 2 + (θ₂ - θ₁) / 2 * (diskToSquare z).2) := by
  rfl

/-- `polarSectorTriv` is jointly continuous in `(r₁, r₂, θ₁, θ₂, z)`. -/
theorem continuous_polarSectorTriv_uncurry :
    Continuous (fun p : ℝ × ℝ × ℝ × ℝ × ℂ ↦
      polarSectorTriv p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  have hd : Continuous (fun p : ℝ × ℝ × ℝ × ℝ × ℂ ↦ diskToSquare p.2.2.2.2) :=
    continuous_diskToSquare.comp (by fun_prop)
  have h1 : Continuous (fun p : ℝ × ℝ × ℝ × ℝ × ℂ ↦
      (p.1 + p.2.1) / 2 + (p.2.1 - p.1) / 2 * (diskToSquare p.2.2.2.2).1) :=
    ((continuous_fst.add (continuous_fst.comp continuous_snd)).div_const 2).add
      ((((continuous_fst.comp continuous_snd).sub continuous_fst).div_const 2).mul
        (continuous_fst.comp hd))
  have h2 : Continuous (fun p : ℝ × ℝ × ℝ × ℝ × ℂ ↦
      (p.2.2.1 + p.2.2.2.1) / 2 + (p.2.2.2.1 - p.2.2.1) / 2 * (diskToSquare p.2.2.2.2).2) :=
    ((((continuous_fst.comp (continuous_snd.comp continuous_snd)).add
        (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))).div_const
      2)).add
      (((((continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))).sub
          (continuous_fst.comp (continuous_snd.comp continuous_snd))).div_const 2)).mul
        (continuous_snd.comp hd))
  exact continuous_polarMap.comp (h1.prodMk h2)

/-- For fixed parameters `(r₁, r₂, θ₁, θ₂)`, `polarSectorTriv r₁ r₂ θ₁ θ₂` is continuous on `ℂ`. -/
theorem continuous_polarSectorTriv (r₁ r₂ θ₁ θ₂ : ℝ) :
    Continuous (polarSectorTriv r₁ r₂ θ₁ θ₂) :=
  continuous_polarSectorTriv_uncurry.comp
    (continuous_const.prodMk (continuous_const.prodMk
      (continuous_const.prodMk (continuous_const.prodMk continuous_id))))

private lemma affine_mem_Ioo_iff {a b x : ℝ} (hab : a < b) :
    (a + b) / 2 + (b - a) / 2 * x ∈ Ioo a b ↔ x ∈ Ioo (-1 : ℝ) 1 := by
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by nlinarith, by nlinarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨by nlinarith, by nlinarith⟩

private lemma affine_mem_Icc_iff {a b x : ℝ} (hab : a < b) :
    (a + b) / 2 + (b - a) / 2 * x ∈ Icc a b ↔ x ∈ Icc (-1 : ℝ) 1 := by
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by nlinarith, by nlinarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨by nlinarith, by nlinarith⟩

/-- For `r₁ < r₂` and `θ₁ < θ₂`, `polarSectorTriv r₁ r₂ θ₁ θ₂` maps `ball 0 1` onto
`polarSector r₁ r₂ θ₁ θ₂`. -/
theorem image_polarSectorTriv_ball {r₁ r₂ θ₁ θ₂ : ℝ} (hr : r₁ < r₂) (hθ : θ₁ < θ₂) :
    polarSectorTriv r₁ r₂ θ₁ θ₂ '' ball 0 1 = polarSector r₁ r₂ θ₁ θ₂ := by
  ext w; simp only [mem_image, mem_polarSector_iff]
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hq : diskToSquare z ∈ Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 :=
      image_diskToSquare_ball ▸ ⟨z, hz, rfl⟩
    exact ⟨_, (affine_mem_Ioo_iff hr).mpr hq.1, _, (affine_mem_Ioo_iff hθ).mpr hq.2, rfl⟩
  · rintro ⟨r, hr', θ, hθ', rfl⟩
    let x := (2 * r - (r₁ + r₂)) / (r₂ - r₁)
    let y := (2 * θ - (θ₁ + θ₂)) / (θ₂ - θ₁)
    have hrp : r₂ - r₁ ≠ 0 := (sub_pos.mpr hr).ne'
    have hθp : θ₂ - θ₁ ≠ 0 := (sub_pos.mpr hθ).ne'
    have hrx : (r₁ + r₂) / 2 + (r₂ - r₁) / 2 * x = r := by dsimp [x]; field_simp [hrp]; ring
    have hθy : (θ₁ + θ₂) / 2 + (θ₂ - θ₁) / 2 * y = θ := by dsimp [y]; field_simp [hθp]; ring
    have hxy : (x, y) ∈ Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 :=
      ⟨(affine_mem_Ioo_iff hr).mp (hrx ▸ hr'), (affine_mem_Ioo_iff hθ).mp (hθy ▸ hθ')⟩
    obtain ⟨z, hz, hdz⟩ := (image_diskToSquare_ball ▸ hxy : (x, y) ∈ diskToSquare '' ball 0 1)
    exact ⟨z, hz, by rw [polarSectorTriv_def, hdz, hrx, hθy]⟩

/-- For `r₁ < r₂` and `θ₁ < θ₂`, `polarSectorTriv r₁ r₂ θ₁ θ₂` maps `closedBall 0 1` onto
`closedPolarSector r₁ r₂ θ₁ θ₂`. -/
theorem image_polarSectorTriv_closedBall {r₁ r₂ θ₁ θ₂ : ℝ} (hr : r₁ < r₂) (hθ : θ₁ < θ₂) :
    polarSectorTriv r₁ r₂ θ₁ θ₂ '' closedBall 0 1 = closedPolarSector r₁ r₂ θ₁ θ₂ := by
  ext w; simp only [mem_image, mem_closedPolarSector_iff]
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hq : diskToSquare z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
      image_diskToSquare_closedBall ▸ ⟨z, hz, rfl⟩
    exact ⟨_, (affine_mem_Icc_iff hr).mpr hq.1, _, (affine_mem_Icc_iff hθ).mpr hq.2, rfl⟩
  · rintro ⟨r, hr', θ, hθ', rfl⟩
    let x := (2 * r - (r₁ + r₂)) / (r₂ - r₁)
    let y := (2 * θ - (θ₁ + θ₂)) / (θ₂ - θ₁)
    have hrp : r₂ - r₁ ≠ 0 := (sub_pos.mpr hr).ne'
    have hθp : θ₂ - θ₁ ≠ 0 := (sub_pos.mpr hθ).ne'
    have hrx : (r₁ + r₂) / 2 + (r₂ - r₁) / 2 * x = r := by dsimp [x]; field_simp [hrp]; ring
    have hθy : (θ₁ + θ₂) / 2 + (θ₂ - θ₁) / 2 * y = θ := by dsimp [y]; field_simp [hθp]; ring
    have hxy : (x, y) ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
      ⟨(affine_mem_Icc_iff hr).mp (hrx ▸ hr'), (affine_mem_Icc_iff hθ).mp (hθy ▸ hθ')⟩
    obtain ⟨z, hz, hdz⟩ :=
      (image_diskToSquare_closedBall ▸ hxy : (x, y) ∈ diskToSquare '' closedBall 0 1)
    exact ⟨z, hz, by rw [polarSectorTriv_def, hdz, hrx, hθy]⟩

/-- For `0 < r₁ < r₂` and `0 < θ₂ - θ₁ < 2π`, `polarSectorTriv r₁ r₂ θ₁ θ₂` is injective on
`closedBall 0 1`. -/
theorem injOn_polarSectorTriv_closedBall {r₁ r₂ θ₁ θ₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂)
    (hθ₁ : θ₁ < θ₂) (hθ₂ : θ₂ - θ₁ < 2 * Real.pi) :
    InjOn (polarSectorTriv r₁ r₂ θ₁ θ₂) (closedBall 0 1) := by
  intro z₁ hz₁ z₂ hz₂ heq
  have hq₁ : diskToSquare z₁ ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
    image_diskToSquare_closedBall ▸ ⟨z₁, hz₁, rfl⟩
  have hq₂ : diskToSquare z₂ ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
    image_diskToSquare_closedBall ▸ ⟨z₂, hz₂, rfl⟩
  have hp := injOn_polarMap_Icc (r₁ := r₁) (r₂ := r₂) (θ₁ := θ₁) (θ₂ := θ₂) hr₁ hθ₂
    (x₁ := ((r₁ + r₂) / 2 + (r₂ - r₁) / 2 * (diskToSquare z₁).1,
      (θ₁ + θ₂) / 2 + (θ₂ - θ₁) / 2 * (diskToSquare z₁).2))
    ⟨(affine_mem_Icc_iff hr).mpr hq₁.1, (affine_mem_Icc_iff hθ₁).mpr hq₁.2⟩
    (x₂ := ((r₁ + r₂) / 2 + (r₂ - r₁) / 2 * (diskToSquare z₂).1,
      (θ₁ + θ₂) / 2 + (θ₂ - θ₁) / 2 * (diskToSquare z₂).2))
    ⟨(affine_mem_Icc_iff hr).mpr hq₂.1, (affine_mem_Icc_iff hθ₁).mpr hq₂.2⟩ heq
  have h1 : (diskToSquare z₁).1 = (diskToSquare z₂).1 := by
    have h := congrArg Prod.fst hp; dsimp only at h
    exact mul_left_cancel₀ (show (r₂ - r₁) / 2 ≠ 0 by linarith) (by linarith)
  have h2 : (diskToSquare z₁).2 = (diskToSquare z₂).2 := by
    have h := congrArg Prod.snd hp; dsimp only at h
    exact mul_left_cancel₀ (show (θ₂ - θ₁) / 2 ≠ 0 by linarith) (by linarith)
  exact injective_diskToSquare (Prod.ext h1 h2)

end Papers.arxiv_2206_10102

end
