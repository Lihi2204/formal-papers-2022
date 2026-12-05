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

public import Papers.arxiv_2206_10102.Joukowski

/-!
# Continuous Disk-to-Half-Ellipse Tubular Trivializations

This module constructs the radial homeomorphism `diskToHalfDisk` from the closed unit disk onto the
closed right half-disk and the jointly continuous family `stdHalfEllipseTriv` mapping `ball 0 1`
onto `stdHalfEllipse ρ` and `closedBall 0 1` injectively onto `closure (stdHalfEllipse ρ)` for
`ρ > 1`.

## Main declarations

- `Papers.arxiv_2206_10102.halfDiskRayDist`: radial boundary distance from `1 / 2` to the
  frontier of the closed right half-disk.
- `Papers.arxiv_2206_10102.diskToHalfDisk`: continuous bijection mapping `ball 0 1` onto
  `{u : ℂ | ‖u‖ < 1 ∧ 0 < u.re}` and `closedBall 0 1` onto `{u : ℂ | ‖u‖ ≤ 1 ∧ 0 ≤ u.re}`.
- `Papers.arxiv_2206_10102.stdHalfEllipseTriv`: jointly continuous trivialization of
  `stdHalfEllipse ρ` and its closure for `1 < ρ`.

## Source correspondence

Corresponds to `Boyd_Mitchell_arxiv_June_2023.tex` (`arXiv:2206.10102v3`): continuous boundary
variation of half-ellipse codomains $\mathbf{U}_{n,a,c}$ and $\mathcal{U}_{n,a,c}$ in Lemma 3.4,
Theorem 2.3, Theorem 3.11, Theorem 4.7, and Theorem 5.7.
-/

public section

namespace Papers.arxiv_2206_10102

open Complex Filter Metric Set Topology

/-! ### Continuous disk-to-half-ellipse trivializations -/

/-- Radial boundary distance from `1 / 2` to the frontier of the closed right half-disk
`{u : ℂ | ‖u‖ ≤ 1 ∧ 0 ≤ u.re}` in direction `w ≠ 0`, given by
`min (circle distance) (vertical-axis distance)`. -/
noncomputable def halfDiskRayDist (w : ℂ) : ℝ :=
  let tCircle := (-w.re / 2 + Real.sqrt (w.re ^ 2 / 4 + 3 / 4 * ‖w‖ ^ 2)) / ‖w‖ ^ 2
  if w.re < 0 then min tCircle (1 / (2 * (-w.re))) else tCircle

/-- Unfolding identity for `halfDiskRayDist`. -/
theorem halfDiskRayDist_def (w : ℂ) :
    halfDiskRayDist w =
      if w.re < 0 then
        min ((-w.re / 2 + Real.sqrt (w.re ^ 2 / 4 + 3 / 4 * ‖w‖ ^ 2)) / ‖w‖ ^ 2)
          (1 / (2 * (-w.re)))
      else
        (-w.re / 2 + Real.sqrt (w.re ^ 2 / 4 + 3 / 4 * ‖w‖ ^ 2)) / ‖w‖ ^ 2 := by
  rfl

private lemma halfDiskRayDist_pos {w : ℂ} (hw : w ≠ 0) : 0 < halfDiskRayDist w := by
  have hns : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw)
  have ht_pos : 0 < (-w.re / 2 + Real.sqrt (w.re ^ 2 / 4 + 3 / 4 * ‖w‖ ^ 2)) / ‖w‖ ^ 2 := by
    have hlt : |w.re / 2| < Real.sqrt (w.re ^ 2 / 4 + 3 / 4 * ‖w‖ ^ 2) :=
      (Real.lt_sqrt (abs_nonneg _)).mpr (by rw [sq_abs]; nlinarith)
    exact div_pos (by linarith [le_abs_self (w.re / 2)]) hns
  rw [halfDiskRayDist_def]
  split_ifs with h
  · have hneg : 0 < -w.re := neg_pos.mpr h
    exact lt_min ht_pos (by positivity)
  · exact ht_pos

private lemma halfDiskRayDist_smul {c : ℝ} (hc : 0 < c) (w : ℂ) :
    halfDiskRayDist ((c : ℂ) * w) = halfDiskRayDist w / c := by
  have hre : ((c : ℂ) * w).re = c * w.re := by simp
  have hnorm : ‖(c : ℂ) * w‖ = c * ‖w‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le]
  have hdisc :
      ((c : ℂ) * w).re ^ 2 / 4 + 3 / 4 * ‖(c : ℂ) * w‖ ^ 2 =
        c ^ 2 * (w.re ^ 2 / 4 + 3 / 4 * ‖w‖ ^ 2) := by
    rw [hre, hnorm]; ring
  have hsqrt :
      Real.sqrt (((c : ℂ) * w).re ^ 2 / 4 + 3 / 4 * ‖(c : ℂ) * w‖ ^ 2) =
        c * Real.sqrt (w.re ^ 2 / 4 + 3 / 4 * ‖w‖ ^ 2) := by
    rw [hdisc, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
  have htc :
      (-((c : ℂ) * w).re / 2 +
          Real.sqrt (((c : ℂ) * w).re ^ 2 / 4 + 3 / 4 * ‖(c : ℂ) * w‖ ^ 2)) /
          ‖(c : ℂ) * w‖ ^ 2 =
        ((-w.re / 2 + Real.sqrt (w.re ^ 2 / 4 + 3 / 4 * ‖w‖ ^ 2)) / ‖w‖ ^ 2) / c := by
    rw [hsqrt, hre, hnorm]
    by_cases hw : ‖w‖ = 0
    · simp [hw]
    · field_simp [hc.ne', hw]
  have hsgn : ((c : ℂ) * w).re < 0 ↔ w.re < 0 := by
    rw [hre, mul_neg_iff]
    exact ⟨fun h ↦ h.elim And.right fun h' ↦ by linarith, fun h ↦ Or.inl ⟨hc, h⟩⟩
  simp only [halfDiskRayDist_def, hsgn, htc]
  split_ifs with h
  · have hvert : 1 / (2 * -((c : ℂ) * w).re) = (1 / (2 * -w.re)) / c := by
      rw [hre]; field_simp [hc.ne', h.ne]
    rw [hvert, min_div_div_right hc.le]
  · rfl

private lemma halfDisk_quad_factor (w : ℂ) (t : ℝ) :
    let R := Real.sqrt (w.re ^ 2 / 4 + 3 / 4 * ‖w‖ ^ 2)
    ‖(1 / 2 : ℂ) + (t : ℂ) * w‖ ^ 2 - 1 =
      (‖w‖ ^ 2 * t + (w.re / 2 - R)) * (t + (w.re / 2 + R) / ‖w‖ ^ 2) ∨ w = 0 := by
  by_cases hw : w = 0
  · exact Or.inr hw
  · left
    have hns_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw)
    have hns_eq : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq]
    have hnorm_sq : ‖(1 / 2 : ℂ) + (t : ℂ) * w‖ ^ 2 = 1 / 4 + t * w.re + t ^ 2 * ‖w‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have hre : ((1 / 2 : ℂ) + (t : ℂ) * w).re = 1 / 2 + t * w.re := by simp
      have him : ((1 / 2 : ℂ) + (t : ℂ) * w).im = t * w.im := by simp
      rw [hre, him, ← sq, ← sq, hns_eq]; ring
    have hR_sq : Real.sqrt (w.re ^ 2 / 4 + 3 / 4 * ‖w‖ ^ 2) ^ 2 =
        w.re ^ 2 / 4 + 3 / 4 * ‖w‖ ^ 2 := Real.sq_sqrt (by positivity)
    set R := Real.sqrt (w.re ^ 2 / 4 + 3 / 4 * ‖w‖ ^ 2)
    rw [hnorm_sq]
    have hmul : (‖w‖ ^ 2 * t + (w.re / 2 - R)) * (t + (w.re / 2 + R) / ‖w‖ ^ 2) =
        t ^ 2 * ‖w‖ ^ 2 + t * w.re + ((w.re / 2) ^ 2 - R ^ 2) / ‖w‖ ^ 2 := by
      field_simp [hns_pos.ne']; ring
    rw [hmul, hR_sq]
    field_simp [hns_pos.ne']
    ring

private lemma halfDisk_mem_iff_le_rayDist {w : ℂ} (hw : w ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    (‖(1 / 2 : ℂ) + (t : ℂ) * w‖ ≤ 1 ∧ 0 ≤ ((1 / 2 : ℂ) + (t : ℂ) * w).re) ↔
      t ≤ halfDiskRayDist w := by
  have hns_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw)
  set R := Real.sqrt (w.re ^ 2 / 4 + 3 / 4 * ‖w‖ ^ 2)
  have hfac := (halfDisk_quad_factor w t).resolve_right hw
  have hother_pos : 0 < t + (w.re / 2 + R) / ‖w‖ ^ 2 := by
    have hlt : |w.re / 2| < R := (Real.lt_sqrt (abs_nonneg _)).mpr (by rw [sq_abs]; nlinarith)
    linarith [div_pos (by linarith [neg_abs_le (w.re / 2)] : 0 < w.re / 2 + R) hns_pos]
  have hquad : ‖(1 / 2 : ℂ) + (t : ℂ) * w‖ ≤ 1 ↔ t ≤ (-w.re / 2 + R) / ‖w‖ ^ 2 := by
    rw [show (‖(1 / 2 : ℂ) + (t : ℂ) * w‖ ≤ 1 ↔ ‖(1 / 2 : ℂ) + (t : ℂ) * w‖ ^ 2 ≤ 1) from
      ⟨fun h ↦ by nlinarith [norm_nonneg ((1 / 2 : ℂ) + (t : ℂ) * w)],
        fun h ↦ by nlinarith [norm_nonneg ((1 / 2 : ℂ) + (t : ℂ) * w)]⟩,
      le_div_iff₀ hns_pos]
    constructor
    · intro hle; by_contra hgt; push Not at hgt
      have : 0 < (‖w‖ ^ 2 * t + (w.re / 2 - R)) * (t + (w.re / 2 + R) / ‖w‖ ^ 2) :=
        mul_pos (by linarith) hother_pos
      linarith
    · intro hle
      have : (‖w‖ ^ 2 * t + (w.re / 2 - R)) * (t + (w.re / 2 + R) / ‖w‖ ^ 2) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) hother_pos.le
      linarith
  have hre : ((1 / 2 : ℂ) + (t : ℂ) * w).re = 1 / 2 + t * w.re := by simp
  rw [hquad, hre, halfDiskRayDist_def]
  split_ifs with h
  · have hneg : 0 < -w.re := neg_pos.mpr h
    rw [show (0 ≤ 1 / 2 + t * w.re ↔ t ≤ 1 / (2 * (-w.re))) from by
      rw [le_div_iff₀ (by positivity)]; constructor <;> intro h' <;> linarith, le_min_iff]
  · have hre_nn : 0 ≤ w.re := not_lt.mp h
    exact ⟨And.left, fun h' ↦ ⟨h', by nlinarith⟩⟩

private lemma halfDisk_mem_open_iff_lt_rayDist {w : ℂ} (hw : w ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    (‖(1 / 2 : ℂ) + (t : ℂ) * w‖ < 1 ∧ 0 < ((1 / 2 : ℂ) + (t : ℂ) * w).re) ↔
      t < halfDiskRayDist w := by
  have hns_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw)
  set R := Real.sqrt (w.re ^ 2 / 4 + 3 / 4 * ‖w‖ ^ 2)
  have hfac := (halfDisk_quad_factor w t).resolve_right hw
  have hother_pos : 0 < t + (w.re / 2 + R) / ‖w‖ ^ 2 := by
    have hlt : |w.re / 2| < R := (Real.lt_sqrt (abs_nonneg _)).mpr (by rw [sq_abs]; nlinarith)
    linarith [div_pos (by linarith [neg_abs_le (w.re / 2)] : 0 < w.re / 2 + R) hns_pos]
  have hquad : ‖(1 / 2 : ℂ) + (t : ℂ) * w‖ < 1 ↔ t < (-w.re / 2 + R) / ‖w‖ ^ 2 := by
    rw [show (‖(1 / 2 : ℂ) + (t : ℂ) * w‖ < 1 ↔ ‖(1 / 2 : ℂ) + (t : ℂ) * w‖ ^ 2 < 1) from
      ⟨fun h ↦ by nlinarith [norm_nonneg ((1 / 2 : ℂ) + (t : ℂ) * w)],
        fun h ↦ by nlinarith [norm_nonneg ((1 / 2 : ℂ) + (t : ℂ) * w)]⟩,
      lt_div_iff₀ hns_pos]
    constructor
    · intro hlt; by_contra hge; push Not at hge
      have : 0 ≤ (‖w‖ ^ 2 * t + (w.re / 2 - R)) * (t + (w.re / 2 + R) / ‖w‖ ^ 2) :=
        mul_nonneg (by linarith) hother_pos.le
      linarith
    · intro hlt
      have : (‖w‖ ^ 2 * t + (w.re / 2 - R)) * (t + (w.re / 2 + R) / ‖w‖ ^ 2) < 0 :=
        mul_neg_of_neg_of_pos (by linarith) hother_pos
      linarith
  have hre : ((1 / 2 : ℂ) + (t : ℂ) * w).re = 1 / 2 + t * w.re := by simp
  rw [hquad, hre, halfDiskRayDist_def]
  split_ifs with h
  · have hneg : 0 < -w.re := neg_pos.mpr h
    rw [show (0 < 1 / 2 + t * w.re ↔ t < 1 / (2 * (-w.re))) from by
      rw [lt_div_iff₀ (by positivity)]; constructor <;> intro h' <;> linarith, lt_min_iff]
  · have hre_nn : 0 ≤ w.re := not_lt.mp h
    exact ⟨And.left, fun h' ↦ ⟨h', by nlinarith⟩⟩

private lemma halfDiskRayDist_le_two_div_norm {w : ℂ} (hw : w ≠ 0) :
    halfDiskRayDist w * ‖w‖ ≤ 3 / 2 := by
  have hmem := (halfDisk_mem_iff_le_rayDist hw (halfDiskRayDist_pos hw).le).mpr le_rfl
  have htri : ‖(halfDiskRayDist w : ℂ) * w‖ ≤
      ‖(1 / 2 : ℂ) + (halfDiskRayDist w : ℂ) * w‖ + ‖(1 / 2 : ℂ)‖ :=
    calc
      ‖(halfDiskRayDist w : ℂ) * w‖
          = ‖((1 / 2 : ℂ) + (halfDiskRayDist w : ℂ) * w) - (1 / 2 : ℂ)‖ := by ring_nf
      _ ≤ ‖(1 / 2 : ℂ) + (halfDiskRayDist w : ℂ) * w‖ + ‖(1 / 2 : ℂ)‖ := norm_sub_le _ _
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (halfDiskRayDist_pos hw).le] at htri
  have hhalf : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
  linarith [hmem.1]

/-- Radial homeomorphism from `ℂ` to `ℂ` centered at `1 / 2`, sending `0 ↦ 1 / 2` and
`z ↦ 1 / 2 + halfDiskRayDist z * ‖z‖ * z`, mapping `ball 0 1` onto the open right half-disk
`{u : ℂ | ‖u‖ < 1 ∧ 0 < u.re}` and `closedBall 0 1` injectively onto the closed right half-disk
`{u : ℂ | ‖u‖ ≤ 1 ∧ 0 ≤ u.re}`. -/
noncomputable def diskToHalfDisk (z : ℂ) : ℂ :=
  if z = 0 then (1 / 2 : ℂ) else (1 / 2 : ℂ) + ((halfDiskRayDist z * ‖z‖ : ℝ) : ℂ) * z

/-- Unfolding identity for `diskToHalfDisk`. -/
theorem diskToHalfDisk_def (z : ℂ) :
    diskToHalfDisk z =
      if z = 0 then (1 / 2 : ℂ) else (1 / 2 : ℂ) + ((halfDiskRayDist z * ‖z‖ : ℝ) : ℂ) * z := by
  rfl

@[simp, grind =]
theorem diskToHalfDisk_zero : diskToHalfDisk 0 = (1 / 2 : ℂ) := by
  simp [diskToHalfDisk_def]

private lemma continuousAt_halfDiskRayDist {z₀ : ℂ} (hz₀ : z₀ ≠ 0) :
    ContinuousAt halfDiskRayDist z₀ := by
  have hns0 : ‖z₀‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hz₀)).ne'
  have htc_cont : ContinuousAt
      (fun w : ℂ ↦ (-w.re / 2 + Real.sqrt (w.re ^ 2 / 4 + 3 / 4 * ‖w‖ ^ 2)) / ‖w‖ ^ 2) z₀ := by
    have hnum : Continuous
        (fun w : ℂ ↦ -w.re / 2 + Real.sqrt (w.re ^ 2 / 4 + 3 / 4 * ‖w‖ ^ 2)) :=
      ((Complex.continuous_re.neg.div_const 2).add
        (Real.continuous_sqrt.comp
          (((Complex.continuous_re.pow 2).div_const 4).add
            (continuous_const.mul (continuous_norm.pow 2)))))
    exact hnum.continuousAt.div (continuous_norm.pow 2).continuousAt hns0
  by_cases hneg : z₀.re < 0
  · have hopen : IsOpen {w : ℂ | w.re < 0} := isOpen_Iio.preimage Complex.continuous_re
    have hdiv : ContinuousAt (fun w : ℂ ↦ 1 / (2 * (-w.re))) z₀ :=
      continuousAt_const.div
        (continuous_const.mul Complex.continuous_re.neg).continuousAt (by linarith)
    have hmin : ContinuousAt
        (fun w : ℂ ↦ min ((-w.re / 2 + Real.sqrt (w.re ^ 2 / 4 + 3 / 4 * ‖w‖ ^ 2)) / ‖w‖ ^ 2)
          (1 / (2 * (-w.re)))) z₀ :=
      htc_cont.min hdiv
    refine hmin.congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hneg] with w hw
    rw [halfDiskRayDist_def, ite_eq_left hw]
  · have hre_nn : 0 ≤ z₀.re := not_lt.mp hneg
    have hns_pos : 0 < ‖z₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz₀)
    have htc0 : 0 < (-z₀.re / 2 + Real.sqrt (z₀.re ^ 2 / 4 + 3 / 4 * ‖z₀‖ ^ 2)) / ‖z₀‖ ^ 2 := by
      have hlt : |z₀.re / 2| < Real.sqrt (z₀.re ^ 2 / 4 + 3 / 4 * ‖z₀‖ ^ 2) :=
        (Real.lt_sqrt (abs_nonneg _)).mpr (by rw [sq_abs]; nlinarith)
      exact div_pos (by linarith [le_abs_self (z₀.re / 2)]) hns_pos
    let T := (-z₀.re / 2 + Real.sqrt (z₀.re ^ 2 / 4 + 3 / 4 * ‖z₀‖ ^ 2)) / ‖z₀‖ ^ 2 + 1
    have hT_pos : 0 < T := by positivity
    have hnhds1 : ∀ᶠ w in 𝓝 z₀,
        (-w.re / 2 + Real.sqrt (w.re ^ 2 / 4 + 3 / 4 * ‖w‖ ^ 2)) / ‖w‖ ^ 2 < T :=
      htc_cont.eventually (Iio_mem_nhds (by dsimp [T]; linarith))
    have hnhds2 : ∀ᶠ w in 𝓝 z₀, -(1 / (2 * T)) < w.re :=
      Complex.continuous_re.continuousAt.eventually
        (Ioi_mem_nhds (by linarith [div_pos zero_lt_one (mul_pos zero_lt_two hT_pos)]))
    refine htc_cont.congr_of_eventuallyEq ?_
    filter_upwards [hnhds1, hnhds2] with w hw1 hw2
    rw [halfDiskRayDist_def]
    split_ifs with hw
    · have hnegw : 0 < -w.re := neg_pos.mpr hw
      have hTlt : T < 1 / (2 * (-w.re)) := by
        rw [lt_div_iff₀ (by positivity)]
        have hmul : -w.re < 1 / (2 * T) := by linarith
        have hmul2 := (lt_div_iff₀ (by positivity)).mp hmul
        linarith
      exact min_eq_left (hw1.trans hTlt).le
    · rfl

/-- `diskToHalfDisk` is continuous on `ℂ`. -/
theorem continuous_diskToHalfDisk : Continuous diskToHalfDisk := by
  rw [continuous_iff_continuousAt]
  intro z₀
  by_cases hz₀ : z₀ = 0
  · subst hz₀
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨min (ε / 2) 1, lt_min (half_pos hε) zero_lt_one, fun z hz ↦ ?_⟩
    rw [dist_zero_right] at hz
    by_cases h0 : z = 0
    · simp [h0, hε]
    · rw [diskToHalfDisk_def, ite_eq_right h0, diskToHalfDisk_zero, dist_eq_norm,
        add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg (halfDiskRayDist_pos h0).le (norm_nonneg z))]
      have hle : halfDiskRayDist z * ‖z‖ ≤ 3 / 2 := halfDiskRayDist_le_two_div_norm h0
      have hz1 : ‖z‖ < ε / 2 := hz.trans_le (min_le_left _ _)
      have hz2 : ‖z‖ < 1 := hz.trans_le (min_le_right _ _)
      nlinarith [norm_nonneg z]
  · have hc : ContinuousAt
        (fun z : ℂ ↦ (1 / 2 : ℂ) + ((halfDiskRayDist z * ‖z‖ : ℝ) : ℂ) * z) z₀ :=
      continuousAt_const.add
        ((Complex.continuous_ofReal.continuousAt.comp
          ((continuousAt_halfDiskRayDist hz₀).mul continuous_norm.continuousAt)).mul
          continuousAt_id)
    refine hc.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hz₀] with z hz
    rw [diskToHalfDisk_def, ite_eq_right hz]

/-- `diskToHalfDisk` is injective on `ℂ`. -/
theorem injective_diskToHalfDisk : Function.Injective diskToHalfDisk := by
  intro z₁ z₂ heq
  by_cases h1 : z₁ = 0
  · subst h1
    by_contra h2
    have h2' : z₂ ≠ 0 := fun h ↦ h2 h.symm
    rw [diskToHalfDisk_zero, diskToHalfDisk_def, ite_eq_right h2'] at heq
    have hzero : ((halfDiskRayDist z₂ * ‖z₂‖ : ℝ) : ℂ) * z₂ = 0 := by linear_combination -heq
    rcases mul_eq_zero.mp hzero with h | h
    · exact (mul_pos (halfDiskRayDist_pos h2') (norm_pos_iff.mpr h2')).ne'
        (Complex.ofReal_eq_zero.mp h)
    · exact h2' h
  · by_cases h2 : z₂ = 0
    · subst h2
      rw [diskToHalfDisk_zero, diskToHalfDisk_def, ite_eq_right h1] at heq
      have hzero : ((halfDiskRayDist z₁ * ‖z₁‖ : ℝ) : ℂ) * z₁ = 0 := by linear_combination heq
      rcases mul_eq_zero.mp hzero with h | h
      · exact False.elim ((mul_pos (halfDiskRayDist_pos h1) (norm_pos_iff.mpr h1)).ne'
          (Complex.ofReal_eq_zero.mp h))
      · exact h1.elim h
    · rw [diskToHalfDisk_def, ite_eq_right h1, diskToHalfDisk_def, ite_eq_right h2] at heq
      have hmul : ((halfDiskRayDist z₁ * ‖z₁‖ : ℝ) : ℂ) * z₁ =
          ((halfDiskRayDist z₂ * ‖z₂‖ : ℝ) : ℂ) * z₂ := by linear_combination heq
      have hc1 : 0 < halfDiskRayDist z₁ * ‖z₁‖ :=
        mul_pos (halfDiskRayDist_pos h1) (norm_pos_iff.mpr h1)
      have hc2 : 0 < halfDiskRayDist z₂ * ‖z₂‖ :=
        mul_pos (halfDiskRayDist_pos h2) (norm_pos_iff.mpr h2)
      let k : ℝ := (halfDiskRayDist z₂ * ‖z₂‖) / (halfDiskRayDist z₁ * ‖z₁‖)
      have hk_pos : 0 < k := div_pos hc2 hc1
      have hz1_eq : z₁ = (k : ℂ) * z₂ := by
        have h1ne : ((halfDiskRayDist z₁ * ‖z₁‖ : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr hc1.ne'
        apply mul_left_cancel₀ h1ne
        rw [hmul, ← mul_assoc, ← Complex.ofReal_mul]
        congr 1; exact_mod_cast (mul_div_cancel₀ _ hc1.ne').symm
      have hray : halfDiskRayDist z₁ = halfDiskRayDist z₂ / k := by
        rw [hz1_eq, halfDiskRayDist_smul hk_pos]
      have hnorm : ‖z₁‖ = k * ‖z₂‖ := by
        rw [hz1_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hk_pos.le]
      have hprod : halfDiskRayDist z₁ * ‖z₁‖ = halfDiskRayDist z₂ * ‖z₂‖ := by
        rw [hray, hnorm]; field_simp [hk_pos.ne']
      have hk_one : k = 1 := by dsimp [k]; rw [hprod, div_self hc2.ne']
      rw [hz1_eq, hk_one, Complex.ofReal_one, one_mul]

/-- Explicit preimage of `u ≠ 1 / 2` under `diskToHalfDisk` with norm
`1 / halfDiskRayDist (u - 1 / 2)`. -/
private lemma exists_diskToHalfDisk_eq {u : ℂ} (hu : u ≠ (1 / 2 : ℂ)) :
    ∃ z : ℂ, ‖z‖ = 1 / halfDiskRayDist (u - 1 / 2) ∧ diskToHalfDisk z = u := by
  let w : ℂ := u - (1 / 2 : ℂ)
  have hw0 : w ≠ 0 := sub_ne_zero.mpr hu
  have hR_pos : 0 < halfDiskRayDist w := halfDiskRayDist_pos hw0
  have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  let c : ℝ := 1 / (halfDiskRayDist w * ‖w‖)
  have hc_pos : 0 < c := by positivity
  let z : ℂ := (c : ℂ) * w
  have hz0 : z ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hc_pos.ne') hw0
  have hz_norm : ‖z‖ = 1 / halfDiskRayDist w := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
    dsimp [c]; field_simp [hR_pos.ne', hwn.ne']
  refine ⟨z, hz_norm, ?_⟩
  rw [diskToHalfDisk_def, ite_eq_right hz0,
    show halfDiskRayDist z = halfDiskRayDist w / c from halfDiskRayDist_smul hc_pos w, hz_norm]
  have hsc : halfDiskRayDist w / c * (1 / halfDiskRayDist w) * c = 1 := by
    field_simp [hR_pos.ne', hc_pos.ne']
  have hmul : ((halfDiskRayDist w / c * (1 / halfDiskRayDist w) : ℝ) : ℂ) * ((c : ℂ) * w) = w := by
    rw [← mul_assoc, ← Complex.ofReal_mul, hsc, Complex.ofReal_one, one_mul]
  rw [show z = (c : ℂ) * w from rfl, hmul]
  dsimp [w]; ring

/-- `diskToHalfDisk` maps `ball 0 1` onto `{u : ℂ | ‖u‖ < 1 ∧ 0 < u.re}`. -/
theorem image_diskToHalfDisk_ball :
    diskToHalfDisk '' ball 0 1 = {u : ℂ | ‖u‖ < 1 ∧ 0 < u.re} := by
  ext u
  simp only [mem_image, mem_ball_zero_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨z, hz, rfl⟩
    by_cases h0 : z = 0
    · subst h0; simp; norm_num
    · have hnn : 0 ≤ halfDiskRayDist z * ‖z‖ :=
        mul_nonneg (halfDiskRayDist_pos h0).le (norm_nonneg z)
      rw [diskToHalfDisk_def, ite_eq_right h0, halfDisk_mem_open_iff_lt_rayDist h0 hnn]
      exact mul_lt_of_lt_one_right (halfDiskRayDist_pos h0) hz
  · rintro ⟨hnorm, hre⟩
    by_cases hu : u = (1 / 2 : ℂ)
    · exact ⟨0, by norm_num, by simp [hu]⟩
    · obtain ⟨z, hz_norm, hdz⟩ := exists_diskToHalfDisk_eq hu
      have hw0 : u - (1 / 2 : ℂ) ≠ 0 := sub_ne_zero.mpr hu
      have h1_lt : 1 < halfDiskRayDist (u - 1 / 2) := by
        rw [← halfDisk_mem_open_iff_lt_rayDist hw0 zero_le_one]
        simpa using And.intro hnorm hre
      exact ⟨z, by rw [hz_norm, div_lt_one (zero_lt_one.trans h1_lt)]; exact h1_lt, hdz⟩

/-- `diskToHalfDisk` maps `closedBall 0 1` onto `{u : ℂ | ‖u‖ ≤ 1 ∧ 0 ≤ u.re}`. -/
theorem image_diskToHalfDisk_closedBall :
    diskToHalfDisk '' closedBall 0 1 = {u : ℂ | ‖u‖ ≤ 1 ∧ 0 ≤ u.re} := by
  ext u
  simp only [mem_image, mem_closedBall_zero_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨z, hz, rfl⟩
    by_cases h0 : z = 0
    · subst h0; simp; norm_num
    · have hnn : 0 ≤ halfDiskRayDist z * ‖z‖ :=
        mul_nonneg (halfDiskRayDist_pos h0).le (norm_nonneg z)
      rw [diskToHalfDisk_def, ite_eq_right h0, halfDisk_mem_iff_le_rayDist h0 hnn]
      exact mul_le_of_le_one_right (halfDiskRayDist_pos h0).le hz
  · rintro ⟨hnorm, hre⟩
    by_cases hu : u = (1 / 2 : ℂ)
    · exact ⟨0, by norm_num, by simp [hu]⟩
    · obtain ⟨z, hz_norm, hdz⟩ := exists_diskToHalfDisk_eq hu
      have hw0 : u - (1 / 2 : ℂ) ≠ 0 := sub_ne_zero.mpr hu
      have h1_le : 1 ≤ halfDiskRayDist (u - 1 / 2) := by
        rw [← halfDisk_mem_iff_le_rayDist hw0 zero_le_one]
        simpa using And.intro hnorm hre
      exact ⟨z, by rw [hz_norm, div_le_one (zero_lt_one.trans_le h1_le)]; exact h1_le, hdz⟩

/-- Continuous trivialization mapping `ball 0 1` onto `stdHalfEllipse ρ` and `closedBall 0 1`
injectively onto `closure (stdHalfEllipse ρ)` whenever `1 < ρ`, depending continuously on `(ρ, z)`
for `ρ ≠ 0`. -/
noncomputable def stdHalfEllipseTriv (ρ : ℝ) (z : ℂ) : ℂ :=
  let u := diskToHalfDisk z
  (((ρ + ρ⁻¹) * u.re : ℝ) : ℂ) + (((ρ - ρ⁻¹) * u.im : ℝ) : ℂ) * Complex.I

/-- Unfolding identity for `stdHalfEllipseTriv`. -/
theorem stdHalfEllipseTriv_def (ρ : ℝ) (z : ℂ) :
    stdHalfEllipseTriv ρ z =
      (((ρ + ρ⁻¹) * (diskToHalfDisk z).re : ℝ) : ℂ) +
        (((ρ - ρ⁻¹) * (diskToHalfDisk z).im : ℝ) : ℂ) * Complex.I := by
  rfl

/-- `stdHalfEllipseTriv` is jointly continuous on `{p : ℝ × ℂ | p.1 ≠ 0}`. -/
theorem continuousOn_stdHalfEllipseTriv_uncurry :
    ContinuousOn (fun p : ℝ × ℂ ↦ stdHalfEllipseTriv p.1 p.2) {p : ℝ × ℂ | p.1 ≠ 0} := by
  have hinv : ContinuousOn (fun p : ℝ × ℂ ↦ p.1⁻¹) {p : ℝ × ℂ | p.1 ≠ 0} :=
    continuous_fst.continuousOn.inv₀ fun p hp ↦ hp
  have hd : ContinuousOn (fun p : ℝ × ℂ ↦ diskToHalfDisk p.2) {p : ℝ × ℂ | p.1 ≠ 0} :=
    (continuous_diskToHalfDisk.comp continuous_snd).continuousOn
  have hre : ContinuousOn (fun p : ℝ × ℂ ↦ (p.1 + p.1⁻¹) * (diskToHalfDisk p.2).re)
      {p : ℝ × ℂ | p.1 ≠ 0} :=
    (continuous_fst.continuousOn.add hinv).mul (Complex.continuous_re.comp_continuousOn hd)
  have him : ContinuousOn (fun p : ℝ × ℂ ↦ (p.1 - p.1⁻¹) * (diskToHalfDisk p.2).im)
      {p : ℝ × ℂ | p.1 ≠ 0} :=
    (continuous_fst.continuousOn.sub hinv).mul (Complex.continuous_im.comp_continuousOn hd)
  exact (Complex.continuous_ofReal.comp_continuousOn hre).add
    ((Complex.continuous_ofReal.comp_continuousOn him).mul continuousOn_const)

/-- For fixed `ρ`, `stdHalfEllipseTriv ρ` is continuous on `ℂ`. -/
theorem continuous_stdHalfEllipseTriv (ρ : ℝ) : Continuous (stdHalfEllipseTriv ρ) :=
  (Complex.continuous_ofReal.comp
    (continuous_const.mul (Complex.continuous_re.comp continuous_diskToHalfDisk))).add
    ((Complex.continuous_ofReal.comp
      (continuous_const.mul (Complex.continuous_im.comp continuous_diskToHalfDisk))).mul
      continuous_const)

/-- For `1 < ρ`, `stdHalfEllipseTriv ρ` maps `ball 0 1` onto `stdHalfEllipse ρ`. -/
theorem image_stdHalfEllipseTriv_ball {ρ : ℝ} (hρ : 1 < ρ) :
    stdHalfEllipseTriv ρ '' ball 0 1 = stdHalfEllipse ρ := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have hA : 0 < ρ + ρ⁻¹ := by positivity
  have hB : 0 < ρ - ρ⁻¹ := sub_pos.mpr ((inv_lt_one_of_one_lt₀ hρ).trans hρ)
  ext w
  rw [mem_stdHalfEllipse_iff, ← mem_stdEllipse_iff, mem_stdEllipse_iff_quad hρ]
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hu : diskToHalfDisk z ∈ {u : ℂ | ‖u‖ < 1 ∧ 0 < u.re} :=
      image_diskToHalfDisk_ball ▸ ⟨z, hz, rfl⟩
    have hnsq : (diskToHalfDisk z).re ^ 2 + (diskToHalfDisk z).im ^ 2 < 1 := by
      have h1 : ‖diskToHalfDisk z‖ ^ 2 < 1 := by nlinarith [hu.1, norm_nonneg (diskToHalfDisk z)]
      rwa [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq] at h1
    have hre_eq : (stdHalfEllipseTriv ρ z).re = (ρ + ρ⁻¹) * (diskToHalfDisk z).re := by
      simp [stdHalfEllipseTriv_def]
    have him_eq : (stdHalfEllipseTriv ρ z).im = (ρ - ρ⁻¹) * (diskToHalfDisk z).im := by
      simp [stdHalfEllipseTriv_def]
    rw [hre_eq, him_eq, mul_div_cancel_left₀ _ hA.ne', mul_div_cancel_left₀ _ hB.ne']
    exact ⟨hnsq, mul_pos hA hu.2⟩
  · rintro ⟨hquad, hre⟩
    let u : ℂ := ⟨w.re / (ρ + ρ⁻¹), w.im / (ρ - ρ⁻¹)⟩
    have hu_mem : u ∈ {v : ℂ | ‖v‖ < 1 ∧ 0 < v.re} := by
      refine ⟨?_, div_pos hre hA⟩
      have hnsq : ‖u‖ ^ 2 < 1 := by
        rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq]; exact hquad
      nlinarith [norm_nonneg u]
    obtain ⟨z, hz, hdz⟩ := (image_diskToHalfDisk_ball ▸ hu_mem : u ∈ diskToHalfDisk '' ball 0 1)
    refine ⟨z, hz, Complex.ext ?_ ?_⟩
    · simp only [stdHalfEllipseTriv_def, hdz, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
      exact mul_div_cancel₀ _ hA.ne'
    · simp only [stdHalfEllipseTriv_def, hdz, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
      exact mul_div_cancel₀ _ hB.ne'

/-- For `1 < ρ`, `stdHalfEllipseTriv ρ` maps `closedBall 0 1` onto `closure (stdHalfEllipse ρ)`. -/
theorem image_stdHalfEllipseTriv_closedBall {ρ : ℝ} (hρ : 1 < ρ) :
    stdHalfEllipseTriv ρ '' closedBall 0 1 = closure (stdHalfEllipse ρ) := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have hA : 0 < ρ + ρ⁻¹ := by positivity
  have hB : 0 < ρ - ρ⁻¹ := sub_pos.mpr ((inv_lt_one_of_one_lt₀ hρ).trans hρ)
  ext w
  rw [closure_stdHalfEllipse_eq hρ]
  simp only [mem_ofPred_eq]
  rw [focal_sum_le_iff_quad_le hρ]
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hu : diskToHalfDisk z ∈ {u : ℂ | ‖u‖ ≤ 1 ∧ 0 ≤ u.re} :=
      image_diskToHalfDisk_closedBall ▸ ⟨z, hz, rfl⟩
    have hnsq : (diskToHalfDisk z).re ^ 2 + (diskToHalfDisk z).im ^ 2 ≤ 1 := by
      have h1 : ‖diskToHalfDisk z‖ ^ 2 ≤ 1 := by nlinarith [hu.1, norm_nonneg (diskToHalfDisk z)]
      rwa [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq] at h1
    have hre_eq : (stdHalfEllipseTriv ρ z).re = (ρ + ρ⁻¹) * (diskToHalfDisk z).re := by
      simp [stdHalfEllipseTriv_def]
    have him_eq : (stdHalfEllipseTriv ρ z).im = (ρ - ρ⁻¹) * (diskToHalfDisk z).im := by
      simp [stdHalfEllipseTriv_def]
    rw [hre_eq, him_eq, mul_div_cancel_left₀ _ hA.ne', mul_div_cancel_left₀ _ hB.ne']
    exact ⟨hnsq, mul_nonneg hA.le hu.2⟩
  · rintro ⟨hquad, hre⟩
    let u : ℂ := ⟨w.re / (ρ + ρ⁻¹), w.im / (ρ - ρ⁻¹)⟩
    have hu_mem : u ∈ {v : ℂ | ‖v‖ ≤ 1 ∧ 0 ≤ v.re} := by
      refine ⟨?_, div_nonneg hre hA.le⟩
      have hnsq : ‖u‖ ^ 2 ≤ 1 := by
        rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq]; exact hquad
      nlinarith [norm_nonneg u]
    obtain ⟨z, hz, hdz⟩ :=
      (image_diskToHalfDisk_closedBall ▸ hu_mem : u ∈ diskToHalfDisk '' closedBall 0 1)
    refine ⟨z, hz, Complex.ext ?_ ?_⟩
    · simp only [stdHalfEllipseTriv_def, hdz, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
      exact mul_div_cancel₀ _ hA.ne'
    · simp only [stdHalfEllipseTriv_def, hdz, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
      exact mul_div_cancel₀ _ hB.ne'

/-- For `1 < ρ`, `stdHalfEllipseTriv ρ` is injective on `ℂ` (hence on `closedBall 0 1`). -/
theorem injective_stdHalfEllipseTriv {ρ : ℝ} (hρ : 1 < ρ) :
    Function.Injective (stdHalfEllipseTriv ρ) := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have hA : 0 < ρ + ρ⁻¹ := by positivity
  have hB : 0 < ρ - ρ⁻¹ := sub_pos.mpr ((inv_lt_one_of_one_lt₀ hρ).trans hρ)
  intro z₁ z₂ heq
  have hre : (ρ + ρ⁻¹) * (diskToHalfDisk z₁).re = (ρ + ρ⁻¹) * (diskToHalfDisk z₂).re := by
    simpa [stdHalfEllipseTriv_def] using congrArg Complex.re heq
  have him : (ρ - ρ⁻¹) * (diskToHalfDisk z₁).im = (ρ - ρ⁻¹) * (diskToHalfDisk z₂).im := by
    simpa [stdHalfEllipseTriv_def] using congrArg Complex.im heq
  exact injective_diskToHalfDisk
    (Complex.ext (mul_left_cancel₀ hA.ne' hre) (mul_left_cancel₀ hB.ne' him))

/-- For `1 < ρ`, `stdHalfEllipseTriv ρ` is injective on `closedBall 0 1`. -/
theorem injOn_stdHalfEllipseTriv_closedBall {ρ : ℝ} (hρ : 1 < ρ) :
    InjOn (stdHalfEllipseTriv ρ) (closedBall 0 1) :=
  (injective_stdHalfEllipseTriv hρ).injOn


end Papers.arxiv_2206_10102

end
