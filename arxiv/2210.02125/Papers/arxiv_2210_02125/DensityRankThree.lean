module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Álvarez-Vizoso, Carlos Beltrán,
   Diego Cuevas, Ignacio Santamarıa, Vit Tucek, Gunnar Peters, "Statistical characterization of
   the chordal product determinant of Grassmannian codes", arXiv:2210.02125 (v1),
   https://arxiv.org/abs/2210.02125. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_02125.Density

/-!
# Closed-Form PDF and CDF of the Chordal Product for Rank Three (`arXiv:2210.02125v1`)

This module formalizes the explicit $M = 3$ case of Corollary 4 (, lines
343–369 of `Gilbert.tex`) from:
* Javier Álvarez-Vizoso, Carlos Beltrán, Diego Cuevas, Ignacio Santamaría, Vít Tuček, and
  Gunnar Peters, *"Statistical characterization of the chordal product determinant of Grassmannian
  codes"*, `arXiv:2210.02125v1` (2022).

## Main Results

* `chordalProductConst3`, `chordalProductPDF3Body`, `chordalProductPDF3`, and `chordalProductCDF3`:
  the explicit probability density function $f_3(x; T)$ and cumulative distribution function
  $F_3(\delta; T)$ for $M = 3$ and $T \ge 6$.
* `map_chordalProduct_eq_withDensity_chordalProductPDF3`: the distribution of
  $\det(I_3 - B^H A A^H B)$ under $\mu_{\mathrm{Gr}}$ on $\mathbb{G}r(3, \mathbb{C}^T)$ has
  density `chordalProductPDF3 T`.
* `chordalProductCDF_three_eq` and `measureReal_chordalProduct_le_eq_chordalProductCDF3`: the CDF
  equals `chordalProductCDF3 T \delta` on $[0, 1]$.
-/

@[expose] public section

namespace Papers.arxiv_2210_02125

open MeasureTheory ProbabilityTheory Complex Matrix Real Set Filter Topology
open scoped ENNReal NNReal Real Interval
open TauCeti (finiteGrassmannian)

/-! #### Case $M = 3$ ($T \ge 6$, Corollary 4 ) -/

/-- Normalization factor $C_3(T) = \frac{1}{288}(T-1)(T-2)^2(T-3)^3(T-4)^2(T-5)$
for rank $M = 3$. -/
noncomputable def chordalProductConst3 (T : ℕ) : ℝ :=
  (1 / 288 : ℝ) * ((T : ℝ) - 1) * ((T : ℝ) - 2) ^ 2 * ((T : ℝ) - 3) ^ 3 *
    ((T : ℝ) - 4) ^ 2 * ((T : ℝ) - 5)

/-- Interior density formula for $M = 3$:
$$f_3(x; T) = C_3(T) x^{T - 6}
  \left(1 + 80 x - 162 x^2 + 80 x^3 + x^4 + 24 x \log x - 24 x^3 \log x -
    36 x^2 \log^2 x\right).$$ -/
noncomputable def chordalProductPDF3Body (T : ℕ) (x : ℝ) : ℝ :=
  chordalProductConst3 T * x ^ (T - 6) *
    (1 + 80 * x - 162 * x ^ 2 + 80 * x ^ 3 + x ^ 4 +
      24 * (x * Real.log x) - 24 * x ^ 2 * (x * Real.log x) -
      36 * (x * Real.log x) ^ 2)

/-- Probability density function of $\det(I_3 - B^H A A^H B)$ supported on $(0, 1)$ for
$M = 3$. -/
noncomputable def chordalProductPDF3 (T : ℕ) (x : ℝ) : ℝ :=
  Set.indicator (Set.Ioo 0 1) (chordalProductPDF3Body T) x

/-- Cumulative distribution function $F_3(\delta; T)$ of the chordal product determinant for
rank $M = 3$. -/
noncomputable def chordalProductCDF3 (T : ℕ) (x : ℝ) : ℝ :=
  chordalProductConst3 T * x ^ (T - 5) *
    (1 / ((T : ℝ) - 5) + 80 * x / ((T : ℝ) - 4) - 24 * x / ((T : ℝ) - 4) ^ 2 -
      162 * x ^ 2 / ((T : ℝ) - 3) - 72 * x ^ 2 / ((T : ℝ) - 3) ^ 3 +
      80 * x ^ 3 / ((T : ℝ) - 2) + 24 * x ^ 3 / ((T : ℝ) - 2) ^ 2 +
      x ^ 4 / ((T : ℝ) - 1) +
      24 * (x * Real.log x) / ((T : ℝ) - 4) +
      72 * x * (x * Real.log x) / ((T : ℝ) - 3) ^ 2 -
      24 * x ^ 2 * (x * Real.log x) / ((T : ℝ) - 2) -
      36 * (x * Real.log x) ^ 2 / ((T : ℝ) - 3))

/-- Elementary nonnegativity of the $M = 3$ logarithmic factor
$1 + 80 x - 162 x^2 + 80 x^3 + x^4 + 24 x \log x - 24 x^3 \log x - 36 x^2 \log^2 x \ge 0$
on $(0, 1]$. -/
lemma chordalProductPDF3_factor_nonneg {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
    0 ≤ 1 + 80 * x - 162 * x ^ 2 + 80 * x ^ 3 + x ^ 4 +
      24 * (x * Real.log x) - 24 * x ^ 2 * (x * Real.log x) -
      36 * (x * Real.log x) ^ 2 := by
  let r : ℝ → ℝ := fun t ↦ (t ^ 3 + 9 * t ^ 2 - 9 * t - 1) / (t ^ 2 + t) - 6 * Real.log t
  let h2 : ℝ → ℝ := fun t ↦ 24 / t - 396 + 360 * t + 12 * t ^ 2 -
    (216 + 144 * t) * Real.log t - 72 * (Real.log t) ^ 2
  let h1 : ℝ → ℝ := fun t ↦ 104 - 324 * t + 216 * t ^ 2 + 4 * t ^ 3 +
    (24 - 72 * t - 72 * t ^ 2) * Real.log t - 72 * t * (Real.log t) ^ 2
  let h0 : ℝ → ℝ := fun t ↦ 1 + 80 * t - 162 * t ^ 2 + 80 * t ^ 3 + t ^ 4 +
    24 * (t * Real.log t) - 24 * t ^ 2 * (t * Real.log t) - 36 * (t * Real.log t) ^ 2
  have hdr : ∀ t > 0, HasDerivAt r ((t - 1) ^ 4 / (t ^ 2 + t) ^ 2) t := by
    intro t ht
    have hden : t ^ 2 + t ≠ 0 := by positivity
    have hd_num : HasDerivAt (fun u : ℝ ↦ u ^ 3 + 9 * u ^ 2 - 9 * u - 1)
        ((3 : ℝ) * t ^ (3 - 1) + 9 * ((2 : ℝ) * t ^ (2 - 1)) - 9 * 1 - 0) t :=
      (((hasDerivAt_pow 3 t).add ((hasDerivAt_pow 2 t).const_mul 9)).sub
        ((hasDerivAt_id t).const_mul 9)).sub (hasDerivAt_const t 1)
    have hd_den : HasDerivAt (fun u : ℝ ↦ u ^ 2 + u) ((2 : ℝ) * t ^ (2 - 1) + 1) t :=
      (hasDerivAt_pow 2 t).add (hasDerivAt_id t)
    have hd_log : HasDerivAt (fun u : ℝ ↦ 6 * Real.log u) (6 * t⁻¹) t :=
      (Real.hasDerivAt_log ht.ne').const_mul 6
    convert (hd_num.div hd_den hden).sub hd_log using 1
    have ht_ne : t ≠ 0 := ht.ne'
    field_simp
    ring
  have hr_nonpos : ∀ t ∈ Set.Ioc (0 : ℝ) 1, r t ≤ 0 := by
    intro t ht
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · simp [r]
    · have hcont_r : ContinuousOn r (Set.Icc t 1) := by
        refine ContinuousOn.sub ?_ (continuousOn_const.mul (Real.continuousOn_log.mono ?_))
        · refine ContinuousOn.div (by fun_prop) (by fun_prop) (fun u hu ↦ by
            have : 0 < u := lt_of_lt_of_le ht.1 hu.1; positivity)
        · exact fun u hu ↦ (lt_of_lt_of_le ht.1 hu.1).ne'
      have hmono : MonotoneOn r (Set.Icc t 1) :=
        monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc t 1) hcont_r
          (fun u hu ↦ by
            have hu' : u ∈ Set.Ioo t 1 := by simpa [interior_Icc] using hu
            exact (hdr u (lt_trans ht.1 hu'.1)).hasDerivWithinAt)
          (fun u _ ↦ by positivity)
      have hle := hmono ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt.le
      have hr1 : r 1 = 0 := by simp [r]
      linarith
  have hdh2 : ∀ t > 0, HasDerivAt h2 (24 * ((t + 1) / t) * r t) t := by
    intro t ht
    have ht_ne : t ≠ 0 := ht.ne'
    have hd1 : HasDerivAt (fun u : ℝ ↦ 24 / u - 396 + 360 * u + 12 * u ^ 2)
        (-24 / t ^ 2 - 0 + 360 * 1 + 12 * ((2 : ℝ) * t ^ (2 - 1))) t := by
      have hinv : HasDerivAt (fun u : ℝ ↦ 24 / u) (-24 / t ^ 2) t := by
        simpa [div_eq_mul_inv, neg_div] using (hasDerivAt_inv ht_ne).const_mul 24
      exact ((hinv.sub (hasDerivAt_const t 396)).add ((hasDerivAt_id t).const_mul 360)).add
        ((hasDerivAt_pow 2 t).const_mul 12)
    have hd2 : HasDerivAt (fun u : ℝ ↦ (216 + 144 * u) * Real.log u)
        ((0 + 144 * 1) * Real.log t + (216 + 144 * t) * t⁻¹) t :=
      ((hasDerivAt_const t 216).add ((hasDerivAt_id t).const_mul 144)).mul
        (Real.hasDerivAt_log ht_ne)
    have hd3 : HasDerivAt (fun u : ℝ ↦ 72 * (Real.log u) ^ 2)
        (72 * ((2 : ℝ) * (Real.log t) ^ (2 - 1) * t⁻¹)) t :=
      ((Real.hasDerivAt_log ht_ne).pow 2).const_mul 72
    convert (hd1.sub hd2).sub hd3 using 1
    simp only [r]
    have hden : t ^ 2 + t ≠ 0 := by positivity
    field_simp; ring
  have hh2_nonneg : ∀ t ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ h2 t := by
    intro t ht
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · simp [h2]; norm_num
    · have hcont_h2 : ContinuousOn h2 (Set.Icc t 1) := by
        have hnot0 : ∀ u ∈ Set.Icc t 1, u ≠ 0 := fun u hu ↦ (lt_of_lt_of_le ht.1 hu.1).ne'
        refine ContinuousOn.sub (ContinuousOn.sub ?_ ?_) ?_
        · refine ContinuousOn.add (ContinuousOn.add
            (ContinuousOn.sub (continuousOn_const.div continuousOn_id hnot0) continuousOn_const)
            (by fun_prop)) (by fun_prop)
        · exact (continuousOn_const.add (continuousOn_const.mul continuousOn_id)).mul
            (Real.continuousOn_log.mono hnot0)
        · exact continuousOn_const.mul ((Real.continuousOn_log.mono hnot0).pow 2)
      have hanti : AntitoneOn h2 (Set.Icc t 1) :=
        antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t 1) hcont_h2
          (fun u hu ↦ by
            have hu' : u ∈ Set.Ioo t 1 := by simpa [interior_Icc] using hu
            exact (hdh2 u (lt_trans ht.1 hu'.1)).hasDerivWithinAt)
          (fun u hu ↦ by
            have hu' : u ∈ Set.Ioo t 1 := by simpa [interior_Icc] using hu
            have hu_pos : 0 < u := lt_trans ht.1 hu'.1
            have hc : 0 ≤ 24 * ((u + 1) / u) := by positivity
            exact mul_nonpos_of_nonneg_of_nonpos hc (hr_nonpos u ⟨hu_pos, hu'.2.le⟩))
      have hle := hanti ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt.le
      have hh2_1 : h2 1 = 0 := by simp [h2]; norm_num
      linarith
  have hdh1 : ∀ t > 0, HasDerivAt h1 (h2 t) t := by
    intro t ht
    have ht_ne : t ≠ 0 := ht.ne'
    have hd1 : HasDerivAt (fun u : ℝ ↦ 104 - 324 * u + 216 * u ^ 2 + 4 * u ^ 3)
        (0 - 324 * 1 + 216 * ((2 : ℝ) * t ^ (2 - 1)) + 4 * ((3 : ℝ) * t ^ (3 - 1))) t :=
      (((hasDerivAt_const t 104).sub ((hasDerivAt_id t).const_mul 324)).add
        ((hasDerivAt_pow 2 t).const_mul 216)).add ((hasDerivAt_pow 3 t).const_mul 4)
    have hd2 : HasDerivAt (fun u : ℝ ↦ (24 - 72 * u - 72 * u ^ 2) * Real.log u)
        ((0 - 72 * 1 - 72 * ((2 : ℝ) * t ^ (2 - 1))) * Real.log t +
          (24 - 72 * t - 72 * t ^ 2) * t⁻¹) t :=
      (((hasDerivAt_const t 24).sub ((hasDerivAt_id t).const_mul 72)).sub
        ((hasDerivAt_pow 2 t).const_mul 72)).mul (Real.hasDerivAt_log ht_ne)
    have hd3 : HasDerivAt (fun u : ℝ ↦ 72 * u * (Real.log u) ^ 2)
        ((72 * 1) * (Real.log t) ^ 2 +
          (72 * t) * ((2 : ℝ) * (Real.log t) ^ (2 - 1) * t⁻¹)) t :=
      ((hasDerivAt_id t).const_mul 72).mul ((Real.hasDerivAt_log ht_ne).pow 2)
    convert (hd1.add hd2).sub hd3 using 1
    simp only [h2]; field_simp; ring
  have hh1_nonpos : ∀ t ∈ Set.Ioc (0 : ℝ) 1, h1 t ≤ 0 := by
    intro t ht
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · simp [h1]; norm_num
    · have hcont_h1 : ContinuousOn h1 (Set.Icc t 1) := by
        have hnot0 : ∀ u ∈ Set.Icc t 1, u ≠ 0 := fun u hu ↦ (lt_of_lt_of_le ht.1 hu.1).ne'
        refine ContinuousOn.sub (ContinuousOn.add (by fun_prop) ?_) ?_
        · exact ((continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).sub
            (continuousOn_const.mul (continuousOn_pow 2))).mul (Real.continuousOn_log.mono hnot0)
        · exact (continuousOn_const.mul continuousOn_id).mul
            ((Real.continuousOn_log.mono hnot0).pow 2)
      have hmono : MonotoneOn h1 (Set.Icc t 1) :=
        monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc t 1) hcont_h1
          (fun u hu ↦ by
            have hu' : u ∈ Set.Ioo t 1 := by simpa [interior_Icc] using hu
            exact (hdh1 u (lt_trans ht.1 hu'.1)).hasDerivWithinAt)
          (fun u hu ↦ by
            have hu' : u ∈ Set.Ioo t 1 := by simpa [interior_Icc] using hu
            exact hh2_nonneg u ⟨lt_trans ht.1 hu'.1, hu'.2.le⟩)
      have hle := hmono ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt.le
      have hh1_1 : h1 1 = 0 := by simp [h1]; norm_num
      linarith
  have hdh0 : ∀ t > 0, HasDerivAt h0 (h1 t) t := by
    intro t ht
    have ht_ne : t ≠ 0 := ht.ne'
    have hd_poly : HasDerivAt (fun u : ℝ ↦ 1 + 80 * u - 162 * u ^ 2 + 80 * u ^ 3 + u ^ 4)
        (0 + 80 * 1 - 162 * ((2 : ℝ) * t ^ (2 - 1)) +
          80 * ((3 : ℝ) * t ^ (3 - 1)) + (4 : ℝ) * t ^ (4 - 1)) t :=
      ((((hasDerivAt_const t 1).add ((hasDerivAt_id t).const_mul 80)).sub
        ((hasDerivAt_pow 2 t).const_mul 162)).add
        ((hasDerivAt_pow 3 t).const_mul 80)).add (hasDerivAt_pow 4 t)
    have hd_l1 : HasDerivAt (fun u : ℝ ↦ 24 * (u * Real.log u))
        (24 * (Real.log t + 1)) t :=
      (Real.hasDerivAt_mul_log ht_ne).const_mul 24
    have hd_l2 : HasDerivAt (fun u : ℝ ↦ 24 * u ^ 2 * (u * Real.log u))
        ((24 * ((2 : ℝ) * t ^ (2 - 1))) * (t * Real.log t) +
          (24 * t ^ 2) * (Real.log t + 1)) t :=
      ((hasDerivAt_pow 2 t).const_mul 24).mul (Real.hasDerivAt_mul_log ht_ne)
    have hd_l3 : HasDerivAt (fun u : ℝ ↦ 36 * (u * Real.log u) ^ 2)
        (36 * ((2 : ℝ) * (t * Real.log t) ^ (2 - 1) * (Real.log t + 1))) t :=
      ((Real.hasDerivAt_mul_log ht_ne).pow 2).const_mul 36
    convert ((hd_poly.add hd_l1).sub hd_l2).sub hd_l3 using 1
    simp only [h1]; ring
  rcases eq_or_lt_of_le hx.2 with rfl | hlt
  · simp; norm_num
  · have hcont_h0 : Continuous h0 := by fun_prop
    have hanti : AntitoneOn h0 (Set.Icc x 1) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc x 1) hcont_h0.continuousOn
        (fun u hu ↦ by
          have hu' : u ∈ Set.Ioo x 1 := by simpa [interior_Icc] using hu
          exact (hdh0 u (lt_trans hx.1 hu'.1)).hasDerivWithinAt)
        (fun u hu ↦ by
          have hu' : u ∈ Set.Ioo x 1 := by simpa [interior_Icc] using hu
          exact hh1_nonpos u ⟨lt_trans hx.1 hu'.1, hu'.2.le⟩)
    have hle := hanti ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt.le
    have hh0_1 : h0 1 = 0 := by simp [h0]; norm_num
    linarith

lemma chordalProductPDF3Body_nonneg {T : ℕ} (hT : 6 ≤ T) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    0 ≤ chordalProductPDF3Body T x := by
  unfold chordalProductPDF3Body chordalProductConst3
  have hT_real : (6 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have h1 : 0 ≤ (T : ℝ) - 1 := by linarith
  have h3 : 0 ≤ (T : ℝ) - 3 := by linarith
  have h5 : 0 ≤ (T : ℝ) - 5 := by linarith
  have hC : 0 ≤ (1 / 288 : ℝ) * ((T : ℝ) - 1) * ((T : ℝ) - 2) ^ 2 * ((T : ℝ) - 3) ^ 3 *
      ((T : ℝ) - 4) ^ 2 * ((T : ℝ) - 5) := by positivity
  exact mul_nonneg (mul_nonneg hC (pow_nonneg hx.1.le (T - 6)))
    (chordalProductPDF3_factor_nonneg ⟨hx.1, hx.2.le⟩)

lemma hasDerivAt_chordalProductCDF3 {T : ℕ} (hT : 6 ≤ T) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (chordalProductCDF3 T) (chordalProductPDF3Body T x) x := by
  have hT_real : (6 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hfun : chordalProductCDF3 T = fun y : ℝ ↦
      chordalProductConst3 T *
        ((1 / ((T : ℝ) - 5)) * y ^ (T - 5) +
          (80 / ((T : ℝ) - 4) - 24 / ((T : ℝ) - 4) ^ 2) * y ^ (T - 4) -
          (162 / ((T : ℝ) - 3) + 72 / ((T : ℝ) - 3) ^ 3) * y ^ (T - 3) +
          (80 / ((T : ℝ) - 2) + 24 / ((T : ℝ) - 2) ^ 2) * y ^ (T - 2) +
          (1 / ((T : ℝ) - 1)) * y ^ (T - 1) +
          (24 / ((T : ℝ) - 4)) * (y ^ (T - 5) * (y * Real.log y)) +
          (72 / ((T : ℝ) - 3) ^ 2) * (y ^ (T - 4) * (y * Real.log y)) -
          (24 / ((T : ℝ) - 2)) * (y ^ (T - 3) * (y * Real.log y)) -
          (36 / ((T : ℝ) - 3)) * (y ^ (T - 5) * (y * Real.log y) ^ 2)) := by
    ext y
    unfold chordalProductCDF3
    have hy4 : y ^ (T - 5) * y = y ^ (T - 4) := by
      have : T - 4 = (T - 5) + 1 := by omega
      rw [this, pow_succ]
    have hy3 : y ^ (T - 5) * y ^ 2 = y ^ (T - 3) := by
      have : T - 3 = (T - 5) + 2 := by omega
      rw [this, pow_add]
    have hy2 : y ^ (T - 5) * y ^ 3 = y ^ (T - 2) := by
      have : T - 2 = (T - 5) + 3 := by omega
      rw [this, pow_add]
    have hy1 : y ^ (T - 5) * y ^ 4 = y ^ (T - 1) := by
      have : T - 1 = (T - 5) + 4 := by omega
      rw [this, pow_add]
    rw [← hy4, ← hy3, ← hy2, ← hy1]; ring
  rw [hfun]
  have hd_p5 : HasDerivAt (fun y : ℝ ↦ y ^ (T - 5)) (((T : ℝ) - 5) * x ^ (T - 6)) x := by
    convert hasDerivAt_pow (T - 5) x using 1
    have h1 : T - 5 - 1 = T - 6 := by omega
    have h2 : ((T - 5 : ℕ) : ℝ) = (T : ℝ) - 5 := by
      rw [Nat.cast_sub (by omega : 5 ≤ T), Nat.cast_ofNat]
    rw [h1, h2]
  have hd_p4 : HasDerivAt (fun y : ℝ ↦ y ^ (T - 4)) (((T : ℝ) - 4) * x ^ (T - 5)) x := by
    convert hasDerivAt_pow (T - 4) x using 1
    have h1 : T - 4 - 1 = T - 5 := by omega
    have h2 : ((T - 4 : ℕ) : ℝ) = (T : ℝ) - 4 := by
      rw [Nat.cast_sub (by omega : 4 ≤ T), Nat.cast_ofNat]
    rw [h1, h2]
  have hd_p3 : HasDerivAt (fun y : ℝ ↦ y ^ (T - 3)) (((T : ℝ) - 3) * x ^ (T - 4)) x := by
    convert hasDerivAt_pow (T - 3) x using 1
    have h1 : T - 3 - 1 = T - 4 := by omega
    have h2 : ((T - 3 : ℕ) : ℝ) = (T : ℝ) - 3 := by
      rw [Nat.cast_sub (by omega : 3 ≤ T), Nat.cast_ofNat]
    rw [h1, h2]
  have hd_p2 : HasDerivAt (fun y : ℝ ↦ y ^ (T - 2)) (((T : ℝ) - 2) * x ^ (T - 3)) x := by
    convert hasDerivAt_pow (T - 2) x using 1
    have h1 : T - 2 - 1 = T - 3 := by omega
    have h2 : ((T - 2 : ℕ) : ℝ) = (T : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ T), Nat.cast_ofNat]
    rw [h1, h2]
  have hd_p1 : HasDerivAt (fun y : ℝ ↦ y ^ (T - 1)) (((T : ℝ) - 1) * x ^ (T - 2)) x := by
    convert hasDerivAt_pow (T - 1) x using 1
    have h1 : T - 1 - 1 = T - 2 := by omega
    have h2 : ((T - 1 : ℕ) : ℝ) = (T : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ T), Nat.cast_one]
    rw [h1, h2]
  have hd_ml : HasDerivAt (fun y : ℝ ↦ y * Real.log y) (Real.log x + 1) x :=
    Real.hasDerivAt_mul_log hx.ne'
  have hd_ml2 : HasDerivAt (fun y : ℝ ↦ (y * Real.log y) ^ 2)
      ((2 : ℝ) * (x * Real.log x) ^ (2 - 1) * (Real.log x + 1)) x :=
    hd_ml.pow 2
  have hd_all :=
    ((((((((hd_p5.const_mul (1 / ((T : ℝ) - 5))).add
      (hd_p4.const_mul (80 / ((T : ℝ) - 4) - 24 / ((T : ℝ) - 4) ^ 2))).sub
      (hd_p3.const_mul (162 / ((T : ℝ) - 3) + 72 / ((T : ℝ) - 3) ^ 3))).add
      (hd_p2.const_mul (80 / ((T : ℝ) - 2) + 24 / ((T : ℝ) - 2) ^ 2))).add
      (hd_p1.const_mul (1 / ((T : ℝ) - 1)))).add
      ((hd_p5.mul hd_ml).const_mul (24 / ((T : ℝ) - 4)))).add
      ((hd_p4.mul hd_ml).const_mul (72 / ((T : ℝ) - 3) ^ 2))).sub
      ((hd_p3.mul hd_ml).const_mul (24 / ((T : ℝ) - 2)))).sub
      ((hd_p5.mul hd_ml2).const_mul (36 / ((T : ℝ) - 3)))
      |>.const_mul (chordalProductConst3 T)
  convert hd_all using 1
  unfold chordalProductPDF3Body
  have hx5 : x ^ (T - 5) = x ^ (T - 6) * x := by
    have : T - 5 = (T - 6) + 1 := by omega
    rw [this, pow_succ]
  have hx4 : x ^ (T - 4) = x ^ (T - 6) * x ^ 2 := by
    have : T - 4 = (T - 6) + 2 := by omega
    rw [this, pow_add]
  have hx3 : x ^ (T - 3) = x ^ (T - 6) * x ^ 3 := by
    have : T - 3 = (T - 6) + 3 := by omega
    rw [this, pow_add]
  have hx2 : x ^ (T - 2) = x ^ (T - 6) * x ^ 4 := by
    have : T - 2 = (T - 6) + 4 := by omega
    rw [this, pow_add]
  have hT1 : (T : ℝ) - 1 ≠ 0 := by linarith
  have hT2 : (T : ℝ) - 2 ≠ 0 := by linarith
  have hT3 : (T : ℝ) - 3 ≠ 0 := by linarith
  have hT4 : (T : ℝ) - 4 ≠ 0 := by linarith
  have hT5 : (T : ℝ) - 5 ≠ 0 := by linarith
  rw [hx5, hx4, hx3, hx2]
  field_simp
  ring

lemma integral_pow_mul_chordalProductPDF3Body {T : ℕ} (hT : 6 ≤ T) (n : ℕ) :
    (∫ x in (0 : ℝ)..1, x ^ n * chordalProductPDF3Body T x) =
      chordalProductMomentFormula 3 T (n : ℝ) := by
  have hTn : 6 ≤ T + n := by omega
  have hTn_real : (6 : ℝ) ≤ ((T + n : ℕ) : ℝ) := by exact_mod_cast hTn
  have hC_ne : chordalProductConst3 (T + n) ≠ 0 := by
    unfold chordalProductConst3
    have h1 : 0 < ((T + n : ℕ) : ℝ) - 1 := by linarith
    have h2 : 0 < ((T + n : ℕ) : ℝ) - 2 := by linarith
    have h3 : 0 < ((T + n : ℕ) : ℝ) - 3 := by linarith
    have h4 : 0 < ((T + n : ℕ) : ℝ) - 4 := by linarith
    have h5 : 0 < ((T + n : ℕ) : ℝ) - 5 := by linarith
    positivity
  have hf_eq : (fun x : ℝ ↦ x ^ n * chordalProductPDF3Body T x) =
      fun x : ℝ ↦ (chordalProductConst3 T / chordalProductConst3 (T + n)) *
        chordalProductPDF3Body (T + n) x := by
    ext x
    unfold chordalProductPDF3Body
    have hpow : x ^ n * x ^ (T - 6) = x ^ (T + n - 6) := by
      rw [← pow_add]
      congr 1
      omega
    calc x ^ n * (chordalProductConst3 T * x ^ (T - 6) *
          (1 + 80 * x - 162 * x ^ 2 + 80 * x ^ 3 + x ^ 4 +
            24 * (x * Real.log x) - 24 * x ^ 2 * (x * Real.log x) -
            36 * (x * Real.log x) ^ 2))
        = chordalProductConst3 T * (x ^ n * x ^ (T - 6)) *
          (1 + 80 * x - 162 * x ^ 2 + 80 * x ^ 3 + x ^ 4 +
            24 * (x * Real.log x) - 24 * x ^ 2 * (x * Real.log x) -
            36 * (x * Real.log x) ^ 2) := by ring
      _ = _ := by
        rw [hpow]
        field_simp
  have hcont_CDF : ∀ S : ℕ, Continuous (chordalProductCDF3 S) := by
    intro S
    unfold chordalProductCDF3
    fun_prop
  have hcont_PDF : ∀ S : ℕ, Continuous (chordalProductPDF3Body S) := by
    intro S
    unfold chordalProductPDF3Body
    fun_prop
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f := fun x ↦ (chordalProductConst3 T / chordalProductConst3 (T + n)) *
      chordalProductCDF3 (T + n) x)
    (f' := fun x ↦ (chordalProductConst3 T / chordalProductConst3 (T + n)) *
      chordalProductPDF3Body (T + n) x)
    zero_le_one
    (continuous_const.mul (hcont_CDF (T + n))).continuousOn
    (fun x hx ↦ (hasDerivAt_chordalProductCDF3 hTn hx.1).const_mul _)
    ((continuous_const.mul (hcont_PDF (T + n))).intervalIntegrable 0 1)
  rw [hf_eq, hFTC]
  have hCDF0 : chordalProductCDF3 (T + n) 0 = 0 := by
    unfold chordalProductCDF3
    simp [zero_pow (by omega : T + n - 5 ≠ 0)]
  have hCDF1 : chordalProductCDF3 (T + n) 1 = 1 := by
    unfold chordalProductCDF3 chordalProductConst3
    simp only [one_pow, mul_one, Real.log_one, mul_zero, zero_div, add_zero, sub_zero,
      zero_pow (by decide : 2 ≠ 0)]
    have h1 : ((T + n : ℕ) : ℝ) - 1 ≠ 0 := by linarith
    have h2 : ((T + n : ℕ) : ℝ) - 2 ≠ 0 := by linarith
    have h3 : ((T + n : ℕ) : ℝ) - 3 ≠ 0 := by linarith
    have h4 : ((T + n : ℕ) : ℝ) - 4 ≠ 0 := by linarith
    have h5 : ((T + n : ℕ) : ℝ) - 5 ≠ 0 := by linarith
    field_simp
    ring
  rw [hCDF1, hCDF0, mul_one, mul_zero, sub_zero]
  have h2M : 2 * 3 ≤ T := by omega
  have hT_real : (6 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hn_real : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hp : 2 * ((3 : ℕ) : ℝ) - (T : ℝ) - 1 < (n : ℝ) := by
    push_cast
    linarith
  rw [chordalProductMomentFormula_eq_prod_rat h2M hp]
  unfold chordalProductConst3
  simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, sub_zero, Nat.cast_add]
  have hs1 : (T : ℝ) + (n : ℝ) - 1 - 1 = (T : ℝ) + (n : ℝ) - 2 := by ring
  have hs2 : (T : ℝ) + (n : ℝ) - 1 - 2 = (T : ℝ) + (n : ℝ) - 3 := by ring
  have hs3 : (T : ℝ) + (n : ℝ) - 2 - 1 = (T : ℝ) + (n : ℝ) - 3 := by ring
  have hs4 : (T : ℝ) + (n : ℝ) - 1 - 1 - 1 = (T : ℝ) + (n : ℝ) - 3 := by ring
  have hs5 : (T : ℝ) + (n : ℝ) - 1 - 1 - 2 = (T : ℝ) + (n : ℝ) - 4 := by ring
  have hs6 : (T : ℝ) + (n : ℝ) - 2 - 1 - 1 = (T : ℝ) + (n : ℝ) - 4 := by ring
  have hs7 : (T : ℝ) + (n : ℝ) - 2 - 1 - 2 = (T : ℝ) + (n : ℝ) - 5 := by ring
  rw [hs4, hs5, hs6, hs7, hs1, hs2, hs3]
  have hne1 : (T : ℝ) + (n : ℝ) - 1 ≠ 0 := by linarith
  have hne2 : (T : ℝ) + (n : ℝ) - 2 ≠ 0 := by linarith
  have hne3 : (T : ℝ) + (n : ℝ) - 3 ≠ 0 := by linarith
  have hne4 : (T : ℝ) + (n : ℝ) - 4 ≠ 0 := by linarith
  have hne5 : (T : ℝ) + (n : ℝ) - 5 ≠ 0 := by linarith
  field_simp
  ring

/-- For $T \ge 6$ and any fixed subspace $V_0 \in \mathbb{G}r(3, \mathbb{C}^T)$, the law of
$\mathrm{chordalProduct}(V_0, W) = \det(I_3 - B^H A A^H B)$ under $\mu_{\mathrm{Gr}}$ has
probability density `chordalProductPDF3 T`. -/
theorem map_chordalProduct_eq_withDensity_chordalProductPDF3 {T : ℕ} (hT : 2 * 3 ≤ T)
    (V₀ : finiteGrassmannian ℂ 3 T) :
    (grassmannianHaarProb (le_of_two_mul_le hT)).map (chordalProduct V₀) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (chordalProductPDF3 T x)) := by
  have hT6 : 6 ≤ T := by omega
  have hcont_f : Continuous (chordalProductPDF3Body T) := by
    unfold chordalProductPDF3Body
    fun_prop
  have hcont_F : Continuous (chordalProductCDF3 T) := by
    unfold chordalProductCDF3
    fun_prop
  have hmain := betaProductMeasure_eq_withDensity_and_cdf_eq hT
    hcont_f (fun x hx ↦ chordalProductPDF3Body_nonneg hT6 hx)
    (integral_pow_mul_chordalProductPDF3Body hT6)
    hcont_F.continuousOn
    (by
      unfold chordalProductCDF3
      simp [zero_pow (by omega : T - 5 ≠ 0)])
    (fun x hx ↦ hasDerivAt_chordalProductCDF3 hT6 hx.1)
  rw [map_chordalProduct_grassmannianHaarProb_eq_betaProductMeasure hT V₀, ← hmain.1]
  rfl

theorem chordalProductCDF_three_eq {T : ℕ} (hT : 2 * 3 ≤ T) {δ : ℝ} (hδ : δ ∈ Set.Icc (0 : ℝ) 1) :
    chordalProductCDF 3 T δ = chordalProductCDF3 T δ := by
  have hT6 : 6 ≤ T := by omega
  have hcont_f : Continuous (chordalProductPDF3Body T) := by
    unfold chordalProductPDF3Body
    fun_prop
  have hcont_F : Continuous (chordalProductCDF3 T) := by
    unfold chordalProductCDF3
    fun_prop
  exact (betaProductMeasure_eq_withDensity_and_cdf_eq hT
    hcont_f (fun x hx ↦ chordalProductPDF3Body_nonneg hT6 hx)
    (integral_pow_mul_chordalProductPDF3Body hT6)
    hcont_F.continuousOn
    (by
      unfold chordalProductCDF3
      simp [zero_pow (by omega : T - 5 ≠ 0)])
    (fun x hx ↦ hasDerivAt_chordalProductCDF3 hT6 hx.1)).2 δ hδ

theorem measureReal_chordalProduct_le_eq_chordalProductCDF3 {T : ℕ} (hT : 2 * 3 ≤ T)
    (V₀ : finiteGrassmannian ℂ 3 T) {δ : ℝ} (hδ : δ ∈ Set.Icc (0 : ℝ) 1) :
    (grassmannianHaarProb (le_of_two_mul_le hT)).real
        {W : finiteGrassmannian ℂ 3 T | chordalProduct V₀ W ≤ δ} =
      chordalProductCDF3 T δ := by
  rw [measureReal_chordalProduct_le_eq_chordalProductCDF hT V₀ δ, chordalProductCDF_three_eq hT hδ]

end Papers.arxiv_2210_02125
