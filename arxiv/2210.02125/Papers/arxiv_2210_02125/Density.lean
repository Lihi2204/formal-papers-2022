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

public import Papers.arxiv_2210_02125.PartialFraction
public import Mathlib.Analysis.Calculus.Monotone
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Closed-Form PDF and CDF of the Chordal Product for $M = 1, 2$ (`arXiv:2210.02125v1`)

This module formalizes Corollary 2 and the closed-form $M = 1, 2$ cases of
Section 3 (Corollary 4 ) from `Gilbert.tex` of:
* Javier Álvarez-Vizoso, Carlos Beltrán, Diego Cuevas, Ignacio Santamaría, Vít Tuček, and
  Gunnar Peters, *"Statistical characterization of the chordal product determinant of Grassmannian
  codes"*, `arXiv:2210.02125v1` (2022).

The logarithmic moment inversion engine and general-$M$ partial-fraction characterization live in
`Papers.arxiv_2210_02125.MomentInversion` and `Papers.arxiv_2210_02125.PartialFraction`; the
$M = 3$ case of Corollary 4 is formalized in `Papers.arxiv_2210_02125.DensityRankThree`.

## Main Results

* **Case $M = 1$ ($T \ge 2$, Corollary 4 )**:
  `chordalProductPDF1`, `chordalProductCDF1`,
  `map_chordalProduct_eq_withDensity_chordalProductPDF1`,
  `chordalProductCDF_one_eq`, and `measureReal_chordalProduct_le_eq_chordalProductCDF1`.
* **Case $M = 2$ ($T \ge 4$, Corollary 2  & Corollary 4)**:
  `chordalProductPDF2`, `chordalProductCDF2`,
  `map_chordalProduct_eq_withDensity_chordalProductPDF2`,
  `chordalProductCDF_two_eq`, and `measureReal_chordalProduct_le_eq_chordalProductCDF2`.
-/

@[expose] public section

namespace Papers.arxiv_2210_02125

open MeasureTheory ProbabilityTheory Complex Matrix Real Set Filter Topology
open scoped ENNReal NNReal Real Interval
open TauCeti (finiteGrassmannian)

/-!
### Closed-Form PDF and CDF for $M = 1, 2$
(Corollary 2  & Corollary 4 )
-/

/-! #### Case $M = 1$ ($T \ge 2$, Corollary 4 , `Gilbert.tex:343, 350`) -/

/-- Interior probability density formula $f_1(x; T) = (T - 1) x^{T - 2}$ for rank $M = 1$. -/
def chordalProductPDF1Body (T : ℕ) (x : ℝ) : ℝ :=
  ((T : ℝ) - 1) * x ^ (T - 2)

/-- Probability density function of $\det(I_1 - B^H A A^H B)$ supported on $(0, 1)$ for $M = 1$. -/
noncomputable def chordalProductPDF1 (T : ℕ) (x : ℝ) : ℝ :=
  Set.indicator (Set.Ioo 0 1) (chordalProductPDF1Body T) x

/-- Cumulative distribution function $F_1(x; T) = x^{T - 1}$ for rank $M = 1$. -/
def chordalProductCDF1 (T : ℕ) (x : ℝ) : ℝ :=
  x ^ (T - 1)

theorem chordalProductCDF1_def (T : ℕ) (x : ℝ) :
    chordalProductCDF1 T x = x ^ (T - 1) := rfl

lemma hasDerivAt_chordalProductCDF1 {T : ℕ} (hT : 2 ≤ T) (x : ℝ) :
    HasDerivAt (chordalProductCDF1 T) (chordalProductPDF1Body T x) x := by
  unfold chordalProductCDF1 chordalProductPDF1Body
  have hd := hasDerivAt_pow (T - 1) x
  convert hd using 1
  have h1 : T - 1 - 1 = T - 2 := by omega
  have hcast : ((T - 1 : ℕ) : ℝ) = (T : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ T), Nat.cast_one]
  rw [h1, hcast]

lemma integral_pow_mul_chordalProductPDF1Body {T : ℕ} (hT : 2 ≤ T) (n : ℕ) :
    (∫ x in (0 : ℝ)..1, x ^ n * chordalProductPDF1Body T x) =
      chordalProductMomentFormula 1 T (n : ℝ) := by
  have hpow : (fun x : ℝ ↦ x ^ n * chordalProductPDF1Body T x) =
      (fun x : ℝ ↦ ((T : ℝ) - 1) * (x ^ (n + (T - 2)) * (Real.log x) ^ 0)) := by
    ext x
    unfold chordalProductPDF1Body
    rw [pow_zero, mul_one, ← mul_assoc, mul_comm (x ^ n), mul_assoc, ← pow_add]
  rw [hpow, intervalIntegral.integral_const_mul, integral_pow_mul_log_pow_eq]
  have hcast : ((n + (T - 2) : ℕ) : ℝ) + 1 = (T : ℝ) + (n : ℝ) - 1 := by
    push_cast [Nat.cast_sub hT]
    ring
  rw [hcast]
  have h2M : 2 * 1 ≤ T := by omega
  have hp : 2 * ((1 : ℕ) : ℝ) - (T : ℝ) - 1 < (n : ℝ) := by
    have : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    push_cast
    linarith
  rw [chordalProductMomentFormula_eq_prod_rat h2M hp]
  simp only [Finset.range_one, Finset.prod_singleton, Nat.cast_zero, sub_zero,
    pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul]
  ring

/-- For $T \ge 2$ and any fixed subspace $V_0 \in \mathbb{G}r(1, \mathbb{C}^T)$, the law of
$\mathrm{chordalProduct}(V_0, W)$ under `grassmannianHaarProb` has probability density
`chordalProductPDF1 T`. -/
theorem map_chordalProduct_eq_withDensity_chordalProductPDF1 {T : ℕ} (hT : 2 * 1 ≤ T)
    (V₀ : finiteGrassmannian ℂ 1 T) :
    (grassmannianHaarProb (le_of_two_mul_le hT)).map (chordalProduct V₀) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (chordalProductPDF1 T x)) := by
  have hT2 : 2 ≤ T := by omega
  have hmain := betaProductMeasure_eq_withDensity_and_cdf_eq hT
    (f₀ := chordalProductPDF1Body T) (F := chordalProductCDF1 T)
    (continuous_const.mul (continuous_pow (T - 2)))
    (fun x hx ↦ mul_nonneg (by
      have : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT2
      linarith) (pow_nonneg hx.1.le (T - 2)))
    (integral_pow_mul_chordalProductPDF1Body hT2)
    (continuous_pow (T - 1)).continuousOn
    (by
      unfold chordalProductCDF1
      exact zero_pow (by omega))
    (fun x _ ↦ hasDerivAt_chordalProductCDF1 hT2 x)
  rw [map_chordalProduct_grassmannianHaarProb_eq_betaProductMeasure hT V₀, ← hmain.1]
  rfl

theorem chordalProductCDF_one_eq {T : ℕ} (hT : 2 * 1 ≤ T) {δ : ℝ} (hδ : δ ∈ Set.Icc (0 : ℝ) 1) :
    chordalProductCDF 1 T δ = chordalProductCDF1 T δ := by
  have hT2 : 2 ≤ T := by omega
  exact (betaProductMeasure_eq_withDensity_and_cdf_eq hT
    (f₀ := chordalProductPDF1Body T) (F := chordalProductCDF1 T)
    (continuous_const.mul (continuous_pow (T - 2)))
    (fun x hx ↦ mul_nonneg (by
      have : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT2
      linarith) (pow_nonneg hx.1.le (T - 2)))
    (integral_pow_mul_chordalProductPDF1Body hT2)
    (continuous_pow (T - 1)).continuousOn
    (by unfold chordalProductCDF1; exact zero_pow (by omega))
    (fun x _ ↦ hasDerivAt_chordalProductCDF1 hT2 x)).2 δ hδ

theorem measureReal_chordalProduct_le_eq_chordalProductCDF1 {T : ℕ} (hT : 2 * 1 ≤ T)
    (V₀ : finiteGrassmannian ℂ 1 T) {δ : ℝ} (hδ : δ ∈ Set.Icc (0 : ℝ) 1) :
    (grassmannianHaarProb (le_of_two_mul_le hT)).real
        {W : finiteGrassmannian ℂ 1 T | chordalProduct V₀ W ≤ δ} =
      chordalProductCDF1 T δ := by
  rw [measureReal_chordalProduct_le_eq_chordalProductCDF hT V₀ δ, chordalProductCDF_one_eq hT hδ]

/-! #### Case $M = 2$ ($T \ge 4$, Corollary 2 , `Gilbert.tex:181`, and
Corollary 4 , `Gilbert.tex:344, 351`) -/

/-- Interior probability density formula for rank $M = 2$:
$$f_2(x; T) = \frac{1}{2}(T - 1)(T - 2)^2(T - 3) x^{T - 4} (1 - x^2 + 2 x \log x).$$ -/
noncomputable def chordalProductPDF2Body (T : ℕ) (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ((T : ℝ) - 1) * ((T : ℝ) - 2) ^ 2 * ((T : ℝ) - 3) *
    x ^ (T - 4) * (1 - x ^ 2 + 2 * (x * Real.log x))

/-- Probability density function of $\det(I_2 - B^H A A^H B)$ supported on $(0, 1)$ for $M = 2$. -/
noncomputable def chordalProductPDF2 (T : ℕ) (x : ℝ) : ℝ :=
  Set.indicator (Set.Ioo 0 1) (chordalProductPDF2Body T) x

/-- Cumulative distribution function $F_2(\delta; T)$ of the chordal product determinant for rank
$M = 2$:
$$F_2(\delta, T) = \frac{1}{2}(T - 1)(T - 2)^2(T - 3) \delta^{T - 3}
  \left(\frac{1}{T - 3} - \frac{2\delta}{(T - 2)^2} - \frac{\delta^2}{T - 1} +
    \frac{2\delta\log\delta}{T - 2}\right).$$ -/
noncomputable def chordalProductCDF2 (T : ℕ) (δ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ((T : ℝ) - 1) * ((T : ℝ) - 2) ^ 2 * ((T : ℝ) - 3) *
    δ ^ (T - 3) *
    (1 / ((T : ℝ) - 3) - 2 * δ / ((T : ℝ) - 2) ^ 2 - δ ^ 2 / ((T : ℝ) - 1) +
      2 * (δ * Real.log δ) / ((T : ℝ) - 2))

theorem chordalProductCDF2_def (T : ℕ) (δ : ℝ) :
    chordalProductCDF2 T δ =
      (1 / 2 : ℝ) * ((T : ℝ) - 1) * ((T : ℝ) - 2) ^ 2 * ((T : ℝ) - 3) *
        δ ^ (T - 3) *
        (1 / ((T : ℝ) - 3) - 2 * δ / ((T : ℝ) - 2) ^ 2 - δ ^ 2 / ((T : ℝ) - 1) +
          2 * (δ * Real.log δ) / ((T : ℝ) - 2)) := rfl

/-- Elementary inequality $1 - x^2 + 2 x \log x \ge 0$ for all $x \in (0, 1]$. -/
lemma one_sub_sq_add_two_mul_log_nonneg {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
    0 ≤ 1 - x ^ 2 + 2 * (x * Real.log x) := by
  let g : ℝ → ℝ := fun t ↦ 1 - t ^ 2 + 2 * (t * Real.log t)
  have hg1 : g 1 = 0 := by simp [g]
  have hderiv : ∀ t ∈ Set.Ioo x 1, HasDerivAt g (2 * (Real.log t + 1 - t)) t := by
    intro t ht
    have ht_pos : 0 < t := lt_trans hx.1 ht.1
    have hd1 : HasDerivAt (fun u : ℝ ↦ 1 - u ^ 2) (0 - (2 : ℝ) * t ^ (2 - 1)) t :=
      (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow 2 t)
    have hd2 : HasDerivAt (fun u : ℝ ↦ 2 * (u * Real.log u)) (2 * (Real.log t + 1)) t :=
      (Real.hasDerivAt_mul_log ht_pos.ne').const_mul 2
    convert hd1.add hd2 using 1
    ring
  have hnonpos : ∀ t ∈ Set.Ioo x 1, 2 * (Real.log t + 1 - t) ≤ 0 := by
    intro t ht
    have ht_pos : 0 < t := lt_trans hx.1 ht.1
    have hlog := Real.log_le_sub_one_of_pos ht_pos
    linarith
  have hcont : Continuous g :=
    (continuous_const.sub (continuous_pow 2)).add
      (continuous_const.mul Real.continuous_mul_log)
  rcases eq_or_lt_of_le hx.2 with rfl | hlt
  · simp
  · have hanti : AntitoneOn g (Set.Icc x 1) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc x 1) hcont.continuousOn
        (fun t ht ↦ (hderiv t (by simpa [interior_Icc] using ht)).hasDerivWithinAt)
        (fun t ht ↦ hnonpos t (by simpa [interior_Icc] using ht))
    have hle := hanti ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt.le
    rw [hg1] at hle
    exact hle

lemma chordalProductPDF2Body_nonneg {T : ℕ} (hT : 4 ≤ T) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    0 ≤ chordalProductPDF2Body T x := by
  unfold chordalProductPDF2Body
  have hT_real : (4 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have h1 : 0 ≤ (T : ℝ) - 1 := by linarith
  have h3 : 0 ≤ (T : ℝ) - 3 := by linarith
  have hC : 0 ≤ (1 / 2 : ℝ) * ((T : ℝ) - 1) * ((T : ℝ) - 2) ^ 2 * ((T : ℝ) - 3) := by
    positivity
  exact mul_nonneg (mul_nonneg hC (pow_nonneg hx.1.le (T - 4)))
    (one_sub_sq_add_two_mul_log_nonneg ⟨hx.1, hx.2.le⟩)

lemma hasDerivAt_chordalProductCDF2 {T : ℕ} (hT : 4 ≤ T) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (chordalProductCDF2 T) (chordalProductPDF2Body T x) x := by
  have hT_real : (4 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hpow3 : x ^ (T - 3) = x ^ (T - 4) * x := by
    have : T - 3 = (T - 4) + 1 := by omega
    rw [this, pow_succ]
  have hfun : chordalProductCDF2 T = fun y : ℝ ↦
      (1 / 2 : ℝ) * ((T : ℝ) - 1) * ((T : ℝ) - 2) ^ 2 * ((T : ℝ) - 3) *
        ((1 / ((T : ℝ) - 3)) * y ^ (T - 3) -
          (2 / ((T : ℝ) - 2) ^ 2) * y ^ (T - 2) -
          (1 / ((T : ℝ) - 1)) * y ^ (T - 1) +
          (2 / ((T : ℝ) - 2)) * (y ^ (T - 3) * (y * Real.log y))) := by
    ext y
    unfold chordalProductCDF2
    have hy2 : y ^ (T - 3) * y = y ^ (T - 2) := by
      have : T - 2 = (T - 3) + 1 := by omega
      rw [this, pow_succ]
    have hy1 : y ^ (T - 3) * y ^ 2 = y ^ (T - 1) := by
      have : T - 1 = (T - 3) + 2 := by omega
      rw [this, pow_add]
    calc (1 / 2 : ℝ) * ((T : ℝ) - 1) * ((T : ℝ) - 2) ^ 2 * ((T : ℝ) - 3) *
          y ^ (T - 3) *
          (1 / ((T : ℝ) - 3) - 2 * y / ((T : ℝ) - 2) ^ 2 - y ^ 2 / ((T : ℝ) - 1) +
            2 * (y * Real.log y) / ((T : ℝ) - 2))
        = (1 / 2 : ℝ) * ((T : ℝ) - 1) * ((T : ℝ) - 2) ^ 2 * ((T : ℝ) - 3) *
          ((1 / ((T : ℝ) - 3)) * y ^ (T - 3) -
            (2 / ((T : ℝ) - 2) ^ 2) * (y ^ (T - 3) * y) -
            (1 / ((T : ℝ) - 1)) * (y ^ (T - 3) * y ^ 2) +
            (2 / ((T : ℝ) - 2)) * (y ^ (T - 3) * (y * Real.log y))) := by ring
      _ = _ := by rw [hy2, hy1]
  rw [hfun]
  have hd_p3 : HasDerivAt (fun y : ℝ ↦ y ^ (T - 3)) (((T : ℝ) - 3) * x ^ (T - 4)) x := by
    have hd := hasDerivAt_pow (T - 3) x
    convert hd using 1
    have h1 : T - 3 - 1 = T - 4 := by omega
    have h2 : ((T - 3 : ℕ) : ℝ) = (T : ℝ) - 3 := by
      rw [Nat.cast_sub (by omega : 3 ≤ T), Nat.cast_ofNat]
    rw [h1, h2]
  have hd_p2 : HasDerivAt (fun y : ℝ ↦ y ^ (T - 2)) (((T : ℝ) - 2) * x ^ (T - 3)) x := by
    have hd := hasDerivAt_pow (T - 2) x
    convert hd using 1
    have h1 : T - 2 - 1 = T - 3 := by omega
    have h2 : ((T - 2 : ℕ) : ℝ) = (T : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ T), Nat.cast_ofNat]
    rw [h1, h2]
  have hd_p1 : HasDerivAt (fun y : ℝ ↦ y ^ (T - 1)) (((T : ℝ) - 1) * x ^ (T - 2)) x := by
    have hd := hasDerivAt_pow (T - 1) x
    convert hd using 1
    have h1 : T - 1 - 1 = T - 2 := by omega
    have h2 : ((T - 1 : ℕ) : ℝ) = (T : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ T), Nat.cast_one]
    rw [h1, h2]
  have hd_log : HasDerivAt (fun y : ℝ ↦ y ^ (T - 3) * (y * Real.log y))
      ((((T : ℝ) - 3) * x ^ (T - 4)) * (x * Real.log x) +
        x ^ (T - 3) * (Real.log x + 1)) x :=
    hd_p3.mul (Real.hasDerivAt_mul_log hx.ne')
  have hd_all :=
    (((hd_p3.const_mul (1 / ((T : ℝ) - 3))).sub
      (hd_p2.const_mul (2 / ((T : ℝ) - 2) ^ 2))).sub
      (hd_p1.const_mul (1 / ((T : ℝ) - 1)))).add
      (hd_log.const_mul (2 / ((T : ℝ) - 2)))
      |>.const_mul ((1 / 2 : ℝ) * ((T : ℝ) - 1) * ((T : ℝ) - 2) ^ 2 * ((T : ℝ) - 3))
  convert hd_all using 1
  unfold chordalProductPDF2Body
  have hx2 : x ^ (T - 2) = x ^ (T - 4) * x ^ 2 := by
    have : T - 2 = (T - 4) + 2 := by omega
    rw [this, pow_add]
  have hT1 : (T : ℝ) - 1 ≠ 0 := by linarith
  have hT2 : (T : ℝ) - 2 ≠ 0 := by linarith
  have hT3 : (T : ℝ) - 3 ≠ 0 := by linarith
  rw [hpow3, hx2]
  field_simp
  ring

lemma integral_pow_mul_chordalProductPDF2Body {T : ℕ} (hT : 4 ≤ T) (n : ℕ) :
    (∫ x in (0 : ℝ)..1, x ^ n * chordalProductPDF2Body T x) =
      chordalProductMomentFormula 2 T (n : ℝ) := by
  let C : ℝ := (1 / 2 : ℝ) * ((T : ℝ) - 1) * ((T : ℝ) - 2) ^ 2 * ((T : ℝ) - 3)
  have hfun : (fun x : ℝ ↦ x ^ n * chordalProductPDF2Body T x) =
      fun x : ℝ ↦ C * (x ^ (n + (T - 4)) * (Real.log x) ^ 0 -
        x ^ (n + (T - 2)) * (Real.log x) ^ 0 +
        2 * (x ^ (n + (T - 3)) * (Real.log x) ^ 1)) := by
    ext x
    unfold chordalProductPDF2Body
    have hp1 : x ^ n * x ^ (T - 4) = x ^ (n + (T - 4)) := (pow_add x n (T - 4)).symm
    have hp2 : x ^ (n + (T - 4)) * x ^ 2 = x ^ (n + (T - 2)) := by
      rw [← pow_add]
      congr 1
      omega
    have hp3 : x ^ (n + (T - 4)) * x = x ^ (n + (T - 3)) := by
      rw [← pow_succ]
      congr 1
      omega
    simp only [C, pow_zero, mul_one, pow_one]
    calc x ^ n * ((1 / 2 : ℝ) * ((T : ℝ) - 1) * ((T : ℝ) - 2) ^ 2 * ((T : ℝ) - 3) *
          x ^ (T - 4) * (1 - x ^ 2 + 2 * (x * Real.log x)))
        = (1 / 2 : ℝ) * ((T : ℝ) - 1) * ((T : ℝ) - 2) ^ 2 * ((T : ℝ) - 3) *
            ((x ^ n * x ^ (T - 4)) - (x ^ n * x ^ (T - 4)) * x ^ 2 +
              2 * (((x ^ n * x ^ (T - 4)) * x) * Real.log x)) := by ring
      _ = _ := by rw [hp1, hp2, hp3]
  have hi1 : IntervalIntegrable
      (fun x : ℝ ↦ x ^ (n + (T - 4)) * (Real.log x) ^ 0) volume 0 1 :=
    intervalIntegrable_pow_mul_log_pow (n + (T - 4)) 0
  have hi2 : IntervalIntegrable
      (fun x : ℝ ↦ x ^ (n + (T - 2)) * (Real.log x) ^ 0) volume 0 1 :=
    intervalIntegrable_pow_mul_log_pow (n + (T - 2)) 0
  have hi3 : IntervalIntegrable
      (fun x : ℝ ↦ 2 * (x ^ (n + (T - 3)) * (Real.log x) ^ 1)) volume 0 1 :=
    (intervalIntegrable_pow_mul_log_pow (n + (T - 3)) 1).const_mul 2
  rw [hfun, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hi1.sub hi2) hi3,
    intervalIntegral.integral_sub hi1 hi2,
    intervalIntegral.integral_const_mul,
    integral_pow_mul_log_pow_eq, integral_pow_mul_log_pow_eq, integral_pow_mul_log_pow_eq]
  have hc4 : ((n + (T - 4) : ℕ) : ℝ) + 1 = (T : ℝ) + (n : ℝ) - 3 := by
    push_cast [Nat.cast_sub hT]; ring
  have hc2 : ((n + (T - 2) : ℕ) : ℝ) + 1 = (T : ℝ) + (n : ℝ) - 1 := by
    push_cast [Nat.cast_sub (by omega : 2 ≤ T)]; ring
  have hc3 : ((n + (T - 3) : ℕ) : ℝ) + 1 = (T : ℝ) + (n : ℝ) - 2 := by
    push_cast [Nat.cast_sub (by omega : 3 ≤ T)]; ring
  rw [hc4, hc2, hc3]
  have h2M : 2 * 2 ≤ T := by omega
  have hT_real : (4 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hn_real : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hp : 2 * ((2 : ℕ) : ℝ) - (T : ℝ) - 1 < (n : ℝ) := by
    push_cast
    linarith
  rw [chordalProductMomentFormula_eq_prod_rat h2M hp]
  simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul,
    Nat.cast_zero, Nat.cast_one, sub_zero, pow_zero, Nat.factorial_zero, Nat.factorial_one,
    pow_one, C]
  have hne1 : (T : ℝ) + (n : ℝ) - 1 ≠ 0 := by linarith
  have hne2 : (T : ℝ) + (n : ℝ) - 2 ≠ 0 := by linarith
  have hne3 : (T : ℝ) + (n : ℝ) - 3 ≠ 0 := by linarith
  have hne2' : (T : ℝ) + (n : ℝ) - 1 - 1 ≠ 0 := by linarith
  have hne3' : (T : ℝ) + (n : ℝ) - 1 - 1 - 1 ≠ 0 := by linarith
  field_simp
  ring

/-- For $T \ge 4$ and any fixed subspace $V_0 \in \mathbb{G}r(2, \mathbb{C}^T)$, the law of
$\mathrm{chordalProduct}(V_0, W) = \det(I_2 - B^H A A^H B)$ under $\mu_{\mathrm{Gr}}$ has
probability density `chordalProductPDF2 T`. -/
theorem map_chordalProduct_eq_withDensity_chordalProductPDF2 {T : ℕ} (hT : 2 * 2 ≤ T)
    (V₀ : finiteGrassmannian ℂ 2 T) :
    (grassmannianHaarProb (le_of_two_mul_le hT)).map (chordalProduct V₀) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (chordalProductPDF2 T x)) := by
  have hT4 : 4 ≤ T := by omega
  have hcont_f : Continuous (chordalProductPDF2Body T) := by
    unfold chordalProductPDF2Body
    fun_prop
  have hcont_F : Continuous (chordalProductCDF2 T) := by
    unfold chordalProductCDF2
    fun_prop
  have hmain := betaProductMeasure_eq_withDensity_and_cdf_eq hT
    hcont_f (fun x hx ↦ chordalProductPDF2Body_nonneg hT4 hx)
    (integral_pow_mul_chordalProductPDF2Body hT4)
    hcont_F.continuousOn
    (by
      unfold chordalProductCDF2
      simp [zero_pow (by omega : T - 3 ≠ 0)])
    (fun x hx ↦ hasDerivAt_chordalProductCDF2 hT4 hx.1)
  rw [map_chordalProduct_grassmannianHaarProb_eq_betaProductMeasure hT V₀, ← hmain.1]
  rfl

theorem chordalProductCDF_two_eq {T : ℕ} (hT : 2 * 2 ≤ T) {δ : ℝ} (hδ : δ ∈ Set.Icc (0 : ℝ) 1) :
    chordalProductCDF 2 T δ = chordalProductCDF2 T δ := by
  have hT4 : 4 ≤ T := by omega
  have hcont_f : Continuous (chordalProductPDF2Body T) := by
    unfold chordalProductPDF2Body
    fun_prop
  have hcont_F : Continuous (chordalProductCDF2 T) := by
    unfold chordalProductCDF2
    fun_prop
  exact (betaProductMeasure_eq_withDensity_and_cdf_eq hT
    hcont_f (fun x hx ↦ chordalProductPDF2Body_nonneg hT4 hx)
    (integral_pow_mul_chordalProductPDF2Body hT4)
    hcont_F.continuousOn
    (by
      unfold chordalProductCDF2
      simp [zero_pow (by omega : T - 3 ≠ 0)])
    (fun x hx ↦ hasDerivAt_chordalProductCDF2 hT4 hx.1)).2 δ hδ

/-- For any fixed subspace $V_0 \in \mathbb{G}r(2, \mathbb{C}^T)$ with $T \ge 4$ and
$\delta \in [0, 1]$, the Haar probability that $\det(I_2 - B^H A A^H B) \le \delta$ is exactly
`chordalProductCDF2 T δ`. -/
theorem measureReal_chordalProduct_le_eq_chordalProductCDF2 {T : ℕ} (hT : 2 * 2 ≤ T)
    (V₀ : finiteGrassmannian ℂ 2 T) {δ : ℝ} (hδ : δ ∈ Set.Icc (0 : ℝ) 1) :
    (grassmannianHaarProb (le_of_two_mul_le hT)).real
        {W : finiteGrassmannian ℂ 2 T | chordalProduct V₀ W ≤ δ} =
      chordalProductCDF2 T δ := by
  rw [measureReal_chordalProduct_le_eq_chordalProductCDF hT V₀ δ, chordalProductCDF_two_eq hT hδ]

end Papers.arxiv_2210_02125
