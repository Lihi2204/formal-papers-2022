module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Pittel, "Perfect partitions of a
   random set of integers", arXiv:2210.00656, https://arxiv.org/abs/2210.00656, DOI:
   https://doi.org/10.1017/jpr.2026.10086. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_00656.IntegralFormulas

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Characteristic Function Bounds and Kernel Localization Estimates

Proves under standard Lean axioms the `2π`-periodic coordinate reduction, outer Jordan/sine bounds,
inner quadratic modulus-squared decay, strict off-lattice contractivity, and Cauchy–Schwarz /
exponential localization bounds for `uniformIccCharFun M` and `𝔼[perfectCharKernel ν x X]`
(`arXiv:2210.00656`).

## Main declarations
* `nearestEvenPiMultiple`, `reducedCoord`, `abs_partDiffCoord_le_of_mem_fourierCube`,
  `abs_nearestEvenPiMultiple_partDiffCoord_le`, `uniformIccCharFun_reducedCoord`,
  `norm_integral_perfectCharKernel_le_sum_reducedCoord`, `sum_reducedCoord_partDiffCoord`.
* `charFunCutoff`, `sin_charFunCutoff_div`, `abs_sin_half_le_iff_abs_le_charFunCutoff`,
  `abs_charFunCutoff_sub_two_mul_le`, `tendsto_charFunCutoff`, `norm_uniformIccCharFun_le_min`.
* `norm_uniformIccCharFun_lt_one`, `charFunDecayConst`, `norm_uniformIccCharFun_sq_le_of_ge`,
  `exists_nat_norm_uniformIccCharFun_sq_le`.
* `nearZeroCoordFinset`, `norm_integral_perfectCharKernel_le_split`,
  `sq_norm_integral_perfectCharKernel_le_split`,
  `sq_norm_integral_perfectCharKernel_le_card_mul_exp`,
  `exists_nat_sq_norm_integral_perfectCharKernel_le`.

## Source correspondence
`main.tex` (`arXiv:2210.00656`), Section 3 Part (II), lines 450–562
(`\eqref{new3.2}`, `\eqref{new3.3}`, `\eqref{3.35}`, `\eqref{new3.4}`, `\eqref{new3.5}`,
Lemma `\ref{lem2.5}` / `\eqref{star2}` and following note).

## Formalization Notes
None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2210_00656

/-! ### Nearest even multiple of `π` and reduced coordinate `z(y)` -/

/-- The even integer `k(y) = 2 ⌊(y + π) / (2π)⌋` minimizing `|y - k π|` over all even integers. -/
noncomputable def nearestEvenPiMultiple (y : ℝ) : ℤ := 2 * ⌊(y + Real.pi) / (2 * Real.pi)⌋

/-- Unfolding lemma for `nearestEvenPiMultiple`. -/
lemma nearestEvenPiMultiple_def (y : ℝ) :
    nearestEvenPiMultiple y = 2 * ⌊(y + Real.pi) / (2 * Real.pi)⌋ := rfl

/-- `nearestEvenPiMultiple y` is an even integer for every `y : ℝ`. -/
theorem even_nearestEvenPiMultiple (y : ℝ) : Even (nearestEvenPiMultiple y) :=
  ⟨⌊(y + Real.pi) / (2 * Real.pi)⌋, by rw [nearestEvenPiMultiple_def]; ring⟩

/-- `nearestEvenPiMultiple` is Borel measurable from `ℝ` to `ℤ`. -/
theorem measurable_nearestEvenPiMultiple : Measurable nearestEvenPiMultiple :=
  Monotone.measurable fun _ _ hy ↦ mul_le_mul_of_nonneg_left
    (Int.floor_mono (div_le_div_of_nonneg_right (by linarith) (by positivity))) (by decide)

/-- The `2π`-reduced coordinate `z(y) = y - k(y) π ∈ [-π, π)`. -/
noncomputable def reducedCoord (y : ℝ) : ℝ := y - (nearestEvenPiMultiple y : ℝ) * Real.pi

/-- Unfolding lemma for `reducedCoord`. -/
lemma reducedCoord_def (y : ℝ) : reducedCoord y = y - (nearestEvenPiMultiple y : ℝ) * Real.pi := rfl

/-- `reducedCoord` is Borel measurable on `ℝ`. -/
theorem measurable_reducedCoord : Measurable reducedCoord :=
  measurable_id.sub (((Measurable.of_discrete (f := (Int.cast : ℤ → ℝ))).comp
    measurable_nearestEvenPiMultiple).mul measurable_const)

/-- The reduced coordinate `reducedCoord y` is bounded below by `-π`. -/
theorem neg_pi_le_reducedCoord (y : ℝ) : -Real.pi ≤ reducedCoord y := by
  have hle := (le_div_iff₀ (by positivity : 0 < 2 * Real.pi)).mp
    (Int.floor_le ((y + Real.pi) / (2 * Real.pi)))
  rw [reducedCoord_def, nearestEvenPiMultiple_def, Int.cast_mul, Int.cast_ofNat]; linarith

/-- The reduced coordinate `reducedCoord y` is strictly less than `π`. -/
theorem reducedCoord_lt_pi (y : ℝ) : reducedCoord y < Real.pi := by
  have hlt := (div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)).mp
    (Int.lt_floor_add_one ((y + Real.pi) / (2 * Real.pi)))
  rw [reducedCoord_def, nearestEvenPiMultiple_def, Int.cast_mul, Int.cast_ofNat]; linarith

/-- The reduced coordinate satisfies `|reducedCoord y| ≤ π` for all `y : ℝ`. -/
theorem abs_reducedCoord_le_pi (y : ℝ) : |reducedCoord y| ≤ Real.pi :=
  abs_le.mpr ⟨neg_pi_le_reducedCoord y, (reducedCoord_lt_pi y).le⟩

private lemma pi_le_abs_sub_of_ne_nearestEvenPiMultiple {y : ℝ} {k : ℤ} (hk : Even k)
    (hne : k ≠ nearestEvenPiMultiple y) : Real.pi ≤ |y - (k : ℝ) * Real.pi| := by
  obtain ⟨m, rfl⟩ := hk; set n := ⌊(y + Real.pi) / (2 * Real.pi)⌋
  have hmn : n ≠ m := fun h ↦ hne (by rw [nearestEvenPiMultiple_def, ← h]; ring)
  have habs : (2 : ℝ) ≤ |(nearestEvenPiMultiple y - (m + m) : ℝ)| := by
    exact_mod_cast (show (2 : ℤ) ≤ |2 * n - (m + m)| by
      rcases lt_trichotomy n m with h | rfl | h
      · rw [abs_of_neg (by omega)]; omega
      · exact absurd rfl hmn
      · rw [abs_of_pos (by omega)]; omega)
  have h2pi : 2 * Real.pi ≤ |(y - ((m + m : ℤ) : ℝ) * Real.pi) - reducedCoord y| := by
    rw [show (y - ((m + m : ℤ) : ℝ) * Real.pi) - reducedCoord y =
        (nearestEvenPiMultiple y - (m + m) : ℝ) * Real.pi by rw [reducedCoord_def]; push_cast; ring,
      abs_mul, abs_of_pos Real.pi_pos]
    exact mul_le_mul_of_nonneg_right habs Real.pi_pos.le
  linarith [abs_sub (y - ((m + m : ℤ) : ℝ) * Real.pi) (reducedCoord y), abs_reducedCoord_le_pi y]

/-- `nearestEvenPiMultiple y` minimizes `|y - k π|` over all even integers `k`. -/
theorem abs_reducedCoord_le_abs_sub_even_pi {y : ℝ} {k : ℤ} (hk : Even k) :
    |reducedCoord y| ≤ |y - (k : ℝ) * Real.pi| := by
  by_cases hkn : k = nearestEvenPiMultiple y
  · rw [hkn, ← reducedCoord_def]
  · exact (abs_reducedCoord_le_pi y).trans (pi_le_abs_sub_of_ne_nearestEvenPiMultiple hk hkn)

/-- Any even integer `k` with `|y - k π| < π` equals `nearestEvenPiMultiple y`. -/
theorem eq_nearestEvenPiMultiple_of_abs_lt_pi {y : ℝ} {k : ℤ} (hk : Even k)
    (h : |y - (k : ℝ) * Real.pi| < Real.pi) : k = nearestEvenPiMultiple y := by
  by_contra hne; exact (not_le_of_gt h) (pi_le_abs_sub_of_ne_nearestEvenPiMultiple hk hne)

/-- When `k` is even and `|y - k π| < π`, `reducedCoord y` equals `y - k π`. -/
theorem reducedCoord_eq_sub_of_abs_lt_pi {y : ℝ} {k : ℤ} (hk : Even k)
    (h : |y - (k : ℝ) * Real.pi| < Real.pi) : reducedCoord y = y - (k : ℝ) * Real.pi := by
  rw [reducedCoord_def, ← eq_nearestEvenPiMultiple_of_abs_lt_pi hk h]

/-- `reducedCoord` vanishes at `0`. -/
@[simp, grind =]
theorem reducedCoord_zero : reducedCoord 0 = 0 := by
  simpa using reducedCoord_eq_sub_of_abs_lt_pi Even.zero (by simp [Real.pi_pos])

/-- On `fourierCube ν` (`1 ≤ ν`), `|partDiffCoord ν x a| ≤ 2(ν - 1)π`. -/
theorem abs_partDiffCoord_le_of_mem_fourierCube {ν : ℕ} (hν : 1 ≤ ν) {x : Fin ν → ℝ}
    (hx : x ∈ fourierCube ν) (a : Fin ν) :
    |partDiffCoord ν x a| ≤ 2 * ((ν : ℝ) - 1) * Real.pi := by
  have h1 : ∑ b : Fin ν, (x a - x b) = partDiffCoord ν x a := by
    simp [partDiffCoord_def, Finset.sum_sub_distrib]
  rw [← h1, ← Finset.add_sum_erase _ _ (Finset.mem_univ a), sub_self, zero_add]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum (g := fun _ ↦ 2 * Real.pi) fun b _ ↦ ?_).trans_eq ?_)
  · have hxa := mem_fourierCube_iff.mp hx a; have hxb := mem_fourierCube_iff.mp hx b
    exact abs_le.mpr ⟨by linarith [hxa.1, hxb.2], by linarith [hxa.2, hxb.1]⟩
  · rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hν, Nat.cast_one]; ring

/-- On `fourierCube ν` (`1 ≤ ν`), `|nearestEvenPiMultiple (partDiffCoord ν x a)| ≤ 2(ν - 1)`. -/
theorem abs_nearestEvenPiMultiple_partDiffCoord_le {ν : ℕ} (hν : 1 ≤ ν) {x : Fin ν → ℝ}
    (hx : x ∈ fourierCube ν) (a : Fin ν) :
    |nearestEvenPiMultiple (partDiffCoord ν x a)| ≤ 2 * ((ν : ℤ) - 1) := by
  have hy := abs_le.mp (abs_partDiffCoord_le_of_mem_fourierCube hν hx a)
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hlo : -((ν : ℤ) - 1) ≤ ⌊(partDiffCoord ν x a + Real.pi) / (2 * Real.pi)⌋ :=
    Int.le_floor.mpr <| (le_div_iff₀ h2pi).mpr <| by push_cast; linarith [hy.1, Real.pi_pos]
  have hhi : ⌊(partDiffCoord ν x a + Real.pi) / (2 * Real.pi)⌋ < ((ν : ℤ) - 1) + 1 :=
    Int.floor_lt.mpr <| (div_lt_iff₀ h2pi).mpr <| by push_cast; linarith [hy.2, Real.pi_pos]
  rw [nearestEvenPiMultiple_def]; exact abs_le.mpr ⟨by omega, by omega⟩

/-- On `fourierCube ν` (`1 ≤ ν`), `nearestEvenPiMultiple (partDiffCoord ν x a)` lies in
`Finset.Icc (-2(ν - 1)) (2(ν - 1))`. -/
theorem nearestEvenPiMultiple_partDiffCoord_mem_Icc {ν : ℕ} (hν : 1 ≤ ν) {x : Fin ν → ℝ}
    (hx : x ∈ fourierCube ν) (a : Fin ν) :
    nearestEvenPiMultiple (partDiffCoord ν x a) ∈
      Finset.Icc (-2 * ((ν : ℤ) - 1)) (2 * ((ν : ℤ) - 1)) := by
  have habs := abs_le.mp (abs_nearestEvenPiMultiple_partDiffCoord_le hν hx a)
  exact Finset.mem_Icc.mpr ⟨by omega, habs.2⟩

/-- Subtracting an even integer multiple of `π` leaves `uniformIccCharFun M` unchanged. -/
theorem uniformIccCharFun_sub_even_pi (M : ℕ) (y : ℝ) {k : ℤ} (hk : Even k) :
    uniformIccCharFun M (y - (k : ℝ) * Real.pi) = uniformIccCharFun M y := by
  obtain ⟨m, rfl⟩ := hk; simp only [uniformIccCharFun_eq_sum]; congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show Complex.I * ((y - ((m + m : ℤ) : ℝ) * Real.pi : ℝ) : ℂ) * (j : ℂ) =
      Complex.I * (y : ℂ) * (j : ℂ) + ((-m * j : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
    push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Evaluating `uniformIccCharFun M` at `reducedCoord y` equals `uniformIccCharFun M y`. -/
@[simp]
theorem uniformIccCharFun_reducedCoord (M : ℕ) (y : ℝ) :
    uniformIccCharFun M (reducedCoord y) = uniformIccCharFun M y :=
  uniformIccCharFun_sub_even_pi M y (even_nearestEvenPiMultiple y)

/-- Triangle-inequality bound for `𝔼[perfectCharKernel ν x X]` in reduced coordinates. -/
theorem norm_integral_perfectCharKernel_le_sum_reducedCoord (ν M : ℕ) (x : Fin ν → ℝ) :
    ‖∫ η : ℤ, perfectCharKernel ν x η ∂uniformIccMeasure M‖ ≤
      ∑ a : Fin ν, ‖uniformIccCharFun M (reducedCoord (partDiffCoord ν x a))‖ := by
  simpa only [uniformIccCharFun_reducedCoord] using norm_integral_perfectCharKernel_le ν M x

/-- The reduced coordinates `reducedCoord (partDiffCoord ν x a)` sum to `-π ∑_a k_a`. -/
theorem sum_reducedCoord_partDiffCoord (ν : ℕ) (x : Fin ν → ℝ) :
    ∑ a : Fin ν, reducedCoord (partDiffCoord ν x a) =
      -Real.pi * ∑ a : Fin ν, (nearestEvenPiMultiple (partDiffCoord ν x a) : ℝ) := by
  simp only [reducedCoord_def, Finset.sum_sub_distrib, sum_partDiffCoord, zero_sub,
    ← Finset.sum_mul]; ring

/-! ### Arcsine cutoff `b₀(M)` and outer characteristic-function bounds -/

/-- The arcsine frequency cutoff `b₀(M) = 2 M arcsin(b / M)`. -/
noncomputable def charFunCutoff (b : ℝ) (M : ℕ) : ℝ := 2 * (M : ℝ) * Real.arcsin (b / (M : ℝ))

/-- Unfolding lemma for `charFunCutoff`. -/
lemma charFunCutoff_def (b : ℝ) (M : ℕ) :
    charFunCutoff b M = 2 * (M : ℝ) * Real.arcsin (b / (M : ℝ)) := rfl

/-- Defining sine identity `sin(b₀(M) / (2 M)) = b / M` for `0 < b ≤ M`. -/
theorem sin_charFunCutoff_div {b : ℝ} {M : ℕ} (hb : 0 < b) (hbM : b ≤ (M : ℝ)) :
    Real.sin (charFunCutoff b M / (2 * (M : ℝ))) = b / (M : ℝ) := by
  have hM0 : (0 : ℝ) < M := lt_of_lt_of_le hb hbM
  rw [show charFunCutoff b M / (2 * (M : ℝ)) = Real.arcsin (b / (M : ℝ)) by
    rw [charFunCutoff_def]; field_simp]
  exact Real.sin_arcsin (by linarith [div_pos hb hM0]) ((div_le_one hM0).mpr hbM)

/-- Lower linear bound `2 b ≤ charFunCutoff b M` for `0 < b ≤ M`. -/
theorem two_mul_le_charFunCutoff {b : ℝ} {M : ℕ} (hb : 0 < b) (hbM : b ≤ (M : ℝ)) :
    2 * b ≤ charFunCutoff b M := by
  have hM0 : (0 : ℝ) < M := lt_of_lt_of_le hb hbM
  have h1 := Real.sin_le (Real.arcsin_nonneg.mpr (div_nonneg hb.le hM0.le))
  rw [Real.sin_arcsin (by linarith [div_pos hb hM0]) ((div_le_one hM0).mpr hbM)] at h1
  rw [charFunCutoff_def, show 2 * b = 2 * (M : ℝ) * (b / (M : ℝ)) by field_simp]
  exact mul_le_mul_of_nonneg_left h1 (by positivity)

/-- Upper Jordan bound `charFunCutoff b M ≤ π b` for `0 < b ≤ M`. -/
theorem charFunCutoff_le_pi_mul {b : ℝ} {M : ℕ} (hb : 0 < b) (hbM : b ≤ (M : ℝ)) :
    charFunCutoff b M ≤ Real.pi * b := by
  have hM0 : (0 : ℝ) < M := lt_of_lt_of_le hb hbM; set t := Real.arcsin (b / (M : ℝ))
  have hjordan : 2 / Real.pi * t ≤ b / (M : ℝ) := by
    simpa [t, Real.sin_arcsin (by linarith [div_pos hb hM0]) ((div_le_one hM0).mpr hbM)] using
      Real.mul_le_sin (Real.arcsin_nonneg.mpr (div_nonneg hb.le hM0.le))
        (Real.arcsin_le_pi_div_two _)
  have hmul := mul_le_mul_of_nonneg_left hjordan (by positivity : 0 ≤ Real.pi * (M : ℝ))
  have hpi := Real.pi_ne_zero; have hMne := hM0.ne'; rw [charFunCutoff_def]
  linarith [show Real.pi * (M : ℝ) * (2 / Real.pi * t) = 2 * (M : ℝ) * t by field_simp,
    show Real.pi * (M : ℝ) * (b / (M : ℝ)) = Real.pi * b by field_simp]

private lemma abs_sin_half_eq {z : ℝ} (hz : |z| ≤ Real.pi) :
    |Real.sin (z / 2)| = Real.sin (|z| / 2) := by
  have h2 : |z / 2| = |z| / 2 := by rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
  rw [Real.abs_sin_eq_sin_abs_of_abs_le_pi (by rw [h2]; linarith [abs_nonneg z]), h2]

/-- Equivalence `|sin(z / 2)| ≤ b / M ↔ |z| ≤ charFunCutoff b M / M` for `z ∈ [-π, π]` and
`0 < b ≤ M`. -/
theorem abs_sin_half_le_iff_abs_le_charFunCutoff {b : ℝ} {M : ℕ} (hb : 0 < b) (hbM : b ≤ (M : ℝ))
    {z : ℝ} (hz : |z| ≤ Real.pi) :
    |Real.sin (z / 2)| ≤ b / (M : ℝ) ↔ |z| ≤ charFunCutoff b M / (M : ℝ) := by
  have hM0 : (0 : ℝ) < M := lt_of_lt_of_le hb hbM
  rw [abs_sin_half_eq hz,
    ← Real.le_arcsin_iff_sin_le ⟨by linarith [abs_nonneg z, Real.pi_pos], by linarith⟩
      ⟨by linarith [div_pos hb hM0], (div_le_one hM0).mpr hbM⟩,
    show charFunCutoff b M / (M : ℝ) = 2 * Real.arcsin (b / (M : ℝ)) by
      rw [charFunCutoff_def]; field_simp]
  constructor <;> intro h <;> linarith

/-- Quantitative expansion bound `|charFunCutoff b M - 2 b| ≤ (π³ / 24) |b|³ / M²` for
`1 ≤ M` and `|b| ≤ M`. -/
theorem abs_charFunCutoff_sub_two_mul_le {M : ℕ} (hM : 1 ≤ M) {b : ℝ} (hbM : |b| ≤ (M : ℝ)) :
    |charFunCutoff b M - 2 * b| ≤ Real.pi ^ 3 / 24 * |b| ^ 3 / (M : ℝ) ^ 2 := by
  have hM0 : (0 : ℝ) < M := Nat.cast_pos.mpr hM; set x := b / (M : ℝ); set t := Real.arcsin x
  have hx_Icc := abs_le.mp (show |x| ≤ 1 by
    rw [abs_div, abs_of_pos hM0]; exact (div_le_one hM0).mpr hbM)
  have hsin_t : Real.sin t = x := Real.sin_arcsin hx_Icc.1 hx_Icc.2
  have ht_le : |t| ≤ Real.pi / 2 * |x| := by
    have hj := Real.mul_abs_le_abs_sin (abs_le.mpr (Real.arcsin_mem_Icc x))
    rw [hsin_t] at hj; have hpi : 0 < Real.pi := Real.pi_pos
    have hmul := mul_le_mul_of_nonneg_left hj (by positivity : 0 ≤ Real.pi / 2)
    linarith [show Real.pi / 2 * (2 / Real.pi * |t|) = |t| by field_simp]
  have hsub : |t - x| ≤ Real.pi ^ 3 / 48 * |x| ^ 3 :=
    (show |t - x| ≤ |t| ^ 3 / 6 by rw [← hsin_t]; exact Real.abs_sub_sin_le t).trans
      ((by gcongr : |t| ^ 3 / 6 ≤ (Real.pi / 2 * |x|) ^ 3 / 6).trans_eq (by ring))
  rw [show charFunCutoff b M - 2 * b = 2 * (M : ℝ) * (t - x) by
      rw [charFunCutoff_def]; simp only [x, t]; field_simp,
    abs_mul, abs_of_pos (by positivity : 0 < 2 * (M : ℝ))]
  refine (mul_le_mul_of_nonneg_left hsub (by positivity)).trans_eq ?_
  simp only [x, abs_div, abs_of_pos hM0]; field_simp; ring

/-- As `M → ∞`, `charFunCutoff b M` converges to `2 * b` for every `b : ℝ`. -/
theorem tendsto_charFunCutoff (b : ℝ) :
    Filter.Tendsto (fun M : ℕ ↦ charFunCutoff b M) Filter.atTop (nhds (2 * b)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Filter.Tendsto (fun M : ℕ ↦ ((M : ℝ) ^ 2)⁻¹) Filter.atTop (nhds 0) := by
    simpa only [Function.comp_def, inv_pow, zero_pow (by decide : 2 ≠ 0)] using
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).pow 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [mul_zero] using hsq.const_mul (Real.pi ^ 3 / 24 * |b| ^ 3))
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [Filter.eventually_ge_atTop (max 1 ⌈|b|⌉₊)] with M hM
  have hbM : |b| ≤ (M : ℝ) :=
    (Nat.le_ceil |b|).trans (by exact_mod_cast (le_max_right 1 ⌈|b|⌉₊).trans hM)
  rw [Real.norm_eq_abs]
  exact (abs_charFunCutoff_sub_two_mul_le (le_trans (le_max_left _ _) hM) hbM).trans_eq
    (div_eq_mul_inv _ _)

private lemma norm_uniformIccCharFun_le_inv_mul_abs_sin {M : ℕ} (hM : 1 ≤ M) {z : ℝ}
    (hz : Real.sin (z / 2) ≠ 0) :
    ‖uniformIccCharFun M z‖ ≤ ((M : ℝ) * |Real.sin (z / 2)|)⁻¹ := by
  have hM0 : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  rw [norm_uniformIccCharFun_of_sin_half_ne_zero hM hz, abs_div, abs_mul, abs_of_pos hM0, ← one_div]
  exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)

/-- Jordan outer bound `‖uniformIccCharFun M z‖ ≤ π / (M |z|)` for `1 ≤ M` and `0 < |z| ≤ π`. -/
theorem norm_uniformIccCharFun_le_pi_div {M : ℕ} (hM : 1 ≤ M) {z : ℝ} (hz0 : z ≠ 0)
    (hz : |z| ≤ Real.pi) : ‖uniformIccCharFun M z‖ ≤ Real.pi / ((M : ℝ) * |z|) := by
  have hM0 : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hz_pos : 0 < |z| := abs_pos.mpr hz0
  have hz2 : |z / 2| = |z| / 2 := by rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
  have hjordan : |z| / Real.pi ≤ |Real.sin (z / 2)| := by
    have h1 := Real.mul_abs_le_abs_sin (x := z / 2) (by rw [hz2]; linarith)
    rw [hz2] at h1; linarith [show |z| / Real.pi = 2 / Real.pi * (|z| / 2) by ring]
  have hsin_ne : Real.sin (z / 2) ≠ 0 := abs_pos.mp (lt_of_lt_of_le (by positivity) hjordan)
  exact (norm_uniformIccCharFun_le_inv_mul_abs_sin hM hsin_ne).trans
    ((inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hjordan hM0.le)).trans_eq
      (by field_simp))

/-- Cutoff outer bound `‖uniformIccCharFun M z‖ ≤ b⁻¹` for `charFunCutoff b M / M ≤ |z| ≤ π`. -/
theorem norm_uniformIccCharFun_le_inv_of_ge_cutoff {M : ℕ} (hM : 1 ≤ M) {b : ℝ} (hb : 0 < b)
    (hbM : b ≤ (M : ℝ)) {z : ℝ} (hlo : charFunCutoff b M / (M : ℝ) ≤ |z|)
    (hhi : |z| ≤ Real.pi) : ‖uniformIccCharFun M z‖ ≤ b⁻¹ := by
  have hM0 : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have harcsin_le : Real.arcsin (b / (M : ℝ)) ≤ |z| / 2 := by
    linarith [show charFunCutoff b M / (M : ℝ) = 2 * Real.arcsin (b / (M : ℝ)) by
      rw [charFunCutoff_def]; field_simp]
  have hsin_ge : b / (M : ℝ) ≤ |Real.sin (z / 2)| := by
    rw [abs_sin_half_eq hhi]
    exact (Real.arcsin_le_iff_le_sin ⟨by linarith [div_pos hb hM0], (div_le_one hM0).mpr hbM⟩
      ⟨by linarith [abs_nonneg z, Real.pi_pos], by linarith⟩).mp harcsin_le
  have hsin_ne : Real.sin (z / 2) ≠ 0 := abs_pos.mp (lt_of_lt_of_le (div_pos hb hM0) hsin_ge)
  exact (norm_uniformIccCharFun_le_inv_mul_abs_sin hM hsin_ne).trans (inv_anti₀ hb <| by
    rw [show b = (M : ℝ) * (b / (M : ℝ)) by field_simp]
    exact mul_le_mul_of_nonneg_left hsin_ge hM0.le)

/-- Combined outer bound `‖uniformIccCharFun M z‖ ≤ min (π / (M |z|)) b⁻¹` for
`charFunCutoff b M / M ≤ |z| ≤ π`. -/
theorem norm_uniformIccCharFun_le_min {M : ℕ} (hM : 1 ≤ M) {b : ℝ} (hb : 0 < b)
    (hbM : b ≤ (M : ℝ)) {z : ℝ} (hlo : charFunCutoff b M / (M : ℝ) ≤ |z|)
    (hhi : |z| ≤ Real.pi) : ‖uniformIccCharFun M z‖ ≤ min (Real.pi / ((M : ℝ) * |z|)) b⁻¹ := by
  have hcut_pos : 0 < charFunCutoff b M / (M : ℝ) :=
    div_pos (lt_of_lt_of_le (by positivity) (two_mul_le_charFunCutoff hb hbM)) (Nat.cast_pos.mpr hM)
  exact le_min (norm_uniformIccCharFun_le_pi_div hM (abs_pos.mp (lt_of_lt_of_le hcut_pos hlo)) hhi)
    (norm_uniformIccCharFun_le_inv_of_ge_cutoff hM hb hbM hlo hhi)

/-! ### Strict global maximum and inner quadratic decay -/

private lemma abs_sin_nat_mul_lt {u : ℝ} (hu : Real.sin u ≠ 0) :
    ∀ m : ℕ, |Real.sin (((m + 2 : ℕ) : ℝ) * u)| < ((m + 2 : ℕ) : ℝ) * |Real.sin u|
  | 0 => by
    have hc : |Real.cos u| < 1 := abs_lt.mpr
      ⟨by nlinarith [Real.sin_sq_add_cos_sq u, sq_pos_of_ne_zero hu],
       by nlinarith [Real.sin_sq_add_cos_sq u, sq_pos_of_ne_zero hu]⟩
    rw [show (((0 + 2 : ℕ) : ℝ) * u) = 2 * u by norm_num, Real.sin_two_mul, abs_mul, abs_mul,
      abs_of_pos (two_pos : (0 : ℝ) < 2),
      show (((0 + 2 : ℕ) : ℝ) * |Real.sin u|) = 2 * |Real.sin u| by norm_num]
    nlinarith [abs_pos.mpr hu]
  | m + 1 => by
    have ih := abs_sin_nat_mul_lt hu m; set s := ((m + 2 : ℕ) : ℝ)
    rw [show (((m + 1 + 2 : ℕ) : ℝ) * u) = s * u + u by simp only [s]; push_cast; ring,
      Real.sin_add, show (((m + 1 + 2 : ℕ) : ℝ) * |Real.sin u|) = s * |Real.sin u| + |Real.sin u| by
        simp only [s]; push_cast; ring]
    refine (abs_add_le _ _).trans_lt ?_; simp only [abs_mul]
    nlinarith [mul_le_mul_of_nonneg_left (Real.abs_cos_le_one u) (abs_nonneg (Real.sin (s * u))),
      mul_le_mul_of_nonneg_right (Real.abs_cos_le_one (s * u)) (abs_nonneg (Real.sin u))]

/-- For `2 ≤ M` and `0 < |z| ≤ π`, `‖uniformIccCharFun M z‖ < 1`. -/
theorem norm_uniformIccCharFun_lt_one {M : ℕ} (hM : 2 ≤ M) {z : ℝ} (hz0 : z ≠ 0)
    (hz : |z| ≤ Real.pi) : ‖uniformIccCharFun M z‖ < 1 := by
  have hz2 : |z / 2| = |z| / 2 := by rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
  have hjordan := Real.mul_abs_le_abs_sin (x := z / 2) (by rw [hz2]; linarith)
  have hy := abs_pos.mp (lt_of_lt_of_le
    (mul_pos (by positivity) (abs_pos.mpr (div_ne_zero hz0 two_ne_zero))) hjordan)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hM
  have hM0 : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
  rw [norm_uniformIccCharFun_of_sin_half_ne_zero (by omega) hy, abs_div, abs_mul, abs_of_pos hM0,
    mul_div_assoc]
  exact (div_lt_one (mul_pos hM0 (abs_pos.mpr hy))).mpr (abs_sin_nat_mul_lt hy m)

/-- For `2 ≤ M`, `‖𝔼[perfectCharKernel ν x X]‖ < ν` whenever some reduced coordinate is nonzero. -/
theorem norm_integral_perfectCharKernel_lt_of_exists_reducedCoord_ne_zero {ν M : ℕ} (hM : 2 ≤ M)
    {x : Fin ν → ℝ} (h : ∃ a : Fin ν, reducedCoord (partDiffCoord ν x a) ≠ 0) :
    ‖∫ η : ℤ, perfectCharKernel ν x η ∂uniformIccMeasure M‖ < (ν : ℝ) := by
  obtain ⟨a₀, ha₀⟩ := h
  refine (norm_integral_perfectCharKernel_le_sum_reducedCoord ν M x).trans_lt ((Finset.sum_lt_sum
    (fun a _ ↦ norm_uniformIccCharFun_le_one M (reducedCoord (partDiffCoord ν x a)))
    ⟨a₀, Finset.mem_univ a₀, norm_uniformIccCharFun_lt_one hM ha₀ (abs_reducedCoord_le_pi _)⟩
    ).trans_eq (by simp))

/-- The quadratic decay coefficient `λ(b) = min (1 / 31) (1 / (7 b²))`. -/
noncomputable def charFunDecayConst (b : ℝ) : ℝ := min (1 / 31) (1 / (7 * b ^ 2))

/-- Unfolding lemma for `charFunDecayConst`. -/
lemma charFunDecayConst_def (b : ℝ) : charFunDecayConst b = min (1 / 31) (1 / (7 * b ^ 2)) := rfl

/-- `charFunDecayConst b` is strictly positive for every `b > 0`. -/
theorem charFunDecayConst_pos {b : ℝ} (hb : 0 < b) : 0 < charFunDecayConst b :=
  lt_min (by positivity) (by positivity)

private lemma cos_le_quartic (t : ℝ) : Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 := by
  suffices ∀ x ≥ 0, Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 by
    rcases le_total 0 t with ht | ht
    · exact this t ht
    · have h := this (-t) (neg_nonneg.mpr ht); rw [Real.cos_neg] at h
      linarith [show (-t) ^ 2 = t ^ 2 by ring, show (-t) ^ 4 = t ^ 4 by ring]
  intro x hx; let g : ℝ → ℝ := fun u ↦ 1 - u ^ 2 / 2 + u ^ 4 / 24 - Real.cos u
  have h0 : g 0 ≤ g x := (monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop)
    fun u hu ↦ by
      rw [interior_Ici, Set.mem_Ioi] at hu
      have hd : HasDerivAt g (0 - 2 * u ^ (2 - 1) / 2 + 4 * u ^ (4 - 1) / 24 - -Real.sin u) u :=
        (((hasDerivAt_const u 1).sub ((hasDerivAt_pow 2 u).div_const 2)).add
          ((hasDerivAt_pow 4 u).div_const 24)).sub (Real.hasDerivAt_cos u)
      rw [hd.deriv]; linarith [Real.sin_ge_sub_cube hu.le]) (Set.mem_Ici.mpr le_rfl) hx hx
  simp only [g, Real.cos_zero] at h0; linarith

private lemma sin_le_quintic {t : ℝ} (ht : 0 ≤ t) : Real.sin t ≤ t - t ^ 3 / 6 + t ^ 5 / 120 := by
  let g : ℝ → ℝ := fun u ↦ u - u ^ 3 / 6 + u ^ 5 / 120 - Real.sin u
  have h0 : g 0 ≤ g t := (monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop)
    fun u _ ↦ by
      have hd : HasDerivAt g (1 - 3 * u ^ (3 - 1) / 6 + 5 * u ^ (5 - 1) / 120 - Real.cos u) u :=
        (((hasDerivAt_id u).sub ((hasDerivAt_pow 3 u).div_const 6)).add
          ((hasDerivAt_pow 5 u).div_const 120)).sub (Real.hasDerivAt_sin u)
      rw [hd.deriv]; linarith [cos_le_quartic u]) (Set.mem_Ici.mpr le_rfl) ht ht
  simp only [g, Real.sin_zero] at h0; linarith

private lemma sinc_half_sq_le_one_sub {ξ : ℝ} (hξ0 : ξ ≠ 0) (hξ : ξ ^ 2 ≤ 18) :
    (Real.sin (ξ / 2) / (ξ / 2)) ^ 2 ≤ 1 - ξ ^ 2 / 30 := by
  set v := |ξ| / 2; have hv0 : 0 ≤ v := by positivity
  have hv_sq : v ^ 2 = ξ ^ 2 / 4 := by simp only [v, div_pow, sq_abs]; norm_num
  have hsin_nonneg : 0 ≤ Real.sin v := by
    have hlo : 0 ≤ v * (1 - v ^ 2 / 6) := mul_nonneg hv0 (by linarith)
    linarith [Real.sin_ge_sub_cube hv0, show v - v ^ 3 / 6 = v * (1 - v ^ 2 / 6) by ring]
  have hsin_hi : Real.sin v ≤ v * (1 - v ^ 2 / 6 + v ^ 4 / 120) := by linarith [sin_le_quintic hv0]
  have hsin_sq_eq : Real.sin (ξ / 2) ^ 2 = Real.sin v ^ 2 := by
    rcases le_total 0 ξ with h0 | h0 <;> simp [v, abs_of_nonneg, abs_of_nonpos, h0, neg_div]
  have hsq_le : Real.sin (ξ / 2) ^ 2 ≤ v ^ 2 * (1 - v ^ 2 / 6 + v ^ 4 / 120) ^ 2 := by
    rw [hsin_sq_eq]; simpa [mul_pow] using pow_le_pow_left₀ hsin_nonneg hsin_hi 2
  have hpoly : (1 - v ^ 2 / 6 + v ^ 4 / 120) ^ 2 ≤ 1 - 2 * v ^ 2 / 15 := by
    have h1 : 0 ≤ 9 / 2 - v ^ 2 := by linarith
    have h2 : 0 ≤ 40 - v ^ 2 := by linarith
    have hp : 0 ≤ 2 / 45 * v ^ 2 * (9 / 2 - v ^ 2) + v ^ 6 * (40 - v ^ 2) / 14400 := by positivity
    linarith [show (1 - 2 * v ^ 2 / 15) - (1 - v ^ 2 / 6 + v ^ 4 / 120) ^ 2 =
      2 / 45 * v ^ 2 * (9 / 2 - v ^ 2) + v ^ 6 * (40 - v ^ 2) / 14400 by ring]
  rw [div_pow, div_le_iff₀ (sq_pos_of_ne_zero (div_ne_zero hξ0 two_ne_zero)),
    show (ξ / 2) ^ 2 = v ^ 2 by rw [hv_sq]; ring,
    show 1 - ξ ^ 2 / 30 = 1 - 2 * v ^ 2 / 15 by rw [hv_sq]; ring]
  exact hsq_le.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hpoly (sq_nonneg v))

private lemma div_sin_sq_le_one_add {u : ℝ} (hu0 : u ≠ 0) (hu1 : |u| ≤ 1) :
    (u / Real.sin u) ^ 2 ≤ 1 + u ^ 2 / 2 := by
  have hcube : |u| * (1 - u ^ 2 / 6) ≤ |Real.sin u| := by
    have h1 := Real.sin_ge_sub_cube (abs_nonneg u)
    rw [← Real.abs_sin_eq_sin_abs_of_abs_le_pi (hu1.trans (by linarith [Real.two_le_pi]))] at h1
    linarith [show |u| ^ 3 = |u| * u ^ 2 by rw [show |u| ^ 3 = |u| * |u| ^ 2 by ring, sq_abs]]
  have hu_sq_le : u ^ 2 ≤ 1 := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg u) hu1 2
  have hsq : u ^ 2 * (1 - u ^ 2 / 6) ^ 2 ≤ Real.sin u ^ 2 := by
    simpa [mul_pow, sq_abs] using
      pow_le_pow_left₀ (mul_nonneg (abs_nonneg u) (by linarith)) hcube 2
  have hsin_ne := abs_pos.mp (lt_of_lt_of_le (mul_pos (abs_pos.mpr hu0) (by linarith)) hcube)
  rw [div_pow, div_le_iff₀ (sq_pos_of_ne_zero hsin_ne)]
  have hmid : 0 ≤ 12 - 10 * u ^ 2 + (u ^ 2) ^ 2 := by linarith [sq_nonneg (u ^ 2)]
  have hp : 0 ≤ u ^ 2 * (12 - 10 * u ^ 2 + (u ^ 2) ^ 2) / 72 := by positivity
  have hpoly : 1 ≤ (1 - u ^ 2 / 6) ^ 2 * (1 + u ^ 2 / 2) := by
    linarith [show (1 - u ^ 2 / 6) ^ 2 * (1 + u ^ 2 / 2) - 1 =
      u ^ 2 * (12 - 10 * u ^ 2 + (u ^ 2) ^ 2) / 72 by ring]
  nlinarith [le_mul_of_one_le_right (sq_nonneg u) hpoly,
    mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 1 + u ^ 2 / 2)]

private lemma eleven_le_and_four_mul_le {b : ℝ} {M : ℕ} (hM : max 11 (⌈4 * b⌉₊ + 1) ≤ M) :
    11 ≤ M ∧ 4 * b ≤ (M : ℝ) := by
  refine ⟨(le_max_left _ _).trans hM, ?_⟩
  have hnat : (⌈4 * b⌉₊ : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast (le_max_right _ _).trans hM
  linarith [Nat.le_ceil (4 * b)]

/-- Explicit inner quadratic decay bound for `b > 0`, `M ≥ max 11 (⌈4 * b⌉₊ + 1)`, and
`|z| ≤ charFunCutoff b M / M`. -/
theorem norm_uniformIccCharFun_sq_le_of_ge {b : ℝ} (hb : 0 < b) {M : ℕ}
    (hM : max 11 (⌈4 * b⌉₊ + 1) ≤ M) {z : ℝ} (hz : |z| ≤ charFunCutoff b M / (M : ℝ)) :
    ‖uniformIccCharFun M z‖ ^ 2 ≤ 1 - charFunDecayConst b * ((M : ℝ) * z) ^ 2 := by
  obtain ⟨hM11, h4b⟩ := eleven_le_and_four_mul_le hM
  have hM1 : 1 ≤ M := by omega
  have hM0 : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
  rcases eq_or_ne z 0 with rfl | hz0
  · simp [uniformIccCharFun_zero hM1]
  have hcut_bound : charFunCutoff b M ≤ 9 / 4 * b := by
    have herr :=
      (abs_le.mp (abs_charFunCutoff_sub_two_mul_le hM1 (by rw [abs_of_pos hb]; linarith))).2
    rw [abs_of_pos hb] at herr
    have hsq : Real.pi ^ 2 ≤ 16 := by nlinarith [Real.pi_le_four, Real.pi_pos]
    have hpi3 : Real.pi ^ 3 / 24 ≤ 3 := by nlinarith [Real.pi_le_four, Real.pi_pos]
    have hfrac : Real.pi ^ 3 / 24 * b ^ 3 / (M : ℝ) ^ 2 ≤ 3 / 16 * b :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hpi3 (by positivity))
        (by positivity)).trans ((div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_left₀ (by positivity) h4b 2)).trans_eq (by field_simp; ring))
    linarith
  set ξ := (M : ℝ) * z; set u := z / 2
  have hξ0 : ξ ≠ 0 := mul_ne_zero hM0.ne' hz0; have hu0 : u ≠ 0 := div_ne_zero hz0 two_ne_zero
  have hξ_le : |ξ| ≤ charFunCutoff b M := by
    rw [show |ξ| = |z| * (M : ℝ) by rw [abs_mul, abs_of_pos hM0, mul_comm]]
    exact (le_div_iff₀ hM0).mp hz
  have hu_half : |u| ≤ 1 / 2 := by
    rw [show |u| = |ξ| / (2 * (M : ℝ)) by
      simp only [u, ξ]; rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2), abs_mul, abs_of_pos hM0]
      field_simp, div_le_iff₀ (by positivity)]; linarith
  have hsin_u_ne : Real.sin u ≠ 0 := abs_pos.mp <| lt_of_lt_of_le
    (mul_pos (by positivity) (abs_pos.mpr hu0))
    (Real.mul_abs_le_abs_sin (x := u) (by linarith [Real.two_le_pi]))
  have hu_factor : (u / Real.sin u) ^ 2 ≤ 1 + ξ ^ 2 / (8 * (M : ℝ) ^ 2) := by
    linarith [div_sin_sq_le_one_add hu0 (hu_half.trans (by norm_num)),
      show u ^ 2 / 2 = ξ ^ 2 / (8 * (M : ℝ) ^ 2) by simp only [u, ξ]; field_simp; ring]
  rw [show ‖uniformIccCharFun M z‖ ^ 2 = (Real.sin (ξ / 2) / (ξ / 2)) ^ 2 * (u / Real.sin u) ^ 2 by
    rw [norm_uniformIccCharFun_of_sin_half_ne_zero hM1 hsin_u_ne, sq_abs]
    change (Real.sin (ξ / 2) / ((M : ℝ) * Real.sin u)) ^ 2 = _
    rw [show ξ / 2 = (M : ℝ) * u by simp only [ξ, u]; ring]; field_simp]
  rcases le_or_gt (ξ ^ 2) 18 with hξ18 | hξ18
  · have hprod := mul_le_mul (sinc_half_sq_le_one_sub hξ0 hξ18) hu_factor (sq_nonneg _)
      (by linarith)
    have h11 : (11 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM11
    have hinv_M : 1 / (8 * (M : ℝ) ^ 2) ≤ 1 / 930 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have hmul_inv := mul_le_mul_of_nonneg_left hinv_M (sq_nonneg ξ)
    have hnp : 0 ≤ (ξ ^ 2 / 30) * (ξ ^ 2 / (8 * (M : ℝ) ^ 2)) := by positivity
    have hdecay_le : charFunDecayConst b * ξ ^ 2 ≤ 1 / 31 * ξ ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg ξ)
    linarith [show (1 - ξ ^ 2 / 30) * (1 + ξ ^ 2 / (8 * (M : ℝ) ^ 2)) = 1 - ξ ^ 2 / 30 +
      ξ ^ 2 * (1 / (8 * (M : ℝ) ^ 2)) - (ξ ^ 2 / 30) * (ξ ^ 2 / (8 * (M : ℝ) ^ 2)) by ring]
  · have hsinc_tail : (Real.sin (ξ / 2) / (ξ / 2)) ^ 2 ≤ 2 / 9 := by
      rw [div_pow, show (ξ / 2) ^ 2 = ξ ^ 2 / 4 by ring, div_le_iff₀ (by linarith)]
      linarith [Real.sin_sq_le_one (ξ / 2)]
    have hu_98 : (u / Real.sin u) ^ 2 ≤ 9 / 8 := by
      linarith [div_sin_sq_le_one_add hu0 (hu_half.trans (by norm_num)),
        show u ^ 2 ≤ 1 / 4 by nlinarith [abs_le.mp hu_half]]
    have hξ_sq_bound : ξ ^ 2 ≤ (9 / 4 * b) ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg ξ) (hξ_le.trans hcut_bound) 2
    have hdecay_tail : charFunDecayConst b * ξ ^ 2 ≤ 3 / 4 :=
      (mul_le_mul (min_le_right _ _) hξ_sq_bound (sq_nonneg ξ) (by positivity)).trans
        (by rw [show 1 / (7 * b ^ 2) * (9 / 4 * b) ^ 2 = 81 / 112 by field_simp; ring]; norm_num)
    linarith [mul_le_mul hsinc_tail hu_98 (sq_nonneg _) (by positivity : (0 : ℝ) ≤ 2 / 9)]

/-- For every `b > 0`, there exists `M₀ ≥ 1` such that for all `M ≥ M₀` and `|z| ≤ b₀(M) / M`,
`‖uniformIccCharFun M z‖ ^ 2 ≤ 1 - charFunDecayConst b * (M z) ^ 2`. -/
theorem exists_nat_norm_uniformIccCharFun_sq_le {b : ℝ} (hb : 0 < b) :
    ∃ M₀ : ℕ, 1 ≤ M₀ ∧ ∀ M ≥ M₀, ∀ z : ℝ, |z| ≤ charFunCutoff b M / (M : ℝ) →
      ‖uniformIccCharFun M z‖ ^ 2 ≤ 1 - charFunDecayConst b * ((M : ℝ) * z) ^ 2 :=
  ⟨max 11 (⌈4 * b⌉₊ + 1), le_trans (by decide : 1 ≤ 11) (le_max_left _ _),
    fun _ hM _ hz ↦ norm_uniformIccCharFun_sq_le_of_ge hb hM hz⟩

/-! ### Near-zero coordinate subset `A(x)` and squared kernel expectation bounds -/

/-- The subset `A(x) ⊆ Fin ν` of part indices with
`|reducedCoord (partDiffCoord ν x a)| ≤ charFunCutoff b M / M`. -/
noncomputable def nearZeroCoordFinset (ν M : ℕ) (b : ℝ) (x : Fin ν → ℝ) : Finset (Fin ν) :=
  Finset.univ.filter fun a : Fin ν ↦
    |reducedCoord (partDiffCoord ν x a)| ≤ charFunCutoff b M / (M : ℝ)

/-- Unfolding lemma for `nearZeroCoordFinset`. -/
lemma nearZeroCoordFinset_def (ν M : ℕ) (b : ℝ) (x : Fin ν → ℝ) :
    nearZeroCoordFinset ν M b x = Finset.univ.filter fun a : Fin ν ↦
      |reducedCoord (partDiffCoord ν x a)| ≤ charFunCutoff b M / (M : ℝ) := rfl

/-- Membership characterization for `nearZeroCoordFinset`. -/
@[simp, grind =]
theorem mem_nearZeroCoordFinset_iff {ν M : ℕ} {b : ℝ} {x : Fin ν → ℝ} {a : Fin ν} :
    a ∈ nearZeroCoordFinset ν M b x ↔
      |reducedCoord (partDiffCoord ν x a)| ≤ charFunCutoff b M / (M : ℝ) := by
  simp [nearZeroCoordFinset]

/-- Unsquared split bound for `‖𝔼[perfectCharKernel ν x X]‖` across `nearZeroCoordFinset ν M b x`
and its complement, without the Cauchy–Schwarz prefactor `ν`. -/
theorem norm_integral_perfectCharKernel_le_split (ν : ℕ) {M : ℕ} (hM : 1 ≤ M) {b : ℝ}
    (hb : 0 < b) (hbM : b ≤ (M : ℝ)) (x : Fin ν → ℝ) :
    ‖∫ η : ℤ, perfectCharKernel ν x η ∂uniformIccMeasure M‖ ≤
      (∑ a ∈ nearZeroCoordFinset ν M b x,
          ‖uniformIccCharFun M (reducedCoord (partDiffCoord ν x a))‖) +
        ∑ a ∈ (nearZeroCoordFinset ν M b x)ᶜ,
          min (Real.pi / |(M : ℝ) * reducedCoord (partDiffCoord ν x a)|) b⁻¹ := by
  have hM0 : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  refine (norm_integral_perfectCharKernel_le_sum_reducedCoord ν M x).trans ?_
  rw [← Finset.sum_add_sum_compl (nearZeroCoordFinset ν M b x)]
  refine add_le_add le_rfl (Finset.sum_le_sum fun a ha ↦ ?_)
  rw [Finset.mem_compl, mem_nearZeroCoordFinset_iff, not_le] at ha
  rw [abs_mul, abs_of_pos hM0]
  exact norm_uniformIccCharFun_le_min hM hb hbM ha.le (abs_reducedCoord_le_pi _)

/-- Cauchy–Schwarz and outer-tail bound splitting `‖𝔼[perfectCharKernel ν x X]‖ ^ 2` across
`nearZeroCoordFinset ν M b x` and its complement, valid for every `1 ≤ M` and `0 < b ≤ M`. -/
theorem sq_norm_integral_perfectCharKernel_le_split (ν : ℕ) {M : ℕ} (hM : 1 ≤ M) {b : ℝ}
    (hb : 0 < b) (hbM : b ≤ (M : ℝ)) (x : Fin ν → ℝ) :
    ‖∫ η : ℤ, perfectCharKernel ν x η ∂uniformIccMeasure M‖ ^ 2 ≤
      (ν : ℝ) * ((∑ a ∈ nearZeroCoordFinset ν M b x,
            ‖uniformIccCharFun M (reducedCoord (partDiffCoord ν x a))‖ ^ 2) +
          ∑ a ∈ (nearZeroCoordFinset ν M b x)ᶜ,
            min (Real.pi / |(M : ℝ) * reducedCoord (partDiffCoord ν x a)|) b⁻¹ ^ 2) := by
  have hM0 : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hcs : (∑ a : Fin ν, ‖uniformIccCharFun M (reducedCoord (partDiffCoord ν x a))‖) ^ 2 ≤
      (ν : ℝ) * ∑ a : Fin ν, ‖uniformIccCharFun M (reducedCoord (partDiffCoord ν x a))‖ ^ 2 := by
    simpa [mul_comm] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun a : Fin ν ↦ ‖uniformIccCharFun M (reducedCoord (partDiffCoord ν x a))‖) (fun _ ↦ (1 : ℝ))
  rw [← Finset.sum_add_sum_compl (nearZeroCoordFinset ν M b x)
    (fun a ↦ ‖uniformIccCharFun M (reducedCoord (partDiffCoord ν x a))‖ ^ 2)] at hcs
  refine (pow_le_pow_left₀ (norm_nonneg _)
    (norm_integral_perfectCharKernel_le_sum_reducedCoord ν M x) 2).trans (hcs.trans ?_)
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl (Finset.sum_le_sum fun a ha ↦ ?_))
    (Nat.cast_nonneg ν)
  rw [Finset.mem_compl, mem_nearZeroCoordFinset_iff, not_le] at ha; rw [abs_mul, abs_of_pos hM0]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (norm_uniformIccCharFun_le_min hM hb hbM ha.le (abs_reducedCoord_le_pi _)) 2

private lemma sum_nearZeroCoordFinset_sq_le_of_nonempty {ν M : ℕ} {b : ℝ} (hb : 0 < b)
    (hM : max 11 (⌈4 * b⌉₊ + 1) ≤ M) {x : Fin ν → ℝ}
    (hA : (nearZeroCoordFinset ν M b x).Nonempty) :
    ∑ a ∈ nearZeroCoordFinset ν M b x,
        ‖uniformIccCharFun M (reducedCoord (partDiffCoord ν x a))‖ ^ 2 ≤
      ((nearZeroCoordFinset ν M b x).card : ℝ) *
        Real.exp (-(charFunDecayConst b / ((nearZeroCoordFinset ν M b x).card : ℝ)) *
          ∑ a ∈ nearZeroCoordFinset ν M b x,
            ((M : ℝ) * reducedCoord (partDiffCoord ν x a)) ^ 2) := by
  set A := nearZeroCoordFinset ν M b x
  have hcard_pos : (0 : ℝ) < A.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hA)
  have hcard_ne : (A.card : ℝ) ≠ 0 := hcard_pos.ne'
  refine (Finset.sum_le_sum fun a ha ↦
    norm_uniformIccCharFun_sq_le_of_ge hb hM (mem_nearZeroCoordFinset_iff.mp ha)).trans ?_
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.mul_sum,
    show (A.card : ℝ) -
        charFunDecayConst b * ∑ a ∈ A, ((M : ℝ) * reducedCoord (partDiffCoord ν x a)) ^ 2 =
      (A.card : ℝ) * (1 - (charFunDecayConst b / (A.card : ℝ)) *
        ∑ a ∈ A, ((M : ℝ) * reducedCoord (partDiffCoord ν x a)) ^ 2) by field_simp]
  exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-(charFunDecayConst b /
    (A.card : ℝ)) * ∑ a ∈ A, ((M : ℝ) * reducedCoord (partDiffCoord ν x a)) ^ 2)]) hcard_pos.le

/-- Nonempty-`nearZeroCoordFinset` form of the squared kernel expectation localization bound for
`b > 0` and `M ≥ max 11 (⌈4 * b⌉₊ + 1)`. -/
theorem sq_norm_integral_perfectCharKernel_le_exp_of_nonempty (ν : ℕ) {b : ℝ} (hb : 0 < b)
    {M : ℕ} (hM : max 11 (⌈4 * b⌉₊ + 1) ≤ M) {x : Fin ν → ℝ}
    (hA : (nearZeroCoordFinset ν M b x).Nonempty) :
    ‖∫ η : ℤ, perfectCharKernel ν x η ∂uniformIccMeasure M‖ ^ 2 ≤
      (ν : ℝ) * (((nearZeroCoordFinset ν M b x).card : ℝ) *
            Real.exp (-(charFunDecayConst b / ((nearZeroCoordFinset ν M b x).card : ℝ)) *
              ∑ a ∈ nearZeroCoordFinset ν M b x,
                ((M : ℝ) * reducedCoord (partDiffCoord ν x a)) ^ 2) +
          ∑ a ∈ (nearZeroCoordFinset ν M b x)ᶜ,
            min (Real.pi / |(M : ℝ) * reducedCoord (partDiffCoord ν x a)|) b⁻¹ ^ 2) := by
  obtain ⟨hM11, h4b⟩ := eleven_le_and_four_mul_le hM
  exact (sq_norm_integral_perfectCharKernel_le_split ν (by omega) hb (by linarith) x).trans
    (mul_le_mul_of_nonneg_left
      (add_le_add (sum_nearZeroCoordFinset_sq_le_of_nonempty hb hM hA) le_rfl) (Nat.cast_nonneg ν))

/-- Unconditional form of the squared kernel expectation bound: when
`nearZeroCoordFinset ν M b x = ∅`, the prefactor `card = 0` annihilates the exponential term,
matching the piecewise zero convention for every `x : Fin ν → ℝ`. -/
theorem sq_norm_integral_perfectCharKernel_le_card_mul_exp (ν : ℕ) {b : ℝ} (hb : 0 < b) {M : ℕ}
    (hM : max 11 (⌈4 * b⌉₊ + 1) ≤ M) (x : Fin ν → ℝ) :
    ‖∫ η : ℤ, perfectCharKernel ν x η ∂uniformIccMeasure M‖ ^ 2 ≤
      (ν : ℝ) * (((nearZeroCoordFinset ν M b x).card : ℝ) *
            Real.exp (-(charFunDecayConst b / ((nearZeroCoordFinset ν M b x).card : ℝ)) *
              ∑ a ∈ nearZeroCoordFinset ν M b x,
                ((M : ℝ) * reducedCoord (partDiffCoord ν x a)) ^ 2) +
          ∑ a ∈ (nearZeroCoordFinset ν M b x)ᶜ,
            min (Real.pi / |(M : ℝ) * reducedCoord (partDiffCoord ν x a)|) b⁻¹ ^ 2) := by
  by_cases hA : (nearZeroCoordFinset ν M b x).Nonempty
  · exact sq_norm_integral_perfectCharKernel_le_exp_of_nonempty ν hb hM hA
  · obtain ⟨hM11, h4b⟩ := eleven_le_and_four_mul_le hM
    have hs := sq_norm_integral_perfectCharKernel_le_split ν (M := M) (by omega) hb (by linarith) x
    simpa [Finset.not_nonempty_iff_eq_empty.mp hA] using hs

/-- Combined two-step localization theorem for `‖𝔼[perfectCharKernel ν x X]‖ ^ 2`: for every
`b > 0`, there exists `M₀ ≥ 1` such that for all `M ≥ M₀`, `ν : ℕ`, and `x : Fin ν → ℝ`, both
the Cauchy–Schwarz split inequality and the piecewise exponential decay bound hold. -/
theorem exists_nat_sq_norm_integral_perfectCharKernel_le {b : ℝ} (hb : 0 < b) :
    ∃ M₀ : ℕ, 1 ≤ M₀ ∧ ∀ M ≥ M₀, ∀ (ν : ℕ) (x : Fin ν → ℝ),
      ‖∫ η : ℤ, perfectCharKernel ν x η ∂uniformIccMeasure M‖ ^ 2 ≤
        (ν : ℝ) * ((∑ a ∈ nearZeroCoordFinset ν M b x,
              ‖uniformIccCharFun M (reducedCoord (partDiffCoord ν x a))‖ ^ 2) +
            ∑ a ∈ (nearZeroCoordFinset ν M b x)ᶜ,
              min (Real.pi / |(M : ℝ) * reducedCoord (partDiffCoord ν x a)|) b⁻¹ ^ 2) ∧
      (ν : ℝ) * ((∑ a ∈ nearZeroCoordFinset ν M b x,
              ‖uniformIccCharFun M (reducedCoord (partDiffCoord ν x a))‖ ^ 2) +
            ∑ a ∈ (nearZeroCoordFinset ν M b x)ᶜ,
              min (Real.pi / |(M : ℝ) * reducedCoord (partDiffCoord ν x a)|) b⁻¹ ^ 2) ≤
        (ν : ℝ) * ((if (nearZeroCoordFinset ν M b x).Nonempty then
              ((nearZeroCoordFinset ν M b x).card : ℝ) *
                Real.exp (-(charFunDecayConst b / ((nearZeroCoordFinset ν M b x).card : ℝ)) *
                  ∑ a ∈ nearZeroCoordFinset ν M b x,
                    ((M : ℝ) * reducedCoord (partDiffCoord ν x a)) ^ 2)
            else 0) +
            ∑ a ∈ (nearZeroCoordFinset ν M b x)ᶜ,
              min (Real.pi / |(M : ℝ) * reducedCoord (partDiffCoord ν x a)|) b⁻¹ ^ 2) := by
  refine ⟨max 11 (⌈4 * b⌉₊ + 1), le_trans (by decide : 1 ≤ 11) (le_max_left _ _), fun M hM ν x ↦ ?_⟩
  obtain ⟨hM11, h4b⟩ := eleven_le_and_four_mul_le hM
  refine ⟨sq_norm_integral_perfectCharKernel_le_split ν (by omega) hb (by linarith) x,
    mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (Nat.cast_nonneg ν)⟩
  split_ifs with hA
  · exact sum_nearZeroCoordFinset_sq_le_of_nonempty hb hM hA
  · simp [Finset.not_nonempty_iff_eq_empty.mp hA]

/-! ### Concrete sharpness and non-vacuity witnesses -/

/-- Sharpness witness for `2 ≤ M` in `norm_uniformIccCharFun_lt_one` (`‖uniformIccCharFun 1 π‖ = 1`
vs `‖uniformIccCharFun 2 (π / 2)‖ < 1`) and for `fourierCube 3` range bounds at `![π, -π, -π]`. -/
theorem norm_and_fourierCube_sharpness_witness :
    ‖uniformIccCharFun 1 Real.pi‖ = 1 ∧ ‖uniformIccCharFun 2 (Real.pi / 2)‖ < 1 ∧
      (![Real.pi, -Real.pi, -Real.pi] : Fin 3 → ℝ) ∈ fourierCube 3 ∧
      nearestEvenPiMultiple (partDiffCoord 3 (![Real.pi, -Real.pi, -Real.pi]) 0) = 4 := by
  refine ⟨?_, norm_uniformIccCharFun_lt_one (by decide) (by positivity)
    (by rw [abs_of_pos (by positivity)]; linarith [Real.pi_pos]), ?_, ?_⟩
  · rw [uniformIccCharFun_eq_sum, show Finset.Icc (1 : ℤ) (1 : ℕ) = {1} by decide,
      Finset.sum_singleton]; simp [mul_comm]
  · rw [mem_fourierCube_iff]; intro a
    fin_cases a <;> constructor <;> simp <;> linarith [Real.pi_pos]
  · rw [show partDiffCoord 3 (![Real.pi, -Real.pi, -Real.pi]) 0 = 4 * Real.pi by
      simp [partDiffCoord_def, Fin.sum_univ_three]; ring]
    exact (eq_nearestEvenPiMultiple_of_abs_lt_pi ⟨2, rfl⟩ (by norm_num [Real.pi_pos])).symm

/-- Joint non-vacuity witness at `ν = 3, M = 12, b = 2, x = ![π / 24, 0, 0]`. -/
theorem charFunBounds_localization_witness :
    let x : Fin 3 → ℝ := ![Real.pi / 24, 0, 0]
    x ∈ fourierCube 3 ∧ (nearZeroCoordFinset 3 12 2 x).Nonempty ∧
      ‖∫ η : ℤ, perfectCharKernel 3 x η ∂uniformIccMeasure 12‖ < 3 ∧
      ‖∫ η : ℤ, perfectCharKernel 3 x η ∂uniformIccMeasure 12‖ ^ 2 ≤
        3 * (((nearZeroCoordFinset 3 12 2 x).card : ℝ) *
              Real.exp (-(charFunDecayConst 2 / ((nearZeroCoordFinset 3 12 2 x).card : ℝ)) *
                ∑ a ∈ nearZeroCoordFinset 3 12 2 x,
                  ((12 : ℝ) * reducedCoord (partDiffCoord 3 x a)) ^ 2) +
            ∑ a ∈ (nearZeroCoordFinset 3 12 2 x)ᶜ,
              min (Real.pi / |(12 : ℝ) * reducedCoord (partDiffCoord 3 x a)|) 2⁻¹ ^ 2) := by
  intro x
  have hx : x ∈ fourierCube 3 := by
    rw [mem_fourierCube_iff]; intro a
    fin_cases a <;> constructor <;> simp [x] <;> linarith [Real.pi_pos]
  have hz0 : reducedCoord (partDiffCoord 3 x 0) = Real.pi / 12 := by
    rw [show partDiffCoord 3 x 0 = Real.pi / 12 by
      simp [x, partDiffCoord_def, Fin.sum_univ_three]; ring]
    simpa using reducedCoord_eq_sub_of_abs_lt_pi Even.zero (by
      simp only [Int.cast_zero, zero_mul, sub_zero, abs_of_pos (by positivity : 0 < Real.pi / 12)]
      linarith [Real.pi_pos])
  have hne : (nearZeroCoordFinset 3 12 2 x).Nonempty := ⟨0, by
    rw [mem_nearZeroCoordFinset_iff, hz0, abs_of_pos (by positivity : 0 < Real.pi / 12)]
    linarith [two_mul_le_charFunCutoff (b := 2) (M := 12) (by norm_num) (by norm_num),
      Real.pi_le_four]⟩
  have hM : max 11 (⌈4 * (2 : ℝ)⌉₊ + 1) ≤ 12 := by rw [show ⌈4 * (2 : ℝ)⌉₊ = 8 by norm_num]; decide
  exact ⟨hx, hne, norm_integral_perfectCharKernel_lt_of_exists_reducedCoord_ne_zero (M := 12)
    (by decide) ⟨0, by rw [hz0]; positivity⟩,
    by simpa using sq_norm_integral_perfectCharKernel_le_exp_of_nonempty 3 (by norm_num) hM hne⟩

end Papers.arxiv_2210_00656
