module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Amodio, L. Brugnano, F. Iavernaro, "A
   note on a stable algorithm for computing the fractional integrals of orthogonal polynomials",
   arXiv:2205.11182, https://arxiv.org/abs/2205.11182, DOI:
   https://doi.org/10.1016/j.aml.2022.108338. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.LegendreProjection
public import Papers.arxiv_2205_11182.Defs
public import Papers.arxiv_2205_11182.RecurrenceAlgorithms

import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.AdditionTheorem
import Mathlib.Topology.Algebra.Polynomial

/-!
# Shifted and Scaled Orthonormal Legendre Polynomials and Fractional Integrals

Formalizes Sections 1–2 of P. Amodio, L. Brugnano, and F. Iavernaro, *"A note on a stable algorithm
for computing the fractional integrals of orthogonal polynomials"* (`arXiv:2205.11182v1`,
`threterm_new.tex`) for the orthonormal shifted Legendre basis on
$[0, 1]$, proved under standard Lean axioms:

- `legendreUnitMeasure`: unit Lebesgue orthogonality measure $\mathrm{d}c$ restricted to $[0, 1]$.
- `shiftedScaledLegendre`: $L^2([0, 1])$-orthonormal shifted Legendre polynomials
  $P_j(c) = (-1)^j \sqrt{2j + 1}\,\widetilde{P}_j(c)$, pointwise evaluations, degree, positive
  leading coefficient, orthonormality, and `isThreeTermOrthonormalSystem_shiftedScaledLegendre`.
- `legendreRecurrenceA`, `legendreRecurrenceB`, `legendreRecurrenceD`: explicit three-term
  recurrence parameters (`\label{legen}`) and `shiftedScaledLegendre_eq_threeTermPoly`.
- `legendreFracIntCoeff`: canonical fractional-integral coefficients (`\label{legint}`), closed-form
  series `riemannLiouvilleIntegral_shiftedScaledLegendre`, generalized Horner evaluation
  `fractionalHorner_legendreFracIntCoeff_eq`, and three-vector equivalence
  `fracIntThreeVec_legendre_eq_fractionalHorner`.
-/

public section

namespace Papers.arxiv_2205_11182

open MeasureTheory Polynomial Set
open scoped Polynomial ENNReal

private lemma sqrt_four_eq_two : Real.sqrt 4 = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]

/-! ### Unit Lebesgue Measure and Orthonormal Shifted Legendre Basis on `[0, 1]` -/

/-- Unit Lebesgue orthogonality measure $\mathrm{d}c$ restricted to $[0, 1]$. -/
noncomputable def legendreUnitMeasure : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)

theorem legendreUnitMeasure_def :
    legendreUnitMeasure = volume.restrict (Set.Icc (0 : ℝ) 1) := by rfl

/-- `legendreUnitMeasure` is a finite Borel measure on $\mathbb{R}$. -/
scoped instance instIsFiniteMeasureLegendreUnitMeasure :
    IsFiniteMeasure legendreUnitMeasure where
  measure_univ_lt_top := by
    rw [legendreUnitMeasure_def, Measure.restrict_apply_univ, Real.volume_Icc]
    exact ENNReal.ofReal_lt_top

/-- Total real mass `legendreUnitMeasure.real (Set.Icc 0 1) = 1`. -/
@[simp, grind =] theorem legendreUnitMeasure_real_Icc :
    legendreUnitMeasure.real (Set.Icc 0 1) = 1 := by
  rw [legendreUnitMeasure_def, Measure.real, Measure.restrict_apply_self, Real.volume_Icc]
  norm_num

/-- Integration against `legendreUnitMeasure` equals $\int_0^1 g(c)\,\mathrm{d}c$. -/
theorem integral_legendreUnitMeasure (g : ℝ → ℝ) :
    ∫ c, g c ∂legendreUnitMeasure = ∫ c in (0 : ℝ)..1, g c := by
  rw [legendreUnitMeasure_def, intervalIntegral.integral_of_le zero_le_one,
    integral_Icc_eq_integral_Ioc]

/-- Shifted and scaled Legendre polynomial $P_j(X) = (-1)^j \sqrt{2j + 1}\,\widetilde{P}_j(X)$. -/
noncomputable def shiftedScaledLegendre (j : ℕ) : ℝ[X] :=
  C ((-1 : ℝ) ^ j * Real.sqrt (2 * (j : ℝ) + 1)) * (shiftedLegendre j).map (Int.castRingHom ℝ)

theorem shiftedScaledLegendre_def (j : ℕ) :
    shiftedScaledLegendre j =
      C ((-1 : ℝ) ^ j * Real.sqrt (2 * (j : ℝ) + 1)) *
        (shiftedLegendre j).map (Int.castRingHom ℝ) := by rfl

/-- Degree-$0$ shifted scaled Legendre polynomial $P_0(X) = 1$. -/
@[simp, grind =] theorem shiftedScaledLegendre_zero : shiftedScaledLegendre 0 = 1 := by
  rw [shiftedScaledLegendre_def]
  simp

/-- Pointwise evaluation of `shiftedScaledLegendre j` equals `shiftedLegendreOrthonormal j`. -/
theorem eval_shiftedScaledLegendre (j : ℕ) (c : ℝ) :
    (shiftedScaledLegendre j).eval c = shiftedLegendreOrthonormal j c := by
  rw [shiftedScaledLegendre_def, eval_mul, eval_C, ← algebraMap_int_eq, ← eval₂_eq_eval_map,
    ← aeval_def, shiftedLegendre_eval_symm j c, shiftedLegendreOrthonormal_apply, legendre_eval,
    show (1 - (2 * c - 1)) / 2 = 1 - c by ring]
  have hsign : (-1 : ℝ) ^ j * (-1 : ℝ) ^ j = 1 := by rw [← mul_pow]; norm_num
  linear_combination Real.sqrt (2 * (j : ℝ) + 1) * (aeval (1 - c)) (shiftedLegendre j) * hsign

/-- Pointwise evaluation of `shiftedScaledLegendre j` via `Polynomial.legendre j` at $2c - 1$. -/
theorem eval_shiftedScaledLegendre_eq_legendre (j : ℕ) (c : ℝ) :
    (shiftedScaledLegendre j).eval c =
      Real.sqrt (2 * (j : ℝ) + 1) * (Polynomial.legendre j).eval (2 * c - 1) := by
  rw [eval_shiftedScaledLegendre, shiftedLegendreOrthonormal_apply]

/-- Degree of `shiftedScaledLegendre j`. -/
@[simp] theorem natDegree_shiftedScaledLegendre (j : ℕ) :
    (shiftedScaledLegendre j).natDegree = j := by
  have hc : (-1 : ℝ) ^ j * Real.sqrt (2 * (j : ℝ) + 1) ≠ 0 :=
    mul_ne_zero (pow_ne_zero j (by norm_num)) (Real.sqrt_ne_zero'.mpr (by positivity))
  rw [shiftedScaledLegendre_def, natDegree_C_mul hc,
    natDegree_map_eq_of_injective (RingHom.injective_int _), natDegree_shiftedLegendre]

/-- `shiftedScaledLegendre j` has strictly positive leading coefficient. -/
theorem leadingCoeff_shiftedScaledLegendre_pos (j : ℕ) :
    0 < (shiftedScaledLegendre j).leadingCoeff := by
  rw [leadingCoeff, natDegree_shiftedScaledLegendre, shiftedScaledLegendre_def, coeff_C_mul,
    coeff_map, coeff_shiftedLegendre]
  simp only [eq_intCast, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]
  have hsign : (-1 : ℝ) ^ j * (-1 : ℝ) ^ j = 1 := by rw [← mul_pow]; norm_num
  have hch2 : (0 : ℝ) < ((j + j).choose j : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_left j j))
  calc (0 : ℝ) < Real.sqrt (2 * (j : ℝ) + 1) * ((j + j).choose j : ℝ) := by positivity
    _ = (-1 : ℝ) ^ j * Real.sqrt (2 * (j : ℝ) + 1) *
          ((-1 : ℝ) ^ j * (j.choose j : ℝ) * ((j + j).choose j : ℝ)) := by
        rw [show (j.choose j : ℝ) = 1 by simp]
        linear_combination -Real.sqrt (2 * (j : ℝ) + 1) * ((j + j).choose j : ℝ) * hsign

/-- $L^2([0, 1])$ orthonormality of `shiftedScaledLegendre`. -/
theorem integral_eval_shiftedScaledLegendre_mul (i j : ℕ) :
    ∫ c in (0 : ℝ)..1, (shiftedScaledLegendre i).eval c * (shiftedScaledLegendre j).eval c =
      if i = j then 1 else 0 := by
  simp_rw [eval_shiftedScaledLegendre]
  exact integral_shiftedLegendreOrthonormal_mul i j

/-! ### Three-Term Orthonormal System and Recurrence Parameters (`\label{legen}`) -/

/-- Symmetric Jacobi off-diagonal sequence $\beta_k = k / (2\sqrt{4k^2 - 1})$ ($k \ge 1$). -/
noncomputable def legendreJacobiBeta (k : ℕ) : ℝ :=
  if k = 0 then 0 else (k : ℝ) / (2 * Real.sqrt (4 * (k : ℝ) ^ 2 - 1))

theorem legendreJacobiBeta_def (k : ℕ) :
    legendreJacobiBeta k =
      if k = 0 then 0 else (k : ℝ) / (2 * Real.sqrt (4 * (k : ℝ) ^ 2 - 1)) := by rfl

private lemma integral_eval_sq_pos_legendreUnitMeasure {q : ℝ[X]} (hq : q ≠ 0) :
    0 < ∫ c, q.eval c ^ 2 ∂legendreUnitMeasure := by
  have hcont : Continuous fun c ↦ q.eval c ^ 2 := by fun_prop
  have hint : Integrable (fun c ↦ q.eval c ^ 2) legendreUnitMeasure := by
    rw [legendreUnitMeasure_def]
    exact hcont.integrableOn_Icc
  rw [integral_pos_iff_support_of_nonneg (fun _ ↦ sq_nonneg _) hint]
  by_contra h0
  push Not at h0
  have hz := nonpos_iff_eq_zero.mp h0
  rw [legendreUnitMeasure_def, Measure.restrict_apply (measurableSet_support hcont.measurable)]
    at hz
  classical
  have hsub : Set.Icc (0 : ℝ) 1 \ (q.roots.toFinset : Set ℝ) ⊆
      Function.support (fun c ↦ q.eval c ^ 2) ∩ Set.Icc (0 : ℝ) 1 := fun c ⟨hcIcc, hcr⟩ ↦
    ⟨Function.mem_support.mpr fun hev ↦ hcr <| Finset.mem_coe.mpr <|
      Multiset.mem_toFinset.mpr <| (mem_roots hq).mpr <| sq_eq_zero_iff.mp hev, hcIcc⟩
  have hmono := measure_mono (μ := (volume : Measure ℝ)) hsub
  rw [hz, measure_sdiff_null ((Finset.finite_toSet _).measure_zero volume), Real.volume_Icc]
    at hmono
  norm_num at hmono

private lemma sqrt_four_mul_sq_sub_one (n : ℕ) :
    Real.sqrt (4 * ((n : ℝ) + 1) ^ 2 - 1) =
      Real.sqrt (2 * (n : ℝ) + 1) * Real.sqrt (2 * (n : ℝ) + 3) := by
  rw [show 4 * ((n : ℝ) + 1) ^ 2 - 1 = (2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 3) by ring,
    Real.sqrt_mul (by positivity)]

/-- `shiftedScaledLegendre` forms a `Polynomial.IsThreeTermOrthonormalSystem` on $[0, 1]$. -/
theorem isThreeTermOrthonormalSystem_shiftedScaledLegendre :
    IsThreeTermOrthonormalSystem 0 1 legendreUnitMeasure shiftedScaledLegendre
      (fun _ ↦ 1 / 2) legendreJacobiBeta := by
  rw [isThreeTermOrthonormalSystem_iff]
  refine ⟨zero_lt_one, ?_, ?_, fun _ hq ↦ integral_eval_sq_pos_legendreUnitMeasure hq,
    fun k ↦ ⟨natDegree_shiftedScaledLegendre k, leadingCoeff_shiftedScaledLegendre_pos k⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [legendreUnitMeasure_def, Measure.restrict_apply measurableSet_Icc.compl, compl_inter_self,
      measure_empty]
  · rw [legendreUnitMeasure_real_Icc]
    exact zero_lt_one
  · intro j k
    rw [integral_legendreUnitMeasure, integral_eval_shiftedScaledLegendre_mul]
  · rw [shiftedScaledLegendre_zero, legendreUnitMeasure_real_Icc, Real.one_rpow, map_one]
  · intro k hk
    have hk_ge : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
    have h4 : (0 : ℝ) < 4 * (k : ℝ) ^ 2 - 1 := by nlinarith
    rw [legendreJacobiBeta_def, ite_eq_right_iff.mpr (by omega)]
    positivity
  · refine Polynomial.funext fun c ↦ ?_
    simp only [shiftedScaledLegendre_zero, mul_one, eval_X, eval_add, eval_mul, eval_C,
      eval_shiftedScaledLegendre_eq_legendre, legendre_one, legendreJacobiBeta_def, one_ne_zero,
      ↓reduceIte, Nat.cast_one]
    norm_num
    have hs3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    field_simp [hs3]
    ring
  · intro k hk
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [Nat.add_sub_cancel]
    refine Polynomial.funext fun c ↦ ?_
    simp only [eval_mul, eval_X, eval_add, eval_C, eval_shiftedScaledLegendre_eq_legendre,
      legendreJacobiBeta_def, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    set P0 := (legendre n).eval (2 * c - 1)
    set P1 := (legendre (n + 1)).eval (2 * c - 1)
    set P2 := (legendre (n + 2)).eval (2 * c - 1)
    have hbonnet := congr_arg (eval (2 * c - 1)) (legendre_three_term_recurrence n)
    simp only [eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_zero] at hbonnet
    have hbonnet' : ((n : ℝ) + 2) * P2 - (2 * (n : ℝ) + 3) * (2 * c - 1) * P1 +
        ((n : ℝ) + 1) * P0 = 0 := by
      simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, P0, P1, P2] using hbonnet
    have hs1 : Real.sqrt (2 * (n : ℝ) + 1) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
    have hs3 : Real.sqrt (2 * (n : ℝ) + 3) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
    have hs5 : Real.sqrt (2 * (n : ℝ) + 5) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
    have hsq2 : Real.sqrt (4 * ((n : ℝ) + 2) ^ 2 - 1) =
        Real.sqrt (2 * (n : ℝ) + 3) * Real.sqrt (2 * (n : ℝ) + 5) := by
      simpa [show 2 * ((n : ℝ) + 1) + 1 = 2 * (n : ℝ) + 3 by ring,
        show 2 * ((n : ℝ) + 1) + 3 = 2 * (n : ℝ) + 5 by ring, add_assoc, one_add_one_eq_two]
        using sqrt_four_mul_sq_sub_one (n + 1)
    rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring,
      show ((n + 2 : ℕ) : ℝ) = (n : ℝ) + 2 by push_cast; ring,
      show 2 * ((n : ℝ) + 1) + 1 = 2 * (n : ℝ) + 3 by ring,
      show 2 * ((n : ℝ) + 2) + 1 = 2 * (n : ℝ) + 5 by ring, sqrt_four_mul_sq_sub_one n, hsq2]
    field_simp [hs1, hs3, hs5]
    rw [sq, Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ) + 3)]
    linear_combination -hbonnet'

/-- Shifted Legendre recurrence parameter $b_j = \sqrt{4 - j^{-2}}$. -/
noncomputable def legendreRecurrenceB (j : ℕ) : ℝ := Real.sqrt (4 - ((j : ℝ) ^ 2)⁻¹)

theorem legendreRecurrenceB_def (j : ℕ) :
    legendreRecurrenceB j = Real.sqrt (4 - ((j : ℝ) ^ 2)⁻¹) := by rfl

/-- Value of `legendreRecurrenceB` at index $0$. -/
@[simp, grind =] theorem legendreRecurrenceB_zero : legendreRecurrenceB 0 = 2 := by
  rw [legendreRecurrenceB_def, show (4 : ℝ) - (((0 : ℕ) : ℝ) ^ 2)⁻¹ = 4 by norm_num,
    sqrt_four_eq_two]

/-- Shifted Legendre recurrence parameter $a_j = 2 b_j$. -/
noncomputable def legendreRecurrenceA (j : ℕ) : ℝ := 2 * legendreRecurrenceB j

theorem legendreRecurrenceA_def (j : ℕ) :
    legendreRecurrenceA j = 2 * legendreRecurrenceB j := by rfl

/-- Value of `legendreRecurrenceA` at index $0$. -/
@[simp, grind =] theorem legendreRecurrenceA_zero : legendreRecurrenceA 0 = 4 := by
  rw [legendreRecurrenceA_def, legendreRecurrenceB_zero]
  norm_num

/-- Shifted Legendre recurrence parameter $d_j$ for $j \ge 2$ ($d_0 = d_1 = 0$). -/
noncomputable def legendreRecurrenceD (j : ℕ) : ℝ :=
  if j ≤ 1 then 0
  else (((j : ℝ) - 1) / (j : ℝ)) * Real.sqrt ((2 * (j : ℝ) + 1) / (2 * (j : ℝ) - 3))

theorem legendreRecurrenceD_def (j : ℕ) :
    legendreRecurrenceD j =
      if j ≤ 1 then 0
      else (((j : ℝ) - 1) / (j : ℝ)) * Real.sqrt ((2 * (j : ℝ) + 1) / (2 * (j : ℝ) - 3)) := by rfl

/-- Value of `legendreRecurrenceD` at index $0$. -/
@[simp, grind =] theorem legendreRecurrenceD_zero : legendreRecurrenceD 0 = 0 := by rfl

/-- Value of `legendreRecurrenceD` at index $1$. -/
@[simp, grind =] theorem legendreRecurrenceD_one : legendreRecurrenceD 1 = 0 := by rfl

/-- Formula for `legendreRecurrenceD j` when $j \ge 2$. -/
@[simp, grind =] theorem legendreRecurrenceD_of_two_le {j : ℕ} (hj : 2 ≤ j) :
    legendreRecurrenceD j =
      (((j : ℝ) - 1) / (j : ℝ)) * Real.sqrt ((2 * (j : ℝ) + 1) / (2 * (j : ℝ) - 3)) := by
  rw [legendreRecurrenceD_def, ite_eq_right_iff.mpr (by omega)]

/-- `shiftedScaledLegendre j` equals `threeTermPoly` with `legendreRecurrenceA/B/D`. -/
theorem shiftedScaledLegendre_eq_threeTermPoly (j : ℕ) :
    shiftedScaledLegendre j =
      threeTermPoly legendreRecurrenceA legendreRecurrenceB legendreRecurrenceD j := by
  rw [eq_threeTermPoly_of_isThreeTermOrthonormalSystem
    isThreeTermOrthonormalSystem_shiftedScaledLegendre legendreUnitMeasure_real_Icc j]
  have hb_eq : ∀ k, 1 ≤ k → (1 / 2 : ℝ) / legendreJacobiBeta k = legendreRecurrenceB k := by
    intro k hk
    have hkr : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have h4 : (0 : ℝ) ≤ 4 * (k : ℝ) ^ 2 - 1 := by
      have : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
      nlinarith
    rw [legendreJacobiBeta_def, ite_eq_right_iff.mpr (by omega), legendreRecurrenceB_def,
      show 4 - ((k : ℝ) ^ 2)⁻¹ = (4 * (k : ℝ) ^ 2 - 1) / (k : ℝ) ^ 2 by field_simp [hkr.ne'],
      Real.sqrt_div h4, Real.sqrt_sq hkr.le]
    field_simp [hkr.ne']
  refine threeTermPoly_congr (fun k hk ↦ by rw [legendreRecurrenceA_def, ← hb_eq k hk]; ring)
    hb_eq (fun k hk ↦ ?_) j
  have hkr : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2k3 : (0 : ℝ) < 2 * (k : ℝ) - 3 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have h2k1 : (0 : ℝ) < 2 * (k : ℝ) - 1 := by linarith
  have h2kp1 : (0 : ℝ) < 2 * (k : ℝ) + 1 := by linarith
  rw [ite_eq_right_iff.mpr (by omega), legendreRecurrenceD_of_two_le hk, legendreJacobiBeta_def,
    legendreJacobiBeta_def, ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
    show ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 by rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one],
    show 4 * (k : ℝ) ^ 2 - 1 = (2 * (k : ℝ) - 1) * (2 * (k : ℝ) + 1) by ring,
    Real.sqrt_mul h2k1.le,
    show 4 * ((k : ℝ) - 1) ^ 2 - 1 = (2 * (k : ℝ) - 3) * (2 * (k : ℝ) - 1) by ring,
    Real.sqrt_mul h2k3.le, Real.sqrt_div h2kp1.le]
  set s1 := Real.sqrt (2 * (k : ℝ) - 1)
  set s3 := Real.sqrt (2 * (k : ℝ) - 3)
  set s5 := Real.sqrt (2 * (k : ℝ) + 1)
  have hs1 : s1 ≠ 0 := Real.sqrt_ne_zero'.mpr h2k1
  have hs3 : s3 ≠ 0 := Real.sqrt_ne_zero'.mpr h2k3
  have hs5 : s5 ≠ 0 := Real.sqrt_ne_zero'.mpr h2kp1
  field_simp [hkr.ne', (sub_pos.mpr (by exact_mod_cast hk : (1 : ℝ) < k)).ne', hs1, hs3, hs5]

/-! ### Fractional Integrals of Shifted Scaled Legendre Polynomials (`\label{legint}`) -/

/-- Canonical-basis fractional-integral coefficient sequence of `shiftedScaledLegendre j`. -/
noncomputable def legendreFracIntCoeff (α : ℝ) (j i : ℕ) : ℝ :=
  Real.sqrt (2 * (j : ℝ) + 1) * ((-1 : ℝ) ^ (j - i) * ((Nat.factorial (j + i) : ℝ) /
    ((Nat.factorial (j - i) : ℝ) * (Nat.factorial i : ℝ) * Real.Gamma (α + (i : ℝ) + 1))))

theorem legendreFracIntCoeff_def (α : ℝ) (j i : ℕ) :
    legendreFracIntCoeff α j i =
      Real.sqrt (2 * (j : ℝ) + 1) * ((-1 : ℝ) ^ (j - i) * ((Nat.factorial (j + i) : ℝ) /
        ((Nat.factorial (j - i) : ℝ) * (Nat.factorial i : ℝ) *
          Real.Gamma (α + (i : ℝ) + 1)))) := by rfl

private lemma canonicalFracIntCoeff_shiftedScaledLegendre_eq (α : ℝ) {j i : ℕ} (hij : i ≤ j) :
    canonicalFracIntCoeff (shiftedScaledLegendre j) α i = legendreFracIntCoeff α j i := by
  rw [canonicalFracIntCoeff_def, legendreFracIntCoeff_def, shiftedScaledLegendre_def, coeff_C_mul,
    coeff_map, coeff_shiftedLegendre]
  simp only [eq_intCast, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]
  have hsign : (-1 : ℝ) ^ j * (-1 : ℝ) ^ i = (-1 : ℝ) ^ (j - i) := by
    conv_lhs => rw [← Nat.sub_add_cancel hij]
    rw [pow_add, mul_assoc, ← mul_pow]
    norm_num
  have hcomb_nat : j.choose i * (j + i).choose j * i.factorial *
      ((j - i).factorial * i.factorial) = (j + i).factorial := by
    have h1 := Nat.choose_mul_factorial_mul_factorial hij
    have h2 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right j i)
    rw [Nat.add_sub_cancel_left] at h2
    calc j.choose i * (j + i).choose j * i.factorial * ((j - i).factorial * i.factorial)
        = (j + i).choose j * (j.choose i * i.factorial * (j - i).factorial) * i.factorial := by
          ring
      _ = (j + i).factorial := by rw [h1, h2]
  have hcomb : (j.choose i : ℝ) * ((j + i).choose j : ℝ) * (i.factorial : ℝ) =
      ((j + i).factorial : ℝ) / (((j - i).factorial : ℝ) * (i.factorial : ℝ)) := by
    rw [eq_div_iff (by positivity : (((j - i).factorial : ℝ) * (i.factorial : ℝ)) ≠ 0)]
    exact_mod_cast hcomb_nat
  calc (-1 : ℝ) ^ j * Real.sqrt (2 * (j : ℝ) + 1) *
          ((-1 : ℝ) ^ i * (j.choose i : ℝ) * ((j + i).choose j : ℝ)) *
          ((i.factorial : ℝ) / Real.Gamma (α + (i : ℝ) + 1))
      = Real.sqrt (2 * (j : ℝ) + 1) * ((-1 : ℝ) ^ j * (-1 : ℝ) ^ i) *
          ((j.choose i : ℝ) * ((j + i).choose j : ℝ) * (i.factorial : ℝ)) /
          Real.Gamma (α + (i : ℝ) + 1) := by ring
    _ = Real.sqrt (2 * (j : ℝ) + 1) * ((-1 : ℝ) ^ (j - i) * (((j + i).factorial : ℝ) /
          (((j - i).factorial : ℝ) * (i.factorial : ℝ) * Real.Gamma (α + (i : ℝ) + 1)))) := by
        simp only [hsign, hcomb, div_eq_mul_inv, mul_inv]
        ring

/-- Closed-form expansion of $I_{0^+}^\alpha P_j(c)$ for `shiftedScaledLegendre j`. -/
theorem riemannLiouvilleIntegral_shiftedScaledLegendre {α c : ℝ} (hα : 0 < α) (hc : 0 ≤ c)
    (j : ℕ) : riemannLiouvilleIntegral α 0 (fun x ↦ (shiftedScaledLegendre j).eval x) c =
      Real.sqrt (2 * (j : ℝ) + 1) * ∑ i ∈ Finset.range (j + 1), (-1 : ℝ) ^ (j - i) *
        ((Nat.factorial (j + i) : ℝ) / ((Nat.factorial (j - i) : ℝ) * (Nat.factorial i : ℝ) *
          Real.Gamma (α + (i : ℝ) + 1))) * c ^ ((i : ℝ) + α) := by
  rw [riemannLiouvilleIntegral_eval_eq_sum hα hc (natDegree_shiftedScaledLegendre j).le,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [canonicalFracIntCoeff_shiftedScaledLegendre_eq α
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)), legendreFracIntCoeff_def]
  ring

/-- Generalized Horner evaluation of `legendreFracIntCoeff α j` equals $I_{0^+}^\alpha P_j(c)$. -/
theorem fractionalHorner_legendreFracIntCoeff_eq {α c : ℝ} (hα : 0 < α) (hc : 0 ≤ c) (j : ℕ) :
    fractionalHorner (legendreFracIntCoeff α j) j α c =
      riemannLiouvilleIntegral α 0 (fun x ↦ (shiftedScaledLegendre j).eval x) c := by
  rw [fractionalHorner_eq_sum hα hc,
    riemannLiouvilleIntegral_eval_eq_sum hα hc (natDegree_shiftedScaledLegendre j).le]
  exact Finset.sum_congr rfl fun i hi ↦ by
    rw [canonicalFracIntCoeff_shiftedScaledLegendre_eq α
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]

/-- Equivalence of `fracIntThreeVec` and `fractionalHorner` on `shiftedScaledLegendre`. -/
theorem fracIntThreeVec_legendre_eq_fractionalHorner {s : ℕ} {α c : ℝ} (hα : 0 < α) (hc : 0 ≤ c)
    (j : Fin (s + 1)) : fracIntThreeVec legendreRecurrenceA legendreRecurrenceB legendreRecurrenceD
      s α c j = fractionalHorner (legendreFracIntCoeff α j) j α c ∧
      fractionalHorner (legendreFracIntCoeff α j) j α c =
        riemannLiouvilleIntegral α 0 (fun x ↦ (shiftedScaledLegendre j).eval x) c := by
  have hhorner := fractionalHorner_legendreFracIntCoeff_eq hα hc j
  refine ⟨?_, hhorner⟩
  rw [fracIntThreeVec_eq_riemannLiouvilleIntegral hα hc j,
    ← shiftedScaledLegendre_eq_threeTermPoly, hhorner]

end Papers.arxiv_2205_11182

end
