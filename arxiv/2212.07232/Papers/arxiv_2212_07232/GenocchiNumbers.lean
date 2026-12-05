module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bishal Deb, Alan D. Sokal, "Classical
   continued fractions for some multivariate polynomials generalizing the Genocchi and median
   Genocchi numbers", arXiv:2212.07232, https://arxiv.org/abs/2212.07232, DOI:
   https://doi.org/10.1016/j.aam.2024.102756. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.FelPolynomial.Identities
public import PaperLib.NumberTheory.BernoulliPolynomial.Genocchi
public import Papers.arxiv_2212_07232.Flajolet

/-!
# Euler, Genocchi, and Median Genocchi Numbers and Classical Continued Fractions

Formalizes Subsections 2.4--2.6 (L1362--1805) of Deb and Sokal (`arXiv:2212.07232v1`) under
standard Lean axioms:

* **§2.4**: `augmentedEuler`,
  `X_mul_eulerZigzagSeries`, `secant_sFraction`, `secant_sFraction_int`, `tangent_sFraction`,
  `tangent_sFraction_int`.
* **§2.5--2.6**:
  `seidelTriangle`, `unsignedGenocchi`, `medianGenocchi`, `genocchiNumber_two_mul_add_two`,
  `four_pow_mul_unsignedGenocchi`, `two_pow_mul_unsignedGenocchi_eq_augmentedEuler`,
  `unsignedGenocchi_pos`, `odd_unsignedGenocchi`, `coeff_two_mul_add_two_X_mul_rescale_tan`,
  `X_mul_rescale_tan_eq_mk_unsignedGenocchi`, Seidel diagonals and row sums,
  `medianGenocchi_eq_sum_unsignedGenocchi`, `four_pow_mul_medianGenocchi`,
  `four_pow_mul_medianGenocchi_eq_sum_eulerZigzag`.
* **Continued fractions**: `genocchiSFracAlpha`, `unsignedGenocchi_sFraction`,
  `unsignedGenocchi_shift_tFraction`, `medianGenocchiSFracAlpha`, `medianGenocchi_sFraction`,
  `medianGenocchi_shift_sFraction`, `medianGenocchi_shift_tFraction`, `medianGenocchiFlatAlpha`,
  `medianGenocchiFlat`, `medianGenocchiFlat_sFraction`, `medianGenocchiFlat_shift_tFraction`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2212_07232

open Combinatorics PowerSeries
open PaperLib.PowerSeries
  (eulerZigzagSeries coeff_eulerZigzagSeries one_add_sin_mul_inv_cos_eq_eulerZigzagSeries)

public section

/-! ### Subsection 2.4: Euler numbers, augmented Euler numbers, and secant/tangent S-fractions -/

/-- Augmented Euler number `E^\sharp_n = (n + 1) E_n`. -/
def augmentedEuler (n : ℕ) : ℕ := (n + 1) * Nat.eulerZigzag n

/-- Definitional formula for `augmentedEuler`. -/
theorem augmentedEuler_def (n : ℕ) : augmentedEuler n = (n + 1) * Nat.eulerZigzag n := by rfl

@[simp] theorem augmentedEuler_zero : augmentedEuler 0 = 1 := by simp [augmentedEuler_def]
@[simp] theorem augmentedEuler_one : augmentedEuler 1 = 2 := by simp [augmentedEuler_def]

/-- Exponential generating function coefficient `[X^{n+1}] (X * eulerZigzagSeries R)`. -/
theorem coeff_succ_X_mul_eulerZigzagSeries {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) :
    coeff (n + 1) (X * eulerZigzagSeries R) =
      algebraMap ℚ R ((augmentedEuler n : ℚ) / ((n + 1).factorial : ℚ)) := by
  rw [coeff_succ_X_mul, coeff_eulerZigzagSeries, augmentedEuler_def]
  congr 1; rw [Nat.factorial_succ]; push_cast
  field_simp [show (n : ℚ) + 1 ≠ 0 by positivity, show (n.factorial : ℚ) ≠ 0 by positivity]

/-- Exponential generating function `X * (sec X + tan X) = ∑ E^\sharp_n X^{n+1} / (n + 1)!`. -/
theorem X_mul_eulerZigzagSeries (R : Type*) [CommRing R] [Algebra ℚ R] :
    X * eulerZigzagSeries R =
      PowerSeries.mk fun n ↦
        if n = 0 then 0 else algebraMap ℚ R ((augmentedEuler (n - 1) : ℚ) / (n.factorial : ℚ)) := by
  ext (_ | n)
  · simp
  · rw [coeff_succ_X_mul_eulerZigzagSeries, coeff_mk,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero n)), Nat.add_sub_cancel]

private noncomputable def secS : ℚ⟦X⟧ := Ring.inverse (PowerSeries.cos ℚ)
private noncomputable def tanS : ℚ⟦X⟧ := PowerSeries.sin ℚ * secS

private theorem complex_cos_sin_exp :
    PowerSeries.cos ℂ =
      C (1 / 2 : ℂ) * (rescale Complex.I (exp ℂ) + rescale (-Complex.I) (exp ℂ)) ∧
    PowerSeries.sin ℂ =
      C (-Complex.I / 2 : ℂ) * (rescale Complex.I (exp ℂ) - rescale (-Complex.I) (exp ℂ)) := by
  constructor <;> ext n <;>
    simp only [PowerSeries.cos, PowerSeries.sin, coeff_mk, coeff_C_mul, map_add, map_sub,
      coeff_rescale, coeff_exp, map_div₀, map_one, map_pow, map_neg, map_natCast] <;>
    rw [show (-Complex.I) ^ n = (-1 : ℂ) ^ n * Complex.I ^ n by rw [← mul_pow, neg_one_mul]] <;>
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨m, rfl⟩ h), show m + m = 2 * m by omega,
      show (2 * m) / 2 = m by omega, (even_two_mul m).neg_one_pow, pow_mul, Complex.I_sq]; ring
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.not_even_two_mul_add_one m)),
      (odd_two_mul_add_one m).neg_one_pow]; ring
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨m, rfl⟩ h),
      (show Even (m + m) from ⟨m, rfl⟩).neg_one_pow]; ring
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.not_even_two_mul_add_one m)),
      (odd_two_mul_add_one m).neg_one_pow, show (2 * m + 1) / 2 = m by omega, pow_succ, pow_mul,
      Complex.I_sq]
    linear_combination (-1 : ℂ) ^ m / ((2 * m + 1).factorial : ℂ) * Complex.I_sq

private theorem derivative_C_mul_rat (c : ℚ) (f : ℚ⟦X⟧) : d⁄dX (C c * f) = C c * d⁄dX f := by
  rw [Derivation.leibniz, derivative_C, smul_eq_mul, smul_eq_mul, mul_zero, add_zero]

private theorem trig_basic :
    constantCoeff (PowerSeries.cos ℚ) = 1 ∧ constantCoeff (PowerSeries.sin ℚ) = 0 ∧
    PowerSeries.cos ℚ * secS = 1 ∧ constantCoeff secS = 1 ∧ constantCoeff tanS = 0 ∧
    d⁄dX (PowerSeries.sin ℚ) = PowerSeries.cos ℚ ∧
    d⁄dX (PowerSeries.cos ℚ) = -PowerSeries.sin ℚ ∧
    PowerSeries.cos ℚ ^ 2 + PowerSeries.sin ℚ ^ 2 = 1 ∧
    d⁄dX secS = tanS * secS ∧ secS ^ 2 = 1 + tanS ^ 2 ∧ d⁄dX tanS = secS ^ 2 := by
  have hmap : ∀ f g : ℚ⟦X⟧, map (algebraMap ℚ ℂ) f = map (algebraMap ℚ ℂ) g → f = g := fun f g h ↦
    PowerSeries.ext fun n ↦ (algebraMap ℚ ℂ).injective (by
      simpa [coeff_map] using congrArg (coeff n) h)
  have hmd : ∀ f : ℚ⟦X⟧, map (algebraMap ℚ ℂ) (d⁄dX f) = d⁄dX (map (algebraMap ℚ ℂ) f) := fun f ↦ by
    ext n; simp [coeff_map, coeff_derivative]
  let e1 := rescale Complex.I (exp ℂ); let e2 := rescale (-Complex.I) (exp ℂ)
  have he12 : e1 * e2 = 1 := by
    rw [exp_mul_exp_eq_exp_add, add_neg_cancel, rescale_zero]; simp
  have hde1 : d⁄dX e1 = C Complex.I * e1 := by rw [derivative_rescale, derivative_exp]
  have hde2 : d⁄dX e2 = -C Complex.I * e2 := by rw [derivative_rescale, derivative_exp, map_neg]
  have hds : d⁄dX (PowerSeries.sin ℚ) = PowerSeries.cos ℚ := hmap _ _ <| by
    rw [hmd, map_sin, map_cos, complex_cos_sin_exp.2, complex_cos_sin_exp.1, Derivation.leibniz,
      derivative_C, smul_eq_mul, smul_eq_mul, mul_zero, add_zero, map_sub, hde1, hde2]
    have hI : C (-Complex.I / 2 : ℂ) * C Complex.I = C (1 / 2 : ℂ) := by
      rw [← map_mul]; congr 1; rw [show -Complex.I / 2 * Complex.I = -(Complex.I ^ 2) / 2 by ring,
        Complex.I_sq]; norm_num
    linear_combination (e1 + e2) * hI
  have hdc : d⁄dX (PowerSeries.cos ℚ) = -PowerSeries.sin ℚ := hmap _ _ <| by
    rw [hmd, map_neg, map_cos, map_sin, complex_cos_sin_exp.1, complex_cos_sin_exp.2,
      Derivation.leibniz, derivative_C, smul_eq_mul, smul_eq_mul, mul_zero, add_zero, map_add,
      hde1, hde2]
    have hI : C (1 / 2 : ℂ) * C Complex.I = -C (-Complex.I / 2 : ℂ) := by
      rw [← map_mul, ← map_neg]; congr 1; ring
    linear_combination (e1 - e2) * hI
  have hpy : PowerSeries.cos ℚ ^ 2 + PowerSeries.sin ℚ ^ 2 = 1 := hmap _ _ <| by
    rw [map_add, map_pow, map_pow, map_one, map_cos, map_sin, complex_cos_sin_exp.1,
      complex_cos_sin_exp.2]
    have h1 : C (1 / 2 : ℂ) ^ 2 + C (-Complex.I / 2 : ℂ) ^ 2 = 0 := by
      rw [← map_pow, ← map_pow, ← map_add, show (1 / 2 : ℂ) ^ 2 + (-Complex.I / 2) ^ 2 =
        (1 + Complex.I ^ 2) / 4 by ring, Complex.I_sq]; simp
    have h2 : C (1 / 2 : ℂ) ^ 2 - C (-Complex.I / 2 : ℂ) ^ 2 = C (1 / 2 : ℂ) := by
      rw [← map_pow, ← map_pow, ← map_sub, show (1 / 2 : ℂ) ^ 2 - (-Complex.I / 2) ^ 2 =
        (1 - Complex.I ^ 2) / 4 by ring, Complex.I_sq]; norm_num
    have h3 : (2 : ℂ⟦X⟧) * C (1 / 2 : ℂ) = 1 := by
      rw [← map_ofNat C 2, ← map_mul]; norm_num
    linear_combination (e1 ^ 2 + e2 ^ 2) * h1 + (2 * e1 * e2) * h2 + (2 * C (1 / 2 : ℂ)) * he12 + h3
  have hc0 : constantCoeff (PowerSeries.cos ℚ) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, PowerSeries.cos, coeff_mk]; simp
  have hs0 : constantCoeff (PowerSeries.sin ℚ) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, PowerSeries.sin, coeff_mk]; simp
  have hu : IsUnit (PowerSeries.cos ℚ) := isUnit_iff_constantCoeff.mpr (hc0 ▸ isUnit_one)
  have hcs : PowerSeries.cos ℚ * secS = 1 := Ring.mul_inverse_cancel _ hu
  have hdsec : d⁄dX secS = tanS * secS := hu.mul_left_cancel <| by
    have h := congrArg (derivative (R := ℚ)) hcs
    rw [Derivation.leibniz, hdc, derivative_one, smul_eq_mul, smul_eq_mul] at h
    dsimp only [tanS]; linear_combination h - PowerSeries.sin ℚ * secS * hcs
  have hsec2 : secS ^ 2 = 1 + tanS ^ 2 := (hu.pow 2).mul_left_cancel <| by
    dsimp only [tanS]
    linear_combination (PowerSeries.cos ℚ * secS + 1 -
      PowerSeries.sin ℚ ^ 2 * (PowerSeries.cos ℚ * secS + 1)) * hcs - hpy
  have hdtan : d⁄dX tanS = secS ^ 2 := by
    dsimp only [tanS]; rw [Derivation.leibniz, hds, hdsec, smul_eq_mul, smul_eq_mul, hsec2]
    dsimp only [tanS]; linear_combination hcs
  exact ⟨hc0, hs0, hcs, by simpa [hc0] using congrArg constantCoeff hcs, by simp [tanS, hs0],
    hds, hdc, hpy, hdsec, hsec2, hdtan⟩

private theorem coeff_secS_tanS_parity :
    (∀ n, coeff (2 * n + 1) secS = 0) ∧ (∀ n, coeff (2 * n) tanS = 0) ∧
    (∀ n, coeff (2 * n) secS = (Nat.eulerZigzag (2 * n) : ℚ) / ((2 * n).factorial : ℚ)) ∧
    (∀ n, coeff (2 * n + 1) tanS =
      (Nat.eulerZigzag (2 * n + 1) : ℚ) / ((2 * n + 1).factorial : ℚ)) := by
  have hcos : evalNegHom (PowerSeries.cos ℚ) = PowerSeries.cos ℚ := by
    ext k; rw [evalNegHom, coeff_rescale, PowerSeries.cos, coeff_mk]
    rcases Nat.even_or_odd k with hev | hodd
    · rw [hev.neg_one_pow, one_mul]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.not_even_iff_odd.mpr hodd)), mul_zero]
  have hsin : evalNegHom (PowerSeries.sin ℚ) = -PowerSeries.sin ℚ := by
    ext k; rw [evalNegHom, coeff_rescale, map_neg, PowerSeries.sin, coeff_mk]
    rcases Nat.even_or_odd k with hev | hodd
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hev h), mul_zero, neg_zero]
    · rw [hodd.neg_one_pow]; ring
  have hu : IsUnit (PowerSeries.cos ℚ) := isUnit_iff_constantCoeff.mpr (trig_basic.1 ▸ isUnit_one)
  have hsec : evalNegHom secS = secS := hu.mul_left_cancel <| by
    have hm := congrArg evalNegHom trig_basic.2.2.1
    rwa [map_mul, hcos, map_one, ← trig_basic.2.2.1] at hm
  have htan : evalNegHom tanS = -tanS := by dsimp only [tanS]; rw [map_mul, hsin, hsec, neg_mul]
  have hso : ∀ n, coeff (2 * n + 1) secS = 0 := fun n ↦ by
    have hc := congrArg (coeff (2 * n + 1)) hsec
    rw [evalNegHom, coeff_rescale, (odd_two_mul_add_one n).neg_one_pow] at hc; linarith
  have hte : ∀ n, coeff (2 * n) tanS = 0 := fun n ↦ by
    have hc := congrArg (coeff (2 * n)) htan
    rw [evalNegHom, coeff_rescale, (even_two_mul n).neg_one_pow, one_mul, map_neg] at hc; linarith
  have hsplit : (1 + PowerSeries.sin ℚ) * Ring.inverse (PowerSeries.cos ℚ) = secS + tanS := by
    dsimp only [secS, tanS]; ring
  refine ⟨hso, hte, fun n ↦ ?_, fun n ↦ ?_⟩
  · have h := congrArg (coeff (2 * n)) (one_add_sin_mul_inv_cos_eq_eulerZigzagSeries ℚ)
    rwa [hsplit, map_add, hte, add_zero, coeff_eulerZigzagSeries,
      Algebra.algebraMap_self, RingHom.id_apply] at h
  · have h := congrArg (coeff (2 * n + 1)) (one_add_sin_mul_inv_cos_eq_eulerZigzagSeries ℚ)
    rwa [hsplit, map_add, hso, zero_add, coeff_eulerZigzagSeries,
      Algebra.algebraMap_self, RingHom.id_apply] at h

private theorem sFraction_of_deriv_dyck {F : ℕ → ℚ⟦X⟧} {b : ℕ → ℚ}
    (hc0 : constantCoeff (F 0) = 1) (hcs : ∀ k, constantCoeff (F (k + 1)) = 0)
    (hd0 : d⁄dX (F 0) = F 1) (hds : ∀ k, d⁄dX (F (k + 1)) = C (b (k + 1)) * F k + F (k + 2)) :
    (PowerSeries.mk fun n ↦ ((2 * n).factorial : ℚ) * coeff (2 * n) (F 0)) = sFraction b := by
  let Dlin : Module.End ℚ ℚ⟦X⟧ := (PowerSeries.derivative (R := ℚ)).toLinearMap
  have hi : ∀ r (g : ℚ⟦X⟧), (d⁄dX)^[r] g = (Dlin ^ r) g := fun r g ↦ by
    rw [pow_apply_eq_iterate]; rfl
  have hm : ∀ m k, constantCoeff ((d⁄dX)^[m] (F k)) = motzkinWeightSum (fun _ ↦ 0) b m k 0 := by
    intro m; induction m with
    | zero =>
      intro k; rw [Function.iterate_zero_apply, motzkinWeightSum_zero]
      rcases k with _ | k <;> simp [hc0, hcs]
    | succ m ih =>
      intro k; rw [Function.iterate_succ_apply, motzkinWeightSum_succ_left]
      rcases k with _ | k
      · rw [hd0, ih 1]; ring
      · rw [hds k, ← smul_eq_C_mul, hi m, map_add, map_smul, ← hi m, ← hi m,
          ← coeff_zero_eq_constantCoeff_apply, map_add, coeff_smul, smul_eq_mul,
          coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, ih k, ih (k + 2)]
        ring
  have hflaj := (flajolet_dyck_sFraction (fun _ ↦ (1 : ℚ)) b).trans
    (sFraction_congr fun _ ↦ one_mul _)
  rw [← hflaj]; ext n
  rw [coeff_mk, coeff_mk, ← constantCoeff_iterate_derivative, hm (2 * n) 0,
    motzkinWeightSum_zero_left]
  exact Finset.sum_congr rfl fun d _ ↦ (motzkinWeight3_one_left b (fun _ ↦ 0) d.1).symm

/-- **Stieltjes--Rogers--Flajolet secant S-fraction** over `ℚ`. -/
theorem secant_sFraction :
    (PowerSeries.mk fun n ↦ (Nat.eulerZigzag (2 * n) : ℚ)) = sFraction (fun k ↦ (k : ℚ) ^ 2) := by
  let Ψ : ℕ → ℚ⟦X⟧ := fun k ↦ C (k.factorial : ℚ) * (tanS ^ k * secS)
  have hΨ0 : Ψ 0 = secS := by simp [Ψ]
  have hd : ∀ k, d⁄dX (Ψ (k + 1)) = C (((k + 1 : ℕ) : ℚ) ^ 2) * Ψ k + Ψ (k + 2) := fun k ↦ by
    dsimp only [Ψ]
    rw [derivative_C_mul_rat, Derivation.leibniz, derivative_pow, trig_basic.2.2.2.2.2.2.2.2.2.2,
      trig_basic.2.2.2.2.2.2.2.2.2.1, trig_basic.2.2.2.2.2.2.2.2.1, Nat.add_sub_cancel,
      smul_eq_mul, smul_eq_mul, Nat.factorial_succ (k + 1), Nat.factorial_succ k]
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, map_mul, map_pow, map_add, map_natCast,
      map_one]; ring
  have hs := sFraction_of_deriv_dyck (F := Ψ) (b := fun k ↦ (k : ℚ) ^ 2)
    (by simp [hΨ0, trig_basic.2.2.2.1]) (fun k ↦ by simp [Ψ, trig_basic.2.2.2.2.1])
    (by simp [Ψ, trig_basic.2.2.2.2.2.2.2.2.1]) hd
  rw [← hs]; ext n; rw [coeff_mk, coeff_mk, hΨ0, coeff_secS_tanS_parity.2.2.1]
  field_simp [show ((2 * n).factorial : ℚ) ≠ 0 by positivity]

/-- **Stieltjes--Rogers--Flajolet secant S-fraction** over `ℤ`. -/
theorem secant_sFraction_int :
    (PowerSeries.mk fun n ↦ (Nat.eulerZigzag (2 * n) : ℤ)) = sFraction (fun k ↦ (k : ℤ) ^ 2) := by
  ext n; apply Int.cast_injective (α := ℚ)
  have hm := congrArg (coeff n) (map_sFraction (Int.castRingHom ℚ) (fun k ↦ (k : ℤ) ^ 2))
  have hα : (Int.castRingHom ℚ ∘ fun k : ℕ ↦ (k : ℤ) ^ 2) = fun k : ℕ ↦ (k : ℚ) ^ 2 :=
    funext fun k ↦ by simp
  rw [hα, ← secant_sFraction, coeff_map, coeff_mk] at hm; simpa [coeff_mk] using hm.symm

/-- **Stieltjes--Rogers--Flajolet tangent S-fraction** over `ℚ`. -/
theorem tangent_sFraction :
    (PowerSeries.mk fun n ↦ (Nat.eulerZigzag (2 * n + 1) : ℚ)) =
      sFraction (fun k ↦ (k : ℚ) * (k + 1)) := by
  let Φ : ℕ → ℚ⟦X⟧ := fun k ↦ C ((k + 1).factorial : ℚ) * (tanS ^ k * secS ^ 2)
  have hd2 : d⁄dX (secS ^ 2) = C (2 : ℚ) * (tanS * secS ^ 2) := by
    rw [derivative_pow, trig_basic.2.2.2.2.2.2.2.2.1, map_ofNat]; simp only [Nat.cast_ofNat]; ring
  have hd : ∀ k, d⁄dX (Φ (k + 1)) =
      C (((k + 1 : ℕ) : ℚ) * (((k + 1 : ℕ) : ℚ) + 1)) * Φ k + Φ (k + 2) := fun k ↦ by
    dsimp only [Φ]
    rw [derivative_C_mul_rat, Derivation.leibniz, hd2, derivative_pow,
      trig_basic.2.2.2.2.2.2.2.2.2.2, trig_basic.2.2.2.2.2.2.2.2.2.1, Nat.add_sub_cancel,
      smul_eq_mul, smul_eq_mul, Nat.factorial_succ (k + 2), Nat.factorial_succ (k + 1)]
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, map_mul, map_add,
      map_natCast, map_one, map_ofNat]; ring
  have hs := sFraction_of_deriv_dyck (F := Φ) (b := fun k ↦ (k : ℚ) * (k + 1))
    (by simp [Φ, trig_basic.2.2.2.1]) (fun k ↦ by simp [Φ, trig_basic.2.2.2.2.1])
    (by simp [Φ, hd2, show C (2 : ℚ) = (2 : ℚ⟦X⟧) from map_ofNat C 2]) hd
  rw [← hs]; ext n; rw [coeff_mk, coeff_mk]
  have hΦ0 : Φ 0 = d⁄dX tanS := by simp [Φ, trig_basic.2.2.2.2.2.2.2.2.2.2]
  rw [hΦ0, coeff_derivative, coeff_secS_tanS_parity.2.2.2, Nat.factorial_succ (2 * n)]
  push_cast; field_simp [show ((2 * n).factorial : ℚ) ≠ 0 by positivity,
    show (2 * (n : ℚ) + 1) ≠ 0 by positivity]

/-- **Stieltjes--Rogers--Flajolet tangent S-fraction** over `ℤ`. -/
theorem tangent_sFraction_int :
    (PowerSeries.mk fun n ↦ (Nat.eulerZigzag (2 * n + 1) : ℤ)) =
      sFraction (fun k ↦ (k : ℤ) * (k + 1)) := by
  ext n; apply Int.cast_injective (α := ℚ)
  have hm := congrArg (coeff n) (map_sFraction (Int.castRingHom ℚ) (fun k ↦ (k : ℤ) * (k + 1)))
  have hα : (Int.castRingHom ℚ ∘ fun k : ℕ ↦ (k : ℤ) * (k + 1)) =
      fun k : ℕ ↦ (k : ℚ) * (k + 1) := funext fun k ↦ by simp
  rw [hα, ← tangent_sFraction, coeff_map, coeff_mk] at hm; simpa [coeff_mk] using hm.symm

/-! ### Subsections 2.5--2.6: Seidel triangle, Genocchi numbers, and median Genocchi numbers -/

/-- The **Seidel triangle** `s_{n, k}` (`s_{0,0} = 1`, `s_{n,k} = 0` for `k > ⌊n / 2⌋`,
left-to-right partial sums on even rows, right-to-left partial sums on odd rows). -/
def seidelTriangle : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k =>
      if k ≤ (n + 1) / 2 then
        if Even (n + 1) then ∑ j ∈ Finset.range (k + 1), seidelTriangle n j
        else ∑ j ∈ Finset.Icc k ((n + 1) / 2), seidelTriangle n j
      else 0

@[simp] theorem seidelTriangle_zero_zero : seidelTriangle 0 0 = 1 := by rfl
@[simp] theorem seidelTriangle_zero_succ (k : ℕ) : seidelTriangle 0 (k + 1) = 0 := by rfl

/-- Definitional recurrence of `seidelTriangle` at row `n + 1`. -/
theorem seidelTriangle_succ_def (n k : ℕ) :
    seidelTriangle (n + 1) k =
      if k ≤ (n + 1) / 2 then
        if Even (n + 1) then ∑ j ∈ Finset.range (k + 1), seidelTriangle n j
        else ∑ j ∈ Finset.Icc k ((n + 1) / 2), seidelTriangle n j
      else 0 := by rfl

/-- Vanishing of `seidelTriangle n k` above the diagonal `k > n / 2`. -/
theorem seidelTriangle_eq_zero_of_gt {n k : ℕ} (hk : n / 2 < k) : seidelTriangle n k = 0 := by
  rcases n with _ | n
  · rcases k with _ | k <;> [omega; rfl]
  · rw [seidelTriangle_succ_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]

/-- Even-row Seidel recurrence `s_{2(m+1), k} = ∑_{j=0}^k s_{2m+1, j}` for `k ≤ m + 1`. -/
theorem seidelTriangle_two_mul_succ (m : ℕ) {k : ℕ} (hk : k ≤ m + 1) :
    seidelTriangle (2 * (m + 1)) k = ∑ j ∈ Finset.range (k + 1), seidelTriangle (2 * m + 1) j := by
  rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, seidelTriangle_succ_def,
    show (2 * m + 1 + 1) / 2 = m + 1 by omega, ite_eq_left_iff.mpr (fun h ↦ absurd hk h),
    ite_eq_left_iff.mpr (fun h ↦ absurd ⟨m + 1, by omega⟩ h)]

/-- Odd-row Seidel recurrence `s_{2m+1, k} = ∑_{j=k}^m s_{2m, j}` for `k ≤ m`. -/
theorem seidelTriangle_two_mul_add_one (m : ℕ) {k : ℕ} (hk : k ≤ m) :
    seidelTriangle (2 * m + 1) k = ∑ j ∈ Finset.Icc k m, seidelTriangle (2 * m) j := by
  rw [seidelTriangle_succ_def, show (2 * m + 1) / 2 = m by omega,
    ite_eq_left_iff.mpr (fun h ↦ absurd hk h),
    ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.not_even_two_mul_add_one m))]

/-- Unsigned **Genocchi numbers** `g_n = s_{2n+1, n}` (`1, 1, 3, 17, 155, ...`). -/
def unsignedGenocchi (n : ℕ) : ℕ := seidelTriangle (2 * n + 1) n

/-- Definitional formula for `unsignedGenocchi`. -/
theorem unsignedGenocchi_def (n : ℕ) : unsignedGenocchi n = seidelTriangle (2 * n + 1) n := by rfl

/-- **Median Genocchi numbers** (Genocchi medians) `h_n = s_{2n, 0}` (`1, 1, 2, 8, 56, ...`). -/
def medianGenocchi (n : ℕ) : ℕ := seidelTriangle (2 * n) 0

/-- Definitional formula for `medianGenocchi`. -/
theorem medianGenocchi_def (n : ℕ) : medianGenocchi n = seidelTriangle (2 * n) 0 := by rfl

@[simp] theorem unsignedGenocchi_zero : unsignedGenocchi 0 = 1 := by decide
@[simp] theorem unsignedGenocchi_one : unsignedGenocchi 1 = 1 := by decide
@[simp] theorem unsignedGenocchi_two : unsignedGenocchi 2 = 3 := by decide
@[simp] theorem medianGenocchi_zero : medianGenocchi 0 = 1 := by decide
@[simp] theorem medianGenocchi_one : medianGenocchi 1 = 1 := by decide
@[simp] theorem medianGenocchi_two : medianGenocchi 2 = 2 := by decide

private noncomputable def μG : Polynomial ℚ →ₗ[ℚ] ℚ :=
  Polynomial.lsum fun n : ℕ ↦ LinearMap.toSpanSingleton ℚ ℚ (genocchiNumber n)

private theorem μG_X_pow (n : ℕ) : μG (Polynomial.X ^ n) = genocchiNumber n := by
  rw [← Polynomial.monomial_one_right_eq_X_pow]; simp [μG]

private theorem μG_comp_X_add_one_add (P : Polynomial ℚ) :
    μG (P.comp (Polynomial.X + 1) + P) = 2 * P.derivative.eval 0 := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [Polynomial.add_comp, add_add_add_comm, map_add, ihp, ihq, Polynomial.derivative_add,
      Polynomial.eval_add, mul_add]
  | monomial n c =>
    rw [Polynomial.monomial_comp, ← Polynomial.C_mul_X_pow_eq_monomial, add_pow, Finset.mul_sum,
      map_add, map_sum, Polynomial.C_mul', map_smul, smul_eq_mul, μG_X_pow]
    have hsum : (∑ i ∈ Finset.range (n + 1),
        μG (Polynomial.C c * (Polynomial.X ^ i * 1 ^ (n - i) * (n.choose i : Polynomial ℚ)))) =
        c * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℚ) * genocchiNumber i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show Polynomial.C c * (Polynomial.X ^ i * 1 ^ (n - i) * (n.choose i : Polynomial ℚ)) =
        (c * (n.choose i : ℚ)) • (Polynomial.X ^ i : Polynomial ℚ) by
          rw [Polynomial.smul_eq_C_mul, map_mul, map_natCast]; ring,
        map_smul, smul_eq_mul, μG_X_pow]; ring
    rw [hsum, ← mul_add, sum_choose_genocchiNumber_add_genocchiNumber,
      Polynomial.derivative_smul, Polynomial.derivative_X_pow]
    rcases n with _ | _ | n <;> simp [mul_comm]

private theorem μG_comp_neg_of_X_sq_mul (P : Polynomial ℚ) :
    μG ((Polynomial.X ^ 2 * P).comp (-Polynomial.X)) = μG (Polynomial.X ^ 2 * P) := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq => rw [mul_add, Polynomial.add_comp, map_add, map_add, ihp, ihq]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_left_comm, ← pow_add, Polynomial.C_mul',
      Polynomial.smul_comp, map_smul, map_smul, Polynomial.pow_comp, Polynomial.X_comp,
      neg_eq_neg_one_mul, mul_pow, show (-1 : Polynomial ℚ) ^ (2 + n) =
        Polynomial.C ((-1 : ℚ) ^ (2 + n)) by simp, Polynomial.C_mul', map_smul, μG_X_pow]
    rcases Nat.even_or_odd (2 + n) with hev | hodd
    · rw [hev.neg_one_pow, one_smul]
    · rw [genocchiNumber_eq_zero_of_odd hodd (by omega), smul_zero, smul_zero]

private theorem seidelTriangle_eq_μG (m : ℕ) :
    (∀ k ≤ m, (seidelTriangle (2 * m) k : ℚ) =
      (-1 : ℚ) ^ (m + 1) * μG (Polynomial.X ^ (m + 2 + k) * (Polynomial.X + 1) ^ (m - k))) ∧
    (∀ k ≤ m, (seidelTriangle (2 * m + 1) k : ℚ) =
      (-1 : ℚ) ^ (m + 1) * μG (Polynomial.X ^ (m + 2 + k) * (Polynomial.X + 1) ^ (m + 1 - k))) := by
  have hsymm : ∀ a, 2 ≤ a → μG (Polynomial.X ^ a * (Polynomial.X + 1) ^ a) = 0 := fun a ha ↦ by
    set P : Polynomial ℚ := Polynomial.X ^ a * (Polynomial.X + 1) ^ a
    set Q : Polynomial ℚ := Polynomial.X ^ a * (Polynomial.X - 1) ^ a
    have hPQ : P.comp (-Polynomial.X) = Q := by
      simp only [P, Q, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.add_comp,
        Polynomial.X_comp, Polynomial.one_comp, ← mul_pow]; congr 1; ring
    have hQP : Q.comp (Polynomial.X + 1) = P := by
      simp only [P, Q, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp,
        Polynomial.X_comp, Polynomial.one_comp]; ring
    have hneg : μG Q = μG P := by
      rw [← hPQ, show P = Polynomial.X ^ 2 * (Polynomial.X ^ (a - 2) * (Polynomial.X + 1) ^ a) by
        dsimp only [P]; rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' ha]]
      exact μG_comp_neg_of_X_sq_mul _
    have hadd : μG (P + Q) = 0 := by
      rw [← hQP, μG_comp_X_add_one_add]
      simp [Q, Polynomial.derivative_mul, Polynomial.derivative_X_pow,
        zero_pow (by omega : a - 1 ≠ 0), zero_pow (by omega : a ≠ 0)]
    rw [map_add, hneg] at hadd; linarith
  have hgeom : ∀ a b N : ℕ, N ≤ b →
      ∑ r ∈ Finset.range N,
          Polynomial.X ^ (a + r) * (Polynomial.X + 1 : Polynomial ℚ) ^ (b - 1 - r) =
        Polynomial.X ^ a * (Polynomial.X + 1) ^ b -
          Polynomial.X ^ (a + N) * (Polynomial.X + 1) ^ (b - N) := fun a b N hNb ↦ by
    have hstep : ∀ r ∈ Finset.range N,
        Polynomial.X ^ (a + r) * (Polynomial.X + 1 : Polynomial ℚ) ^ (b - 1 - r) =
        Polynomial.X ^ (a + r) * (Polynomial.X + 1) ^ (b - r) -
          Polynomial.X ^ (a + (r + 1)) * (Polynomial.X + 1) ^ (b - (r + 1)) := fun r hr ↦ by
      have hrN := Finset.mem_range.mp hr
      rw [show b - r = (b - 1 - r) + 1 by omega, show b - (r + 1) = b - 1 - r by omega,
        show a + (r + 1) = (a + r) + 1 by omega, pow_succ, pow_succ]; ring
    rw [Finset.sum_congr rfl hstep,
      Finset.sum_range_sub' (fun r ↦ Polynomial.X ^ (a + r) * (Polynomial.X + 1) ^ (b - r)) N]
    simp
  have hodd : ∀ m,
      (∀ k ≤ m, (seidelTriangle (2 * m) k : ℚ) =
        (-1 : ℚ) ^ (m + 1) * μG (Polynomial.X ^ (m + 2 + k) * (Polynomial.X + 1) ^ (m - k))) →
      ∀ k ≤ m, (seidelTriangle (2 * m + 1) k : ℚ) =
        (-1 : ℚ) ^ (m + 1) *
          μG (Polynomial.X ^ (m + 2 + k) * (Polynomial.X + 1) ^ (m + 1 - k)) := fun m hev k hk ↦ by
    rw [seidelTriangle_two_mul_add_one m hk, Nat.cast_sum]
    have hbij : (∑ j ∈ Finset.Icc k m, (seidelTriangle (2 * m) j : ℚ)) =
        ∑ r ∈ Finset.range (m + 1 - k), (seidelTriangle (2 * m) (k + r) : ℚ) :=
      Finset.sum_nbij' (fun j ↦ j - k) (fun r ↦ k + r)
        (fun j hj ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega))
        (fun r hr ↦ Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hr; omega))
        (fun j hj ↦ by have := Finset.mem_Icc.mp hj; omega) (fun _ _ ↦ by omega)
        (fun j hj ↦ by have := Finset.mem_Icc.mp hj; rw [show k + (j - k) = j by omega])
    rw [hbij,
      Finset.sum_congr rfl (fun r hr ↦ hev (k + r) (by have := Finset.mem_range.mp hr; omega)),
      ← Finset.mul_sum, ← map_sum]
    have hg := hgeom (m + 2 + k) (m + 1 - k) (m + 1 - k) le_rfl
    rw [Nat.sub_self, pow_zero, mul_one, show m + 2 + k + (m + 1 - k) = 2 * m + 3 by omega] at hg
    have hsum : (∑ r ∈ Finset.range (m + 1 - k),
        Polynomial.X ^ (m + 2 + (k + r)) * (Polynomial.X + 1 : Polynomial ℚ) ^ (m - (k + r))) =
        Polynomial.X ^ (m + 2 + k) * (Polynomial.X + 1) ^ (m + 1 - k) -
          Polynomial.X ^ (2 * m + 3) := by
      rw [← hg]; exact Finset.sum_congr rfl fun r _ ↦ by
        rw [show m + 2 + (k + r) = m + 2 + k + r by omega,
          show m - (k + r) = m + 1 - k - 1 - r by omega]
    rw [hsum, map_sub, μG_X_pow, genocchiNumber_eq_zero_of_odd ⟨m + 1, by omega⟩ (by omega),
      sub_zero]
  suffices hev : ∀ m k, k ≤ m → (seidelTriangle (2 * m) k : ℚ) =
      (-1 : ℚ) ^ (m + 1) * μG (Polynomial.X ^ (m + 2 + k) * (Polynomial.X + 1) ^ (m - k)) from
    ⟨hev m, hodd m (hev m)⟩
  intro m; induction m with
  | zero => intro k hk; obtain rfl : k = 0 := (by omega); simp [μG_X_pow, genocchiNumber_two]
  | succ m ih =>
    have hod := hodd m ih
    intro k hkm; rw [seidelTriangle_two_mul_succ m hkm, Nat.cast_sum]
    rcases eq_or_lt_of_le hkm with rfl | hlt
    · rw [Finset.sum_range_succ, seidelTriangle_eq_zero_of_gt (by omega : (2 * m + 1) / 2 < m + 1),
        Nat.cast_zero, add_zero, Finset.sum_congr rfl (fun j hj ↦ hod j
          (by have := Finset.mem_range.mp hj; omega)), ← Finset.mul_sum, ← map_sum]
      have hg := hgeom (m + 2) (m + 2) (m + 1) (by omega)
      rw [show m + 2 + (m + 1) = 2 * m + 3 by omega, show m + 2 - (m + 1) = 1 by omega,
        pow_one] at hg
      rw [show (∑ j ∈ Finset.range (m + 1),
          Polynomial.X ^ (m + 2 + j) * (Polynomial.X + 1 : Polynomial ℚ) ^ (m + 1 - j)) =
          Polynomial.X ^ (m + 2) * (Polynomial.X + 1) ^ (m + 2) -
            Polynomial.X ^ (2 * m + 3) * (Polynomial.X + 1) from hg,
        map_sub, hsymm (m + 2) (by omega), zero_sub, mul_neg, ← neg_mul,
        show -(-1 : ℚ) ^ (m + 1) = (-1 : ℚ) ^ (m + 1 + 1) by rw [pow_succ]; ring,
        show Polynomial.X ^ (2 * m + 3) * (Polynomial.X + 1 : Polynomial ℚ) =
          Polynomial.X ^ (2 * m + 4) + Polynomial.X ^ (2 * m + 3) by ring, map_add, μG_X_pow,
        μG_X_pow, genocchiNumber_eq_zero_of_odd (n := 2 * m + 3) ⟨m + 1, by omega⟩ (by omega),
        add_zero, show m + 1 + 2 + (m + 1) = 2 * m + 4 by omega, Nat.sub_self, pow_zero, mul_one,
        μG_X_pow]
    · rw [Finset.sum_congr rfl (fun j hj ↦ hod j (by have := Finset.mem_range.mp hj; omega)),
        ← Finset.mul_sum, ← map_sum]
      have hg := hgeom (m + 2) (m + 2) (k + 1) (by omega)
      rw [show m + 2 + (k + 1) = m + 1 + 2 + k by omega,
        show m + 2 - (k + 1) = m + 1 - k by omega] at hg
      rw [show (∑ j ∈ Finset.range (k + 1),
          Polynomial.X ^ (m + 2 + j) * (Polynomial.X + 1 : Polynomial ℚ) ^ (m + 1 - j)) =
          Polynomial.X ^ (m + 2) * (Polynomial.X + 1) ^ (m + 2) -
            Polynomial.X ^ (m + 1 + 2 + k) * (Polynomial.X + 1) ^ (m + 1 - k) from hg,
        map_sub, hsymm (m + 2) (by omega), zero_sub, mul_neg, ← neg_mul,
        show -(-1 : ℚ) ^ (m + 1) = (-1 : ℚ) ^ (m + 1 + 1) by rw [pow_succ]; ring]

/-- **Signed vs. unsigned Genocchi numbers**: `G_{2n+2} = (-1)^{n+1} g_n` for all `n ≥ 0`. -/
theorem genocchiNumber_two_mul_add_two (n : ℕ) :
    genocchiNumber (2 * n + 2) = (-1 : ℚ) ^ (n + 1) * (unsignedGenocchi n : ℚ) := by
  have h := (seidelTriangle_eq_μG n).2 n le_rfl
  rw [← unsignedGenocchi_def, show n + 2 + n = 2 * n + 2 by omega,
    show n + 1 - n = 1 by omega, pow_one, show Polynomial.X ^ (2 * n + 2) * (Polynomial.X + 1) =
    Polynomial.X ^ (2 * n + 3) + Polynomial.X ^ (2 * n + 2) by ring, map_add, μG_X_pow, μG_X_pow,
    genocchiNumber_eq_zero_of_odd ⟨n + 1, by omega⟩ (by omega), zero_add] at h
  have hsq : (-1 : ℚ) ^ (n + 1) * (-1 : ℚ) ^ (n + 1) = 1 := by
    rw [← pow_add]; exact (show Even ((n + 1) + (n + 1)) from ⟨n + 1, rfl⟩).neg_one_pow
  linear_combination -(-1 : ℚ) ^ (n + 1) * h - genocchiNumber (2 * n + 2) * hsq

/-- **Augmented tangent identity**: `4^n g_n = (n + 1) E_{2n+1}` for all `n ≥ 0`. -/
theorem four_pow_mul_unsignedGenocchi (n : ℕ) :
    4 ^ n * unsignedGenocchi n = (n + 1) * Nat.eulerZigzag (2 * n + 1) := by
  apply Nat.cast_injective (R := ℚ); push_cast
  have hg := genocchiNumber_two_mul_add_two n
  rw [genocchiNumber_eq_mul_bernoulli (2 * n + 2)] at hg
  rw [PaperLib.Nat.eulerZigzag_two_mul_add_one_eq_bernoulli n]
  have hsq : (-1 : ℚ) ^ (n + 1) * (-1 : ℚ) ^ (n + 1) = 1 := by
    rw [← pow_add]; exact (show Even ((n + 1) + (n + 1)) from ⟨n + 1, rfl⟩).neg_one_pow
  have hpow : (2 : ℚ) ^ (2 * n + 2) = 4 * (4 : ℚ) ^ n := by
    rw [pow_add, show (4 : ℚ) = (2 : ℚ) ^ 2 by norm_num, ← pow_mul]; ring
  have hg' : (unsignedGenocchi n : ℚ) =
      (-1 : ℚ) ^ (n + 1) * (2 * (1 - 2 ^ (2 * n + 2)) * _root_.bernoulli (2 * n + 2)) := by
    linear_combination -(-1 : ℚ) ^ (n + 1) * hg - (unsignedGenocchi n : ℚ) * hsq
  rw [hg', hpow, pow_succ (-1 : ℚ) n]
  field_simp [show (2 * (n : ℚ) + 2) ≠ 0 by positivity]; ring

/-- Rescaled augmented-Euler form: `2^{2n+1} g_n = E^\sharp_{2n+1}`. -/
theorem two_pow_mul_unsignedGenocchi_eq_augmentedEuler (n : ℕ) :
    2 ^ (2 * n + 1) * unsignedGenocchi n = augmentedEuler (2 * n + 1) := by
  rw [augmentedEuler_def, show 2 ^ (2 * n + 1) = 2 * 4 ^ n by
    rw [pow_succ, show 4 = 2 ^ 2 by rfl, ← pow_mul]; ring,
    mul_assoc, four_pow_mul_unsignedGenocchi]; ring

/-- Strict positivity of unsigned Genocchi numbers: `0 < g_n`. -/
theorem unsignedGenocchi_pos (n : ℕ) : 0 < unsignedGenocchi n := by
  have hpos : 0 < 4 ^ n * unsignedGenocchi n := by
    rw [four_pow_mul_unsignedGenocchi]
    exact Nat.mul_pos (Nat.succ_pos n) (PaperLib.Nat.eulerZigzag_pos (2 * n + 1))
  exact Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hpos

/-- Coefficient `[X^{2n+2}]` of `X * tan(X / 2)` equals `g_n / (2n + 2)!`. -/
theorem coeff_two_mul_add_two_X_mul_rescale_tan (n : ℕ) :
    coeff (2 * n + 2)
      ((X : ℚ⟦X⟧) *
        PowerSeries.rescale (1 / 2 : ℚ) (PowerSeries.sin ℚ * Ring.inverse (PowerSeries.cos ℚ))) =
      (unsignedGenocchi n : ℚ) / ((2 * n + 2).factorial : ℚ) := by
  change coeff ((2 * n + 1) + 1) (X * PowerSeries.rescale (1 / 2 : ℚ) tanS) = _
  rw [coeff_succ_X_mul, coeff_rescale, coeff_secS_tanS_parity.2.2.2]
  have hrel : (2 : ℚ) ^ (2 * n + 1) * (unsignedGenocchi n : ℚ) =
      (2 * (n : ℚ) + 2) * (Nat.eulerZigzag (2 * n + 1) : ℚ) := by
    have h := congrArg (Nat.cast (R := ℚ)) (two_pow_mul_unsignedGenocchi_eq_augmentedEuler n)
    rw [augmentedEuler_def] at h; push_cast at h ⊢; linarith
  have hfac : ((2 * n + 2).factorial : ℚ) = (2 * (n : ℚ) + 2) * ((2 * n + 1).factorial : ℚ) := by
    rw [show 2 * n + 2 = (2 * n + 1) + 1 by omega, Nat.factorial_succ]; push_cast; ring
  rw [one_div_pow, hfac]
  field_simp [show ((2 * n + 1).factorial : ℚ) ≠ 0 by positivity,
    show (2 * (n : ℚ) + 2) ≠ 0 by positivity, show (2 : ℚ) ^ (2 * n + 1) ≠ 0 by positivity]
  linear_combination -hrel

/-- Exponential generating series `X * tan(X / 2) = ∑ g_n X^{2n+2} / (2n + 2)!`. -/
theorem X_mul_rescale_tan_eq_mk_unsignedGenocchi :
    (X : ℚ⟦X⟧) *
      PowerSeries.rescale (1 / 2 : ℚ) (PowerSeries.sin ℚ * Ring.inverse (PowerSeries.cos ℚ)) =
      PowerSeries.mk fun m ↦
        if Even m ∧ 2 ≤ m then (unsignedGenocchi (m / 2 - 1) : ℚ) / (m.factorial : ℚ) else 0 := by
  ext m; rcases m with _ | _ | m'
  · simp
  · change coeff (0 + 1) (X * PowerSeries.rescale (1 / 2 : ℚ) tanS) = _
    rw [coeff_succ_X_mul, coeff_rescale, show (0 : ℕ) = 2 * 0 by rfl,
      coeff_secS_tanS_parity.2.1]; simp
  · rcases Nat.even_or_odd m' with ⟨n, rfl⟩ | ⟨n, rfl⟩
    · have hev : Even (2 * n + 2) ∧ 2 ≤ 2 * n + 2 := ⟨⟨n + 1, by omega⟩, by omega⟩
      rw [show n + n + 2 = 2 * n + 2 by omega, coeff_two_mul_add_two_X_mul_rescale_tan, coeff_mk,
        ite_eq_left_iff.mpr (fun h ↦ absurd hev h), show (2 * n + 2) / 2 - 1 = n by omega]
    · have hnot : ¬ (Even ((2 * (n + 1)) + 1) ∧ 2 ≤ (2 * (n + 1)) + 1) :=
        fun h ↦ Nat.not_even_two_mul_add_one (n + 1) h.1
      change coeff (2 * n + 1 + 2) (X * PowerSeries.rescale (1 / 2 : ℚ) tanS) = _
      rw [show 2 * n + 1 + 2 = (2 * (n + 1)) + 1 by omega, coeff_succ_X_mul, coeff_rescale,
        coeff_secS_tanS_parity.2.1, mul_zero, coeff_mk,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)]

/-- Main-diagonal Seidel identity `s_{2n, n} = g_n`. -/
theorem seidelTriangle_two_mul_diag (n : ℕ) : seidelTriangle (2 * n) n = unsignedGenocchi n := by
  apply Nat.cast_injective (R := ℚ)
  rw [(seidelTriangle_eq_μG n).1 n le_rfl, show n + 2 + n = 2 * n + 2 by omega, Nat.sub_self,
    pow_zero, mul_one, μG_X_pow, genocchiNumber_two_mul_add_two, ← mul_assoc, ← pow_add,
    (show Even ((n + 1) + (n + 1)) from ⟨n + 1, rfl⟩).neg_one_pow, one_mul]

/-- Subdiagonal Seidel identity `s_{2n, n - 1} = g_n` for `n ≥ 1`. -/
theorem seidelTriangle_two_mul_sub_one (n : ℕ) (hn : 1 ≤ n) :
    seidelTriangle (2 * n) (n - 1) = unsignedGenocchi n := by
  apply Nat.cast_injective (R := ℚ)
  rw [(seidelTriangle_eq_μG n).1 (n - 1) (Nat.sub_le n 1),
    show n + 2 + (n - 1) = 2 * n + 1 by omega, show n - (n - 1) = 1 by omega, pow_one,
    show Polynomial.X ^ (2 * n + 1) * (Polynomial.X + 1) =
    Polynomial.X ^ (2 * n + 2) + Polynomial.X ^ (2 * n + 1) by ring, map_add, μG_X_pow, μG_X_pow,
    genocchiNumber_eq_zero_of_odd ⟨n, rfl⟩ (by omega), add_zero, genocchiNumber_two_mul_add_two,
    ← mul_assoc, ← pow_add, (show Even ((n + 1) + (n + 1)) from ⟨n + 1, rfl⟩).neg_one_pow, one_mul]

/-- Odd-row diagonal Seidel identity `s_{2n+1, n} = g_n`. -/
theorem seidelTriangle_two_mul_add_one_diag (n : ℕ) :
    seidelTriangle (2 * n + 1) n = unsignedGenocchi n := by rfl

/-- Odd-row sum of the Seidel triangle: `∑_{k=0}^n s_{2n+1, k} = g_{n+1}`. -/
theorem sum_seidelTriangle_odd_row (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), seidelTriangle (2 * n + 1) k) = unsignedGenocchi (n + 1) := by
  rw [← seidelTriangle_two_mul_succ n (Nat.le_succ n)]
  simpa using seidelTriangle_two_mul_sub_one (n + 1) (by omega)

/-- Zeroth-column Seidel identity `h_n = s_{2n-1, 0}` for `n ≥ 1`. -/
theorem medianGenocchi_eq_seidel_odd (n : ℕ) (hn : 1 ≤ n) :
    medianGenocchi n = seidelTriangle (2 * n - 1) 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [medianGenocchi_def, seidelTriangle_two_mul_succ m (Nat.zero_le _), Finset.sum_range_one,
    show 2 * (m + 1) - 1 = 2 * m + 1 by omega]

/-- Even-row sum of the Seidel triangle: `∑_{k=0}^n s_{2n, k} = h_{n+1}`. -/
theorem sum_seidelTriangle_even_row (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), seidelTriangle (2 * n) k) = medianGenocchi (n + 1) := by
  rw [medianGenocchi_eq_seidel_odd (n + 1) (by omega),
    show 2 * (n + 1) - 1 = 2 * n + 1 by omega, seidelTriangle_two_mul_add_one n (Nat.zero_le n)]
  congr 1; ext k; simp only [Finset.mem_Icc, Finset.mem_range]; omega

/-- Alternating binomial formula `h_n = ∑_{i=0}^{n-1} (-1)^i C(n, 2i + 1) g_{n-1-i}` (`n ≥ 1`). -/
theorem medianGenocchi_eq_sum_unsignedGenocchi {n : ℕ} (hn : 1 ≤ n) :
    (medianGenocchi n : ℤ) =
      ∑ i ∈ Finset.range n,
        (-1 : ℤ) ^ i * (n.choose (2 * i + 1) : ℤ) * (unsignedGenocchi (n - 1 - i) : ℤ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  apply Int.cast_injective (α := ℚ); push_cast
  rw [medianGenocchi_eq_seidel_odd (m + 1) (by omega),
    show 2 * (m + 1) - 1 = 2 * m + 1 by omega, (seidelTriangle_eq_μG m).2 0 (Nat.zero_le m),
    add_zero, Nat.sub_zero, add_comm Polynomial.X 1, add_pow, Finset.mul_sum, map_sum,
    Finset.mul_sum]
  have hterm : ∀ j ∈ Finset.range (m + 2),
      (-1 : ℚ) ^ (m + 1) * μG (Polynomial.X ^ (m + 2) *
        (1 ^ j * Polynomial.X ^ (m + 1 - j) * ((m + 1).choose j : Polynomial ℚ))) =
      if Odd j then (-1 : ℚ) ^ (j / 2) * ((m + 1).choose j : ℚ) *
        (unsignedGenocchi (m - j / 2) : ℚ) else 0 := fun j hj ↦ by
    have hj' : j ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [one_pow, one_mul, ← mul_assoc, ← pow_add, ← Polynomial.C_eq_natCast,
      mul_comm _ (Polynomial.C _), Polynomial.C_mul', map_smul, smul_eq_mul, μG_X_pow]
    rcases Nat.even_or_odd j with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.not_odd_iff_even.mpr ⟨i, rfl⟩)),
        genocchiNumber_eq_zero_of_odd ⟨m + 1 - i, by omega⟩ (by omega), mul_zero, mul_zero]
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨i, rfl⟩ h), show (2 * i + 1) / 2 = i by omega,
        show m + 2 + (m + 1 - (2 * i + 1)) = 2 * (m - i) + 2 by omega,
        genocchiNumber_two_mul_add_two]
      have hs : (-1 : ℚ) ^ (m + 1) * (-1 : ℚ) ^ (m - i + 1) = (-1 : ℚ) ^ i := by
        rw [← pow_add, show m + 1 + (m - i + 1) = 2 * (m - i + 1) + i by omega, pow_add,
          (even_two_mul _).neg_one_pow, one_mul]
      linear_combination ((m + 1).choose (2 * i + 1) : ℚ) * (unsignedGenocchi (m - i) : ℚ) * hs
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  let S := Finset.filter Odd (Finset.range (m + 2))
  have hbij : (∑ j ∈ S, (-1 : ℚ) ^ (j / 2) * ((m + 1).choose j : ℚ) *
        (unsignedGenocchi (m - j / 2) : ℚ)) =
      ∑ i ∈ Finset.range (m / 2 + 1), (-1 : ℚ) ^ i * ((m + 1).choose (2 * i + 1) : ℚ) *
        (unsignedGenocchi (m - i) : ℚ) :=
    Finset.sum_nbij' (fun j ↦ j / 2) (fun i ↦ 2 * i + 1)
      (fun j hj ↦ by rcases Finset.mem_filter.mp hj with ⟨hjr, i, rfl⟩
                     have := Finset.mem_range.mp hjr; exact Finset.mem_range.mpr (by omega))
      (fun i hi ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega), ⟨i, rfl⟩⟩)
      (fun j hj ↦ by rcases (Finset.mem_filter.mp hj).2 with ⟨i, rfl⟩; omega)
      (fun _ _ ↦ by omega)
      (fun j hj ↦ by rcases (Finset.mem_filter.mp hj).2 with ⟨i, rfl⟩
                     simp only [show (2 * i + 1) / 2 = i by omega])
  rw [hbij]
  refine Finset.sum_subset (Finset.range_mono (by omega : m / 2 + 1 ≤ m + 1)) fun i hi hne ↦ ?_
  rw [Finset.mem_range] at hi hne
  rw [Nat.choose_eq_zero_of_lt (by omega : m + 1 < 2 * i + 1), Nat.cast_zero, mul_zero, zero_mul]

/-- **1-binomial transform of augmented secant numbers**:
`4^n h_n = ∑_{k=0}^n C(n, k) E^\sharp_{2k}` for all `n ≥ 0`. -/
theorem four_pow_mul_medianGenocchi (n : ℕ) :
    4 ^ n * medianGenocchi n =
      ∑ k ∈ Finset.range (n + 1), n.choose k * augmentedEuler (2 * k) := by
  rcases n with _ | n
  · simp
  · set m := n + 1; apply Nat.cast_injective (R := ℚ); push_cast
    have hGhalf : ∀ k : ℕ, μG ((Polynomial.X + Polynomial.C (1 / 2 : ℚ)) ^ (2 * k + 1)) =
        (-1 / 4 : ℚ) ^ k * (augmentedEuler (2 * k) : ℚ) := fun k ↦ by
      have hμ : μG ((Polynomial.X + Polynomial.C (1 / 2 : ℚ)) ^ (2 * k + 1)) =
          (Polynomial.genocchi (2 * k + 1)).eval (1 / 2 : ℚ) := by
        rw [add_pow, map_sum, Polynomial.eval_genocchi]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← map_pow, ← Polynomial.C_eq_natCast, mul_assoc, ← map_mul, mul_comm (Polynomial.X ^ j),
          Polynomial.C_mul', map_smul, smul_eq_mul, μG_X_pow]; ring
      rw [hμ]
      have hcos_g : PowerSeries.cos ℂ *
          rescale (2 * Complex.I) (PowerSeries.genocchiPoly (1 / 2 : ℂ)) =
          C (2 * Complex.I) * X := by
        rw [PowerSeries.genocchiPoly_eq_genocchi_mul_rescale_exp, map_mul, rescale_rescale,
          show (1 / 2 : ℂ) * (2 * Complex.I) = Complex.I by ring, complex_cos_sin_exp.1]
        have he1 : rescale Complex.I (exp ℂ) * rescale Complex.I (exp ℂ) =
            rescale (2 * Complex.I) (exp ℂ) := by
          rw [exp_mul_exp_eq_exp_add]; congr 1; ring
        have he2 : rescale (-Complex.I) (exp ℂ) * rescale Complex.I (exp ℂ) = 1 := by
          rw [exp_mul_exp_eq_exp_add, neg_add_cancel, rescale_zero]; simp
        have hrel : (rescale (2 * Complex.I) (exp ℂ) + 1) *
            rescale (2 * Complex.I) (PowerSeries.genocchi ℂ) =
            C (2 : ℂ) * (C (2 * Complex.I) * X) := by
          have h := congrArg (rescale (2 * Complex.I)) (PowerSeries.exp_add_one_mul_genocchi ℂ)
          rw [map_mul, map_add, map_one, two_nsmul, map_add, rescale_X] at h
          rw [show C (2 : ℂ) = 1 + 1 by rw [show (2 : ℂ) = 1 + 1 by norm_num, map_add, map_one]]
          linear_combination h
        have h2 : C (1 / 2 : ℂ) * C (2 : ℂ) = 1 := by rw [← map_mul]; norm_num
        linear_combination C (1 / 2 : ℂ) * rescale (2 * Complex.I) (PowerSeries.genocchi ℂ) *
          (he1 + he2) + C (1 / 2 : ℂ) * hrel + (C (2 * Complex.I) * X) * h2
      have hmap : PowerSeries.cos ℂ * map (algebraMap ℚ ℂ) secS = 1 := by
        simpa [map_cos] using congrArg (map (algebraMap ℚ ℂ)) trig_basic.2.2.1
      have hu : IsUnit (PowerSeries.cos ℂ) := isUnit_iff_constantCoeff.mpr (by
        rw [← coeff_zero_eq_constantCoeff_apply, PowerSeries.cos, coeff_mk]; simp)
      have hser : rescale (2 * Complex.I) (PowerSeries.genocchiPoly (1 / 2 : ℂ)) =
          C (2 * Complex.I) * X * map (algebraMap ℚ ℂ) secS := hu.mul_left_cancel <| by
        rw [hcos_g]; linear_combination -(C (2 * Complex.I) * X) * hmap
      have hc := congrArg (coeff (2 * k + 1)) hser
      rw [coeff_rescale, PowerSeries.coeff_genocchiPoly, mul_assoc, coeff_C_mul, coeff_succ_X_mul,
        coeff_map, coeff_secS_tanS_parity.2.2.1, pow_succ', pow_mul, mul_pow, Complex.I_sq,
        show (2 : ℂ) ^ 2 * (-1 : ℂ) = -4 by norm_num, Algebra.smul_def,
        show (1 / 2 : ℂ) = algebraMap ℚ ℂ (1 / 2 : ℚ) by simp, Polynomial.aeval_algebraMap_apply,
        Nat.factorial_succ (2 * k)] at hc
      have hI0 : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
      have hq : (-4 : ℚ) ^ k * (((2 * k + 1 : ℚ) * ((2 * k).factorial : ℚ))⁻¹ *
          (Polynomial.genocchi (2 * k + 1)).eval (1 / 2 : ℚ)) =
          (Nat.eulerZigzag (2 * k) : ℚ) / ((2 * k).factorial : ℚ) :=
        (algebraMap ℚ ℂ).injective <| mul_left_cancel₀ hI0 (by
          simpa [map_mul, map_pow, map_inv₀, map_add, map_natCast, mul_assoc] using hc)
      rw [augmentedEuler_def]; push_cast
      have h4 : (-4 : ℚ) ^ k * (-1 / 4 : ℚ) ^ k = 1 := by rw [← mul_pow]; norm_num
      field_simp [show ((2 * k).factorial : ℚ) ≠ 0 by positivity,
        show (2 * (k : ℚ) + 1) ≠ 0 by positivity] at hq
      linear_combination (-1 / 4 : ℚ) ^ k * hq -
        (Polynomial.genocchi (2 * k + 1)).eval (1 / 2 : ℚ) * h4
    let A : Polynomial ℚ := Polynomial.X ^ (m + 2) * (Polynomial.X - 1) ^ m
    let Q : Polynomial ℚ := (2 * Polynomial.X + 1) * (Polynomial.X * (Polynomial.X + 1)) ^ m
    have hA_eq : μG A = μG (Polynomial.X ^ (m + 2) * (Polynomial.X + 1) ^ m) := by
      have hcomp : (Polynomial.X ^ (m + 2) * (Polynomial.X + 1) ^ m : Polynomial ℚ).comp
          (-Polynomial.X) = A := by
        simp only [A, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.add_comp,
          Polynomial.X_comp, Polynomial.one_comp, show m + 2 = 2 + m by omega, pow_add,
          mul_assoc, ← mul_pow]; congr 1 <;> ring
      rw [← hcomp, show Polynomial.X ^ (m + 2) * (Polynomial.X + 1 : Polynomial ℚ) ^ m =
        Polynomial.X ^ 2 * (Polynomial.X ^ m * (Polynomial.X + 1) ^ m) by
          rw [← mul_assoc, ← pow_add, add_comm 2 m]]
      exact μG_comp_neg_of_X_sq_mul _
    have hA0 : μG (A.comp (Polynomial.X + 1) + A) = 0 := by
      rw [μG_comp_X_add_one_add]
      simp [A, Polynomial.derivative_mul, zero_pow (by omega : m + 2 ≠ 0)]
    have hQ_rel : (Polynomial.X ^ (m + 2) * (Polynomial.X + 1) ^ m) - A.comp (Polynomial.X + 1) =
        -Q := by
      simp only [A, Q, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp,
        Polynomial.X_comp, Polynomial.one_comp, mul_pow]; ring
    have hmed : (medianGenocchi m : ℚ) = (-1 : ℚ) ^ m * (1 / 2 : ℚ) * μG Q := by
      have h0 := (seidelTriangle_eq_μG m).1 0 (Nat.zero_le m)
      rw [← medianGenocchi_def, add_zero, Nat.sub_zero] at h0
      have h2 := congrArg μG hQ_rel; rw [map_sub, map_neg] at h2; rw [map_add, hA_eq] at hA0
      have hμ : 2 * μG (Polynomial.X ^ (m + 2) * (Polynomial.X + 1) ^ m) = -μG Q := by linarith
      rw [h0, pow_succ (-1 : ℚ) m]; linear_combination (-1 : ℚ) ^ m * (-1 / 2 : ℚ) * hμ
    have hQ_exp : Q = Polynomial.C (2 : ℚ) * ∑ k ∈ Finset.range (m + 1),
        Polynomial.C ((m.choose k : ℚ) * (-1 / 4 : ℚ) ^ (m - k)) *
          (Polynomial.X + Polynomial.C (1 / 2 : ℚ)) ^ (2 * k + 1) := by
      have h1 : (2 * Polynomial.X + 1 : Polynomial ℚ) =
          Polynomial.C (2 : ℚ) * (Polynomial.X + Polynomial.C (1 / 2 : ℚ)) := by
        rw [mul_add, ← map_mul, show (2 : ℚ) * (1 / 2) = 1 by norm_num, map_one, map_ofNat]
      have h2 : (Polynomial.X * (Polynomial.X + 1) : Polynomial ℚ) =
          (Polynomial.X + Polynomial.C (1 / 2 : ℚ)) ^ 2 + Polynomial.C (-1 / 4 : ℚ) := by
        have h2c : (2 : Polynomial ℚ) * Polynomial.C (1 / 2 : ℚ) = 1 := by
          rw [← map_ofNat Polynomial.C 2, ← map_mul]; norm_num
        have h4c : Polynomial.C (1 / 2 : ℚ) ^ 2 + Polynomial.C (-1 / 4 : ℚ) = 0 := by
          rw [← map_pow, ← map_add]; norm_num
        linear_combination -Polynomial.X * h2c - h4c
      dsimp only [Q]; rw [h1, h2, add_pow, mul_assoc, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← pow_mul, ← map_pow, ← Polynomial.C_eq_natCast, map_mul, pow_succ]; ring
    rw [hQ_exp, Polynomial.C_mul', map_smul, map_sum, smul_eq_mul] at hmed
    rw [hmed, show (4 : ℚ) ^ m * ((-1 : ℚ) ^ m * (1 / 2 : ℚ) * (2 * ∑ k ∈ Finset.range (m + 1),
        μG (Polynomial.C ((m.choose k : ℚ) * (-1 / 4 : ℚ) ^ (m - k)) *
          (Polynomial.X + Polynomial.C (1 / 2 : ℚ)) ^ (2 * k + 1)))) =
        (-4 : ℚ) ^ m * ∑ k ∈ Finset.range (m + 1),
          μG (Polynomial.C ((m.choose k : ℚ) * (-1 / 4 : ℚ) ^ (m - k)) *
            (Polynomial.X + Polynomial.C (1 / 2 : ℚ)) ^ (2 * k + 1)) by
          rw [show (-4 : ℚ) = (-1 : ℚ) * 4 by norm_num, mul_pow]; ring,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Polynomial.C_mul', map_smul, smul_eq_mul, hGhalf k]
    have h4 : (-4 : ℚ) ^ m * ((-1 / 4 : ℚ) ^ (m - k) * (-1 / 4 : ℚ) ^ k) = 1 := by
      rw [← pow_add, Nat.sub_add_cancel hkm, ← mul_pow]; norm_num
    linear_combination (m.choose k : ℚ) * (augmentedEuler (2 * k) : ℚ) * h4

/-- Explicit secant-number form: `4^n h_n = ∑_{k=0}^n C(n, k) (2k + 1) E_{2k}`. -/
theorem four_pow_mul_medianGenocchi_eq_sum_eulerZigzag (n : ℕ) :
    4 ^ n * medianGenocchi n =
      ∑ k ∈ Finset.range (n + 1), n.choose k * (2 * k + 1) * Nat.eulerZigzag (2 * k) := by
  rw [four_pow_mul_medianGenocchi]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [augmentedEuler_def, mul_assoc]

/-! ### Classical S- and T-fractions for `g_n`, `h_n`, and `h^\flat_{n+1}` -/

private noncomputable def fallFact (k : ℕ) : Polynomial ℚ :=
  ∏ j ∈ Finset.range k, (Polynomial.X - Polynomial.C (j : ℚ))

private theorem fallFact_succ (k : ℕ) :
    fallFact (k + 1) = fallFact k * (Polynomial.X - Polynomial.C (k : ℚ)) := by
  simp [fallFact, Finset.prod_range_succ]

private noncomputable def shiftOp (d : ℚ) : Module.End ℚ (Polynomial ℚ) where
  toFun P := (Polynomial.X + 1) ^ 2 * P.comp (Polynomial.X + 1) -
    (Polynomial.X ^ 2 + Polynomial.C d * Polynomial.X) * P
  map_add' P Q := by rw [Polynomial.add_comp]; ring
  map_smul' c P := by
    simp only [RingHom.id_apply, Polynomial.smul_eq_C_mul, Polynomial.mul_comp, Polynomial.C_comp]
    ring

private theorem shiftOp_apply (d : ℚ) (P : Polynomial ℚ) :
    shiftOp d P = (Polynomial.X + 1) ^ 2 * P.comp (Polynomial.X + 1) -
      (Polynomial.X ^ 2 + Polynomial.C d * Polynomial.X) * P := rfl

private theorem shiftOp_jFraction (d : ℚ) :
    (PowerSeries.mk fun n ↦ ((shiftOp d ^ n) 1).eval 0) =
      jFraction (fun k ↦ (((k - 1 : ℕ) : ℚ) + 2 - d) * (k : ℚ) ^ 3)
        (fun h ↦ ((h : ℚ) + 1) * (2 * (h : ℚ) + 1) - d * (h : ℚ)) := by
  have hcomp : ∀ k, (fallFact k).comp (Polynomial.X + 1) =
      fallFact k + Polynomial.C (k : ℚ) * fallFact (k - 1) := fun k ↦ by
    induction k with
    | zero => simp [fallFact]
    | succ k ih =>
      rw [fallFact_succ, Polynomial.mul_comp, ih, Polynomial.sub_comp, Polynomial.X_comp,
        Polynomial.C_comp, Nat.add_sub_cancel]
      rcases k with _ | k
      · simp [fallFact]
      · rw [fallFact_succ k, Nat.add_sub_cancel]
        simp only [Nat.cast_add, Nat.cast_one, map_add, map_one]; ring
  have hff : ∀ k, shiftOp d (fallFact k) =
      ((k : ℚ) ^ 3) • fallFact (k - 1) +
        (((k : ℚ) + 1) * (2 * (k : ℚ) + 1) - d * (k : ℚ)) • fallFact k +
        ((k : ℚ) + 2 - d) • fallFact (k + 1) := fun k ↦ by
    rw [shiftOp_apply, hcomp, fallFact_succ, Polynomial.smul_eq_C_mul,
      Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul]
    rcases k with _ | k
    · simp [fallFact, map_sub, map_ofNat]; ring
    · rw [Nat.add_sub_cancel, fallFact_succ k]
      simp only [Nat.cast_add, Nat.cast_one, map_sub, map_pow, map_add, map_mul, map_ofNat, map_one]
      ring
  let a : ℕ → ℚ := fun h ↦ (h : ℚ) + 2 - d
  let b : ℕ → ℚ := fun h ↦ (h : ℚ) ^ 3
  let c : ℕ → ℚ := fun h ↦ ((h : ℚ) + 1) * (2 * (h : ℚ) + 1) - d * (h : ℚ)
  have hm : ∀ n k, ((shiftOp d ^ n) (fallFact k)).eval 0 = motzkinWeightSum3 a b c n k 0 := by
    intro n; induction n with
    | zero =>
      intro k; rw [pow_zero, one_apply_eq_self, motzkinWeightSum3_zero]
      rcases k with _ | k <;> simp [fallFact, Polynomial.eval_prod, Finset.prod_range_succ']
    | succ n ih =>
      intro k; rw [pow_succ, mul_apply_eq_comp, motzkinWeightSum3_succ_left]
      rcases k with _ | k
      · have h0 : shiftOp d (fallFact 0) = c 0 • fallFact 0 + a 0 • fallFact 1 := by
          simpa [a, c] using hff 0
        rw [h0, map_add, map_smul, map_smul, Polynomial.eval_add, Polynomial.eval_smul,
          Polynomial.eval_smul, smul_eq_mul, smul_eq_mul, ih 0, ih 1]; ring
      · have hs : shiftOp d (fallFact (k + 1)) = b (k + 1) • fallFact k +
            c (k + 1) • fallFact (k + 1) + a (k + 1) • fallFact (k + 2) := by
          simpa [a, b, c, Nat.add_sub_cancel] using hff (k + 1)
        rw [hs, map_add, map_add, map_smul, map_smul, map_smul, Polynomial.eval_add,
          Polynomial.eval_add, Polynomial.eval_smul, Polynomial.eval_smul, Polynomial.eval_smul,
          smul_eq_mul, smul_eq_mul, smul_eq_mul, ih k, ih (k + 1), ih (k + 2)]; ring
  rw [← flajolet_motzkin_jFraction a b c]; ext n
  rw [coeff_mk, coeff_mk, ← motzkinWeightSum3_def, ← hm n 0]; simp [fallFact]

private theorem coeff_pow_eq_zero_of_lt {R : Type*} [CommRing R] {f : R⟦X⟧}
    (hf : constantCoeff f = 0) {m n : ℕ} (h : n < m) : coeff n (f ^ m) = 0 := by
  induction m generalizing n with
  | zero => omega
  | succ m ih =>
    rw [pow_succ', coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rcases k with _ | k
    · rw [coeff_zero_eq_constantCoeff_apply, hf, zero_mul]
    · rw [ih (by have := Finset.mem_range.mp hk; omega), mul_zero]

private noncomputable def wallisOp (d : ℚ) : Module.End ℚ ℚ⟦X⟧ :=
  (1 / 4 : ℚ) • ((PowerSeries.derivative (R := ℚ)).toLinearMap ^ 2 + d • 1)

private theorem wallisOp_apply (d : ℚ) (g : ℚ⟦X⟧) :
    wallisOp d g = C (1 / 4 : ℚ) * (d⁄dX (d⁄dX g) + C d * g) := by
  simp only [wallisOp, LinearMap.smul_apply, LinearMap.add_apply, one_apply_eq_self,
    pow_apply_eq_iterate, Function.iterate_succ_apply, Function.iterate_zero_apply,
    smul_eq_C_mul]; rfl

private theorem wallisOp_pow_apply (d : ℚ) (r : ℕ) (g : ℚ⟦X⟧) :
    (wallisOp d ^ r) g = C ((1 / 4 : ℚ) ^ r) *
      ∑ k ∈ Finset.range (r + 1), C ((r.choose k : ℚ) * d ^ (r - k)) * (d⁄dX)^[2 * k] g := by
  let D2 : Module.End ℚ ℚ⟦X⟧ := (PowerSeries.derivative (R := ℚ)).toLinearMap ^ 2
  have hD2 : ∀ k (h : ℚ⟦X⟧), (D2 ^ k) h = (d⁄dX)^[2 * k] h := fun k h ↦ by
    dsimp only [D2]; rw [← pow_mul, pow_apply_eq_iterate]; rfl
  rw [show wallisOp d = (1 / 4 : ℚ) • (D2 + d • (1 : Module.End ℚ ℚ⟦X⟧)) from rfl, smul_pow,
    LinearMap.smul_apply, smul_eq_C_mul, ((Commute.one_right D2).smul_right d).add_pow]
  congr 1; rw [LinearMap.sum_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_pow, one_pow, mul_apply_eq_comp, mul_apply_eq_comp, LinearMap.smul_apply,
    one_apply_eq_self, show ((r.choose k : Module.End ℚ ℚ⟦X⟧) g) = (r.choose k : ℚ) • g by
      rw [show (r.choose k : Module.End ℚ ℚ⟦X⟧) = (r.choose k : ℕ) • (1 : Module.End ℚ ℚ⟦X⟧) by
        simp, LinearMap.smul_apply, one_apply_eq_self, Nat.cast_smul_eq_nsmul],
    map_smul, map_smul, hD2, smul_eq_C_mul, smul_eq_C_mul, map_mul]; ring

private theorem eval_shiftOp_of_series (d : ℚ) (G : ℕ → ℚ⟦X⟧)
    (hc0 : constantCoeff (G 0) = 1) (hM0 : wallisOp d (G 0) = 0)
    (hord : ∀ m k, k < 2 * m → coeff k (G m) = 0)
    (hrec : ∀ m, wallisOp d (G (m + 1)) = C (((m + 1 : ℕ) : ℚ) ^ 2) * G m -
      C (((m + 1 : ℕ) : ℚ) ^ 2 + d * ((m + 1 : ℕ) : ℚ)) * G (m + 1)) (n : ℕ) :
    constantCoeff ((wallisOp d ^ n) (∑ m ∈ Finset.range (n + 1), G m)) =
      ((shiftOp d ^ n) 1).eval 0 := by
  let cA : ℕ → ℕ → ℚ := fun m r ↦ constantCoeff ((wallisOp d ^ r) (G m))
  have h0 : ∀ r, cA 0 r = if r = 0 then 1 else 0 := fun r ↦ by
    dsimp only [cA]; rcases r with _ | r
    · simp [hc0]
    · rw [pow_succ, mul_apply_eq_comp, hM0, map_zero, map_zero]; simp
  have hlt : ∀ m r, r < m → cA m r = 0 := fun m r hrm ↦ by
    dsimp only [cA]; rw [wallisOp_pow_apply, map_mul, map_sum, Finset.mul_sum]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [map_mul, constantCoeff_iterate_derivative, hord m (2 * k) (by omega), mul_zero, mul_zero,
      mul_zero]
  have hstep_cA : ∀ m r, cA (m + 1) (r + 1) = ((m + 1 : ℕ) : ℚ) ^ 2 * cA m r -
      (((m + 1 : ℕ) : ℚ) ^ 2 + d * ((m + 1 : ℕ) : ℚ)) * cA (m + 1) r := fun m r ↦ by
    dsimp only [cA]
    rw [pow_succ, mul_apply_eq_comp, hrec, ← smul_eq_C_mul, ← smul_eq_C_mul, map_sub, map_smul,
      map_smul, ← coeff_zero_eq_constantCoeff_apply, map_sub, coeff_smul, coeff_smul, smul_eq_mul,
      smul_eq_mul, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply]
  let Φ : Polynomial ℚ → ℕ → ℚ := fun R r ↦ ∑ m ∈ Finset.range (r + 1), R.eval (m : ℚ) * cA m r
  have hstep : ∀ R r, Φ R (r + 1) = Φ (shiftOp d R) r := fun R r ↦ by
    dsimp only [Φ]
    rw [Finset.sum_range_succ', h0 (r + 1),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero r)), mul_zero, add_zero]
    rw [Finset.sum_congr rfl (fun m _ ↦ show R.eval ((m + 1 : ℕ) : ℚ) * cA (m + 1) (r + 1) =
      R.eval ((m + 1 : ℕ) : ℚ) * ((m + 1 : ℕ) : ℚ) ^ 2 * cA m r -
        R.eval ((m + 1 : ℕ) : ℚ) * (((m + 1 : ℕ) : ℚ) ^ 2 + d * ((m + 1 : ℕ) : ℚ)) * cA (m + 1) r
        by rw [hstep_cA]; ring), Finset.sum_sub_distrib]
    let g : ℕ → ℚ := fun m ↦ R.eval (m : ℚ) * ((m : ℚ) ^ 2 + d * (m : ℚ)) * cA m r
    have htop : g (r + 1) = 0 := by
      dsimp only [g]; rw [hlt (r + 1) r (Nat.lt_succ_self r), mul_zero]
    have hshift : (∑ m ∈ Finset.range (r + 1), g (m + 1)) = ∑ m ∈ Finset.range (r + 1), g m := by
      calc (∑ m ∈ Finset.range (r + 1), g (m + 1))
          = (∑ m ∈ Finset.range (r + 1), g (m + 1)) + g 0 := by simp [g]
        _ = ∑ m ∈ Finset.range (r + 2), g m := (Finset.sum_range_succ' g (r + 1)).symm
        _ = ∑ m ∈ Finset.range (r + 1), g m := by rw [Finset.sum_range_succ, htop, add_zero]
    rw [show (∑ m ∈ Finset.range (r + 1),
        R.eval ((m + 1 : ℕ) : ℚ) * (((m + 1 : ℕ) : ℚ) ^ 2 + d * ((m + 1 : ℕ) : ℚ)) * cA (m + 1) r) =
      ∑ m ∈ Finset.range (r + 1), g m from hshift, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [g, shiftOp_apply, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C,
      Polynomial.eval_comp, Nat.cast_add, Nat.cast_one]; ring
  have hiter : ∀ r R, Φ R r = ((shiftOp d ^ r) R).eval 0 := fun r ↦ by
    induction r with
    | zero => intro R; simp [Φ, h0]
    | succ r ih => intro R; rw [hstep, ih, pow_succ, mul_apply_eq_comp]
  simpa [Φ, cA, map_sum] using hiter n 1

private theorem eval_shiftOp_zero_and_one (n : ℕ) :
    ((shiftOp 0 ^ n) 1).eval 0 = (unsignedGenocchi n : ℚ) ∧
    ((shiftOp 1 ^ n) 1).eval 0 = (medianGenocchi n : ℚ) := by
  let s := PowerSeries.sin ℚ; let c := PowerSeries.cos ℚ
  let α : ℕ → ℚ := fun m ↦ (4 : ℚ) ^ m * (m.factorial : ℚ) ^ 2 / ((2 * m).factorial : ℚ)
  let β : ℕ → ℚ := fun m ↦ (4 : ℚ) ^ m * (m.factorial : ℚ) ^ 2 / ((2 * m + 1).factorial : ℚ)
  let U : ℕ → ℚ⟦X⟧ := fun N ↦ ∑ m ∈ Finset.range (N + 1), C (β m) * s ^ (2 * m + 1)
  have hβ : ∀ m, β m * ((2 * m + 1 : ℕ) : ℚ) = α m ∧
      β m * ((2 * m + 2 : ℕ) : ℚ) = α (m + 1) ∧
      (2 : ℚ) * β m = (1 / ((m + 1 : ℕ) : ℚ)) * α (m + 1) ∧
      (1 / 4 : ℚ) * α (m + 1) * ((2 * m + 2 : ℕ) : ℚ) * ((2 * m + 1 : ℕ) : ℚ) =
        ((m + 1 : ℕ) : ℚ) ^ 2 * α m := fun m ↦ by
    dsimp only [α, β]
    rw [pow_succ, Nat.factorial_succ m, show 2 * (m + 1) = (2 * m + 1) + 1 by omega,
      Nat.factorial_succ (2 * m + 1), Nat.factorial_succ (2 * m)]; push_cast
    have h1 : ((2 * m).factorial : ℚ) ≠ 0 := by positivity
    have h2 : (2 * (m : ℚ) + 1) ≠ 0 := by positivity
    have h3 : (2 * (m : ℚ) + 1 + 1) ≠ 0 := by positivity
    have h4 : ((m : ℚ) + 1) ≠ 0 := by positivity
    exact ⟨by field_simp, by field_simp; ring, by field_simp; ring, by field_simp; ring⟩
  have hdcs : ∀ k : ℕ, d⁄dX (c * s ^ (k + 1)) =
      ((k + 1 : ℕ) : ℚ⟦X⟧) * s ^ k - ((k + 2 : ℕ) : ℚ⟦X⟧) * s ^ (k + 2) := fun k ↦ by
    rw [Derivation.leibniz, trig_basic.2.2.2.2.2.2.1, derivative_pow, trig_basic.2.2.2.2.2.1,
      Nat.add_sub_cancel, smul_eq_mul, smul_eq_mul]
    have hc2 : c ^ 2 = 1 - s ^ 2 := by linear_combination trig_basic.2.2.2.2.2.2.2.1
    rw [show c * (((k + 1 : ℕ) : ℚ⟦X⟧) * s ^ k * c) + s ^ (k + 1) * (-s) =
      ((k + 1 : ℕ) : ℚ⟦X⟧) * s ^ k * c ^ 2 - s ^ (k + 2) by
        rw [show k + 2 = (k + 1) + 1 by omega, pow_succ]; ring, hc2]; push_cast; ring
  have hdn : ∀ k : ℕ, d⁄dX (k : ℚ⟦X⟧) = 0 := fun k ↦ by rw [← map_natCast C, derivative_C]
  have hU : ∀ N k, k ≤ 2 * N + 1 → coeff k (U N) = coeff k (X * secS) := fun N k hk ↦ by
    have hd : d⁄dX (c * U N) = 1 - C (α (N + 1)) * s ^ (2 * (N + 1)) := by
      dsimp only [U]; rw [Finset.mul_sum, map_sum]
      have ht : ∀ m, d⁄dX (c * (C (β m) * s ^ (2 * m + 1))) =
          C (α m) * s ^ (2 * m) - C (α (m + 1)) * s ^ (2 * (m + 1)) := fun m ↦ by
        rw [mul_left_comm, derivative_C_mul_rat, hdcs (2 * m)]
        have hC1 := congrArg (C (R := ℚ)) (hβ m).1
        have hC2 := congrArg (C (R := ℚ)) (hβ m).2.1
        simp only [map_mul, map_natCast] at hC1 hC2
        rw [show 2 * (m + 1) = 2 * m + 2 by omega]
        linear_combination s ^ (2 * m) * hC1 - s ^ (2 * m + 2) * hC2
      rw [Finset.sum_congr rfl (fun m _ ↦ ht m),
        Finset.sum_range_sub' (fun m ↦ C (α m) * s ^ (2 * m)) (N + 1)]; simp [α]
    have hcU : ∀ j ≤ 2 * N + 1, coeff j (c * U N) = coeff j X := fun j hj ↦ by
      rcases j with _ | j
      · simp [U, s, trig_basic.2.1]
      · have hdj := congrArg (coeff j) hd
        rw [coeff_derivative, map_sub, coeff_one, coeff_C_mul,
          coeff_pow_eq_zero_of_lt trig_basic.2.1 (by omega : j < 2 * (N + 1)), mul_zero,
          sub_zero] at hdj
        have hrhs : coeff (j + 1) (X : ℚ⟦X⟧) * (j + 1 : ℚ) = if j = 0 then 1 else 0 := by
          rcases j with _ | j <;> simp [coeff_X]
        exact mul_right_cancel₀ (by positivity : (j + 1 : ℚ) ≠ 0) (hdj.trans hrhs.symm)
    have h0 : coeff k (secS * (c * U N - X)) = 0 := by
      rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      exact Finset.sum_eq_zero fun j _ ↦ by rw [map_sub, hcU (k - j) (by omega), sub_self, mul_zero]
    have halg : secS * (c * U N - X) = U N - X * secS := by
      linear_combination U N * trig_basic.2.2.1
    rw [halg, map_sub] at h0; linarith
  constructor
  · let E : ℕ → ℚ⟦X⟧ := fun m ↦ C (α m) * s ^ (2 * m)
    have hM0_s : ∀ m, wallisOp 0 (E (m + 1)) = C (((m + 1 : ℕ) : ℚ) ^ 2) * E m -
        C (((m + 1 : ℕ) : ℚ) ^ 2 + 0 * ((m + 1 : ℕ) : ℚ)) * E (m + 1) := fun m ↦ by
      have hd2 : d⁄dX (d⁄dX (s ^ (2 * (m + 1)))) =
          ((2 * m + 2 : ℕ) : ℚ⟦X⟧) * (((2 * m + 1 : ℕ) : ℚ⟦X⟧) * s ^ (2 * m) -
            ((2 * m + 2 : ℕ) : ℚ⟦X⟧) * s ^ (2 * (m + 1))) := by
        rw [derivative_pow, trig_basic.2.2.2.2.2.1, show 2 * (m + 1) - 1 = 2 * m + 1 by omega,
          show ((2 * (m + 1) : ℕ) : ℚ⟦X⟧) * s ^ (2 * m + 1) * c =
            ((2 * m + 2 : ℕ) : ℚ⟦X⟧) * (c * s ^ (2 * m + 1)) by push_cast; ring,
          Derivation.leibniz, hdn, hdcs (2 * m), smul_eq_mul, smul_eq_mul, mul_zero, add_zero,
          show 2 * (m + 1) = 2 * m + 2 by omega]
      have hC := congrArg (C (R := ℚ)) (hβ m).2.2.2
      have h4 : C (1 / 4 : ℚ) * ((2 * m + 2 : ℕ) : ℚ⟦X⟧) ^ 2 = ((m + 1 : ℕ) : ℚ⟦X⟧) ^ 2 := by
        rw [← map_natCast C, ← map_natCast C, ← map_pow, ← map_pow, ← map_mul]; congr 1
        push_cast; ring
      rw [wallisOp_apply]; dsimp only [E]
      rw [derivative_C_mul_rat, derivative_C_mul_rat, map_zero, zero_mul, add_zero, hd2]
      simp only [zero_mul, add_zero, map_mul, map_pow, map_natCast] at hC ⊢
      linear_combination s ^ (2 * m) * hC - C (α (m + 1)) * s ^ (2 * (m + 1)) * h4
    rw [← eval_shiftOp_of_series 0 E (by simp [E, α]) (by rw [wallisOp_apply]; simp [E, α])
      (fun m k hk ↦ by dsimp only [E]; rw [coeff_C_mul, coeff_pow_eq_zero_of_lt trig_basic.2.1 hk,
        mul_zero]) hM0_s n]
    have h2sU : wallisOp 0 (C (2 : ℚ) * s * U (n + 1)) =
        (∑ m ∈ Finset.range (n + 2), E m) - C ((n + 2 : ℕ) : ℚ) * E (n + 2) := by
      have hrew : C (2 : ℚ) * s * U (n + 1) =
          ∑ m ∈ Finset.range (n + 2), C (1 / ((m + 1 : ℕ) : ℚ)) * E (m + 1) := by
        dsimp only [U, E]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
        have hC := congrArg (C (R := ℚ)) (hβ m).2.2.1; simp only [map_mul] at hC
        rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, pow_succ]
        linear_combination s ^ (2 * m + 1) * s * hC
      rw [hrew, map_sum]
      have ht : ∀ m ∈ Finset.range (n + 2), wallisOp 0 (C (1 / ((m + 1 : ℕ) : ℚ)) * E (m + 1)) =
          E m + (C ((m : ℕ) : ℚ) * E m - C ((m + 1 : ℕ) : ℚ) * E (m + 1)) := fun m _ ↦ by
        rw [← smul_eq_C_mul, map_smul, smul_eq_C_mul, hM0_s, zero_mul, add_zero, ← mul_sub,
          ← mul_assoc, ← map_mul, show (1 / ((m + 1 : ℕ) : ℚ)) * ((m + 1 : ℕ) : ℚ) ^ 2 =
            ((m + 1 : ℕ) : ℚ) by field_simp [show ((m + 1 : ℕ) : ℚ) ≠ 0 by positivity],
          Nat.cast_add, Nat.cast_one, map_add, map_one]; ring
      rw [Finset.sum_congr rfl ht, Finset.sum_add_distrib,
        Finset.sum_range_sub' (fun m ↦ C ((m : ℕ) : ℚ) * E m) (n + 2)]; simp [sub_eq_add_neg]
    have hM0_pow : ∀ g, constantCoeff ((wallisOp 0 ^ n) g) =
        (1 / 4 : ℚ) ^ n * ((2 * n).factorial : ℚ) * coeff (2 * n) g := fun g ↦ by
      rw [wallisOp_pow_apply, map_mul, constantCoeff_C, map_sum, Finset.sum_eq_single n]
      · simp [constantCoeff_iterate_derivative, mul_assoc]
      · intro k hk hkn; have hlt : 0 < n - k := by have := Finset.mem_range.mp hk; omega
        rw [zero_pow (by omega), mul_zero, map_zero, zero_mul, map_zero]
      · simp
    have hc2n : coeff (2 * n) (∑ m ∈ Finset.range (n + 1), E m) =
        coeff (2 * n) (wallisOp 0 (C (2 : ℚ) * s * U (n + 1))) := by
      have hz : ∀ j, n < j → coeff (2 * n) (E j) = 0 := fun j hj ↦ by
        dsimp only [E]
        rw [coeff_C_mul, coeff_pow_eq_zero_of_lt trig_basic.2.1 (by omega : 2 * n < 2 * j),
          mul_zero]
      rw [h2sU, map_sub, Finset.sum_range_succ (fun m ↦ E m) (n + 1), map_add,
        hz (n + 1) (by omega), add_zero, coeff_C_mul, hz (n + 2) (by omega), mul_zero, sub_zero]
    have hcsU : coeff (2 * n + 2) (s * U (n + 1)) = coeff (2 * n + 2) (X * tanS) := by
      have h0 : coeff (2 * n + 2) (s * (U (n + 1) - X * secS)) = 0 := by
        rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        exact Finset.sum_eq_zero fun j _ ↦ by
          rw [map_sub, hU (n + 1) (2 * n + 2 - j) (by omega), sub_self, mul_zero]
      have halg : s * (U (n + 1) - X * secS) = s * U (n + 1) - X * tanS := by
        dsimp only [s, tanS]; ring
      rw [halg, map_sub] at h0; linarith
    rw [hM0_pow, hc2n, wallisOp_apply, map_zero, zero_mul, add_zero, coeff_C_mul, coeff_derivative,
      coeff_derivative, mul_assoc (C (2 : ℚ)), coeff_C_mul,
      show 2 * n + 1 + 1 = 2 * n + 2 by omega, hcsU, show 2 * n + 2 = (2 * n + 1) + 1 by omega,
      coeff_succ_X_mul, coeff_secS_tanS_parity.2.2.2, Nat.factorial_succ (2 * n)]
    have h4 := congrArg (Nat.cast (R := ℚ)) (four_pow_mul_unsignedGenocchi n); push_cast at h4
    have hmul : (1 / 4 : ℚ) ^ n * (4 : ℚ) ^ n = 1 := by rw [← mul_pow]; norm_num
    push_cast
    have hcalc : (1 / 4 : ℚ) ^ n * ((2 * n).factorial : ℚ) *
        (1 / 4 * (2 * ((Nat.eulerZigzag (2 * n + 1) : ℚ) /
          (((2 * n : ℚ) + 1) * ((2 * n).factorial : ℚ))) * (2 * n + 1 + 1) * (2 * n + 1))) =
        (1 / 4 : ℚ) ^ n * (((n : ℚ) + 1) * (Nat.eulerZigzag (2 * n + 1) : ℚ)) := by
      field_simp [show ((2 * n).factorial : ℚ) ≠ 0 by positivity,
        show (2 * (n : ℚ) + 1) ≠ 0 by positivity]; ring
    rw [hcalc]; linear_combination -(1 / 4 : ℚ) ^ n * h4 + (unsignedGenocchi n : ℚ) * hmul
  · let F : ℕ → ℚ⟦X⟧ := fun m ↦ C (α m) * (c * s ^ (2 * m))
    have hM1_0 : wallisOp 1 (F 0) = 0 := by
      rw [wallisOp_apply]; dsimp only [F, α]
      simp only [pow_zero, mul_zero, Nat.factorial_zero, Nat.cast_one, one_pow, mul_one, div_one,
        map_one, one_mul]
      rw [trig_basic.2.2.2.2.2.2.1, map_neg, trig_basic.2.2.2.2.2.1]; ring
    have hM1_s : ∀ m, wallisOp 1 (F (m + 1)) = C (((m + 1 : ℕ) : ℚ) ^ 2) * F m -
        C (((m + 1 : ℕ) : ℚ) ^ 2 + 1 * ((m + 1 : ℕ) : ℚ)) * F (m + 1) := fun m ↦ by
      have hd2 : d⁄dX (d⁄dX (c * s ^ (2 * (m + 1)))) + c * s ^ (2 * (m + 1)) =
          ((2 * m + 2 : ℕ) : ℚ⟦X⟧) * ((2 * m + 1 : ℕ) : ℚ⟦X⟧) * (c * s ^ (2 * m)) -
            (4 : ℚ⟦X⟧) * ((m + 1 : ℕ) : ℚ⟦X⟧) * (((m + 1 : ℕ) : ℚ⟦X⟧) + 1) *
              (c * s ^ (2 * (m + 1))) := by
        rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, hdcs (2 * m + 1), map_sub,
          Derivation.leibniz, Derivation.leibniz, hdn, hdn, derivative_pow, derivative_pow,
          trig_basic.2.2.2.2.2.1, Nat.add_sub_cancel, show 2 * m + 1 + 2 - 1 = 2 * m + 2 by omega]
        simp only [smul_eq_mul]; push_cast; ring
      have hC := congrArg (C (R := ℚ)) (hβ m).2.2.2
      have h4 : C (1 / 4 : ℚ) * (4 : ℚ⟦X⟧) = 1 := by rw [← map_ofNat C 4, ← map_mul]; norm_num
      rw [wallisOp_apply]; dsimp only [F]
      rw [derivative_C_mul_rat, derivative_C_mul_rat, map_one, one_mul, ← mul_add, hd2]
      simp only [map_mul, map_add, map_pow, map_natCast, one_mul] at hC ⊢
      linear_combination (c * s ^ (2 * m)) * hC -
        C (α (m + 1)) * ((m + 1 : ℕ) : ℚ⟦X⟧) * (((m + 1 : ℕ) : ℚ⟦X⟧) + 1) *
          (c * s ^ (2 * (m + 1))) * h4
    have hU_d : d⁄dX (U n) = ∑ m ∈ Finset.range (n + 1), F m := by
      dsimp only [U, F]; rw [map_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [derivative_C_mul_rat, derivative_pow, trig_basic.2.2.2.2.2.1, Nat.add_sub_cancel]
      have hC := congrArg (C (R := ℚ)) (hβ m).1
      simp only [map_mul, map_natCast] at hC; linear_combination s ^ (2 * m) * c * hC
    rw [← eval_shiftOp_of_series 1 F (by simp [F, α, c, trig_basic.1]) hM1_0
      (fun m k hk ↦ by
        dsimp only [F]; rw [coeff_C_mul, mul_comm c, coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        have hz : (∑ j ∈ Finset.range (k + 1), coeff j (s ^ (2 * m)) * coeff (k - j) c) = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by
            have := Finset.mem_range.mp hj
            rw [coeff_pow_eq_zero_of_lt trig_basic.2.1 (by omega), zero_mul]
        rw [hz, mul_zero]) hM1_s n,
      ← hU_d, wallisOp_pow_apply, map_mul, constantCoeff_C, map_sum, Finset.mul_sum]
    have hterm : ∀ k ∈ Finset.range (n + 1),
        (1 / 4 : ℚ) ^ n * constantCoeff (C ((n.choose k : ℚ) * (1 : ℚ) ^ (n - k)) *
          (d⁄dX)^[2 * k] (d⁄dX (U n))) =
        (1 / 4 : ℚ) ^ n * ((n.choose k : ℚ) * (augmentedEuler (2 * k) : ℚ)) := fun k hk ↦ by
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [one_pow, mul_one, map_mul, constantCoeff_C, constantCoeff_iterate_derivative,
        coeff_derivative, hU n (2 * k + 1) (by omega), coeff_succ_X_mul,
        coeff_secS_tanS_parity.2.2.1, augmentedEuler_def]
      push_cast; field_simp [show ((2 * k).factorial : ℚ) ≠ 0 by positivity]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have h4 := congrArg (Nat.cast (R := ℚ)) (four_pow_mul_medianGenocchi n); push_cast at h4
    have hmul : (1 / 4 : ℚ) ^ n * (4 : ℚ) ^ n = 1 := by rw [← mul_pow]; norm_num
    linear_combination -(1 / 4 : ℚ) ^ n * h4 + (medianGenocchi n : ℚ) * hmul

/-- Every unsigned Genocchi number `g_n` is odd (`Lucas 1877`). -/
theorem odd_unsignedGenocchi (n : ℕ) : Odd (unsignedGenocchi n) := by
  let Lℤ : Module.End ℤ (Polynomial ℤ) :=
    { toFun := fun P ↦ (Polynomial.X + 1) ^ 2 * P.comp (Polynomial.X + 1) - Polynomial.X ^ 2 * P
      map_add' := fun P Q ↦ by rw [Polynomial.add_comp]; ring
      map_smul' := fun c P ↦ by
        simp only [RingHom.id_apply, Polynomial.smul_eq_C_mul, Polynomial.mul_comp,
          Polynomial.C_comp]; ring }
  have hcast : ∀ r, ((Lℤ ^ r) 1).map (Int.castRingHom ℚ) = (shiftOp 0 ^ r) 1 := fun r ↦ by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp, ← ih]
      change ((Polynomial.X + 1) ^ 2 * ((Lℤ ^ r) 1).comp (Polynomial.X + 1) -
        Polynomial.X ^ 2 * (Lℤ ^ r) 1).map (Int.castRingHom ℚ) = _
      simp only [shiftOp_apply, map_zero, zero_mul, add_zero, Polynomial.map_sub,
        Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_X,
        Polynomial.map_one, Polynomial.map_comp]
  have hpar : ∀ r, Odd (((Lℤ ^ r) 1).eval 0) ∧ Odd (((Lℤ ^ r) 1).eval 1) := fun r ↦ by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ', mul_apply_eq_comp]
      change Odd (((Polynomial.X + 1) ^ 2 * ((Lℤ ^ r) 1).comp (Polynomial.X + 1) -
        Polynomial.X ^ 2 * (Lℤ ^ r) 1).eval 0) ∧
        Odd (((Polynomial.X + 1) ^ 2 * ((Lℤ ^ r) 1).comp (Polynomial.X + 1) -
          Polynomial.X ^ 2 * (Lℤ ^ r) 1).eval 1)
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_comp, zero_add, one_pow, one_mul,
        zero_pow (by decide : 2 ≠ 0), zero_mul, sub_zero]
      refine ⟨ih.2, ?_⟩
      obtain ⟨k, hk⟩ := ih.2; exact ⟨2 * ((Lℤ ^ r) 1).eval (1 + 1) - k - 1, by omega⟩
  have heval : ((((Lℤ ^ n) 1).eval (0 : ℤ) : ℤ) : ℚ) = (unsignedGenocchi n : ℚ) := by
    rw [← (eval_shiftOp_zero_and_one n).1, ← hcast n, ← Polynomial.coeff_zero_eq_eval_zero,
      ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map]; rfl
  have hint : ((Lℤ ^ n) 1).eval (0 : ℤ) = (unsignedGenocchi n : ℤ) :=
    Int.cast_injective (α := ℚ) heval
  obtain ⟨k, hk⟩ := (hpar n).1; rw [hint] at hk; exact ⟨k.toNat, by omega⟩

/-- S-fraction coefficients for `g_n`: `α_{2k-1} = k^2`, `α_{2k} = k(k + 1)` (`k ≥ 1`). -/
def genocchiSFracAlpha : ℕ → ℤ
  | 0 => 0
  | k + 1 =>
      if Even k then ((k / 2 + 1 : ℕ) : ℤ) ^ 2
      else ((k / 2 + 1 : ℕ) : ℤ) * ((k / 2 + 2 : ℕ) : ℤ)

@[simp] theorem genocchiSFracAlpha_two_mul_add_one (k : ℕ) :
    genocchiSFracAlpha (2 * k + 1) = ((k + 1 : ℕ) : ℤ) ^ 2 := by simp [genocchiSFracAlpha]

@[simp] theorem genocchiSFracAlpha_two_mul_add_two (k : ℕ) :
    genocchiSFracAlpha (2 * k + 2) = ((k + 1 : ℕ) : ℤ) * ((k + 2 : ℕ) : ℤ) := by
  rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, genocchiSFracAlpha,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.not_even_two_mul_add_one k)),
    show (2 * k + 1) / 2 = k by omega]

/-- **Classical S-fraction for `g_n`**. -/
theorem unsignedGenocchi_sFraction :
    (PowerSeries.mk fun n ↦ (unsignedGenocchi n : ℤ)) = sFraction genocchiSFracAlpha := by
  have hq : (PowerSeries.mk fun n ↦ (unsignedGenocchi n : ℚ)) =
      sFraction (fun k ↦ (genocchiSFracAlpha k : ℚ)) := by
    have hev := tFraction_even_contraction
      (α := fun k ↦ (genocchiSFracAlpha k : ℚ)) (δ := (0 : ℕ → ℚ))
      (β := fun k ↦ (((k - 1 : ℕ) : ℚ) + 2 - 0) * (k : ℚ) ^ 3)
      (γ := fun h ↦ ((h : ℚ) + 1) * (2 * (h : ℚ) + 1) - 0 * (h : ℚ))
      (fun _ ↦ rfl) (by simp [genocchiSFracAlpha_two_mul_add_one 0])
      (fun n ↦ by
        simp only [Pi.zero_apply, add_zero, show 2 * n + 3 = 2 * (n + 1) + 1 by omega,
          genocchiSFracAlpha_two_mul_add_two, genocchiSFracAlpha_two_mul_add_one]; push_cast; ring)
      (fun n ↦ by
        simp only [Nat.add_sub_cancel, sub_zero, genocchiSFracAlpha_two_mul_add_one,
          genocchiSFracAlpha_two_mul_add_two]; push_cast; ring)
    rw [tFraction_zero_right] at hev; rw [hev, ← shiftOp_jFraction 0]
    ext n; rw [coeff_mk, coeff_mk, (eval_shiftOp_zero_and_one n).1]
  ext n; apply Int.cast_injective (α := ℚ)
  have hm := congrArg (coeff n) (map_sFraction (Int.castRingHom ℚ) genocchiSFracAlpha)
  rw [coeff_map] at hm
  simpa [coeff_mk, Function.comp_def] using (congrArg (coeff n) hq).trans hm.symm

/-- **Once-shifted T-fraction for `g_{n+1}`**. -/
theorem unsignedGenocchi_shift_tFraction :
    (PowerSeries.mk fun n ↦ (unsignedGenocchi (n + 1) : ℤ)) =
      tFraction (fun k ↦ genocchiSFracAlpha (k + 1)) (fun k ↦ if k = 1 then 1 else 0) := by
  have h := tFraction_restrict_seq
    (a' := fun n ↦ (unsignedGenocchi n : ℤ))
    (α' := genocchiSFracAlpha) (δ' := (0 : ℕ → ℤ))
    (α := fun k ↦ genocchiSFracAlpha (k + 1)) (δ := fun k ↦ if k = 1 then 1 else 0)
    (by simpa using unsignedGenocchi_sFraction) rfl rfl (fun _ ↦ rfl)
    (by simp [genocchiSFracAlpha_two_mul_add_one 0]) (fun _ ↦ by simp)
  simpa [genocchiSFracAlpha_two_mul_add_one 0] using h

/-- S-fraction coefficients for `h_n`: `α_{2k-1} = α_{2k} = k^2` (`k ≥ 1`). -/
def medianGenocchiSFracAlpha : ℕ → ℤ
  | 0 => 0
  | k + 1 => ((k / 2 + 1 : ℕ) : ℤ) ^ 2

@[simp] theorem medianGenocchiSFracAlpha_two_mul_add_one (k : ℕ) :
    medianGenocchiSFracAlpha (2 * k + 1) = ((k + 1 : ℕ) : ℤ) ^ 2 := by
  simp [medianGenocchiSFracAlpha]

@[simp] theorem medianGenocchiSFracAlpha_two_mul_add_two (k : ℕ) :
    medianGenocchiSFracAlpha (2 * k + 2) = ((k + 1 : ℕ) : ℤ) ^ 2 := by
  rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, medianGenocchiSFracAlpha,
    show (2 * k + 1) / 2 = k by omega]

/-- **Classical S-fraction for `h_n`**. -/
theorem medianGenocchi_sFraction :
    (PowerSeries.mk fun n ↦ (medianGenocchi n : ℤ)) = sFraction medianGenocchiSFracAlpha := by
  have hq : (PowerSeries.mk fun n ↦ (medianGenocchi n : ℚ)) =
      sFraction (fun k ↦ (medianGenocchiSFracAlpha k : ℚ)) := by
    have hev := tFraction_even_contraction
      (α := fun k ↦ (medianGenocchiSFracAlpha k : ℚ)) (δ := (0 : ℕ → ℚ))
      (β := fun k ↦ (((k - 1 : ℕ) : ℚ) + 2 - 1) * (k : ℚ) ^ 3)
      (γ := fun h ↦ ((h : ℚ) + 1) * (2 * (h : ℚ) + 1) - 1 * (h : ℚ))
      (fun _ ↦ rfl) (by simp [medianGenocchiSFracAlpha_two_mul_add_one 0])
      (fun n ↦ by
        simp only [Pi.zero_apply, add_zero, show 2 * n + 3 = 2 * (n + 1) + 1 by omega,
          medianGenocchiSFracAlpha_two_mul_add_two, medianGenocchiSFracAlpha_two_mul_add_one]
        push_cast; ring)
      (fun n ↦ by
        simp only [Nat.add_sub_cancel, medianGenocchiSFracAlpha_two_mul_add_one,
          medianGenocchiSFracAlpha_two_mul_add_two]; push_cast; ring)
    rw [tFraction_zero_right] at hev; rw [hev, ← shiftOp_jFraction 1]
    ext n; rw [coeff_mk, coeff_mk, (eval_shiftOp_zero_and_one n).2]
  ext n; apply Int.cast_injective (α := ℚ)
  have hm := congrArg (coeff n) (map_sFraction (Int.castRingHom ℚ) medianGenocchiSFracAlpha)
  rw [coeff_map] at hm
  simpa [coeff_mk, Function.comp_def] using (congrArg (coeff n) hq).trans hm.symm

/-- **Once-shifted S-fraction for `h_{n+1}`**. -/
theorem medianGenocchi_shift_sFraction :
    (PowerSeries.mk fun n ↦ (medianGenocchi (n + 1) : ℤ)) =
      sFraction (fun k ↦ if k = 0 then 0 else
        (((k - 1) / 2 + 1 : ℕ) : ℤ) * (((k - 1) / 2 + 2 : ℕ) : ℤ)) := by
  have h := tFraction_shift_contraction
    (a := fun n ↦ (medianGenocchi n : ℤ))
    (α := medianGenocchiSFracAlpha) (δ := (0 : ℕ → ℤ))
    (α' := fun k ↦ if k = 0 then 0 else
      (((k - 1) / 2 + 1 : ℕ) : ℤ) * (((k - 1) / 2 + 2 : ℕ) : ℤ))
    (δ' := (0 : ℕ → ℤ))
    (by simpa using medianGenocchi_sFraction) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (by simp [medianGenocchiSFracAlpha_two_mul_add_one 0,
      medianGenocchiSFracAlpha_two_mul_add_two 0])
    (fun n ↦ by
      simp only [Pi.zero_apply, add_zero, medianGenocchiSFracAlpha_two_mul_add_one,
        medianGenocchiSFracAlpha_two_mul_add_two]
      rw [ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_right_iff.mpr (fun h ↦ by omega),
        show (2 * n + 2 - 1) / 2 = n by omega, show (2 * n + 3 - 1) / 2 = n + 1 by omega]
      push_cast; ring)
    (fun n ↦ by
      simp only [show 2 * n + 3 = 2 * (n + 1) + 1 by omega,
        medianGenocchiSFracAlpha_two_mul_add_two, medianGenocchiSFracAlpha_two_mul_add_one]
      rw [ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_right_iff.mpr (fun h ↦ by omega),
        show (2 * n + 1 - 1) / 2 = n by omega, show (2 * n + 2 - 1) / 2 = n by omega]
      push_cast; ring)
  simpa [medianGenocchi_one] using h

/-- S-fraction coefficients for `h^\flat_{n+1}`: `α_{2k-1} = k^2`, `α_{2k} = (k + 1)^2`. -/
def medianGenocchiFlatAlpha : ℕ → ℤ
  | 0 => 0
  | k + 1 => if Even k then ((k / 2 + 1 : ℕ) : ℤ) ^ 2 else ((k / 2 + 2 : ℕ) : ℤ) ^ 2

@[simp] theorem medianGenocchiFlatAlpha_two_mul_add_one (k : ℕ) :
    medianGenocchiFlatAlpha (2 * k + 1) = ((k + 1 : ℕ) : ℤ) ^ 2 := by
  simp [medianGenocchiFlatAlpha]

@[simp] theorem medianGenocchiFlatAlpha_two_mul_add_two (k : ℕ) :
    medianGenocchiFlatAlpha (2 * k + 2) = ((k + 2 : ℕ) : ℤ) ^ 2 := by
  rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, medianGenocchiFlatAlpha,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.not_even_two_mul_add_one k)),
    show (2 * k + 1) / 2 = k by omega]

/-- **Once-shifted T-fraction for `h_{n+1}`**. -/
theorem medianGenocchi_shift_tFraction :
    (PowerSeries.mk fun n ↦ (medianGenocchi (n + 1) : ℤ)) =
      tFraction medianGenocchiFlatAlpha (fun k ↦ if k = 1 then 1 else 0) := by
  have h := tFraction_restrict_seq
    (a' := fun n ↦ (medianGenocchi n : ℤ))
    (α' := medianGenocchiSFracAlpha) (δ' := (0 : ℕ → ℤ))
    (α := medianGenocchiFlatAlpha) (δ := fun k ↦ if k = 1 then 1 else 0)
    (by simpa using medianGenocchi_sFraction) rfl rfl
    (fun n ↦ by
      rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · rw [show k + k = 2 * k by omega, medianGenocchiFlatAlpha_two_mul_add_one,
          medianGenocchiSFracAlpha_two_mul_add_two]
      · rw [show 2 * k + 1 + 1 = 2 * k + 2 by omega,
          show 2 * k + 1 + 2 = 2 * (k + 1) + 1 by omega,
          medianGenocchiFlatAlpha_two_mul_add_two, medianGenocchiSFracAlpha_two_mul_add_one])
    (by simp [medianGenocchiSFracAlpha_two_mul_add_one 0]) (fun _ ↦ by simp)
  simpa [medianGenocchiSFracAlpha_two_mul_add_one 0] using h

/-- Flat median Genocchi sequence `medianGenocchiFlat n = h^\flat_{n+1}` (`1, 1, 5, 41, ...`). -/
noncomputable def medianGenocchiFlat (n : ℕ) : ℕ :=
  (coeff n (sFraction medianGenocchiFlatAlpha)).toNat

/-- Definitional formula for `medianGenocchiFlat`. -/
theorem medianGenocchiFlat_def (n : ℕ) :
    medianGenocchiFlat n = (coeff n (sFraction medianGenocchiFlatAlpha)).toNat := by rfl

/-- **S-fraction representation of `h^\flat_{n+1}`**. -/
theorem medianGenocchiFlat_sFraction :
    (PowerSeries.mk fun n ↦ (medianGenocchiFlat n : ℤ)) =
      sFraction medianGenocchiFlatAlpha := by
  have hnn : ∀ n, 0 ≤ coeff n (sFraction medianGenocchiFlatAlpha) := fun n ↦ by
    have hflaj := (flajolet_dyck_sFraction (fun _ ↦ (1 : ℤ)) medianGenocchiFlatAlpha).trans
      (sFraction_congr fun _ ↦ one_mul _)
    rw [← congrArg (coeff n) hflaj, coeff_mk]
    refine Finset.sum_nonneg fun d _ ↦ ?_
    rw [motzkinWeight3_one_left, MotzkinPath.weight_eq_prod]
    refine Finset.prod_nonneg fun t _ ↦ ?_
    cases hst : d.1.step t with
    | up => simp
    | level => simp
    | down =>
      rw [MotzkinStep.weight_down]
      rcases d.1.height t.castSucc with _ | k
      · simp [medianGenocchiFlatAlpha]
      · dsimp only [medianGenocchiFlatAlpha]; split_ifs <;> positivity
  ext n; rw [coeff_mk, medianGenocchiFlat_def, Int.toNat_of_nonneg (hnn n)]

@[simp] theorem medianGenocchiFlat_zero : medianGenocchiFlat 0 = 1 := by
  have h := congrArg (coeff 0) medianGenocchiFlat_sFraction
  rw [coeff_mk, coeff_zero_eq_constantCoeff, constantCoeff_sFraction] at h
  exact Int.ofNat_inj.mp h

@[simp] theorem medianGenocchiFlat_one : medianGenocchiFlat 1 = 1 := by
  have h := congrArg (coeff 1) medianGenocchiFlat_sFraction
  rw [coeff_mk, sFraction_def, coeff_one_tFraction, Pi.zero_apply, zero_add,
    medianGenocchiFlatAlpha_two_mul_add_one 0] at h
  exact Int.ofNat_inj.mp (by simpa using h)

/-- Evaluation `h^\flat_3 = 5` (`medianGenocchiFlat 2 = 5`). -/
theorem medianGenocchiFlat_two : medianGenocchiFlat 2 = 5 := by
  set D := 1 - C ((0 : ℕ → ℤ) 1) * X - C (medianGenocchiFlatAlpha 1) * X *
    tFraction (fun k ↦ medianGenocchiFlatAlpha (k + 1)) (fun k ↦ (0 : ℕ → ℤ) (k + 1))
  have hmul := congrArg (coeff 2) (mul_tFraction_eq_one medianGenocchiFlatAlpha (0 : ℕ → ℤ))
  change coeff 2 (D * tFraction medianGenocchiFlatAlpha 0) = coeff 2 1 at hmul
  rw [tFraction_zero_right, ← medianGenocchiFlat_sFraction, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, coeff_one,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide))] at hmul
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.sub_self, Nat.sub_zero, coeff_mk, medianGenocchiFlat_zero, Nat.cast_one] at hmul
  have hc0 : coeff 0 D = 1 := by simp [D]
  have hc1 : coeff 1 D = -1 := by
    simp only [D, Pi.zero_apply, map_zero, zero_mul, sub_zero, map_sub, coeff_one,
      ite_eq_right_iff.mpr (fun h ↦ absurd h one_ne_zero), mul_assoc, coeff_C_mul, coeff_succ_X_mul,
      coeff_zero_eq_constantCoeff, constantCoeff_tFraction, mul_one]
    change 0 - medianGenocchiFlatAlpha (2 * 0 + 1) = -1
    rw [medianGenocchiFlatAlpha_two_mul_add_one 0]; norm_num
  have hc2 : coeff 2 D = -4 := by
    simp only [D, Pi.zero_apply, map_zero, zero_mul, sub_zero, map_sub, coeff_one,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide : (2 : ℕ) ≠ 0)), mul_assoc, coeff_C_mul,
      coeff_succ_X_mul, coeff_one_tFraction]
    change 0 - medianGenocchiFlatAlpha (2 * 0 + 1) * (0 + medianGenocchiFlatAlpha (2 * 0 + 2)) = -4
    rw [medianGenocchiFlatAlpha_two_mul_add_one 0, medianGenocchiFlatAlpha_two_mul_add_two 0]
    norm_num
  rw [hc0, hc1, hc2, show 2 - 1 = 1 by rfl, medianGenocchiFlat_one] at hmul; omega

/-- **Once-shifted T-fraction for `h^\flat_{n+2}`**. -/
theorem medianGenocchiFlat_shift_tFraction :
    (PowerSeries.mk fun n ↦ (medianGenocchiFlat (n + 1) : ℤ)) =
      tFraction (fun k ↦ if k = 0 then 0 else (((k - 1) / 2 + 2 : ℕ) : ℤ) ^ 2)
        (fun k ↦ if k = 1 then 1 else 0) := by
  have h := tFraction_restrict_seq
    (a' := fun n ↦ (medianGenocchiFlat n : ℤ))
    (α' := medianGenocchiFlatAlpha) (δ' := (0 : ℕ → ℤ))
    (α := fun k ↦ if k = 0 then 0 else (((k - 1) / 2 + 2 : ℕ) : ℤ) ^ 2)
    (δ := fun k ↦ if k = 1 then 1 else 0)
    (by simpa using medianGenocchiFlat_sFraction) rfl rfl
    (fun n ↦ by
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero n)), Nat.add_sub_cancel]
      rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · rw [show k + k = 2 * k by omega, show (2 * k) / 2 = k by omega,
          medianGenocchiFlatAlpha_two_mul_add_two]
      · rw [show (2 * k + 1) / 2 = k by omega, show 2 * k + 1 + 2 = 2 * (k + 1) + 1 by omega,
          medianGenocchiFlatAlpha_two_mul_add_one])
    (by simp [medianGenocchiFlatAlpha_two_mul_add_one 0]) (fun _ ↦ by simp)
  simpa [medianGenocchiFlatAlpha_two_mul_add_one 0] using h

end

end Papers.arxiv_2212_07232
