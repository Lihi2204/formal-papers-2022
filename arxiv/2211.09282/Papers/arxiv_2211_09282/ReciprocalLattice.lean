module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gordon W. Semenoff, "Boundary
   ferromagnetism in zigzag edged graphene", arXiv:2211.09282, https://arxiv.org/abs/2211.09282,
   DOI: https://doi.org/10.1063/5.0135165. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2211_09282.Lattice
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Reciprocal Lattice, Structure Factor, Dirac Points, and Brillouin Zone

Reciprocal-lattice vectors $b_{1,2,3}$, tight-binding structure factor $S(k)$, Dirac $K$-points,
rectangular Brillouin zone $\Omega$ and half-zone $\Omega^+$, and plane-wave Fourier orthogonality
for Gordon W. Semenoff, *Boundary ferromagnetism in zigzag edged graphene*, *J. Math. Phys.* 64,
072301 (2023) (`arXiv:2211.09282v1`).

## Main declarations

* `dualVec`, `structureFactor`, `diracK1`, `diracK2`: reciprocal-lattice vectors $b_{1,2,3}$,
  tight-binding structure factor $S(k)$, and Dirac points.
* `brillouinZone`, `brillouinHalfZone`, `brillouinVolume`: Brillouin zone $\Omega$, half-zone
  $\Omega^+$, and area.
* `setIntegral_brillouinZone`, `setIntegral_brillouinHalfZone`, `integral_exp_inner_siteB`,
  `integral_exp_inner_siteA_sub`: Fubini formulas and Fourier orthogonality on $\Omega$.

## Source correspondence

* Structure factor  (line 209): `structureFactor`, `structureFactor_eq`.
* Dual lattice  and Dirac points , ,
  (lines 730–784): `dualVec`, `exp_inner_dualVec_siteB`, `exp_inner_dualVec_siteA`,
  `not_forall_exp_inner_dualVec_siteA`, `exp_inner_dualVec_siteA_sub`, `diracK1`, `diracK2`,
  `structureFactor_diracK1`, `structureFactor_diracK2`, `structureFactor_eq_zero_iff`,
  `diracK1_sub_diracK2_not_mem_span`.
* Brillouin zone  and Fourier orthogonality ,
   (lines 788–796, 865–876): `brillouinZone`, `brillouinHalfZone`,
  `brillouinVolume`, `existsUnique_mem_brillouinZone`, `integral_exp_inner_siteB`,
  `integral_exp_inner_siteA_zero_zero`, `integral_exp_inner_siteA_sub`.

## Formalization Notes

* **Appendix A line 731**: Because `siteA m n = siteB m n - δ₁` carries the origin shift
  `-δ₁ = (1, 0)`, `exp(i ⟪b_i, siteA m n⟫) = exp(-2πi/3) ≠ 1` (`exp_inner_dualVec_siteA`,
  `not_forall_exp_inner_dualVec_siteA`); periodicity holds on differences
  `siteA m n - siteA m' n'` (`exp_inner_dualVec_siteA_sub`).
* ** line 791**: `siteA m n ≠ 0` (`siteA_ne_zero`), and
  `∫_{Ω} exp(i ⟪k, siteA 0 0⟫) d²k = 2π ≠ 0` (`integral_exp_inner_siteA_zero_zero`); plane-wave
  orthogonality holds on differences `siteA m n - siteA m' n'` (`integral_exp_inner_siteA_sub`).
-/

public section

namespace Papers.arxiv_2211_09282

open scoped InnerProductSpace
open MeasureTheory

private lemma real_inner_eq_coord (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

/-! ### 3. Dual lattice, structure factor $S(k)$, Brillouin zone, and Dirac $K$-points -/

/-- Reciprocal-lattice generator $b_i = -\frac{4\pi}{3} \hat{\delta}_i$ ($i \in \{0, 1, 2\}$). -/
noncomputable def dualVec (i : Fin 3) : EuclideanSpace ℝ (Fin 2) :=
  -(4 * Real.pi / 3) • deltaVec i

lemma dualVec_def (i : Fin 3) : dualVec i = -(4 * Real.pi / 3) • deltaVec i := by rfl
lemma dualVec_zero : dualVec 0 = vec2 (4 * Real.pi / 3) 0 := by
  ext c; fin_cases c <;> simp [dualVec_def]
lemma dualVec_one : dualVec 1 = vec2 (-2 * Real.pi / 3) (-2 * Real.pi / Real.sqrt 3) := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hsqrt : (Real.sqrt 3 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.2 (by norm_num)
  ext c; fin_cases c <;> simp [dualVec_def]
  · ring
  · field_simp [hsqrt]; nlinarith [h3]
lemma dualVec_two : dualVec 2 = vec2 (-2 * Real.pi / 3) (2 * Real.pi / Real.sqrt 3) := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hsqrt : (Real.sqrt 3 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.2 (by norm_num)
  ext c; fin_cases c <;> simp [dualVec_def]
  · ring
  · field_simp [hsqrt]; nlinarith [h3]
@[simp, grind =] lemma dualVec_zero_zero : dualVec 0 0 = 4 * Real.pi / 3 := by
  rw [dualVec_zero, vec2_zero_apply]
@[simp, grind =] lemma dualVec_zero_one : dualVec 0 1 = 0 := by rw [dualVec_zero, vec2_one_apply]
@[simp, grind =] lemma dualVec_one_zero : dualVec 1 0 = -2 * Real.pi / 3 := by
  rw [dualVec_one, vec2_zero_apply]
@[simp, grind =] lemma dualVec_one_one : dualVec 1 1 = -2 * Real.pi / Real.sqrt 3 := by
  rw [dualVec_one, vec2_one_apply]
@[simp, grind =] lemma dualVec_two_zero : dualVec 2 0 = -2 * Real.pi / 3 := by
  rw [dualVec_two, vec2_zero_apply]
@[simp, grind =] lemma dualVec_two_one : dualVec 2 1 = 2 * Real.pi / Real.sqrt 3 := by
  rw [dualVec_two, vec2_one_apply]

/-- Every dual-lattice generator $b_i$ has Euclidean norm $4\pi / 3$. -/
@[simp, grind =] theorem norm_dualVec (i : Fin 3) : ‖dualVec i‖ = 4 * Real.pi / 3 := by
  rw [dualVec_def, norm_smul, norm_deltaVec, mul_one, Real.norm_eq_abs, abs_neg,
    abs_of_pos (by positivity)]

/-- The three dual-lattice generators satisfy $\sum_i b_i = 0$. -/
@[simp] theorem sum_dualVec : ∑ i : Fin 3, dualVec i = 0 := by
  simp only [dualVec_def, ← Finset.smul_sum, sum_deltaVec, smul_zero]

lemma inner_dualVec_deltaVec_self (i : Fin 3) : ⟪dualVec i, deltaVec i⟫_ℝ = -4 * Real.pi / 3 := by
  rw [dualVec_def, real_inner_smul_left, inner_deltaVec_self]; ring
lemma inner_dualVec_deltaVec_of_ne {i j : Fin 3} (hij : i ≠ j) :
    ⟪dualVec i, deltaVec j⟫_ℝ = 2 * Real.pi / 3 := by
  rw [dualVec_def, real_inner_smul_left, inner_deltaVec_of_ne hij]; ring

/-- Exact reciprocal-lattice periodicity $\exp(i \langle b_i, B(m, n) \rangle) = 1$. -/
@[simp] theorem exp_inner_dualVec_siteB (i : Fin 3) (m n : ℤ) :
    Complex.exp (Complex.I * (⟪dualVec i, siteB m n⟫_ℝ : ℂ)) = 1 := by
  have hz : ∃ z : ℤ, ⟪dualVec i, siteB m n⟫_ℝ = (z : ℝ) * (2 * Real.pi) := by
    rw [siteB_def, sublatticeVec_zero_def, sublatticeVec_one_def, inner_add_right,
      real_inner_smul_right, real_inner_smul_right, inner_sub_right, inner_sub_right]
    fin_cases i <;> dsimp
    · exact ⟨n, by rw [inner_dualVec_deltaVec_of_ne (by decide),
        inner_dualVec_deltaVec_of_ne (by decide), inner_dualVec_deltaVec_self]; ring⟩
    · exact ⟨-m, by rw [inner_dualVec_deltaVec_self, inner_dualVec_deltaVec_of_ne (by decide),
        inner_dualVec_deltaVec_of_ne (by decide)]; push_cast; ring⟩
    · exact ⟨m - n, by rw [inner_dualVec_deltaVec_of_ne (by decide), inner_dualVec_deltaVec_self,
        inner_dualVec_deltaVec_of_ne (by decide)]; push_cast; ring⟩
  obtain ⟨z, hzeq⟩ := hz
  rw [hzeq]; push_cast
  simpa [mul_assoc, mul_comm, mul_left_comm] using Complex.exp_int_mul_two_pi_mul_I z

/-- **Erratum 3a**: $\exp(i \langle b_i, A(m, n) \rangle) = \exp(-2\pi i / 3)$. -/
theorem exp_inner_dualVec_siteA (i : Fin 3) (m n : ℤ) :
    Complex.exp (Complex.I * (⟪dualVec i, siteA m n⟫_ℝ : ℂ)) =
      Complex.exp (-2 * Real.pi * Complex.I / 3) := by
  rw [siteA_eq_siteB_sub_deltaVec_zero, inner_sub_right, Complex.ofReal_sub, mul_sub,
    Complex.exp_sub, exp_inner_dualVec_siteB, one_div, ← Complex.exp_neg]
  fin_cases i <;> dsimp
  · rw [inner_dualVec_deltaVec_self, show -(Complex.I * ((-4 * Real.pi / 3 : ℝ) : ℂ)) =
      (-2 * Real.pi * Complex.I / 3) + 2 * Real.pi * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  · rw [inner_dualVec_deltaVec_of_ne (by decide)]; congr 1; push_cast; ring
  · rw [inner_dualVec_deltaVec_of_ne (by decide)]; congr 1; push_cast; ring

/-- **Erratum 3a**: For every $i, m, n$, $\exp(i \langle b_i, A(m, n) \rangle) \neq 1$. -/
theorem exp_inner_dualVec_siteA_ne_one (i : Fin 3) (m n : ℤ) :
    Complex.exp (Complex.I * (⟪dualVec i, siteA m n⟫_ℝ : ℂ)) ≠ 1 := by
  intro h
  rw [exp_inner_dualVec_siteA, show -2 * (Real.pi : ℂ) * Complex.I / 3 =
    ((-2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I by push_cast; ring] at h
  have him := congrArg Complex.im h
  rw [Complex.exp_ofReal_mul_I_im, Complex.one_im] at him
  have hneg : Real.sin (-2 * Real.pi / 3) = -Real.sin (2 * Real.pi / 3) := by
    simp [neg_div, neg_mul]
  linarith [Real.sin_pos_of_pos_of_lt_pi (x := 2 * Real.pi / 3)
    (by positivity) (by linarith [Real.pi_pos])]

/-- **Erratum 3a disproof**: $\neg \forall m\, n,\, \exp(i \langle b_i, A(m, n) \rangle) = 1$. -/
theorem not_forall_exp_inner_dualVec_siteA (i : Fin 3) :
    ¬ ∀ m n : ℤ, Complex.exp (Complex.I * (⟪dualVec i, siteA m n⟫_ℝ : ℂ)) = 1 :=
  fun hall ↦ exp_inner_dualVec_siteA_ne_one i 0 0 (hall 0 0)

/-- **Erratum 3a (repaired)**: $\exp(i \langle b_i, A(m, n) - A(m', n') \rangle) = 1$. -/
@[simp] theorem exp_inner_dualVec_siteA_sub (i : Fin 3) (m n m' n' : ℤ) :
    Complex.exp (Complex.I * (⟪dualVec i, siteA m n - siteA m' n'⟫_ℝ : ℂ)) = 1 := by
  rw [siteA_sub_siteA, exp_inner_dualVec_siteB]

/-- Structure factor $S(k) = \sum_{i=1}^3 \exp(i \langle k, \hat{\delta}_i \rangle)$. -/
noncomputable def structureFactor (k : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ∑ i : Fin 3, Complex.exp (Complex.I * (⟪k, deltaVec i⟫_ℝ : ℂ))

lemma structureFactor_def (k : EuclideanSpace ℝ (Fin 2)) :
    structureFactor k = ∑ i : Fin 3, Complex.exp (Complex.I * (⟪k, deltaVec i⟫_ℝ : ℂ)) := by rfl

/-- Explicit trigonometric expansion
$S(k) = e^{-i k_1} + e^{i k_1 / 2} \cdot 2 \cos(\frac{\sqrt{3}}{2} k_2)$. -/
theorem structureFactor_eq (k : EuclideanSpace ℝ (Fin 2)) :
    structureFactor k =
      Complex.exp (-Complex.I * (k 0 : ℂ)) +
        Complex.exp (Complex.I * ((k 0 : ℂ) / 2)) *
          (2 * Complex.cos ((Real.sqrt 3 / 2 * k 1 : ℝ) : ℂ)) := by
  rw [structureFactor_def, Fin.sum_univ_three]
  simp only [real_inner_eq_coord, deltaVec_zero_zero, deltaVec_zero_one, deltaVec_one_zero,
    deltaVec_one_one, deltaVec_two_zero, deltaVec_two_one, mul_zero, add_zero, mul_neg, mul_one]
  rw [show Complex.I * ((-(k 0) : ℝ) : ℂ) = -Complex.I * (k 0 : ℂ) by push_cast; ring,
    show Complex.I * ((k 0 * (1 / 2) + k 1 * (Real.sqrt 3 / 2) : ℝ) : ℂ) =
      Complex.I * ((k 0 : ℂ) / 2) + ((Real.sqrt 3 / 2 * k 1 : ℝ) : ℂ) * Complex.I by
      push_cast; ring,
    show Complex.I * ((k 0 * (1 / 2) + k 1 * (-Real.sqrt 3 / 2) : ℝ) : ℂ) =
      Complex.I * ((k 0 : ℂ) / 2) + -(((Real.sqrt 3 / 2 * k 1 : ℝ) : ℂ) * Complex.I) by
      push_cast; ring,
    Complex.exp_add, Complex.exp_add, add_assoc, ← mul_add]
  congr 2; rw [Complex.two_cos, neg_mul]

lemma structureFactor_eq_real_cos (k : EuclideanSpace ℝ (Fin 2)) :
    structureFactor k =
      Complex.exp (-Complex.I * (k 0 : ℂ)) +
        Complex.exp (Complex.I * ((k 0 : ℂ) / 2)) *
          ((2 * Real.cos (Real.sqrt 3 / 2 * k 1) : ℝ) : ℂ) := by
  rw [structureFactor_eq]; congr 2
  rw [← Complex.ofReal_cos, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul]

/-- Reflecting $k_1 \mapsto -k_1$ conjugates $S(k)$. -/
theorem structureFactor_reflect_x (k : EuclideanSpace ℝ (Fin 2)) :
    structureFactor (vec2 (-k 0) (k 1)) = star (structureFactor k) := by
  rw [structureFactor_eq_real_cos, structureFactor_eq_real_cos, vec2_zero_apply, vec2_one_apply]
  simp only [RCLike.star_def, map_add, map_mul, Complex.ofReal_neg, mul_neg, neg_div]
  have he1 : (starRingEnd ℂ) (Complex.exp (-Complex.I * (k 0 : ℂ))) =
      Complex.exp (Complex.I * (k 0 : ℂ)) := by rw [← Complex.exp_conj]; congr 1; simp
  have he2 : (starRingEnd ℂ) (Complex.exp (Complex.I * ((k 0 : ℂ) / 2))) =
      Complex.exp (-(Complex.I * ((k 0 : ℂ) / 2))) := by
    rw [← Complex.exp_conj]; congr 1; simp [map_ofNat]
  rw [he1, he2, show Complex.exp (-(-Complex.I * (k 0 : ℂ))) = Complex.exp (Complex.I * (k 0 : ℂ))
    from congrArg Complex.exp (by ring), Complex.conj_ofReal]

/-- Negating $k \mapsto -k$ conjugates $S(k)$. -/
theorem structureFactor_neg (k : EuclideanSpace ℝ (Fin 2)) :
    structureFactor (-k) = star (structureFactor k) := by
  rw [← structureFactor_reflect_x k, structureFactor_eq_real_cos, structureFactor_eq_real_cos]
  simp [Real.cos_neg]

/-- Shifting $k$ by $b_i$ multiplies $S(k)$ by $\exp(2\pi i / 3)$. -/
theorem structureFactor_add_dualVec (k : EuclideanSpace ℝ (Fin 2)) (i : Fin 3) :
    structureFactor (k + dualVec i) =
      Complex.exp (2 * Real.pi * Complex.I / 3) * structureFactor k := by
  rw [structureFactor_def, structureFactor_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_add_left, Complex.ofReal_add, mul_add, Complex.exp_add, mul_comm]; congr 1
  by_cases hij : i = j
  · subst hij; rw [inner_dualVec_deltaVec_self, show Complex.I * ((-4 * Real.pi / 3 : ℝ) : ℂ) =
      (2 * Real.pi * Complex.I / 3) - 2 * Real.pi * Complex.I by push_cast; ring,
      Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
  · rw [inner_dualVec_deltaVec_of_ne hij]; congr 1; push_cast; ring

/-- The magnitude $|S(k)|$ is invariant under shifts by dual-lattice vectors $b_i$. -/
@[simp] theorem norm_structureFactor_add_dualVec (k : EuclideanSpace ℝ (Fin 2)) (i : Fin 3) :
    ‖structureFactor (k + dualVec i)‖ = ‖structureFactor k‖ := by
  rw [structureFactor_add_dualVec, norm_mul,
    show 2 * (Real.pi : ℂ) * Complex.I / 3 = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I by
      push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul]

private lemma exp_mul_structureFactor_eq (k : EuclideanSpace ℝ (Fin 2)) :
    Complex.exp (-Complex.I * ((k 0 : ℂ) / 2)) * structureFactor k =
      Complex.exp (((-(3 / 2 * k 0) : ℝ) : ℂ) * Complex.I) +
        ((2 * Real.cos (Real.sqrt 3 / 2 * k 1) : ℝ) : ℂ) := by
  rw [structureFactor_eq_real_cos, mul_add, ← Complex.exp_add, ← mul_assoc, ← Complex.exp_add,
    show -Complex.I * ((k 0 : ℂ) / 2) + -Complex.I * (k 0 : ℂ) =
      ((-(3 / 2 * k 0) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    show -Complex.I * ((k 0 : ℂ) / 2) + Complex.I * ((k 0 : ℂ) / 2) = 0 by ring,
    Complex.exp_zero, one_mul]

/-- $S(k) \neq 0$ throughout the open strip $0 < k_1 < 2\pi / 3$. -/
theorem structureFactor_ne_zero_of_mem_Ioo {k : EuclideanSpace ℝ (Fin 2)}
    (hk0 : 0 < k 0) (hk1 : k 0 < 2 * Real.pi / 3) : structureFactor k ≠ 0 := by
  intro hzero
  have hmul := exp_mul_structureFactor_eq k
  rw [hzero, mul_zero] at hmul
  have him := congrArg Complex.im hmul.symm
  rw [Complex.add_im, Complex.exp_ofReal_mul_I_im, Complex.ofReal_im, Complex.zero_im,
    add_zero, Real.sin_neg] at him
  linarith [Real.sin_pos_of_pos_of_lt_pi (x := 3 / 2 * k 0) (by linarith) (by linarith)]

/-- Rectangular Brillouin zone
$\Omega = (-2\pi/3, 2\pi/3] \times (-2\pi/(3\sqrt{3}), 4\pi/(3\sqrt{3})]$. -/
noncomputable def brillouinZone : Set (EuclideanSpace ℝ (Fin 2)) :=
  {k | k 0 ∈ Set.Ioc (-2 * Real.pi / 3) (2 * Real.pi / 3) ∧
       k 1 ∈ Set.Ioc (-2 * Real.pi / (3 * Real.sqrt 3)) (4 * Real.pi / (3 * Real.sqrt 3))}

/-- Positive-$k_1$ half-Brillouin zone
$\Omega^+ = [0, 2\pi/3) \times (-2\pi/(3\sqrt{3}), 4\pi/(3\sqrt{3})]$. -/
noncomputable def brillouinHalfZone : Set (EuclideanSpace ℝ (Fin 2)) :=
  {k | k 0 ∈ Set.Ico 0 (2 * Real.pi / 3) ∧
       k 1 ∈ Set.Ioc (-2 * Real.pi / (3 * Real.sqrt 3)) (4 * Real.pi / (3 * Real.sqrt 3))}

/-- Area $\Omega = \frac{4\pi}{3} \cdot \frac{2\pi}{\sqrt{3}}$ of the Brillouin zone. -/
noncomputable def brillouinVolume : ℝ := (4 * Real.pi / 3) * (2 * Real.pi / Real.sqrt 3)
lemma brillouinVolume_def :
    brillouinVolume = (4 * Real.pi / 3) * (2 * Real.pi / Real.sqrt 3) := by rfl

/-- Strictly positive volume of the Brillouin zone. -/
theorem brillouinVolume_pos : 0 < brillouinVolume := by rw [brillouinVolume_def]; positivity
lemma brillouinVolume_ne_zero : brillouinVolume ≠ 0 := brillouinVolume_pos.ne'

@[simp, grind =] lemma mem_brillouinZone {k : EuclideanSpace ℝ (Fin 2)} :
    k ∈ brillouinZone ↔
      k 0 ∈ Set.Ioc (-2 * Real.pi / 3) (2 * Real.pi / 3) ∧
      k 1 ∈ Set.Ioc (-2 * Real.pi / (3 * Real.sqrt 3)) (4 * Real.pi / (3 * Real.sqrt 3)) := Iff.rfl

@[simp, grind =] lemma mem_brillouinHalfZone {k : EuclideanSpace ℝ (Fin 2)} :
    k ∈ brillouinHalfZone ↔
      k 0 ∈ Set.Ico 0 (2 * Real.pi / 3) ∧
      k 1 ∈ Set.Ioc (-2 * Real.pi / (3 * Real.sqrt 3)) (4 * Real.pi / (3 * Real.sqrt 3)) := Iff.rfl

private lemma existsUnique_int_add_mul_mem_Ioc {a p : ℝ} (hp : 0 < p) (x : ℝ) :
    ∃! z : ℤ, x + (z : ℝ) * p ∈ Set.Ioc a (a + p) := by
  let z₀ : ℤ := ⌊(a - x) / p⌋ + 1
  have hz₀ : x + (z₀ : ℝ) * p ∈ Set.Ioc a (a + p) := by
    have hlt1 : (a - x) / p < (z₀ : ℝ) := by push_cast [z₀]; exact Int.lt_floor_add_one _
    have hlt := (div_lt_iff₀ hp).1 hlt1
    have hmul := mul_le_mul_of_nonneg_right
      (by push_cast [z₀]; linarith [Int.floor_le ((a - x) / p)] : (z₀ : ℝ) ≤ (a - x) / p + 1) hp.le
    rw [add_mul, div_mul_cancel₀ _ hp.ne', one_mul] at hmul
    exact ⟨by linarith, by linarith⟩
  refine ⟨z₀, hz₀, fun z ⟨hz1, hz2⟩ ↦ ?_⟩
  have hi1 : z - z₀ < 1 := by
    exact_mod_cast (by nlinarith [show ((z - z₀ : ℤ) : ℝ) * p < p by push_cast; linarith [hz₀.1]] :
      ((z - z₀ : ℤ) : ℝ) < 1)
  have hi2 : -1 < z - z₀ := by
    exact_mod_cast (by nlinarith [show -p < ((z - z₀ : ℤ) : ℝ) * p by push_cast; linarith [hz₀.2]] :
      (-1 : ℝ) < ((z - z₀ : ℤ) : ℝ))
  omega

/-- Fundamental-domain uniqueness of `brillouinZone` under $\mathbb{Z} b_1 + \mathbb{Z} b_2$. -/
theorem existsUnique_mem_brillouinZone (k : EuclideanSpace ℝ (Fin 2)) :
    ∃! uv : ℤ × ℤ, k - (uv.1 : ℝ) • dualVec 0 - (uv.2 : ℝ) • dualVec 1 ∈ brillouinZone := by
  have hb1 : -2 * Real.pi / 3 + 4 * Real.pi / 3 = 2 * Real.pi / 3 := by ring
  have hb2 : -2 * Real.pi / (3 * Real.sqrt 3) + 2 * Real.pi / Real.sqrt 3 =
      4 * Real.pi / (3 * Real.sqrt 3) := by ring
  obtain ⟨v₀, hv₀, hv_uniq⟩ := existsUnique_int_add_mul_mem_Ioc
    (by positivity : 0 < 2 * Real.pi / Real.sqrt 3) (a := -2 * Real.pi / (3 * Real.sqrt 3)) (k 1)
  obtain ⟨uneg, huneg, hu_uniq⟩ := existsUnique_int_add_mul_mem_Ioc
    (by positivity : 0 < 4 * Real.pi / 3) (a := -2 * Real.pi / 3)
    (k 0 + (v₀ : ℝ) * (2 * Real.pi / 3))
  refine ⟨(-uneg, v₀), ?_, ?_⟩
  · dsimp only; rw [mem_brillouinZone]
    refine ⟨?_, ?_⟩
    · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, dualVec_zero_zero,
        dualVec_one_zero, Int.cast_neg]
      rw [← hb1]; convert huneg using 1; ring
    · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, dualVec_zero_one,
        dualVec_one_one, mul_zero, sub_zero]
      rw [← hb2]; convert hv₀ using 1; ring
  · rintro ⟨u, v⟩ huv
    rw [mem_brillouinZone] at huv; rcases huv with ⟨hu_mem, hv_mem⟩
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, dualVec_zero_zero, dualVec_one_zero,
      dualVec_zero_one, dualVec_one_one, mul_zero, sub_zero] at hu_mem hv_mem
    have hv_eq : v = v₀ := hv_uniq v (by rw [hb2]; convert hv_mem using 1; ring)
    subst hv_eq
    have hu_eq : -u = uneg := hu_uniq (-u) (by rw [hb1]; convert hu_mem using 1; push_cast; ring)
    exact Prod.ext (by omega) rfl

/-- First valley of Dirac $K$-points $K_1^{(i)} = \frac{4\pi}{9} \vec{a}_i$. -/
noncomputable def diracK1 (i : Fin 3) : EuclideanSpace ℝ (Fin 2) :=
  (4 * Real.pi / 9) • sublatticeVec i

/-- Second valley of Dirac $K$-points $K_2^{(i)} = -\frac{4\pi}{9} \vec{a}_i$. -/
noncomputable def diracK2 (i : Fin 3) : EuclideanSpace ℝ (Fin 2) :=
  -(4 * Real.pi / 9) • sublatticeVec i

lemma diracK1_def (i : Fin 3) : diracK1 i = (4 * Real.pi / 9) • sublatticeVec i := by rfl
lemma diracK2_def (i : Fin 3) : diracK2 i = -(4 * Real.pi / 9) • sublatticeVec i := by rfl
lemma diracK2_eq_neg_diracK1 (i : Fin 3) : diracK2 i = -diracK1 i := by
  rw [diracK1_def, diracK2_def, neg_smul]

lemma diracK1_zero : diracK1 0 = vec2 0 (4 * Real.pi / (3 * Real.sqrt 3)) := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hsqrt : (Real.sqrt 3 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.2 (by norm_num)
  ext c; fin_cases c <;> simp [diracK1_def]; field_simp [hsqrt]; nlinarith [h3]

lemma diracK2_zero : diracK2 0 = vec2 0 (-4 * Real.pi / (3 * Real.sqrt 3)) := by
  rw [diracK2_eq_neg_diracK1, diracK1_zero, vec2_neg]; congr 1 <;> ring

/-- Wigner–Seitz projection $\langle K_1^{(0)}, b_3 \rangle / \|b_3\| = 2\pi / 3$. -/
theorem inner_diracK1_zero_dualVec_two_div_norm :
    ⟪diracK1 0, dualVec 2⟫_ℝ / ‖dualVec 2‖ = 2 * Real.pi / 3 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt : (Real.sqrt 3 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.2 (by norm_num)
  rw [norm_dualVec, diracK1_zero, dualVec_two, inner_vec2]
  field_simp [hsqrt, Real.pi_ne_zero]; rw [h3]; ring

/-- Reciprocal-lattice equivalence $K_1^{(0)} - K_1^{(1)} = b_3$. -/
theorem diracK1_zero_sub_one : diracK1 0 - diracK1 1 = dualVec 2 := by
  ext c; fin_cases c <;> simp [diracK1_def, sublatticeVec_zero_def, sublatticeVec_one_def,
    dualVec_def] <;> ring
/-- Reciprocal-lattice equivalence $K_1^{(1)} - K_1^{(2)} = b_1$. -/
theorem diracK1_one_sub_two : diracK1 1 - diracK1 2 = dualVec 0 := by
  ext c; fin_cases c <;> simp [diracK1_def]; ring
/-- Reciprocal-lattice equivalence $K_1^{(2)} - K_1^{(0)} = b_2$. -/
theorem diracK1_two_sub_zero : diracK1 2 - diracK1 0 = dualVec 1 := by
  ext c; fin_cases c <;> simp [diracK1_def, sublatticeVec_two_def, sublatticeVec_zero_def,
    dualVec_def] <;> ring

/-- Every Dirac point in the $K_1$ valley satisfies $S(K_1^{(i)}) = 0$. -/
@[simp] theorem structureFactor_diracK1 (i : Fin 3) : structureFactor (diracK1 i) = 0 := by
  have h0 : structureFactor (diracK1 0) = 0 := by
    rw [diracK1_zero, structureFactor_eq_real_cos, vec2_zero_apply, vec2_one_apply]
    have hsqrt : (Real.sqrt 3 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.2 (by norm_num)
    rw [show Real.sqrt 3 / 2 * (4 * Real.pi / (3 * Real.sqrt 3)) = 2 * Real.pi / 3 by
      field_simp [hsqrt]; ring,
      show Real.cos (2 * Real.pi / 3) = -1 / 2 by
        rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
          Real.cos_pi_div_three]; ring]
    simp; ring
  fin_cases i <;> dsimp
  · exact h0
  · rw [show diracK1 0 = diracK1 1 + dualVec 2 by rw [← diracK1_zero_sub_one]; abel,
      structureFactor_add_dualVec, mul_eq_zero] at h0
    exact h0.resolve_left (Complex.exp_ne_zero _)
  · rw [show diracK1 2 = diracK1 0 + dualVec 1 by rw [← diracK1_two_sub_zero]; abel,
      structureFactor_add_dualVec, h0, mul_zero]

/-- Every Dirac point in the $K_2$ valley satisfies $S(K_2^{(i)}) = 0$. -/
@[simp] theorem structureFactor_diracK2 (i : Fin 3) : structureFactor (diracK2 i) = 0 := by
  rw [diracK2_eq_neg_diracK1, structureFactor_neg, structureFactor_diracK1, star_zero]

/-- Valley inequivalence of $K_1$ and $K_2$ modulo the dual lattice. -/
theorem diracK1_sub_diracK2_not_mem_span (i j : Fin 3) :
    diracK1 i - diracK2 j ∉ Submodule.span ℤ (Set.range dualVec) := by
  intro hmem
  let φ : EuclideanSpace ℝ (Fin 2) →+ ℝ :=
    { toFun := fun v ↦ v 1 * Real.sqrt 3 / (2 * Real.pi)
      map_zero' := by simp
      map_add' := fun u v ↦ by simp [add_mul, add_div] }
  have hsqrt : (Real.sqrt 3 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.2 (by norm_num)
  have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hspan : ∀ v ∈ Submodule.span ℤ (Set.range dualVec), ∃ z : ℤ, φ v = (z : ℝ) := fun v hv ↦ by
    refine Submodule.span_induction ?_ ⟨0, by simp⟩ ?_ ?_ hv
    · rintro _ ⟨k, rfl⟩; fin_cases k <;> dsimp [φ]
      · exact ⟨0, by simp⟩
      · exact ⟨-1, by rw [dualVec_one_one]; push_cast; field_simp [hsqrt, hpi]⟩
      · exact ⟨1, by rw [dualVec_two_one]; push_cast; field_simp [hsqrt, hpi]⟩
    · exact fun x y _ _ ⟨zx, hzx⟩ ⟨zy, hzy⟩ ↦
        ⟨zx + zy, by rw [map_add, hzx, hzy]; push_cast; ring⟩
    · exact fun n x _ ⟨zx, hzx⟩ ↦ ⟨n * zx, by rw [map_zsmul, hzx]; simp [zsmul_eq_mul]⟩
  obtain ⟨z, hz⟩ := hspan _ hmem
  have hφK1 : ∀ k : Fin 3, ∃ m : ℤ, 3 * φ (diracK1 k) = 3 * (m : ℝ) + 2 := by
    intro k; fin_cases k <;> dsimp [φ]
    · exact ⟨0, by rw [diracK1_zero, vec2_one_apply]; field_simp [hsqrt, hpi]; ring⟩
    · refine ⟨-1, ?_⟩; rw [diracK1_def, PiLp.smul_apply, sublatticeVec_one_one, smul_eq_mul]
      push_cast; field_simp [hpi]; nlinarith [h3]
    · refine ⟨-1, ?_⟩; rw [diracK1_def, PiLp.smul_apply, sublatticeVec_two_one, smul_eq_mul]
      push_cast; field_simp [hpi]; nlinarith [h3]
  obtain ⟨mi, hmi⟩ := hφK1 i; obtain ⟨mj, hmj⟩ := hφK1 j
  have hdiff : φ (diracK1 i - diracK2 j) = φ (diracK1 i) + φ (diracK1 j) := by
    rw [diracK2_eq_neg_diracK1, sub_neg_eq_add, map_add]
  have heq_int : 3 * z = 3 * (mi + mj) + 4 := Int.cast_injective
    (by push_cast; linarith [hz, hdiff, hmi, hmj] :
      ((3 * z : ℤ) : ℝ) = ((3 * (mi + mj) + 4 : ℤ) : ℝ))
  omega

private lemma structureFactor_add_int_smul_dualVec (v : EuclideanSpace ℝ (Fin 2)) (m : ℤ)
    (i : Fin 3) : structureFactor v = 0 ↔ structureFactor (v + (m : ℝ) • dualVec i) = 0 := by
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [ih, show v + (((k : ℤ) + 1 : ℤ) : ℝ) • dualVec i =
        (v + (k : ℝ) • dualVec i) + dualVec i by push_cast; rw [add_smul, one_smul, add_assoc],
      structureFactor_add_dualVec, mul_eq_zero]
    exact ⟨Or.inr, fun h ↦ h.resolve_left (Complex.exp_ne_zero _)⟩
  | pred k ih =>
    rw [ih, ← show (v + (((-(k : ℤ) - 1 : ℤ) : ℝ) • dualVec i)) + dualVec i =
        v + ((-(k : ℤ) : ℤ) : ℝ) • dualVec i by
        ext c; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; push_cast; ring,
      structureFactor_add_dualVec, mul_eq_zero]
    exact ⟨fun h ↦ h.resolve_left (Complex.exp_ne_zero _), Or.inr⟩

/-- Complete zero-locus characterization of $S(k)$: $S(k) = 0$ iff $k$ lies in the
reciprocal-lattice coset of $K_1^{(0)}$ or $K_2^{(0)}$. -/
theorem structureFactor_eq_zero_iff (k : EuclideanSpace ℝ (Fin 2)) :
    structureFactor k = 0 ↔
      (∃ m n : ℤ, k = diracK1 0 + (m : ℝ) • dualVec 0 + (n : ℝ) • dualVec 1) ∨
      (∃ m n : ℤ, k = diracK2 0 + (m : ℝ) • dualVec 0 + (n : ℝ) • dualVec 1) := by
  refine ⟨fun hk0 ↦ ?_, ?_⟩
  · obtain ⟨⟨u, v⟩, huv_mem, -⟩ := existsUnique_mem_brillouinZone k
    let q : EuclideanSpace ℝ (Fin 2) := k - (u : ℝ) • dualVec 0 - (v : ℝ) • dualVec 1
    have hkq : k = q + (u : ℝ) • dualVec 0 + (v : ℝ) • dualVec 1 := by dsimp [q]; abel
    have hq0 : structureFactor q = 0 :=
      (structureFactor_add_int_smul_dualVec q u 0).2 <|
        (structureFactor_add_int_smul_dualVec (q + (u : ℝ) • dualVec 0) v 1).2
          (by simpa [← hkq] using hk0)
    rw [mem_brillouinZone] at huv_mem
    rcases huv_mem with ⟨⟨hqx_gt, hqx_le⟩, ⟨hqy_gt, hqy_le⟩⟩
    change -2 * Real.pi / 3 < q 0 at hqx_gt; change q 0 ≤ 2 * Real.pi / 3 at hqx_le
    change -2 * Real.pi / (3 * Real.sqrt 3) < q 1 at hqy_gt
    change q 1 ≤ 4 * Real.pi / (3 * Real.sqrt 3) at hqy_le
    have hqx_cases : q 0 = 0 ∨ q 0 = 2 * Real.pi / 3 := by
      by_contra! hne
      rcases lt_or_gt_of_ne hne.1 with hneg | hpos
      · exact structureFactor_ne_zero_of_mem_Ioo (k := vec2 (-q 0) (q 1))
          (by simp; linarith) (by simp; linarith)
          (by rw [structureFactor_reflect_x, hq0, star_zero])
      · exact structureFactor_ne_zero_of_mem_Ioo hpos (lt_of_le_of_ne hqx_le hne.2) hq0
    let φ : ℝ := Real.sqrt 3 / 2 * q 1
    have hsqrt_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
    have hφ_gt : -Real.pi / 3 < φ := by
      have hmul := mul_lt_mul_of_pos_left hqy_gt (by positivity : (0 : ℝ) < Real.sqrt 3 / 2)
      have h3 : Real.sqrt 3 / 2 * (-2 * Real.pi / (3 * Real.sqrt 3)) = -Real.pi / 3 := by
        field_simp [hsqrt_pos.ne']
      dsimp [φ]; linarith
    have hφ_le : φ ≤ 2 * Real.pi / 3 := by
      have hmul := mul_le_mul_of_nonneg_left hqy_le (by positivity : (0 : ℝ) ≤ Real.sqrt 3 / 2)
      have h3 : Real.sqrt 3 / 2 * (4 * Real.pi / (3 * Real.sqrt 3)) = 2 * Real.pi / 3 := by
        field_simp [hsqrt_pos.ne']; ring
      dsimp [φ]; linarith
    have hre : Real.cos (-(3 / 2 * q 0)) + 2 * Real.cos φ = 0 := by
      have hmul := exp_mul_structureFactor_eq q
      rw [hq0, mul_zero] at hmul
      have h1 := congrArg Complex.re hmul.symm
      rw [Complex.add_re, Complex.exp_ofReal_mul_I_re, Complex.ofReal_re, Complex.zero_re] at h1
      linarith [h1]
    have hφ_nn : Real.cos φ ≤ 1 / 2 → 0 ≤ φ := fun hle ↦ by
      by_contra! hneg
      have hgt : 1 / 2 < Real.cos φ := by
        rw [← Real.cos_neg, ← Real.cos_pi_div_three]
        exact Real.strictAntiOn_cos ⟨by linarith, by linarith [Real.pi_pos]⟩
          ⟨by positivity, by linarith [Real.pi_pos]⟩ (by linarith)
      linarith
    rcases hqx_cases with hqx0 | hqx_top
    · left
      rw [hqx0, mul_zero, neg_zero, Real.cos_zero] at hre
      have h2pi3 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
        rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
          Real.cos_pi_div_three]; ring
      have hφ_eq : φ = 2 * Real.pi / 3 := Real.strictAntiOn_cos.injOn
        ⟨hφ_nn (by linarith), by linarith [Real.pi_pos]⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩ (by linarith)
      have hqy_eq : q 1 = 4 * Real.pi / (3 * Real.sqrt 3) := by
        dsimp [φ] at hφ_eq; field_simp [hsqrt_pos.ne'] at hφ_eq ⊢; linarith
      exact ⟨u, v, by rw [hkq, ← vec2_eta q, hqx0, hqy_eq, diracK1_zero]⟩
    · right
      rw [hqx_top, show -(3 / 2 * (2 * Real.pi / 3)) = -Real.pi by ring, Real.cos_neg,
        Real.cos_pi] at hre
      have hφ_eq : φ = Real.pi / 3 := Real.strictAntiOn_cos.injOn
        ⟨hφ_nn (by linarith), by linarith [Real.pi_pos]⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩ (by rw [Real.cos_pi_div_three]; linarith)
      have hqy_eq : q 1 = 2 * Real.pi / (3 * Real.sqrt 3) := by
        dsimp [φ] at hφ_eq; field_simp [hsqrt_pos.ne'] at hφ_eq ⊢; linarith
      have hq_dirac : q = diracK2 0 - dualVec 1 := by
        ext c; fin_cases c
        · simp [hqx_top, diracK2_zero]; ring
        · simp [hqy_eq, diracK2_zero]; field_simp [hsqrt_pos.ne']; ring
      refine ⟨u, v - 1, ?_⟩
      rw [hkq, hq_dirac]; ext c
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; push_cast; ring
  · rintro (⟨m, n, rfl⟩ | ⟨m, n, rfl⟩)
    · exact (structureFactor_add_int_smul_dualVec _ n 1).1 <|
        (structureFactor_add_int_smul_dualVec (diracK1 0) m 0).1 (structureFactor_diracK1 0)
    · exact (structureFactor_add_int_smul_dualVec _ n 1).1 <|
        (structureFactor_add_int_smul_dualVec (diracK2 0) m 0).1 (structureFactor_diracK2 0)

/-! ### 4. Brillouin-zone Fubini integration and Fourier orthogonality -/

private noncomputable def coordMeasurableEquiv : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
private lemma coordMeasurableEquiv_symm_apply (p : ℝ × ℝ) :
    coordMeasurableEquiv.symm p = vec2 p.1 p.2 := by
  ext i; fin_cases i <;> simp [coordMeasurableEquiv]
private lemma measurePreserving_coordMeasurableEquiv_symm :
    MeasurePreserving coordMeasurableEquiv.symm volume volume :=
  ((MeasureTheory.volume_preserving_finTwoArrow ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))).symm
private lemma brillouin_k2_le :
    -2 * Real.pi / (3 * Real.sqrt 3) ≤ 4 * Real.pi / (3 * Real.sqrt 3) :=
  div_le_div_of_nonneg_right (by linarith [Real.pi_pos]) (by positivity)
private lemma preimage_brillouinZone :
    coordMeasurableEquiv.symm ⁻¹' brillouinZone =
      Set.Ioc (-2 * Real.pi / 3) (2 * Real.pi / 3) ×ˢ
        Set.Ioc (-2 * Real.pi / (3 * Real.sqrt 3)) (4 * Real.pi / (3 * Real.sqrt 3)) := by
  ext ⟨x, y⟩; simp [coordMeasurableEquiv_symm_apply]
private lemma preimage_brillouinHalfZone :
    coordMeasurableEquiv.symm ⁻¹' brillouinHalfZone =
      Set.Ico 0 (2 * Real.pi / 3) ×ˢ
        Set.Ioc (-2 * Real.pi / (3 * Real.sqrt 3)) (4 * Real.pi / (3 * Real.sqrt 3)) := by
  ext ⟨x, y⟩; simp [coordMeasurableEquiv_symm_apply]
lemma measurableSet_brillouinZone : MeasurableSet brillouinZone :=
  ((PiLp.continuous_apply 2 _ 0).measurable measurableSet_Ioc).inter
    ((PiLp.continuous_apply 2 _ 1).measurable measurableSet_Ioc)
lemma measurableSet_brillouinHalfZone : MeasurableSet brillouinHalfZone :=
  ((PiLp.continuous_apply 2 _ 0).measurable measurableSet_Ico).inter
    ((PiLp.continuous_apply 2 _ 1).measurable measurableSet_Ioc)

/-- The Lebesgue area `volume.real brillouinZone` equals `brillouinVolume`. -/
@[simp] theorem volume_real_brillouinZone :
    MeasureTheory.volume.real brillouinZone = brillouinVolume := by
  have hvol := (measurePreserving_coordMeasurableEquiv_symm.measure_preimage
    measurableSet_brillouinZone.nullMeasurableSet).symm
  rw [Measure.real, hvol, preimage_brillouinZone, Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_Ioc, Real.volume_Ioc, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by linarith [Real.pi_pos]),
    ENNReal.toReal_ofReal (sub_nonneg.2 brillouin_k2_le), brillouinVolume_def]
  congr 1 <;> ring

/-- The Lebesgue area `volume.real brillouinHalfZone` equals `brillouinVolume / 2`. -/
@[simp] theorem volume_real_brillouinHalfZone :
    MeasureTheory.volume.real brillouinHalfZone = brillouinVolume / 2 := by
  have hvol := (measurePreserving_coordMeasurableEquiv_symm.measure_preimage
    measurableSet_brillouinHalfZone.nullMeasurableSet).symm
  rw [Measure.real, hvol, preimage_brillouinHalfZone, Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_Ico, Real.volume_Ioc, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by linarith [Real.pi_pos]),
    ENNReal.toReal_ofReal (sub_nonneg.2 brillouin_k2_le), brillouinVolume_def]
  have hsqrt : (Real.sqrt 3 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.2 (by norm_num)
  field_simp [hsqrt]; ring

/-- Fubini iterated-integral formula on `brillouinZone`. -/
theorem setIntegral_brillouinZone {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : EuclideanSpace ℝ (Fin 2) → E} (hf : IntegrableOn f brillouinZone volume) :
    ∫ k in brillouinZone, f k =
      ∫ k₁ in (-2 * Real.pi / 3)..(2 * Real.pi / 3),
        ∫ k₂ in (-2 * Real.pi / (3 * Real.sqrt 3))..(4 * Real.pi / (3 * Real.sqrt 3)),
          f (vec2 k₁ k₂) := by
  have hcomp : IntegrableOn (fun p : ℝ × ℝ ↦ f (coordMeasurableEquiv.symm p))
      (coordMeasurableEquiv.symm ⁻¹' brillouinZone) volume :=
    (measurePreserving_coordMeasurableEquiv_symm.integrableOn_comp_preimage
      coordMeasurableEquiv.symm.measurableEmbedding).2 hf
  rw [← measurePreserving_coordMeasurableEquiv_symm.setIntegral_preimage_emb
    coordMeasurableEquiv.symm.measurableEmbedding f brillouinZone]
  rw [preimage_brillouinZone, Measure.volume_eq_prod] at hcomp ⊢
  rw [setIntegral_prod _ hcomp]; simp only [coordMeasurableEquiv_symm_apply]
  rw [← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  congr 1 with k₁; rw [← intervalIntegral.integral_of_le brillouin_k2_le]

/-- Fubini iterated-integral formula on `brillouinHalfZone`. -/
theorem setIntegral_brillouinHalfZone {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : EuclideanSpace ℝ (Fin 2) → E} (hf : IntegrableOn f brillouinHalfZone volume) :
    ∫ k in brillouinHalfZone, f k =
      ∫ k₁ in (0 : ℝ)..(2 * Real.pi / 3),
        ∫ k₂ in (-2 * Real.pi / (3 * Real.sqrt 3))..(4 * Real.pi / (3 * Real.sqrt 3)),
          f (vec2 k₁ k₂) := by
  have hcomp : IntegrableOn (fun p : ℝ × ℝ ↦ f (coordMeasurableEquiv.symm p))
      (coordMeasurableEquiv.symm ⁻¹' brillouinHalfZone) volume :=
    (measurePreserving_coordMeasurableEquiv_symm.integrableOn_comp_preimage
      coordMeasurableEquiv.symm.measurableEmbedding).2 hf
  rw [← measurePreserving_coordMeasurableEquiv_symm.setIntegral_preimage_emb
    coordMeasurableEquiv.symm.measurableEmbedding f brillouinHalfZone]
  rw [preimage_brillouinHalfZone, Measure.volume_eq_prod] at hcomp ⊢
  rw [setIntegral_prod _ hcomp]; simp only [coordMeasurableEquiv_symm_apply]
  rw [Measure.restrict_congr_set Ico_ae_eq_Ioc, ← intervalIntegral.integral_of_le (by positivity)]
  congr 1 with k₁; rw [← intervalIntegral.integral_of_le brillouin_k2_le]

/-- Fubini factorization of separable integrands $g(k_1) h(k_2)$ over `brillouinZone`. -/
theorem setIntegral_brillouinZone_mul (g h : ℝ → ℂ) :
    (∫ k in brillouinZone, g (k 0) * h (k 1)) =
      (∫ k₁ in (-2 * Real.pi / 3)..(2 * Real.pi / 3), g k₁) *
        (∫ k₂ in (-2 * Real.pi / (3 * Real.sqrt 3))..(4 * Real.pi / (3 * Real.sqrt 3)), h k₂) := by
  rw [← measurePreserving_coordMeasurableEquiv_symm.setIntegral_preimage_emb
    coordMeasurableEquiv.symm.measurableEmbedding (fun k ↦ g (k 0) * h (k 1)) brillouinZone,
    preimage_brillouinZone, Measure.volume_eq_prod]
  simp only [coordMeasurableEquiv_symm_apply, vec2_zero_apply, vec2_one_apply]
  rw [setIntegral_prod_mul, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    ← intervalIntegral.integral_of_le brillouin_k2_le]

private lemma integral_brillouinZone_exp_inner (v : EuclideanSpace ℝ (Fin 2)) :
    (∫ k in brillouinZone, Complex.exp (Complex.I * (⟪k, v⟫_ℝ : ℂ))) =
      (∫ k₁ in (-2 * Real.pi / 3)..(2 * Real.pi / 3),
        Complex.exp ((Complex.I * (v 0 : ℂ)) * (k₁ : ℂ))) *
      (∫ k₂ in (-2 * Real.pi / (3 * Real.sqrt 3))..(4 * Real.pi / (3 * Real.sqrt 3)),
        Complex.exp ((Complex.I * (v 1 : ℂ)) * (k₂ : ℂ))) := by
  have hsplit : ∀ k : EuclideanSpace ℝ (Fin 2),
      Complex.exp (Complex.I * (⟪k, v⟫_ℝ : ℂ)) =
        Complex.exp ((Complex.I * (v 0 : ℂ)) * (k 0 : ℂ)) *
          Complex.exp ((Complex.I * (v 1 : ℂ)) * (k 1 : ℂ)) := fun k ↦ by
    rw [real_inner_eq_coord, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul, mul_add,
      Complex.exp_add]
    congr 2 <;> ring
  simp_rw [hsplit]
  exact setIntegral_brillouinZone_mul
    (fun x ↦ Complex.exp ((Complex.I * (v 0 : ℂ)) * (x : ℂ)))
    (fun y ↦ Complex.exp ((Complex.I * (v 1 : ℂ)) * (y : ℂ)))

/-- Fourier orthogonality of plane waves on the $B$ sublattice over `brillouinZone`. -/
theorem integral_exp_inner_siteB (m n : ℤ) :
    (∫ k in brillouinZone, Complex.exp (Complex.I * (⟪k, siteB m n⟫_ℝ : ℂ))) =
      if m = 0 ∧ n = 0 then (brillouinVolume : ℂ) else 0 := by
  rw [integral_brillouinZone_exp_inner]
  by_cases hn : n = 0
  · subst hn
    by_cases hm : m = 0
    · subst hm; simp [siteB_zero_zero, brillouinVolume_def]; ring
    · simp only [hm, false_and, ↓reduceIte, siteB_one_apply, Int.cast_zero, mul_zero, sub_zero]
      have h3c : ((Real.sqrt 3 : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (by norm_num))
      rw [integral_exp_mul_complex (mul_ne_zero Complex.I_ne_zero <| Complex.ofReal_ne_zero.2 <|
        mul_ne_zero (Real.sqrt_ne_zero'.2 (by norm_num)) (Int.cast_ne_zero.2 hm)),
        show Complex.I * ((Real.sqrt 3 * (m : ℝ) : ℝ) : ℂ) *
            ((4 * Real.pi / (3 * Real.sqrt 3) : ℝ) : ℂ) =
          Complex.I * ((Real.sqrt 3 * (m : ℝ) : ℝ) : ℂ) *
              ((-2 * Real.pi / (3 * Real.sqrt 3) : ℝ) : ℂ) +
            (m : ℂ) * (2 * Real.pi * Complex.I) by push_cast; field_simp [h3c]; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, sub_self, zero_div, mul_zero]
  · simp only [hn, and_false, ↓reduceIte, siteB_zero_apply]
    rw [integral_exp_mul_complex (mul_ne_zero Complex.I_ne_zero <| Complex.ofReal_ne_zero.2 <|
      mul_ne_zero (by norm_num) (Int.cast_ne_zero.2 hn)),
      show Complex.I * ((3 / 2 * (n : ℝ) : ℝ) : ℂ) * ((2 * Real.pi / 3 : ℝ) : ℂ) =
        Complex.I * ((3 / 2 * (n : ℝ) : ℝ) : ℂ) * ((-2 * Real.pi / 3 : ℝ) : ℂ) +
          (n : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, sub_self, zero_div, zero_mul]

/-- **Erratum 3b**: $\int_\Omega \exp(i \langle k, A(0, 0) \rangle)\, d^2k = 2\pi \neq 0$. -/
theorem integral_exp_inner_siteA_zero_zero :
    (∫ k in brillouinZone, Complex.exp (Complex.I * (⟪k, siteA 0 0⟫_ℝ : ℂ))) =
      2 * Real.pi := by
  rw [integral_brillouinZone_exp_inner]
  simp only [siteA_zero_apply, siteA_one_apply, Int.cast_zero, mul_zero, zero_add, sub_zero,
    Complex.ofReal_one, Complex.ofReal_zero, mul_one, zero_mul, Complex.exp_zero]
  have h1 : (∫ k₁ in (-2 * Real.pi / 3)..(2 * Real.pi / 3), Complex.exp (Complex.I * (k₁ : ℂ))) =
      ((Real.sqrt 3 : ℝ) : ℂ) := by
    rw [show (fun k₁ : ℝ ↦ Complex.exp (Complex.I * (k₁ : ℂ))) =
        fun k₁ : ℝ ↦ Complex.exp ((k₁ : ℂ) * Complex.I) from
        funext fun _ ↦ congrArg Complex.exp (mul_comm _ _),
      show (-2 * Real.pi / 3 : ℝ) = -(2 * Real.pi / 3) by ring, integral_exp_mul_I_eq_sin,
      show Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 by
        rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
          Real.sin_pi_div_three]]
    push_cast; ring
  have h2 :
      (∫ _k₂ in (-2 * Real.pi / (3 * Real.sqrt 3))..(4 * Real.pi / (3 * Real.sqrt 3)), (1 : ℂ)) =
        ((2 * Real.pi / Real.sqrt 3 : ℝ) : ℂ) := by simp; ring
  have h3c : ((Real.sqrt 3 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (by norm_num))
  rw [h1, h2]; push_cast; field_simp [h3c]

/-- **Erratum 3b (repaired)**: Plane-wave Fourier orthogonality for $A(m, n) - A(m', n')$. -/
theorem integral_exp_inner_siteA_sub (m n m' n' : ℤ) :
    (∫ k in brillouinZone, Complex.exp (Complex.I * (⟪k, siteA m n - siteA m' n'⟫_ℝ : ℂ))) =
      if m = m' ∧ n = n' then (brillouinVolume : ℂ) else 0 := by
  rw [siteA_sub_siteA, integral_exp_inner_siteB]
  simp only [show (m - m' = 0 ∧ n - n' = 0) ↔ (m = m' ∧ n = n') by omega]


end Papers.arxiv_2211_09282
