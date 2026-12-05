module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaditya V. Rangan, Leslie Greengard,
   "Robust ab initio solution of the cryo-EM reconstruction problem at low resolution with small
   data sets", arXiv:2209.06420, https://arxiv.org/abs/2209.06420. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_06420.Defs
import Mathlib.Data.Fin.Tuple.Embedding
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Fourier-Slice Templates, Correlations, Ranks, and Maximum-Entropy Alignment

Analytical, geometric, and algorithmic properties of 2D Fourier–Bessel symmetries, 3D ZYZ
Euler-angle CTF slice templates, volumetric and directional correlations, rank permutations, and
maximum-likelihood versus maximum-entropy alignment from Rangan and Greengard
(`arXiv:2209.06420v2`), proved under standard Lean axioms.

## Source correspondence

* `main.tex` (`arXiv:2209.06420v2`): Section 2 (Eqs. 1–7,
  lines 404–556), Section 3.1 (lines 867–876), Appendix A.1–A.8 (Eqs. 8–39, lines 1175–1476),
  and Appendix A.19–A.21 (lines 2039–2105).
* **Formalization note (Appendix A.7, Eq. 38, `main.tex:1440`)**: The printed formula swaps `α`
  and `γ` relative to active rotation `Ĝ(k) = F̂(ℛ(τ)⁻¹ k)` with `ℛ(τ) = R_z(α) R_y(β) R_z(γ)`.
  Theorem `degOneShellCoeff_rotateVolume3D_toSO3` proves the repaired law (`e^{-i m₁ α}` and
  `e^{-i m₂ γ}`), and `wignerCounterexample_ne_swapped_sum` refutes the printed sum.
-/

public section
noncomputable section

namespace Papers.arxiv_2209_06420

open MeasureTheory Metric Set Filter
open Matrix.SpecialOrthogonalGroup (toLinearIsometryEquiv so2Rotation eulerZYZ_inv eulerZYZ_def
  rotZ_zero rotZ_inv continuous_eulerZYZ coe_actSphere toLinearIsometryEquiv_apply)
open SphericalHarmonic (normFactor normFactor_of_abs_le normFactor_neg_mul_factorial_ratio
  cartSphHarmOne cartSphHarmOne_zero wignerSmallDOne wignerSmallDOne_one_zero
  integral_cartSphHarmOne_comp_eulerZYZ_inv continuous_cartSphHarmOne
  integral_cartSphHarmOne_toSphere)
open scoped ComplexConjugate InnerProductSpace Real Matrix

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "SO3" => Matrix.specialOrthogonalGroup (Fin 3) ℝ

/-! ### Section 1: 2D Image Symmetries, Fourier–Bessel Expansion, and Bandlimited Alignment -/

/-- Polar-coordinate action of `rotateImage2D`: rotating by `γ` shifts angle `θ` to `θ - γ`. -/
theorem rotateImage2D_polarVec2D (γ x θ : ℝ) (A : E2 → ℂ) :
    rotateImage2D γ A (polarVec2D x θ) = A (polarVec2D x (θ - γ)) := by
  rw [rotateImage2D_apply, toLinearIsometryEquiv_so2Rotation_inv_polarVec2D]

/-- Planar rotation commutes with `fourierPhys2D`. -/
theorem fourierPhys2D_rotateImage2D (γ : ℝ) (A : E2 → ℂ) :
    fourierPhys2D (rotateImage2D γ A) = rotateImage2D γ (fourierPhys2D A) := by
  ext k; rw [rotateImage2D_def, rotateImage2D_apply, fourierPhys2D_comp_so2Rotation_inv]

/-- Polar ring shift of `fourierPhys2D` under planar image rotation by `γ`. -/
theorem fourierPhys2D_rotateImage2D_polarVec2D (γ k ψ : ℝ) (A : E2 → ℂ) :
    fourierPhys2D (rotateImage2D γ A) (polarVec2D k ψ) =
      fourierPhys2D A (polarVec2D k (ψ - γ)) := by
  rw [fourierPhys2D_rotateImage2D, rotateImage2D_polarVec2D]

/-- Spatial translation by `δ` modulates `fourierPhys2D` by `fourierTranslationKernel δ`. -/
theorem fourierPhys2D_translateImage2D (δ k : E2) (A : E2 → ℂ) :
    fourierPhys2D (translateImage2D δ A) k =
      fourierTranslationKernel δ k * fourierPhys2D A k := by
  rw [translateImage2D_def, fourierTranslationKernel_apply, fourierPhys2D_comp_sub]

/-- Pointwise inverse relation between `fourierShiftPhase` and `fourierTranslationKernel`. -/
theorem fourierShiftPhase_mul_fourierTranslationKernel (δ k : E2) :
    fourierShiftPhase δ k * fourierTranslationKernel δ k = 1 := by
  rw [fourierShiftPhase_apply, fourierTranslationKernel_apply, ← Complex.exp_add]; simp

/-- Plancherel identity relating `spatialInner2D A B` and `spatialInner2D` of `fourierPhys2D`. -/
theorem spatialInner2D_eq_fourierPhys2D {A B : E2 → ℂ} (hA : Integrable A volume)
    (hA₂ : MemLp A 2 volume) (hB : Integrable B volume) (hB₂ : MemLp B 2 volume) :
    spatialInner2D A B =
      ((2 * π : ℝ) : ℂ)⁻¹ ^ 2 * spatialInner2D (fourierPhys2D A) (fourierPhys2D B) := by
  rw [spatialInner2D_def, spatialInner2D_def, integral_star_mul_fourierPhys2D_eq hA hA₂ hB hB₂]
  have hpi : ((2 * π : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rw [show (2 * (π : ℂ)) = ((2 * π : ℝ) : ℂ) by push_cast; rfl, ← mul_assoc, inv_pow,
    inv_mul_cancel₀ (pow_ne_zero 2 hpi), one_mul]

/-- Angular phase-modulation law for `fbCoeff2D` under `rotateImage2D γ`. -/
theorem fbCoeff2D_rotateImage2D (γ : ℝ) (fA : E2 → ℂ) (q : ℤ) (k : ℝ) :
    fbCoeff2D (rotateImage2D γ fA) q k =
      Complex.exp (-Complex.I * (q : ℂ) * (γ : ℂ)) * fbCoeff2D fA q k := by
  rw [rotateImage2D_def, fbCoeff2D_comp_so2Rotation_inv]

/-- Quarter-turn phase identity `exp(-i q (θ + π/2)) = (-i)^q exp(-i q θ)`. -/
theorem exp_neg_I_mul_add_pi_div_two (q : ℤ) (θ : ℝ) :
    Complex.exp (-Complex.I * (q : ℂ) * ((θ + π / 2 : ℝ) : ℂ)) =
      (-Complex.I) ^ q * Complex.exp (-Complex.I * (q : ℂ) * (θ : ℂ)) := by
  rw [show -Complex.I * (q : ℂ) * ((θ + π / 2 : ℝ) : ℂ) =
    (q : ℂ) * (-(π / 2 : ℂ) * Complex.I) + (-Complex.I * (q : ℂ) * (θ : ℂ)) by push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul]; congr 2
  rw [show -(π / 2 : ℂ) * Complex.I = (((-(π / 2) : ℝ) : ℂ) * Complex.I) by push_cast; ring,
    Complex.exp_ofReal_mul_I]; simp [Real.cos_neg, Real.sin_neg]

/-- Real-space Bessel-`J_q` integral representation of `fbCoeff2D (fourierPhys2D A) q k`. -/
theorem fbCoeff2D_fourierPhys2D_eq_shifted_phase_besselJ {A : E2 → ℂ}
    (hA : Integrable A volume) (q : ℤ) (k : ℝ) :
    fbCoeff2D (fourierPhys2D A) q k = ∫ r in Ioi (0 : ℝ), r • ∫ θ in (0 : ℝ)..(2 * π),
      A (polarVec2D r θ) * Complex.exp (-Complex.I * (q : ℂ) * ((θ + π / 2 : ℝ) : ℂ)) *
        (Real.besselJ q (k * r) : ℂ) := by
  rw [fbCoeff2D_fourierPhys2D_eq_besselJ_integral hA q k, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
  rw [Complex.real_smul, Complex.real_smul, mul_left_comm, ← intervalIntegral.integral_const_mul]
  exact congrArg _ (intervalIntegral.integral_congr fun θ _ ↦ by
    rw [exp_neg_I_mul_add_pi_div_two, mul_comm k r]; ring)

/-- Discrete `Q`-periodicity of `trapezoidalFBCoeff Q fA k` in mode index `q`. -/
theorem trapezoidalFBCoeff_add_period (Q : ℕ) (fA : E2 → ℂ) (k : ℝ) (q : ℤ) :
    trapezoidalFBCoeff Q fA k (q + Q) = trapezoidalFBCoeff Q fA k q := by
  rcases eq_or_ne Q 0 with rfl | hQ; · simp
  rw [trapezoidalFBCoeff_def, trapezoidalFBCoeff_def]
  refine congrArg _ (Finset.sum_congr rfl fun q' _ ↦ congrArg _ ?_)
  have hQ' : (Q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hQ
  rw [show -Complex.I * ((q + (Q : ℤ) : ℤ) : ℂ) * (((q'.val : ℝ) * (2 * π / Q) : ℝ) : ℂ) =
    -Complex.I * (q : ℂ) * (((q'.val : ℝ) * (2 * π / Q) : ℝ) : ℂ) +
      ((-(q'.val : ℤ) : ℤ) : ℂ) * (2 * (π : ℂ) * Complex.I) by
      push_cast; field_simp [hQ']; ring,
    Complex.exp_add, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow, mul_one]

private theorem sum_roots_of_unity_eq_zero {Q : ℕ} (hQ : 0 < Q) {n : ℤ}
    (hn0 : n ≠ 0) (hnQ : |n| < (Q : ℤ)) : ∑ q' : Fin Q,
      Complex.exp (Complex.I * (n : ℂ) * (((q'.val : ℝ) * (2 * π / Q) : ℝ) : ℂ)) = 0 := by
  let ζ : ℂ := Complex.exp (Complex.I * (n : ℂ) * ((2 * π / Q : ℝ) : ℂ))
  have hQ0 : (Q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hQ.ne'
  have hrw : (∑ q' : Fin Q, Complex.exp (Complex.I * (n : ℂ) *
      (((q'.val : ℝ) * (2 * π / Q) : ℝ) : ℂ))) = ∑ j ∈ Finset.range Q, ζ ^ j := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun q' _ ↦ by rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hζ_ne : ζ ≠ 1 := fun h1 ↦ by
    rcases Complex.exp_eq_one_iff.mp h1 with ⟨m, hm⟩
    have h2piI : (2 * (π : ℂ) * Complex.I) ≠ 0 := mul_ne_zero
      (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
    have heqZ : n = m * (Q : ℤ) := Int.cast_injective (α := ℂ) <| mul_right_cancel₀ h2piI <| by
      calc (n : ℂ) * (2 * (π : ℂ) * Complex.I) =
          (Complex.I * (n : ℂ) * ((2 * π / Q : ℝ) : ℂ)) * (Q : ℂ) := by
            push_cast; field_simp [hQ0]
        _ = (((m * (Q : ℤ) : ℤ) : ℂ)) * (2 * (π : ℂ) * Complex.I) := by rw [hm]; push_cast; ring
    have hm0 : m ≠ 0 := fun h0 ↦ hn0 (by simp [heqZ, h0])
    refine not_lt_of_ge ?_ hnQ
    rw [heqZ, abs_mul, abs_of_nonneg (Nat.cast_nonneg Q : (0 : ℤ) ≤ Q)]
    exact le_mul_of_one_le_left (Nat.cast_nonneg Q) (Int.one_le_abs hm0)
  have hζ_pow : ζ ^ Q = 1 := by
    rw [← Complex.exp_nat_mul, show (Q : ℂ) * (Complex.I * (n : ℂ) * ((2 * π / Q : ℝ) : ℂ)) =
      (n : ℂ) * (2 * (π : ℂ) * Complex.I) by push_cast; field_simp [hQ0],
      Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
  rw [hrw]; exact mul_right_cancel₀ (sub_ne_zero.mpr hζ_ne)
    (by rw [geom_sum_mul, hζ_pow, sub_self, zero_mul])

private theorem intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) volume a b ∧
      (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨intervalIntegrable_const, by simp⟩
  | @insert j t hjt ih =>
    have ht := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hj := hf j (Finset.mem_insert_self j t)
    simp_rw [Finset.sum_insert hjt]
    exact ⟨hj.add ht.1, by rw [intervalIntegral.integral_add hj ht.1, ht.2]⟩

private theorem integral_exp_int_sub_two_pi (m q : ℤ) :
    (2 * (π : ℂ))⁻¹ * (∫ ψ in (0 : ℝ)..(2 * π), Complex.exp (Complex.I * (m : ℂ) * (ψ : ℂ)) *
      Complex.exp (-Complex.I * (q : ℂ) * (ψ : ℂ))) = if m = q then 1 else 0 := by
  have h2pi : (2 * (π : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  split_ifs with hmq
  · subst hmq; rw [intervalIntegral.integral_congr (g := fun _ ↦ (1 : ℂ)) fun ψ _ ↦ by
      rw [← Complex.exp_add]; simp, intervalIntegral.integral_const, sub_zero, Complex.real_smul,
      mul_one]; push_cast; exact inv_mul_cancel₀ h2pi
  · let α : ℂ := Complex.I * ((m - q : ℤ) : ℂ)
    have hα : α ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr (sub_ne_zero.mpr hmq))
    have hcomb : (fun ψ : ℝ ↦ Complex.exp (Complex.I * (m : ℂ) * (ψ : ℂ)) *
        Complex.exp (-Complex.I * (q : ℂ) * (ψ : ℂ))) =
        fun ψ : ℝ ↦ Complex.exp (α * (ψ : ℂ)) := by
      ext ψ; rw [← Complex.exp_add]; congr 1; dsimp only [α]; push_cast; ring
    have hd : ∀ ψ ∈ uIcc (0 : ℝ) (2 * π), HasDerivAt (fun t : ℝ ↦ α⁻¹ * Complex.exp (α * (t : ℂ)))
        (Complex.exp (α * (ψ : ℂ))) ψ := fun ψ _ ↦ by
      have h2 := ((by simpa using (Complex.ofRealCLM.hasDerivAt (x := ψ)).const_mul α :
        HasDerivAt (fun t : ℝ ↦ α * (t : ℂ)) α ψ)).cexp.const_mul α⁻¹
      rwa [mul_comm (Complex.exp _), ← mul_assoc, inv_mul_cancel₀ hα, one_mul] at h2
    rw [hcomb, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) 0 (2 * π)),
      show α * ((2 * π : ℝ) : ℂ) = ((m - q : ℤ) : ℂ) * (2 * (π : ℂ) * Complex.I) by
        dsimp only [α]; push_cast; ring, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow,
      Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self, mul_zero]

/-- Exactness of `Q`-node equispaced trapezoidal Fourier–Bessel quadrature on trigonometric
polynomials of degree `M` whenever `|q| + M < Q`. -/
theorem trapezoidalFBCoeff_eq_fbCoeff2D_of_trigPoly {Q M : ℕ} (hQ : 0 < Q)
    (fA : E2 → ℂ) (k : ℝ) (c : ℤ → ℂ) (hfA : ∀ ψ : ℝ, fA (polarVec2D k ψ) =
      ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), c m * Complex.exp (Complex.I * (m : ℂ) * (ψ : ℂ)))
    {q : ℤ} (hqQ : |q| + (M : ℤ) < (Q : ℤ)) :
    trapezoidalFBCoeff Q fA k q = fbCoeff2D fA q k ∧
      fbCoeff2D fA q k = if q ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) then c q else 0 := by
  have hfb : fbCoeff2D fA q k = if q ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) then c q else 0 := by
    rw [fbCoeff2D_def]
    have hc : (∫ θ in (0 : ℝ)..(2 * π), fA (polarVec2D k θ) *
        Complex.exp (-Complex.I * (q : ℂ) * (θ : ℂ))) = ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          c m * ∫ θ in (0 : ℝ)..(2 * π), Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) *
            Complex.exp (-Complex.I * (q : ℂ) * (θ : ℂ)) := by
      rw [intervalIntegral.integral_congr (g := fun θ ↦ ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          c m * (Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) *
            Complex.exp (-Complex.I * (q : ℂ) * (θ : ℂ)))) (fun θ _ ↦ by
          rw [hfA θ, Finset.sum_mul]; exact Finset.sum_congr rfl fun m _ ↦ mul_assoc _ _ _),
        (intervalIntegral_finset_sum _ _ fun m _ ↦
          Continuous.intervalIntegrable (by fun_prop) 0 _).2]
      exact Finset.sum_congr rfl fun m _ ↦ intervalIntegral.integral_const_mul _ _
    rw [hc, Finset.mul_sum, Finset.sum_congr rfl fun m _ ↦ by
      rw [← mul_left_comm, integral_exp_int_sub_two_pi]]; simp
  refine ⟨?_, hfb⟩; rw [hfb, trapezoidalFBCoeff_def]
  have hswap : (∑ q' : Fin Q, fA (polarVec2D k ((q'.val : ℝ) * (2 * π / Q))) *
      Complex.exp (-Complex.I * (q : ℂ) * (((q'.val : ℝ) * (2 * π / Q) : ℝ) : ℂ))) =
      ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), c m * ∑ q' : Fin Q,
        Complex.exp (Complex.I * ((m - q : ℤ) : ℂ) * (((q'.val : ℝ) * (2 * π / Q) : ℝ) : ℂ)) := by
    trans ∑ q' : Fin Q, ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), c m *
      Complex.exp (Complex.I * ((m - q : ℤ) : ℂ) * (((q'.val : ℝ) * (2 * π / Q) : ℝ) : ℂ))
    · refine Finset.sum_congr rfl fun q' _ ↦ ?_; rw [hfA, Finset.sum_mul]
      exact Finset.sum_congr rfl fun m _ ↦ by
        rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
    · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun m _ ↦ (Finset.mul_sum _ _ _).symm
  have hQ0 : (Q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hQ.ne'
  rw [hswap, Finset.mul_sum, Finset.sum_congr rfl (g := fun m ↦ c m * if m = q then 1 else 0)
    fun m hm ↦ ?_]; · simp
  split_ifs with hmq
  · subst hmq; simp only [sub_self, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    field_simp [hQ0]
  · have hm_abs : |m| ≤ (M : ℤ) := abs_le.mpr (Finset.mem_Icc.mp hm)
    rw [sum_roots_of_unity_eq_zero hQ (sub_ne_zero.mpr hmq)
      (lt_of_le_of_lt (abs_sub m q) (by linarith)), mul_zero, mul_zero]

private theorem full_fourier_align_eq (γ : ℝ) (δ : E2) {A B : E2 → ℂ}
    (hA : Integrable A volume) (hA₂ : MemLp A 2 volume)
    (hB : Integrable B volume) (hB₂ : MemLp B 2 volume) :
    (∫ k : E2, star (rotateImage2D γ (fourierPhys2D A) k) *
      (fourierTranslationKernel δ k * fourierPhys2D B k)) =
      ((2 * π) ^ 2 : ℂ) * imageAlignInnerSpatial γ δ A B := by
  let U := toLinearIsometryEquiv (so2Rotation γ)⁻¹
  have hAr : Integrable (rotateImage2D γ A) volume := by
    rw [rotateImage2D_def]
    exact U.measurePreserving.integrable_comp_emb U.toHomeomorph.measurableEmbedding |>.mpr hA
  have hAr₂ : MemLp (rotateImage2D γ A) 2 volume := by
    rw [rotateImage2D_def]; exact hA₂.comp_measurePreserving U.measurePreserving
  have hsub := measurePreserving_sub_right (volume : Measure E2) δ
  have hBt : Integrable (translateImage2D δ B) volume := by
    rw [translateImage2D_def]
    exact hsub.integrable_comp_emb (Homeomorph.subRight δ).measurableEmbedding |>.mpr hB
  have hBt₂ : MemLp (translateImage2D δ B) 2 volume := by
    rw [translateImage2D_def]; exact hB₂.comp_measurePreserving hsub
  rw [imageAlignInnerSpatial_def, spatialInner2D_def,
    ← integral_star_mul_fourierPhys2D_eq hAr hAr₂ hBt hBt₂]
  congr 1 with k; rw [fourierPhys2D_rotateImage2D, fourierPhys2D_translateImage2D]

/-- Exactness of `imageAlignInnerBandlimited` when `fourierPhys2D A` or `fourierPhys2D B` is
supported inside `freqDisk2D K`. -/
theorem imageAlignInnerBandlimited_eq_of_support_subset (K γ : ℝ) (δ : E2) {A B : E2 → ℂ}
    (hA : Integrable A volume) (hA₂ : MemLp A 2 volume)
    (hB : Integrable B volume) (hB₂ : MemLp B 2 volume)
    (hsupp : (∀ k, k ∉ freqDisk2D K → fourierPhys2D A k = 0) ∨
      (∀ k, k ∉ freqDisk2D K → fourierPhys2D B k = 0)) :
    imageAlignInnerBandlimited K γ δ (fourierPhys2D A) (fourierPhys2D B) =
      ((2 * π) ^ 2 : ℂ) * imageAlignInnerSpatial γ δ A B := by
  rw [imageAlignInnerBandlimited_def, bandlimitedInner2D_def,
    setIntegral_eq_integral_of_forall_compl_eq_zero, full_fourier_align_eq γ δ hA hA₂ hB hB₂]
  intro k hk; rcases hsupp with hA0 | hB0
  · rw [rotateImage2D_apply, hA0 _ (by simpa [mem_freqDisk2D_iff] using
      (mem_freqDisk2D_iff K k |>.not.mp hk)), star_zero, zero_mul]
  · rw [hB0 k hk, mul_zero, mul_zero]

/-- Filter convergence of `imageAlignInnerBandlimited` as `K → ∞` for `A, B ∈ L¹(ℝ²) ∩ L²(ℝ²)`. -/
theorem tendsto_imageAlignInnerBandlimited (γ : ℝ) (δ : E2) {A B : E2 → ℂ}
    (hA : Integrable A volume) (hA₂ : MemLp A 2 volume)
    (hB : Integrable B volume) (hB₂ : MemLp B 2 volume) :
    Tendsto (fun K : ℝ ↦ imageAlignInnerBandlimited K γ δ (fourierPhys2D A) (fourierPhys2D B))
      atTop (nhds (((2 * π) ^ 2 : ℂ) * imageAlignInnerSpatial γ δ A B)) := by
  let U := toLinearIsometryEquiv (so2Rotation γ)⁻¹
  let g : E2 → ℂ := fun k ↦ star (rotateImage2D γ (fourierPhys2D A) k) *
    (fourierTranslationKernel δ k * fourierPhys2D B k)
  have hf₂ : ∀ {f : E2 → ℂ}, Integrable f volume → MemLp f 2 volume →
      MemLp (fourierPhys2D f) 2 volume := fun {f} hf hf2 ↦ by
    rw [funext (fourierPhys2D_eq_two_pi_mul_bochnerFourier f)]
    exact (hf.memLp_bochnerFourier_two hf2).const_mul _
  have hfAr₂ : MemLp (fun k ↦ star (rotateImage2D γ (fourierPhys2D A) k)) 2 volume := by
    have hr : MemLp (rotateImage2D γ (fourierPhys2D A)) 2 volume := by
      rw [rotateImage2D_def]; exact (hf₂ hA hA₂).comp_measurePreserving U.measurePreserving
    exact hr.star
  have hcont_ker : Continuous (fourierTranslationKernel δ) := by
    rw [fourierTranslationKernel_def]
    have hin : Continuous fun k : E2 ↦ ⟪δ, k⟫_ℝ := continuous_const.inner continuous_id; fun_prop
  have hg_int : Integrable g volume := by
    rw [show g = fun k ↦ fourierTranslationKernel δ k *
      (star (rotateImage2D γ (fourierPhys2D A) k) * fourierPhys2D B k) by ext k; dsimp [g]; ring]
    exact (hfAr₂.integrable_mul (hf₂ hB hB₂)).bdd_mul hcont_ker.aestronglyMeasurable
      (Eventually.of_forall fun k ↦ by
        rw [fourierTranslationKernel_apply, show -Complex.I * (⟪δ, k⟫_ℝ : ℂ) =
          (((-⟪δ, k⟫_ℝ : ℝ) : ℂ) * Complex.I) by push_cast; ring, Complex.norm_exp_ofReal_mul_I])
  rw [← full_fourier_align_eq γ δ hA hA₂ hB hB₂]
  simp_rw [imageAlignInnerBandlimited_def, bandlimitedInner2D_def, freqDisk2D_def,
    ← integral_indicator measurableSet_closedBall]
  refine tendsto_integral_filter_of_dominated_convergence (fun k ↦ ‖g k‖)
    (Eventually.of_forall fun _ ↦ hg_int.aestronglyMeasurable.indicator measurableSet_closedBall)
    (Eventually.of_forall fun _ ↦ Eventually.of_forall fun k ↦ norm_indicator_le_norm_self g k)
    hg_int.norm (Eventually.of_forall fun k ↦ tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop ‖k‖] with K hK
  exact (indicator_of_mem (by rwa [mem_closedBall_zero_iff] : k ∈ closedBall (0 : E2) K) g).symm

/-! ### Section 2: 3D ZYZ Euler Angles, CTF Templates, and Wigner Rotation Law -/

/-- Inverse Euler angle triple `(-γ, -β, -α)` induces the inverse `SO(3)` rotation `τ.toSO3⁻¹`. -/
@[simp, grind =] theorem EulerAngles.invAngles_toSO3 (τ : EulerAngles) :
    τ.invAngles.toSO3 = τ.toSO3⁻¹ := by
  rw [EulerAngles.toSO3_def, EulerAngles.toSO3_def, EulerAngles.invAngles_α,
    EulerAngles.invAngles_β, EulerAngles.invAngles_γ, eulerZYZ_inv]

/-- Rotating a 3D volume by `τ.toSO3` evaluates `fF` along `τ.invAngles.toSO3`. -/
theorem rotateVolume3D_toSO3_eq_invAngles (τ : EulerAngles) (fF : E3 → ℂ) (k : E3) :
    rotateVolume3D τ.toSO3 fF k = fF (toLinearIsometryEquiv τ.invAngles.toSO3 k) := by
  rw [rotateVolume3D_apply, EulerAngles.invAngles_toSO3]

/-- Rotated CTF Fourier-slice theorem for `ctfTemplate R ctf (fourierPhys3D F)`. -/
theorem ctfTemplate_fourierPhys3D (R : SO3) (ctf : E2 → ℝ) {F : E3 → ℂ}
    (hF : Integrable F volume) (k : E2) : ctfTemplate R ctf (fourierPhys3D F) k =
      (ctf k : ℂ) * fourierPhys2D (xrayProjZ (rotateVolume3D R F)) k := by
  rw [ctfTemplate_apply, fourierSlice2D_apply, rotateVolume3D_apply, rotateVolume3D_def,
    fourierPhys2D_xrayProjZ_comp_so3_inv R hF k]

/-- Displaced CTF Fourier-slice theorem for `shiftedCtfTemplate R δ ctf (fourierPhys3D F)`. -/
theorem shiftedCtfTemplate_fourierPhys3D (R : SO3) (δ : E2) (ctf : E2 → ℝ)
    {F : E3 → ℂ} (hF : Integrable F volume) (k : E2) :
    shiftedCtfTemplate R δ ctf (fourierPhys3D F) k =
      (ctf k : ℂ) * fourierPhys2D (translateImage2D (-δ) (xrayProjZ (rotateVolume3D R F))) k := by
  rw [shiftedCtfTemplate_apply, ctfTemplate_fourierPhys3D R ctf hF k, fourierShiftPhase_apply,
    translateImage2D_def, show (fun x : E2 ↦ xrayProjZ (rotateVolume3D R F) (x - -δ)) =
      fun x ↦ xrayProjZ (rotateVolume3D R F) (x + δ) from funext fun _ ↦ by rw [sub_neg_eq_add],
    fourierPhys2D_comp_add]; ring

/-- Unmodulated displaced Fourier-slice theorem (`ctf = 1`). -/
theorem shiftedCtfTemplate_one_fourierPhys3D (R : SO3) (δ : E2)
    {F : E3 → ℂ} (hF : Integrable F volume) (k : E2) :
    shiftedCtfTemplate R δ (fun _ ↦ 1) (fourierPhys3D F) k =
      fourierPhys2D (translateImage2D (-δ) (xrayProjZ (rotateVolume3D R F))) k := by
  rw [shiftedCtfTemplate_fourierPhys3D R δ (fun _ ↦ 1) hF k, Complex.ofReal_one, one_mul]

/-- Symmetric spherical-harmonic normalization constant `Z_l^m = normFactor l |m|`. -/
theorem normFactor_abs_eq_symm_formula (l : ℕ) {m : ℤ} (hm : |m| ≤ (l : ℤ)) :
    normFactor l |m| = Real.sqrt (((2 * (l : ℝ) + 1) / (4 * π)) *
      (((l - m.natAbs).factorial : ℝ) / ((l + m.natAbs).factorial : ℝ))) := by
  rw [normFactor_of_abs_le (by simpa using hm),
    show ((l : ℤ) - |m|).toNat = l - m.natAbs by have := Int.abs_eq_natAbs m; omega,
    show ((l : ℤ) + |m|).toNat = l + m.natAbs by have := Int.abs_eq_natAbs m; omega]
  congr 1; ring

/-- Factorial-ratio bridge between `normFactor l (-k)` and symmetric `normFactor l |-(k : ℤ)|`. -/
theorem normFactor_neg_mul_ratio_eq_normFactor_abs {l k : ℕ} (hk : k ≤ l) :
    normFactor l (-(k : ℤ)) * (((l - k).factorial : ℝ) / ((l + k).factorial : ℝ)) =
      normFactor l |-(k : ℤ)| := by
  rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg k)]; exact normFactor_neg_mul_factorial_ratio hk

/-- Degree-1 spherical-harmonic coefficient of a 3D volume `fF` on the shell of radius `k`. -/
def degOneShellCoeff (fF : E3 → ℂ) (k : ℝ) (m : ℤ) : ℂ :=
  ∫ η : sphere (0 : E3) 1, fF (k • (η : E3)) * star (cartSphHarmOne m (η : E3))
    ∂(volume : Measure E3).toSphere

theorem degOneShellCoeff_def (fF : E3 → ℂ) (k : ℝ) (m : ℤ) : degOneShellCoeff fF k m =
    ∫ η : sphere (0 : E3) 1, fF (k • (η : E3)) * star (cartSphHarmOne m (η : E3))
      ∂(volume : Measure E3).toSphere := by rfl

/-- Repaired degree-1 Wigner rotation law for `rotateVolume3D τ.toSO3 fF`: output order `m₁`
carries phase `exp(-i m₁ α)` and input order `m₂` carries phase `exp(-i m₂ γ)`. -/
theorem degOneShellCoeff_rotateVolume3D_toSO3 (τ : EulerAngles) {fF : E3 → ℂ}
    (hfF : Continuous fF) (k : ℝ) {m₁ : ℤ} (hm₁ : |m₁| ≤ 1) :
    degOneShellCoeff (rotateVolume3D τ.toSO3 fF) k m₁ = ∑ m₂ ∈ ({-1, 0, 1} : Finset ℤ),
      Complex.exp (-Complex.I * (m₁ : ℂ) * (τ.α : ℂ)) * (wignerSmallDOne m₁ m₂ τ.β : ℂ) *
        Complex.exp (-Complex.I * (m₂ : ℂ) * (τ.γ : ℂ)) * degOneShellCoeff fF k m₂ := by
  rw [degOneShellCoeff_def]; refine (integral_congr_ae (Eventually.of_forall fun η ↦ ?_)).trans
    (integral_cartSphHarmOne_comp_eulerZYZ_inv τ.α τ.β τ.γ
      (hfF.comp (continuous_id.const_smul k)) hm₁)
  rw [rotateVolume3D_apply, EulerAngles.toSO3_def, map_smul, coe_actSphere]; rfl

/-- Smooth Gaussian-modulated zonal degree-1 volume in `L¹(ℝ³) ∩ L²(ℝ³)`. -/
def wignerCounterexampleVol (x : E3) : ℂ := ((Real.exp (-‖x‖ ^ 2) : ℝ) : ℂ) * cartSphHarmOne 0 x

@[simp, grind =] theorem wignerCounterexampleVol_apply (x : E3) : wignerCounterexampleVol x =
    ((Real.exp (-‖x‖ ^ 2) : ℝ) : ℂ) * cartSphHarmOne 0 x := by rfl

/-- `wignerCounterexampleVol` is continuous and belongs to `L¹(ℝ³) ∩ L²(ℝ³)`. -/
theorem continuous_and_memLp_wignerCounterexampleVol : Continuous wignerCounterexampleVol ∧
    Integrable wignerCounterexampleVol volume ∧ MemLp wignerCounterexampleVol 2 volume := by
  have hcont : Continuous wignerCounterexampleVol :=
    (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_norm.pow 2).neg)).mul
      (continuous_cartSphHarmOne 0)
  have hbound : ∀ x : E3, ‖wignerCounterexampleVol x‖ ≤ Real.exp 1 * Real.exp (-‖x‖) := fun x ↦ by
    rw [wignerCounterexampleVol_apply, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    have hsq : Real.sqrt (3 / (4 * π)) ≤ 1 := Real.sqrt_le_one.mpr
      (div_le_one_of_le₀ (by linarith [Real.two_le_pi]) (by positivity))
    have hx2 : |x 2| ≤ ‖x‖ := by
      rw [EuclideanSpace.norm_eq]; refine Real.le_sqrt_of_sq_le ?_
      simpa [Real.norm_eq_abs, sq_abs] using Finset.single_le_sum (f := fun i : Fin 3 ↦ ‖x i‖ ^ 2)
        (fun i _ ↦ sq_nonneg _) (Finset.mem_univ (2 : Fin 3))
    have hY : ‖cartSphHarmOne 0 x‖ ≤ ‖x‖ := by
      rw [cartSphHarmOne_zero, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_eq_abs]
      exact le_trans (mul_le_mul hsq hx2 (abs_nonneg _) zero_le_one) (le_of_eq (one_mul _))
    calc Real.exp (-‖x‖ ^ 2) * ‖cartSphHarmOne 0 x‖
        ≤ Real.exp (-‖x‖ ^ 2) * Real.exp ‖x‖ := mul_le_mul_of_nonneg_left
          (le_trans hY (le_trans (by linarith) (Real.add_one_le_exp ‖x‖))) (Real.exp_pos _).le
      _ ≤ Real.exp (1 - ‖x‖) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (‖x‖ - 1)])
      _ = Real.exp 1 * Real.exp (-‖x‖) := by rw [sub_eq_add_neg, Real.exp_add]
  have hdom : Integrable (fun x : E3 ↦ Real.exp (-‖x‖)) volume := by
    simpa [one_mul] using TauCeti.integrable_exp_neg_mul_norm (volume : Measure E3) zero_lt_one
  refine ⟨hcont, (hdom.const_mul (Real.exp 1)).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall hbound),
    (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).mpr ?_⟩
  refine (hdom.const_mul (Real.exp 1 ^ 2)).mono' (hcont.norm.pow 2).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_); rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hexp_le : Real.exp (-‖x‖) ^ 2 ≤ Real.exp (-‖x‖) := by
    rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr (by push_cast; linarith [norm_nonneg x])
  exact le_trans (pow_le_pow_left₀ (norm_nonneg _) (hbound x) 2)
    (by rw [mul_pow]; exact mul_le_mul_of_nonneg_left hexp_le (sq_nonneg _))

/-- Genuine-carrier counterexample refuting the swapped-angle spherical-harmonic rotation sum at
`τ = ⟨π / 2, π / 2, 0⟩`, shell `k = 1`, and order `m₁ = 1`. -/
theorem wignerCounterexample_ne_swapped_sum :
    let τ : EulerAngles := ⟨π / 2, π / 2, 0⟩
    degOneShellCoeff (rotateVolume3D τ.toSO3 wignerCounterexampleVol) 1 1 ≠
      ∑ m₂ ∈ ({-1, 0, 1} : Finset ℤ), Complex.exp (-Complex.I * (1 : ℂ) * (τ.γ : ℂ)) *
        (wignerSmallDOne 1 m₂ τ.β : ℂ) * Complex.exp (-Complex.I * (m₂ : ℂ) * (τ.α : ℂ)) *
        degOneShellCoeff wignerCounterexampleVol 1 m₂ := by
  intro τ
  have hcoeff (m₂ : ℤ) (hm₂ : |m₂| ≤ 1) : degOneShellCoeff wignerCounterexampleVol 1 m₂ =
      if m₂ = 0 then ((Real.exp (-1) : ℝ) : ℂ) else 0 := by
    rw [degOneShellCoeff_def, show (fun η : sphere (0 : E3) 1 ↦
      wignerCounterexampleVol ((1 : ℝ) • (η : E3)) * star (cartSphHarmOne m₂ (η : E3))) =
        fun η : sphere (0 : E3) 1 ↦ ((Real.exp (-1) : ℝ) : ℂ) * (cartSphHarmOne 0 (η : E3) *
          star (cartSphHarmOne m₂ (η : E3))) by
      ext η; rw [one_smul, wignerCounterexampleVol_apply, mem_sphere_zero_iff_norm.mp η.2,
        one_pow, mul_assoc], integral_const_mul,
      integral_cartSphHarmOne_toSphere (by norm_num) hm₂]
    rcases eq_or_ne m₂ 0 with rfl | hm0
    · simp
    · simp [hm0, hm0.symm]
  rw [degOneShellCoeff_rotateVolume3D_toSO3 τ continuous_and_memLp_wignerCounterexampleVol.1 1
    (by norm_num), show ({-1, 0, 1} : Finset ℤ) = insert (-1) (insert 0 {1}) from rfl,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    hcoeff (-1) (by norm_num), hcoeff 0 (by norm_num), hcoeff 1 (by norm_num)]
  simp only [↓reduceIte, show (-1 : ℤ) ≠ 0 by decide, show (1 : ℤ) ≠ 0 by decide,
    mul_zero, zero_add, add_zero]; intro heq
  have hexp_pi2 : Complex.exp (-Complex.I * (1 : ℂ) * ((π / 2 : ℝ) : ℂ)) = -Complex.I := by
    rw [show -Complex.I * (1 : ℂ) * ((π / 2 : ℝ) : ℂ) = (((-(π / 2) : ℝ) : ℂ) * Complex.I) by
      push_cast; ring, Complex.exp_ofReal_mul_I]; simp [Real.cos_neg, Real.sin_neg]
  have hd10 : wignerSmallDOne 1 0 (π / 2) = -(1 / Real.sqrt 2) := by
    rw [wignerSmallDOne_one_zero, Real.sin_pi_div_two]
  dsimp only [τ] at heq; rw [Int.cast_one, Int.cast_zero, hexp_pi2, hd10] at heq
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one, one_mul] at heq
  have hre := congrArg Complex.re heq
  simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, neg_zero] at hre
  linarith [mul_pos (by positivity : 0 < 1 / Real.sqrt 2) (Real.exp_pos (-1))]

/-! ### Section 3: Volumetric, Masked, and Image-Template Correlations and Quality -/

/-- Conjugate symmetry of `fourierPhys3D` for real-valued spatial volumes. -/
theorem fourierPhys3D_ofReal_neg (F : E3 → ℝ) (k : E3) :
    fourierPhys3D (fun x ↦ (F x : ℂ)) (-k) = star (fourierPhys3D (fun x ↦ (F x : ℂ)) k) := by
  rw [fourierPhys3D_def, fourierPhys3D_def, Complex.star_def, ← integral_conj]
  congr 1 with x; rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  congr 2; simp [inner_neg_right]

/-- Conjugate symmetry of `fourierPhys2D` for real-valued planar images. -/
theorem fourierPhys2D_ofReal_neg (A : E2 → ℝ) (k : E2) :
    fourierPhys2D (fun x ↦ (A x : ℂ)) (-k) = star (fourierPhys2D (fun x ↦ (A x : ℂ)) k) := by
  simpa [Complex.star_def] using congrArg star (fourierPhys2D_conj_neg (fun x ↦ (A x : ℂ)) k)

private theorem im_integral_eq_zero_of_neg {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℂ}
    (hneg : ∀ k, g (-k) = conj (g k)) : (∫ k, g k).im = 0 := by
  have hint : (∫ k, g (-k)) = ∫ k, g k :=
    (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin n))).measurePreserving.integral_comp
      (LinearIsometryEquiv.neg ℝ).toHomeomorph.toMeasurableEquiv.measurableEmbedding g
  exact Complex.conj_eq_iff_im.mp (by rw [← integral_conj, ← funext hneg, hint])

/-- Hermitian reality of the 3D volumetric alignment integral on conjugate-symmetric volumes. -/
theorem im_integral_rotateVolume3D_eq_zero (R : SO3) {fF fG : E3 → ℂ}
    (hfF : ∀ k, fF (-k) = star (fF k)) (hfG : ∀ k, fG (-k) = star (fG k)) :
    (∫ k : E3, star (rotateVolume3D R fF k) * fG k).im = 0 :=
  im_integral_eq_zero_of_neg fun k ↦ by simp [rotateVolume3D_apply, map_neg, hfF, hfG]

/-- Hermitian reality of the 2D image-template alignment inner product when `fF` and `fA` are
conjugate-symmetric and `ctf` is even. -/
theorem im_imgTemplateInner_raw_eq_zero (τ : EulerAngles) (δ : E2)
    {fA : E2 → ℂ} {ctf : E2 → ℝ} {fF : E3 → ℂ} (hfA : ∀ k, fA (-k) = star (fA k))
    (hctf : ∀ k, ctf (-k) = ctf k) (hfF : ∀ k, fF (-k) = star (fF k)) :
    (spatialInner2D (ctfTemplate τ.toSO3 ctf fF)
      (fun k ↦ fourierTranslationKernel δ k * fA k)).im = 0 := by
  rw [spatialInner2D_def]; refine im_integral_eq_zero_of_neg fun k ↦ ?_
  rw [ctfTemplate_apply, ctfTemplate_apply, fourierSlice2D_apply, fourierSlice2D_apply,
    rotateVolume3D_apply, rotateVolume3D_apply, fourierTranslationKernel_apply,
    fourierTranslationKernel_apply, map_neg, map_neg, hctf, hfA, hfF, inner_neg_right]
  simp [← Complex.exp_conj]

private theorem norm_toLp_two_eq_sqrt {𝕜 : Type*} [RCLike 𝕜] {f : E3 → 𝕜}
    (hf : MemLp f 2 (volume : Measure E3)) : ‖hf.toLp f‖ = Real.sqrt (∫ x : E3, ‖f x‖ ^ 2) := by
  have hsq : ‖hf.toLp f‖ ^ 2 = ∫ x : E3, ‖f x‖ ^ 2 := by
    rw [(inner_self_eq_norm_sq (𝕜 := 𝕜) (hf.toLp f)).symm, L2.inner_def,
      ← integral_re (L2.integrable_inner _ _)]; refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp] with x hx; rw [hx, inner_self_eq_norm_sq (𝕜 := 𝕜)]
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- Rotational invariance of `volL2Norm` under `rotateVolume3D R`. -/
theorem volL2Norm_rotateVolume3D (R : SO3) (fF : E3 → ℂ) :
    volL2Norm (rotateVolume3D R fF) = volL2Norm fF := by
  let U := toLinearIsometryEquiv R⁻¹
  rw [volL2Norm_def, volL2Norm_def]; congr 1; simp only [rotateVolume3D_apply]
  exact U.measurePreserving.integral_comp U.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    fun k : E3 ↦ ‖fF k‖ ^ 2

private theorem abs_volInner_le_mul_volL2Norm (R : SO3) {fF fG : E3 → ℂ}
    (hfF : MemLp fF 2 volume) (hfG : MemLp fG 2 volume) :
    |volInner R fF fG| ≤ volL2Norm fF * volL2Norm fG := by
  let U := toLinearIsometryEquiv R⁻¹
  have hfFr : MemLp (rotateVolume3D R fF) 2 volume := by
    rw [rotateVolume3D_def]; exact hfF.comp_measurePreserving U.measurePreserving
  have hinner : volInner R fF fG = (⟪hfFr.toLp (rotateVolume3D R fF), hfG.toLp fG⟫_ℂ).re := by
    rw [volInner_def, L2.inner_def]; congr 1; refine integral_congr_ae ?_
    filter_upwards [hfFr.coeFn_toLp, hfG.coeFn_toLp] with k hk₁ hk₂
    rw [hk₁, hk₂, RCLike.inner_apply, Complex.star_def, mul_comm]
  have hneq : ‖hfFr.toLp (rotateVolume3D R fF)‖ = volL2Norm fF := by
    rw [norm_toLp_two_eq_sqrt hfFr, ← volL2Norm_def, volL2Norm_rotateVolume3D]
  rw [hinner, ← hneq, volL2Norm_def (fF := fG), ← norm_toLp_two_eq_sqrt hfG]
  exact le_trans (Complex.abs_re_le_norm _) (norm_inner_le_norm _ _)

/-- Cauchy–Schwarz bound `|volCorr R fF fG| ≤ 1` on nonzero `L²(ℝ³)` Fourier volumes. -/
theorem abs_volCorr_le_one (R : SO3) {fF fG : E3 → ℂ} (hfF : MemLp fF 2 volume)
    (hfG : MemLp fG 2 volume) (hfF0 : volL2Norm fF ≠ 0) (hfG0 : volL2Norm fG ≠ 0) :
    |volCorr R fF fG| ≤ 1 := by
  have hpF := lt_of_le_of_ne (by rw [volL2Norm_def]; exact Real.sqrt_nonneg _) hfF0.symm
  have hpG := lt_of_le_of_ne (by rw [volL2Norm_def]; exact Real.sqrt_nonneg _) hfG0.symm
  rw [volCorr_def, abs_div, abs_of_pos (mul_pos hpF hpG), div_le_one (mul_pos hpF hpG)]
  exact abs_volInner_le_mul_volL2Norm R hfF hfG

private theorem continuous_so3_inv_act :
    Continuous (fun p : SO3 × E3 ↦ toLinearIsometryEquiv p.1⁻¹ p.2) :=
  ((PiLp.continuous_toLp 2 fun _ : Fin 3 ↦ ℝ).comp <|
    (continuous_subtype_val.comp (continuous_inv.comp continuous_fst)).matrix_mulVec
      ((PiLp.continuous_ofLp 2 fun _ : Fin 3 ↦ ℝ).comp continuous_snd)).congr fun p ↦
    (toLinearIsometryEquiv_apply p.1⁻¹ p.2).symm

private theorem continuous_integral_of_dom {X α E : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : X → α → E} {bound : α → ℝ} (hb : Integrable bound μ)
    (hm : ∀ x, AEStronglyMeasurable (F x) μ) (hle : ∀ x a, ‖F x a‖ ≤ bound a)
    (hc : ∀ a, Continuous fun x ↦ F x a) : Continuous fun x ↦ ∫ a, F x a ∂μ :=
  continuous_iff_continuousAt.mpr fun _ ↦ tendsto_integral_filter_of_dominated_convergence bound
    (Eventually.of_forall hm) (Eventually.of_forall fun x ↦ Eventually.of_forall (hle x)) hb
    (Eventually.of_forall fun a ↦ (hc a).continuousAt)

/-- Continuity of `R ↦ volInner R fF fG` on `SO(3)` for arbitrary `L²(ℝ³)` Fourier volumes. -/
theorem continuous_volInner {fF fG : E3 → ℂ} (hfF : MemLp fF 2 volume)
    (hfG : MemLp fG 2 volume) : Continuous (fun R : SO3 ↦ volInner R fF fG) := by
  have hcomp_case : ∀ {φ : E3 → ℂ}, Continuous φ → HasCompactSupport φ →
      Continuous (fun R : SO3 ↦ volInner R φ fG) := fun {φ} hφc hφs ↦ by
    rcases isBounded_iff_subset_closedBall (0 : E3) |>.mp hφs.isCompact.isBounded with ⟨M, hM⟩
    obtain ⟨C, hC⟩ := hφc.bounded_above_of_compact_support hφs
    have hbnd : Integrable (fun k ↦ (closedBall (0 : E3) M).indicator (fun _ ↦ C) k * ‖fG k‖)
        volume := (memLp_indicator_const (μ := (volume : Measure E3)) 2
          measurableSet_closedBall.nullMeasurableSet C
          (Or.inr (isCompact_closedBall (x := (0 : E3)) (r := M)).measure_lt_top.ne)
          ).integrable_mul hfG.norm
    simp_rw [volInner_def]; refine Complex.continuous_re.comp (continuous_integral_of_dom hbnd
      (fun R ↦ ?_) (fun R k ↦ ?_) fun k ↦ ?_)
    · rw [rotateVolume3D_def]
      exact (hφc.comp (toLinearIsometryEquiv R⁻¹).continuous).star.aestronglyMeasurable.mul
        hfG.aestronglyMeasurable
    · by_cases hk : k ∈ closedBall (0 : E3) M
      · rw [indicator_of_mem hk, norm_mul, norm_star, rotateVolume3D_apply]
        exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)
      · have hk' : toLinearIsometryEquiv R⁻¹ k ∉ tsupport φ :=
          fun hm ↦ hk (by simpa [mem_closedBall_zero_iff] using hM hm)
        rw [indicator_of_notMem hk, zero_mul, rotateVolume3D_apply,
          image_eq_zero_of_notMem_tsupport hk', star_zero, zero_mul, norm_zero]
    · simp only [rotateVolume3D_apply]; exact ((hφc.comp (continuous_so3_inv_act.comp
        (continuous_id.prodMk continuous_const))).star).mul continuous_const
  rw [continuous_iff_continuousAt]; intro R₀; rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  by_cases hG0 : volL2Norm fG = 0
  · refine Eventually.of_forall fun R ↦ ?_
    have h1 := abs_volInner_le_mul_volL2Norm R hfF hfG
    have h2 := abs_volInner_le_mul_volL2Norm R₀ hfF hfG
    rw [hG0, mul_zero] at h1 h2
    have hR : volInner R fF fG = 0 := abs_nonpos_iff.mp h1
    have hR₀ : volInner R₀ fF fG = 0 := abs_nonpos_iff.mp h2
    simp [hR, hR₀, hε]
  · have hpG := lt_of_le_of_ne (by rw [volL2Norm_def]; exact Real.sqrt_nonneg _) (Ne.symm hG0)
    obtain ⟨φ, hφs, hφe, hφc, hφm⟩ := (show MemLp fF (ENNReal.ofReal 2) volume by simpa using hfF
      ).exists_hasCompactSupport_integral_rpow_sub_le (by positivity)
      (by positivity : 0 < (ε / (3 * volL2Norm fG)) ^ 2)
    have hφm2 : MemLp φ 2 volume := by simpa using hφm
    have hnd : volL2Norm (fF - φ) ≤ ε / (3 * volL2Norm fG) := by
      rw [volL2Norm_def, ← Real.sqrt_sq (by positivity : 0 ≤ ε / (3 * volL2Norm fG))]
      exact Real.sqrt_le_sqrt (by simpa [Real.rpow_two] using hφe)
    have hlin : ∀ S : SO3, |volInner S fF fG - volInner S φ fG| ≤ ε / 3 := fun S ↦ by
      let U := toLinearIsometryEquiv S⁻¹
      have hSF : Integrable (fun k ↦ star (rotateVolume3D S fF k) * fG k) volume := by
        rw [rotateVolume3D_def]; exact ((hfF.comp_measurePreserving U.measurePreserving).star
          ).integrable_mul hfG
      have hSφ : Integrable (fun k ↦ star (rotateVolume3D S φ k) * fG k) volume := by
        rw [rotateVolume3D_def]; exact ((hφm2.comp_measurePreserving U.measurePreserving).star
          ).integrable_mul hfG
      rw [show volInner S fF fG - volInner S φ fG = volInner S (fF - φ) fG by
        rw [volInner_def, volInner_def, volInner_def, ← Complex.sub_re, ← integral_sub hSF hSφ]
        congr 2 with k; simp [rotateVolume3D_apply, sub_mul]]
      exact le_trans (abs_volInner_le_mul_volL2Norm S (hfF.sub hφm2) hfG)
        (le_trans (mul_le_mul_of_nonneg_right hnd hpG.le) (le_of_eq (by field_simp [hpG.ne'])))
    filter_upwards [Metric.tendsto_nhds.mp ((hcomp_case hφc hφs).continuousAt (x := R₀))
      (ε / 3) (by positivity)] with R hR; rw [Real.dist_eq] at hR ⊢
    linarith [abs_sub_le (volInner R fF fG) (volInner R φ fG) (volInner R₀ fF fG),
      abs_sub_le (volInner R φ fG) (volInner R₀ φ fG) (volInner R₀ fF fG),
      abs_sub_comm (volInner R₀ fF fG) (volInner R₀ φ fG), hlin R, hlin R₀]

/-- Attainability of `volMaxCorr fF fG` at an actual rotation `R ∈ SO(3)`. -/
theorem exists_volCorr_eq_volMaxCorr {fF fG : E3 → ℂ} (hfF : MemLp fF 2 volume)
    (hfG : MemLp fG 2 volume) : ∃ R : SO3, volCorr R fF fG = volMaxCorr fF fG := by
  have hc : Continuous fun R : SO3 ↦ volCorr R fF fG := by
    simp_rw [volCorr_def]; exact (continuous_volInner hfF hfG).div_const _
  obtain ⟨R₀, _, hmax⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hc.continuousOn
  refine ⟨R₀, ?_⟩; rw [volMaxCorr_def]
  exact le_antisymm
    (le_csSup ⟨volCorr R₀ fF fG, by rintro _ ⟨R, rfl⟩; exact hmax (mem_univ R)⟩ ⟨R₀, rfl⟩)
    (csSup_le ⟨_, ⟨R₀, rfl⟩⟩ (by rintro _ ⟨R, rfl⟩; exact hmax (mem_univ R)))

/-- Left `SO(3)` rotation invariance of `volMaxCorr`. -/
theorem volMaxCorr_rotateVolume3D_left (R₀ : SO3) (fF fG : E3 → ℂ) :
    volMaxCorr (rotateVolume3D R₀ fF) fG = volMaxCorr fF fG := by
  rw [volMaxCorr_def, volMaxCorr_def]; congr 1; ext y; simp only [mem_range]
  have hc : ∀ R : SO3, volCorr R (rotateVolume3D R₀ fF) fG = volCorr (R * R₀) fF fG := fun R ↦ by
    rw [volCorr_def, volCorr_def, volL2Norm_rotateVolume3D, volInner_def, volInner_def]
    congr 3 with k; simp [rotateVolume3D_apply, mul_inv_rev, map_mul]
  exact ⟨fun ⟨R, h⟩ ↦ ⟨R * R₀, (hc R).symm.trans h⟩,
    fun ⟨R, h⟩ ↦ ⟨R * R₀⁻¹, by rw [hc, inv_mul_cancel_right]; exact h⟩⟩

/-- Self-alignment `volMaxCorr fF fF = 1` for nonzero `L²(ℝ³)` Fourier volumes. -/
theorem volMaxCorr_self {fF : E3 → ℂ} (hfF : MemLp fF 2 volume) (hpos : 0 < volL2Norm fF) :
    volMaxCorr fF fF = 1 := by
  have h1 : volCorr 1 fF fF = 1 := by
    rw [volCorr_def, volInner_def,
      show rotateVolume3D 1 fF = fF by ext k; simp [rotateVolume3D_apply]]
    have hre : (∫ k : E3, star (fF k) * fF k).re = volL2Norm fF ^ 2 := by
      rw [show (fun k : E3 ↦ star (fF k) * fF k) = fun k ↦ (RCLike.ofReal (‖fF k‖ ^ 2) : ℂ) by
        ext k; rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          RCLike.ofReal_eq_complex_ofReal], integral_ofReal, RCLike.ofReal_eq_complex_ofReal,
        Complex.ofReal_re, volL2Norm_def, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
    rw [hre, sq, div_self (mul_pos hpos hpos).ne']
  rw [volMaxCorr_def]
  have hbdd : BddAbove (range fun R : SO3 ↦ volCorr R fF fF) :=
    ⟨1, by rintro _ ⟨R, rfl⟩; exact le_of_abs_le (abs_volCorr_le_one R hfF hfF hpos.ne' hpos.ne')⟩
  exact le_antisymm (csSup_le ⟨_, ⟨1, rfl⟩⟩ fun _ ⟨R, hr⟩ ↦
      hr ▸ le_of_abs_le (abs_volCorr_le_one R hfF hfF hpos.ne' hpos.ne'))
    (h1 ▸ le_csSup hbdd ⟨1, rfl⟩)

/-- `SO(3)` rotational invariance of `sphericalMask3D rad`. -/
theorem sphericalMask3D_toLinearIsometryEquiv (rad : ℝ) (R : SO3) (x : E3) :
    sphericalMask3D rad (toLinearIsometryEquiv R x) = sphericalMask3D rad x := by
  have hmem : toLinearIsometryEquiv R x ∈ closedBall (0 : E3) rad ↔
      x ∈ closedBall (0 : E3) rad := by
    rw [mem_closedBall_zero_iff, mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map]
  rw [sphericalMask3D_def]; by_cases hx : x ∈ closedBall (0 : E3) rad
  · rw [indicator_of_mem hx, indicator_of_mem (hmem.mpr hx)]
  · rw [indicator_of_notMem hx, indicator_of_notMem (hmem.not.mpr hx)]

/-- Norm preservation `‖(ℛ(R) ∘ F) · G_rad‖_{L²} = ‖F · G_rad‖_{L²}` for masked real volumes. -/
theorem maskedL2Norm_rotateVolume3D (rad : ℝ) (R : SO3) (F : E3 → ℝ) :
    Real.sqrt (∫ x : E3, (F (toLinearIsometryEquiv R⁻¹ x) * sphericalMask3D rad x) ^ 2) =
      Real.sqrt (∫ x : E3, (F x * sphericalMask3D rad x) ^ 2) := by
  let U := toLinearIsometryEquiv R⁻¹
  congr 1; rw [show (fun x : E3 ↦ (F (U x) * sphericalMask3D rad x) ^ 2) =
    fun x ↦ (F (U x) * sphericalMask3D rad (U x)) ^ 2 by
      ext x; rw [sphericalMask3D_toLinearIsometryEquiv]]
  exact U.measurePreserving.integral_comp U.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    fun y : E3 ↦ (F y * sphericalMask3D rad y) ^ 2

/-- Cauchy–Schwarz bound `|maskedVolCorr rad R F Ftrue| ≤ 1` for masked real-space volumes. -/
theorem abs_maskedVolCorr_le_one (rad : ℝ) (R : SO3) {F Ftrue : E3 → ℝ}
    (hF : MemLp (fun x ↦ F x * sphericalMask3D rad x) 2 volume) (hFtrue : MemLp Ftrue 2 volume)
    (hF0 : Real.sqrt (∫ x, (F x * sphericalMask3D rad x) ^ 2) ≠ 0)
    (hFtrue0 : Real.sqrt (∫ x, Ftrue x ^ 2) ≠ 0) : |maskedVolCorr rad R F Ftrue| ≤ 1 := by
  let U := toLinearIsometryEquiv R⁻¹
  let g : E3 → ℝ := fun x ↦ F (U x) * sphericalMask3D rad x
  have hg : MemLp g 2 volume := by
    rw [show g = fun x ↦ (fun y ↦ F y * sphericalMask3D rad y) (U x) by
      ext x; dsimp [g]; rw [← sphericalMask3D_toLinearIsometryEquiv rad R⁻¹ x]]
    exact hF.comp_measurePreserving U.measurePreserving
  have hin : maskedVolInner rad R F Ftrue = ⟪hg.toLp g, hFtrue.toLp Ftrue⟫_ℝ := by
    rw [maskedVolInner_def, L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hg.coeFn_toLp, hFtrue.coeFn_toLp] with x hx₁ hx₂
    rw [hx₁, hx₂, real_inner_eq_re_inner, RCLike.inner_apply]
    simp only [g, U, starRingEnd_apply, star_trivial, RCLike.re_to_real]; ring
  have hp1 := lt_of_le_of_ne (Real.sqrt_nonneg _) hF0.symm
  have hp2 := lt_of_le_of_ne (Real.sqrt_nonneg _) hFtrue0.symm
  have hnorm_g : ‖hg.toLp g‖ = Real.sqrt (∫ x, (F x * sphericalMask3D rad x) ^ 2) := by
    rw [norm_toLp_two_eq_sqrt hg]; simp only [Real.norm_eq_abs, sq_abs, g]
    exact maskedL2Norm_rotateVolume3D rad R F
  have hnorm_t : ‖hFtrue.toLp Ftrue‖ = Real.sqrt (∫ x, Ftrue x ^ 2) := by
    rw [norm_toLp_two_eq_sqrt hFtrue]; simp only [Real.norm_eq_abs, sq_abs]
  rw [maskedVolCorr_def, abs_div, abs_of_pos (mul_pos hp1 hp2), div_le_one (mul_pos hp1 hp2),
    hin, ← hnorm_g, ← hnorm_t]; exact abs_real_inner_le_norm _ _

/-- Masked self-alignment `maskedVolMaxCorr rad F F = 1` when `F` is supported in the mask. -/
theorem maskedVolMaxCorr_self (rad : ℝ) {F : E3 → ℝ} (hF : MemLp F 2 volume)
    (hmask : ∀ x, F x * sphericalMask3D rad x = F x)
    (hpos : 0 < Real.sqrt (∫ x : E3, F x ^ 2)) : maskedVolMaxCorr rad F F = 1 := by
  have hFm : MemLp (fun x ↦ F x * sphericalMask3D rad x) 2 volume := by
    simpa [funext hmask] using hF
  have h1 : maskedVolCorr rad 1 F F = 1 := by
    rw [maskedVolCorr_def, maskedVolInner_def]
    simp only [inv_one, map_one, LinearIsometryEquiv.coe_one, id_eq, hmask, ← sq]
    rw [Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
    refine div_self (ne_of_gt (by
      by_contra hle; rw [le_antisymm (not_lt.mp hle)
        (integral_nonneg fun x : E3 ↦ sq_nonneg (F x)), Real.sqrt_zero] at hpos
      exact lt_irrefl 0 hpos))
  rw [maskedVolMaxCorr_def]
  have hpos_m : Real.sqrt (∫ x, (F x * sphericalMask3D rad x) ^ 2) ≠ 0 := by
    simpa [hmask] using hpos.ne'
  have hbdd : BddAbove (range fun R : SO3 ↦ maskedVolCorr rad R F F) := ⟨1, by
    rintro _ ⟨R, rfl⟩; exact le_of_abs_le (abs_maskedVolCorr_le_one rad R hFm hF hpos_m hpos.ne')⟩
  exact le_antisymm (csSup_le ⟨_, ⟨1, rfl⟩⟩ fun _ ⟨R, hr⟩ ↦
      hr ▸ le_of_abs_le (abs_maskedVolCorr_le_one rad R hFm hF hpos_m hpos.ne'))
    (h1 ▸ le_csSup hbdd ⟨1, rfl⟩)

/-- For an isotropic CTF, `imgL2Norm (ctfTemplate ...)` is independent of azimuthal angle `α`. -/
theorem imgL2Norm_ctfTemplate_eq_of_isotropic_ctf (α β γ : ℝ) {ctf : E2 → ℝ}
    (hctf : ∀ φ k, ctf (toLinearIsometryEquiv (so2Rotation φ) k) = ctf k) (fF : E3 → ℂ) :
    imgL2Norm (ctfTemplate (EulerAngles.toSO3 ⟨α, β, γ⟩) ctf fF) =
      imgL2Norm (ctfTemplate (EulerAngles.toSO3 ⟨0, β, γ⟩) ctf fF) := by
  let U₂ := toLinearIsometryEquiv (so2Rotation (-α))
  rw [imgL2Norm_def, imgL2Norm_def]; congr 1
  rw [show (fun k : E2 ↦ ‖ctfTemplate (EulerAngles.toSO3 ⟨α, β, γ⟩) ctf fF k‖ ^ 2) =
    fun k ↦ ‖ctfTemplate (EulerAngles.toSO3 ⟨0, β, γ⟩) ctf fF (U₂ k)‖ ^ 2 by
      ext k; rw [ctfTemplate_apply, ctfTemplate_apply, fourierSlice2D_apply, fourierSlice2D_apply,
        rotateVolume3D_apply, rotateVolume3D_apply, EulerAngles.toSO3_def, EulerAngles.toSO3_def,
        eulerZYZ_def, eulerZYZ_def, rotZ_zero, one_mul, mul_assoc, mul_inv_rev, rotZ_inv, map_mul,
        LinearIsometryEquiv.coe_mul, Function.comp_apply,
        toLinearIsometryEquiv_rotZ_equatorialEmbed (-α) k]; simp only [U₂, hctf (-α) k]]
  exact U₂.measurePreserving.integral_comp U₂.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    fun y : E2 ↦ ‖ctfTemplate (EulerAngles.toSO3 ⟨0, β, γ⟩) ctf fF y‖ ^ 2

/-- Attainability of `viewingDirCorr` on `Icc 0 (2 * π) ×ˢ freqDisk2D δmax`. -/
theorem exists_imgTemplateCorr_eq_viewingDirCorr {δmax : ℝ} (hδ : 0 ≤ δmax) (α β : ℝ)
    {fA : E2 → ℂ} {ctf : E2 → ℝ} {fF : E3 → ℂ} (hfA : Integrable fA volume)
    (hctf : Continuous ctf) (hfF : Continuous fF) (hfF_supp : HasCompactSupport fF)
    (hS0 : ∀ γ ∈ Icc 0 (2 * π),
      imgL2Norm (ctfTemplate (EulerAngles.toSO3 ⟨α, β, γ⟩) ctf fF) ≠ 0) :
    ∃ γ ∈ Icc 0 (2 * π), ∃ δ ∈ freqDisk2D δmax,
      imgTemplateCorr ⟨α, β, γ⟩ δ fA ctf fF = viewingDirCorr δmax α β fA ctf fF := by
  rcases isBounded_iff_subset_closedBall (0 : E3) |>.mp hfF_supp.isCompact.isBounded with
    ⟨K₀, hK₀⟩
  let r₀ := max K₀ 0
  obtain ⟨CF, hCF⟩ := hfF.bounded_above_of_compact_support hfF_supp
  obtain ⟨CC, hCC⟩ := (isCompact_closedBall (x := (0 : E2)) (r := r₀)
    ).exists_bound_of_continuousOn hctf.continuousOn
  have hCC0 : 0 ≤ CC := le_trans (norm_nonneg (ctf 0))
    (hCC 0 (by rw [mem_closedBall_zero_iff, norm_zero]; exact le_max_right K₀ 0))
  have hB0 : 0 ≤ CC * CF := mul_nonneg hCC0 (le_trans (norm_nonneg (fF 0)) (hCF 0))
  have hsb : ∀ (R : SO3) (k : E2), ‖ctfTemplate R ctf fF k‖ ≤
      (closedBall (0 : E2) r₀).indicator (fun _ ↦ CC * CF) k := fun R k ↦ by
    by_cases hk : k ∈ closedBall (0 : E2) r₀
    · rw [indicator_of_mem hk, ctfTemplate_apply, fourierSlice2D_apply, rotateVolume3D_apply,
        norm_mul, Complex.norm_real]; exact mul_le_mul (hCC k hk) (hCF _) (norm_nonneg _) hCC0
    · have hout : toLinearIsometryEquiv R⁻¹ (equatorialEmbed k) ∉ tsupport fF := fun hm ↦ hk <| by
        have hb := mem_closedBall_zero_iff.mp (hK₀ hm)
        rw [LinearIsometryEquiv.norm_map, LinearIsometry.norm_map] at hb
        exact mem_closedBall_zero_iff.mpr (le_trans hb (le_max_left K₀ 0))
      rw [indicator_of_notMem hk, ctfTemplate_apply, fourierSlice2D_apply, rotateVolume3D_apply,
        image_eq_zero_of_notMem_tsupport hout, mul_zero, norm_zero]
  have hsj : Continuous fun p : ℝ × E2 ↦
      ctfTemplate (EulerAngles.toSO3 ⟨α, β, p.1⟩) ctf fF p.2 := by
    simp_rw [ctfTemplate_apply, fourierSlice2D_apply, rotateVolume3D_apply, EulerAngles.toSO3_def]
    exact (Complex.continuous_ofReal.comp (hctf.comp continuous_snd)).mul <|
      hfF.comp <| continuous_so3_inv_act.comp <| ((continuous_eulerZYZ.comp
        (continuous_const.prodMk (continuous_const.prodMk continuous_fst))).prodMk
        (continuous_equatorialEmbed.comp continuous_snd))
  have hnum : Continuous fun p : ℝ × E2 ↦ imgTemplateInner ⟨α, β, p.1⟩ p.2 fA ctf fF := by
    simp_rw [imgTemplateInner_def, spatialInner2D_def]
    refine Complex.continuous_re.comp (continuous_integral_of_dom (hfA.norm.const_mul (CC * CF))
      (fun p ↦ ?_) (fun p k ↦ ?_) fun k ↦ ?_)
    · have hker : Continuous (fourierTranslationKernel p.2) := by
        rw [fourierTranslationKernel_def]
        have hin : Continuous fun k : E2 ↦ ⟪p.2, k⟫_ℝ := continuous_const.inner continuous_id
        fun_prop
      exact (hsj.comp (continuous_const.prodMk continuous_id)).star.aestronglyMeasurable.mul
        (hker.aestronglyMeasurable.mul hfA.aestronglyMeasurable)
    · rw [norm_mul, norm_star, norm_mul, fourierTranslationKernel_apply,
        show -Complex.I * (⟪p.2, k⟫_ℝ : ℂ) = (((-⟪p.2, k⟫_ℝ : ℝ) : ℂ) * Complex.I) by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]
      exact mul_le_mul_of_nonneg_right (le_trans (hsb _ k)
        (by by_cases hk : k ∈ closedBall 0 r₀ <;> simp [hk, hB0])) (norm_nonneg _)
    · have hk2 : Continuous fun p : ℝ × E2 ↦ fourierTranslationKernel p.2 k := by
        simp_rw [fourierTranslationKernel_apply]
        have hin : Continuous fun p : ℝ × E2 ↦ ⟪p.2, k⟫_ℝ := continuous_snd.inner continuous_const
        fun_prop
      exact ((hsj.comp (continuous_fst.prodMk continuous_const)).star).mul
        (hk2.mul continuous_const)
  have hden : Continuous fun γ : ℝ ↦
      imgL2Norm (ctfTemplate (EulerAngles.toSO3 ⟨α, β, γ⟩) ctf fF) := by
    simp_rw [imgL2Norm_def]
    refine Real.continuous_sqrt.comp (continuous_integral_of_dom
      (bound := (closedBall (0 : E2) r₀).indicator fun _ ↦ (CC * CF) ^ 2)
      ((integrable_indicator_iff measurableSet_closedBall).mpr
        (integrableOn_const (isCompact_closedBall (x := (0 : E2)) (r := r₀)).measure_lt_top.ne))
      (fun γ ↦ ((hsj.comp (continuous_const.prodMk continuous_id)).norm.pow 2
        ).aestronglyMeasurable)
      (fun γ k ↦ ?_) fun k ↦ ((hsj.comp (continuous_id.prodMk continuous_const)).norm.pow 2))
    have hb := hsb (EulerAngles.toSO3 ⟨α, β, γ⟩) k
    by_cases hk : k ∈ closedBall (0 : E2) r₀
    · rw [indicator_of_mem hk] at hb ⊢
      simpa [Real.norm_of_nonneg (sq_nonneg _)] using pow_le_pow_left₀ (norm_nonneg _) hb 2
    · rw [indicator_of_notMem hk] at hb ⊢
      rw [Real.norm_of_nonneg (sq_nonneg _), le_antisymm hb (norm_nonneg _), zero_pow two_ne_zero]
  let S : Set (ℝ × E2) := Icc 0 (2 * π) ×ˢ freqDisk2D δmax
  have hSc : IsCompact S :=
    isCompact_Icc.prod (by rw [freqDisk2D_def]; exact isCompact_closedBall 0 _)
  have hSne : S.Nonempty := ⟨(0, 0), ⟨⟨le_refl 0, by positivity⟩,
    mem_freqDisk2D_iff δmax 0 |>.mpr (by simpa using hδ)⟩⟩
  have hcc : ContinuousOn (fun p : ℝ × E2 ↦ imgTemplateCorr ⟨α, β, p.1⟩ p.2 fA ctf fF) S := by
    by_cases hA0 : imgL2Norm fA = 0
    · exact continuousOn_const.congr fun p _ ↦ by
        rw [imgTemplateCorr_def, hA0, mul_zero, div_zero]
    · refine (hnum.continuousOn.div (((hden.comp continuous_fst).mul continuous_const
        ).continuousOn) fun p hp ↦ mul_ne_zero (hS0 p.1 (Set.mem_prod.mp hp).1) hA0).congr
        fun p _ ↦ imgTemplateCorr_def _ _ _ _ _
  obtain ⟨⟨γ₀, δ₀⟩, hp₀, hmax⟩ := hSc.exists_isMaxOn hSne hcc
  refine ⟨γ₀, hp₀.1, δ₀, hp₀.2, ?_⟩; rw [viewingDirCorr_def]
  exact le_antisymm (le_csSup ⟨_, by rintro _ ⟨p, hp, rfl⟩; exact hmax hp⟩ ⟨(γ₀, δ₀), hp₀, rfl⟩)
    (csSup_le ⟨_, ⟨(γ₀, δ₀), hp₀, rfl⟩⟩ (by rintro _ ⟨p, hp, rfl⟩; exact hmax hp))

/-- Non-expansive sup-norm stability of `imageQuality Z j`. -/
theorem abs_imageQuality_sub_le {NS NA : ℕ} [NeZero NS]
    (Z₁ Z₂ : Matrix (Fin NS) (Fin NA) ℝ) (j : Fin NA) :
    |imageQuality Z₁ j - imageQuality Z₂ j| ≤
      Finset.univ.sup' Finset.univ_nonempty (fun t : Fin NS ↦ |Z₁ t j - Z₂ t j|) := by
  rw [imageQuality_def, imageQuality_def, abs_sub_le_iff]
  refine ⟨sub_le_iff_le_add.mpr (Finset.sup'_le Finset.univ_nonempty _ fun t _ ↦ by
      linarith [le_abs_self (Z₁ t j - Z₂ t j),
        Finset.le_sup' (fun s : Fin NS ↦ |Z₁ s j - Z₂ s j|) (Finset.mem_univ t),
        Finset.le_sup' (fun s : Fin NS ↦ Z₂ s j) (Finset.mem_univ t)]),
    sub_le_iff_le_add.mpr (Finset.sup'_le Finset.univ_nonempty _ fun t _ ↦ by
      linarith [neg_le_abs (Z₁ t j - Z₂ t j),
        Finset.le_sup' (fun s : Fin NS ↦ |Z₁ s j - Z₂ s j|) (Finset.mem_univ t),
        Finset.le_sup' (fun s : Fin NS ↦ Z₁ s j) (Finset.mem_univ t)])⟩

/-! ### Section 4: Ranks, Maximum-Likelihood vs Maximum-Entropy Alignment, and EMPM Updates -/

private def rankLt {L : ℕ} (a : Fin L → ℝ) (l₁ l₂ : Fin L) : Prop :=
  a l₁ < a l₂ ∨ (a l₁ = a l₂ ∧ l₁ < l₂)
private theorem rankLt_irrefl {L : ℕ} (a : Fin L → ℝ) (l : Fin L) : ¬ rankLt a l l := by
  rintro (h | ⟨_, h⟩) <;> exact lt_irrefl _ h
private theorem rankLt_trans {L : ℕ} (a : Fin L → ℝ) {l₁ l₂ l₃ : Fin L}
    (h₁₂ : rankLt a l₁ l₂) (h₂₃ : rankLt a l₂ l₃) : rankLt a l₁ l₃ := by
  rcases h₁₂ with h1 | ⟨he1, hlt1⟩ <;> rcases h₂₃ with h2 | ⟨he2, hlt2⟩
  · exact Or.inl (lt_trans h1 h2)
  · exact Or.inl (he2 ▸ h1)
  · exact Or.inl (he1.symm ▸ h2)
  · exact Or.inr ⟨he1.trans he2, lt_trans hlt1 hlt2⟩

/-- Range bounds `1 ≤ sortRank a l ≤ L`. -/
theorem sortRank_bounds {L : ℕ} (a : Fin L → ℝ) (l : Fin L) :
    1 ≤ sortRank a l ∧ sortRank a l ≤ L := by
  classical
  rw [sortRank_def]; refine ⟨Nat.le_add_right 1 _, ?_⟩
  have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.filter_subset (fun l' ↦ a l' < a l ∨ (a l' = a l ∧ l' < l)) Finset.univ, fun heq ↦ by
      have hl : l ∈ Finset.univ := Finset.mem_univ l; rw [← heq] at hl
      exact rankLt_irrefl a l (Finset.mem_filter.mp hl).2⟩)
  simp only [Finset.card_univ, Fintype.card_fin] at hlt; omega

private theorem sortRank_lt_of_rankLt {L : ℕ} {a : Fin L → ℝ} {l₁ l₂ : Fin L}
    (h : rankLt a l₁ l₂) : sortRank a l₁ < sortRank a l₂ := by
  classical
  rw [sortRank_def, sortRank_def]
  refine Nat.add_lt_add_left (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)) 1
  · intro l' hl'; rw [Finset.mem_filter] at hl' ⊢; exact ⟨hl'.1, rankLt_trans a hl'.2 h⟩
  · intro heq
    have hl₁ : l₁ ∈ Finset.univ.filter fun l' ↦ a l' < a l₂ ∨ (a l' = a l₂ ∧ l' < l₂) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ l₁, h⟩
    rw [← heq] at hl₁; exact rankLt_irrefl a l₁ (Finset.mem_filter.mp hl₁).2

/-- Injectivity of `sortRank a` on `Fin L` for arbitrary `a : Fin L → ℝ`. -/
theorem sortRank_injective {L : ℕ} (a : Fin L → ℝ) : Function.Injective (sortRank a) := by
  intro l₁ l₂ heq; by_contra hne; rcases lt_trichotomy (a l₁) (a l₂) with h | ha | h
  · exact (ne_of_lt (sortRank_lt_of_rankLt (Or.inl h))) heq
  · rcases lt_trichotomy l₁ l₂ with hl | rfl | hl
    · exact (ne_of_lt (sortRank_lt_of_rankLt (Or.inr ⟨ha, hl⟩))) heq
    · exact hne rfl
    · exact (ne_of_gt (sortRank_lt_of_rankLt (Or.inr ⟨ha.symm, hl⟩))) heq
  · exact (ne_of_gt (sortRank_lt_of_rankLt (Or.inl h))) heq

/-- Canonical rank bijection `sortRankEquiv a : Fin L ≃ Fin L` mapping `l ↦ sortRank a l - 1`. -/
def sortRankEquiv {L : ℕ} (a : Fin L → ℝ) : Fin L ≃ Fin L :=
  Equiv.ofBijective (fun l ↦ ⟨sortRank a l - 1, by have hb := sortRank_bounds a l; omega⟩)
    (Finite.injective_iff_bijective.mp fun l₁ l₂ h ↦ by
      have hv := congrArg Fin.val h; dsimp at hv
      have hb₁ := (sortRank_bounds a l₁).1; have hb₂ := (sortRank_bounds a l₂).1
      exact sortRank_injective a (by omega))

@[simp, grind =] theorem coe_sortRankEquiv {L : ℕ} (a : Fin L → ℝ) (l : Fin L) :
    (sortRankEquiv a l).val + 1 = sortRank a l := by
  dsimp [sortRankEquiv]; have hb := (sortRank_bounds a l).1; omega

/-- Strict monotonicity of `sortRank`: `a l₁ < a l₂ → sortRank a l₁ < sortRank a l₂`. -/
theorem sortRank_strictMono {L : ℕ} {a : Fin L → ℝ} {l₁ l₂ : Fin L} (h : a l₁ < a l₂) :
    sortRank a l₁ < sortRank a l₂ := sortRank_lt_of_rankLt (Or.inl h)

/-- Positive affine invariance of `sortRank` under `x ↦ c * x + b` with `0 < c`. -/
theorem sortRank_affine_invariant {L : ℕ} (a : Fin L → ℝ) {c : ℝ} (hc : 0 < c) (b : ℝ) :
    sortRank (fun l ↦ c * a l + b) = sortRank a := by
  classical
  ext l; rw [sortRank_def, sortRank_def]; congr 2; ext l'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [show (c * a l' + b < c * a l + b ↔ a l' < a l) from
    ⟨fun h ↦ lt_of_mul_lt_mul_left (by linarith) hc.le,
      fun h ↦ by linarith [mul_lt_mul_of_pos_left h hc]⟩,
    show (c * a l' + b = c * a l + b ↔ a l' = a l) from
      ⟨fun h ↦ mul_left_cancel₀ hc.ne' (by linarith), fun h ↦ by rw [h]⟩]

/-- For injective `a : Fin L → ℝ`, `sortRank a l = L` characterizes the global maximum. -/
theorem sortRank_eq_card_iff {L : ℕ} {a : Fin L → ℝ} (ha : Function.Injective a) (l : Fin L) :
    sortRank a l = L ↔ ∀ l' : Fin L, a l' ≤ a l := by
  classical
  rw [sortRank_def]
  have hL : 1 ≤ L := Nat.succ_le_of_lt (Nat.zero_lt_of_lt l.is_lt)
  let S := Finset.univ.filter fun l' : Fin L ↦ a l' < a l ∨ (a l' = a l ∧ l' < l)
  have hsub : S ⊆ Finset.univ.erase l := fun l' hl' ↦ Finset.mem_erase.mpr
    ⟨fun h ↦ rankLt_irrefl a l (h ▸ (Finset.mem_filter.mp hl').2), Finset.mem_univ l'⟩
  have hce : (Finset.univ.erase l).card = L - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_univ, Fintype.card_fin]
  refine ⟨fun hr l' ↦ ?_, fun hm ↦ ?_⟩
  · by_cases hll : l' = l; · rw [hll]
    change 1 + S.card = L at hr
    have heq := Finset.eq_of_subset_of_card_le hsub
      (by omega : (Finset.univ.erase l).card ≤ S.card)
    have hl' : l' ∈ Finset.univ.erase l := Finset.mem_erase.mpr ⟨hll, Finset.mem_univ l'⟩
    rw [← heq] at hl'; rcases (Finset.mem_filter.mp hl').2 with hlt | ⟨he, _⟩
    · exact hlt.le
    · exact (hll (ha he)).elim
  · have heq : S = Finset.univ.erase l := Finset.Subset.antisymm hsub fun l' hl' ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ l',
        Or.inl (lt_of_le_of_ne (hm l') fun h ↦ (Finset.mem_erase.mp hl').1 (ha h))⟩
    change 1 + S.card = L; rw [heq, hce]; omega

/-- Transpose duality between `imageRank` and `templateRank`. -/
@[simp, grind =] theorem imageRank_eq_templateRank_transpose {NS NA : ℕ}
    (Z : Matrix (Fin NS) (Fin NA) ℝ) (l : Fin NS) (j : Fin NA) :
    imageRank Z l j = templateRank Zᵀ j l := by
  rw [imageRank_def, templateRank_def]; rfl

private def argmaxFinsetSub {N : ℕ} (S : Finset (Fin N)) (hS : S.Nonempty) (v : Fin N → ℝ) :
    {j : Fin N // j ∈ S ∧ ∀ k ∈ S, v k ≤ v j} := by
  classical
  let T := S.filter fun j ↦ v j = S.sup' hS v
  have hT : T.Nonempty := by
    obtain ⟨j₀, hj₀, hv₀⟩ := S.exists_mem_eq_sup' hS v
    exact ⟨j₀, Finset.mem_filter.mpr ⟨hj₀, hv₀.symm⟩⟩
  refine ⟨T.min' hT, (Finset.mem_filter.mp (Finset.min'_mem T hT)).1, fun k hk ↦ ?_⟩
  rw [(Finset.mem_filter.mp (Finset.min'_mem T hT)).2]; exact Finset.le_sup' v hk

private def argmaxFinset {N : ℕ} (S : Finset (Fin N)) (hS : S.Nonempty) (v : Fin N → ℝ) : Fin N :=
  (argmaxFinsetSub S hS v).1
private theorem argmaxFinset_spec {N : ℕ} (S : Finset (Fin N)) (hS : S.Nonempty) (v : Fin N → ℝ) :
    argmaxFinset S hS v ∈ S ∧ ∀ j ∈ S, v j ≤ v (argmaxFinset S hS v) := (argmaxFinsetSub S hS v).2

/-- Greedy maximum-likelihood template assignment `argmax_l Z_{l, j}` for image `j`. -/
def mlBestTemplate {NS NA : ℕ} [NeZero NS] (Z : Matrix (Fin NS) (Fin NA) ℝ) (j : Fin NA) :
    Fin NS := argmaxFinset Finset.univ Finset.univ_nonempty (fun l ↦ Z l j)

/-- `mlBestTemplate Z j` achieves `imageQuality Z j` and dominates all templates `l`. -/
theorem Z_mlBestTemplate_eq_imageQuality {NS NA : ℕ} [NeZero NS]
    (Z : Matrix (Fin NS) (Fin NA) ℝ) (j : Fin NA) :
    Z (mlBestTemplate Z j) j = imageQuality Z j ∧
      ∀ l : Fin NS, Z l j ≤ Z (mlBestTemplate Z j) j := by
  have hs := (argmaxFinset_spec Finset.univ Finset.univ_nonempty (fun t ↦ Z t j)).2
  refine ⟨?_, fun l ↦ hs l (Finset.mem_univ l)⟩; rw [imageQuality_def]
  exact le_antisymm (Finset.le_sup' (fun t : Fin NS ↦ Z t j) (Finset.mem_univ _))
    (Finset.sup'_le Finset.univ_nonempty _ fun l _ ↦ hs l (Finset.mem_univ l))

private def maxEntropyPrefix {NA : ℕ} (targetDirs : Fin NA → ℝ × ℝ)
    (score : (ℝ × ℝ) → Fin NA → ℝ) : (n : ℕ) → n ≤ NA → Fin n ↪ Fin NA
  | 0, _ => ⟨Fin.elim0, fun i ↦ i.elim0⟩
  | n + 1, hn =>
    let prev := maxEntropyPrefix targetDirs score n (Nat.le_of_succ_le hn)
    let used : Finset (Fin NA) := Finset.univ.image prev
    have hne : (Finset.univ \ used).Nonempty := by
      by_contra hempty
      have hc := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp
        (Finset.not_nonempty_iff_eq_empty.mp hempty))
      rw [Finset.card_univ, Fintype.card_fin, Finset.card_image_of_injective _ prev.injective,
        Finset.card_univ, Fintype.card_fin] at hc; omega
    let jNext := argmaxFinset (Finset.univ \ used) hne (score (targetDirs ⟨n, hn⟩))
    have hj_not : jNext ∉ Set.range prev := fun ⟨i, hi⟩ ↦
      (Finset.mem_sdiff.mp (argmaxFinset_spec (Finset.univ \ used) hne _).1).2
        (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩)
    Fin.Embedding.snoc prev hj_not

private theorem maxEntropyPrefix_le_eq {NA : ℕ} (targetDirs : Fin NA → ℝ × ℝ)
    (score : (ℝ × ℝ) → Fin NA → ℝ) {m n : ℕ} (hmn : m ≤ n) (hn : n ≤ NA) (i : Fin m) :
    maxEntropyPrefix targetDirs score n hn ⟨i.val, lt_of_lt_of_le i.is_lt hmn⟩ =
      maxEntropyPrefix targetDirs score m (le_trans hmn hn) i := by
  induction hmn with
  | refl => rfl
  | @step k hmk ih =>
    change maxEntropyPrefix targetDirs score (k + 1) hn
        (⟨i.val, lt_of_lt_of_le i.is_lt hmk⟩ : Fin k).castSucc = _
    rw [maxEntropyPrefix, Fin.Embedding.snoc_castSucc]; exact ih (Nat.le_of_succ_le hn)

/-- Sequential maximum-entropy greedy alignment permutation `Equiv.Perm (Fin NA)`. -/
def maxEntropyAssign {NA : ℕ} (targetDirs : Fin NA → ℝ × ℝ)
    (score : (ℝ × ℝ) → Fin NA → ℝ) : Equiv.Perm (Fin NA) :=
  Equiv.ofBijective (maxEntropyPrefix targetDirs score NA (le_refl NA))
    (Finite.injective_iff_bijective.mp
      (maxEntropyPrefix targetDirs score NA (le_refl NA)).injective)

/-- Viewing direction assigned to image `j` under `maxEntropyAssign targetDirs score`. -/
def maxEntropyAssignedDir {NA : ℕ} (targetDirs : Fin NA → ℝ × ℝ)
    (score : (ℝ × ℝ) → Fin NA → ℝ) (j : Fin NA) : ℝ × ℝ :=
  targetDirs ((maxEntropyAssign targetDirs score).symm j)

@[simp, grind =] theorem maxEntropyAssignedDir_apply {NA : ℕ} (targetDirs : Fin NA → ℝ × ℝ)
    (score : (ℝ × ℝ) → Fin NA → ℝ) (j : Fin NA) : maxEntropyAssignedDir targetDirs score j =
      targetDirs ((maxEntropyAssign targetDirs score).symm j) := by rfl

/-- Stepwise greedy optimality of `maxEntropyAssign` over unassigned images `j` at step `s`. -/
theorem maxEntropyAssign_greedy_le {NA : ℕ} (targetDirs : Fin NA → ℝ × ℝ)
    (score : (ℝ × ℝ) → Fin NA → ℝ) (s j : Fin NA)
    (hunassigned : ∀ t : Fin NA, t < s → maxEntropyAssign targetDirs score t ≠ j) :
    score (targetDirs s) j ≤ score (targetDirs s) (maxEntropyAssign targetDirs score s) := by
  have hs : maxEntropyAssign targetDirs score s =
      maxEntropyPrefix targetDirs score (s.val + 1) s.is_lt (Fin.last s.val) :=
    maxEntropyPrefix_le_eq targetDirs score s.is_lt (le_refl NA) (Fin.last s.val)
  rw [hs]; dsimp only [maxEntropyPrefix]; rw [Fin.Embedding.snoc_last]
  refine (argmaxFinset_spec _ _ (score (targetDirs s))).2 j
    (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, fun hj_in ↦ ?_⟩)
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hj_in
  have hi' : maxEntropyAssign targetDirs score ⟨i.val, lt_trans i.is_lt s.is_lt⟩ =
      maxEntropyPrefix targetDirs score s.val (le_of_lt s.is_lt) i :=
    maxEntropyPrefix_le_eq targetDirs score (le_of_lt s.is_lt) (le_refl NA) i
  exact hunassigned ⟨i.val, lt_trans i.is_lt s.is_lt⟩ i.is_lt (hi'.trans hi)

/-- Exact viewing-direction multiset conservation of `maxEntropyAssignedDir` for any `score`. -/
theorem maxEntropyAssignedDir_multiset_eq {NA : ℕ} (targetDirs : Fin NA → ℝ × ℝ)
    (score : (ℝ × ℝ) → Fin NA → ℝ) :
    Multiset.map (maxEntropyAssignedDir targetDirs score) Finset.univ.val =
      Multiset.map targetDirs Finset.univ.val := by
  let e := (maxEntropyAssign targetDirs score).symm
  have hu : Finset.univ.val = Multiset.map e Finset.univ.val := by
    have h := congrArg Finset.val (Finset.map_univ_equiv e).symm; rwa [Finset.map_val] at h
  conv_rhs => rw [hu, Multiset.map_map]
  rfl

/-- Spurious clustering of `mlBestTemplate` versus uniform coverage of `maxEntropyAssign` for
`2 ≤ NA`: a non-degenerate correlation matrix collapses ML onto one viewing direction, while
`maxEntropyAssignedDir` remains injective and preserves `Set.range dirs`. -/
theorem mlBestTemplate_spurious_clustering {NA : ℕ} [NeZero NA] (hNA : 2 ≤ NA)
    (dirs : Fin NA → ℝ × ℝ) (hdirs : Function.Injective dirs) :
    ∃ Z : Matrix (Fin NA) (Fin NA) ℝ,
      (∀ j, Function.Injective fun l ↦ Z l j) ∧ (∀ l, Function.Injective fun j ↦ Z l j) ∧
      (∃ l₀ : Fin NA, (∀ j : Fin NA, mlBestTemplate Z j = l₀) ∧
        Set.range (fun j ↦ dirs (mlBestTemplate Z j)) = {dirs l₀}) ∧
      (Finset.univ.image fun j ↦ mlBestTemplate Z j).card = 1 ∧
      ∀ score : (ℝ × ℝ) → Fin NA → ℝ, Function.Injective (maxEntropyAssignedDir dirs score) ∧
        Set.range (maxEntropyAssignedDir dirs score) = Set.range dirs := by
  let l₀ : Fin NA := ⟨0, by omega⟩
  let Z : Matrix (Fin NA) (Fin NA) ℝ :=
    Matrix.of fun l j ↦ (NA : ℝ) - (l.val : ℝ) + (j.val : ℝ) / ((NA : ℝ) + 1)
  have hall : ∀ j : Fin NA, mlBestTemplate Z j = l₀ := fun j ↦ by
    by_contra hne; have hle := (Z_mlBestTemplate_eq_imageQuality Z j).2 l₀
    simp only [Z, l₀, Matrix.of_apply, Nat.cast_zero, sub_zero] at hle
    linarith [Nat.cast_pos (α := ℝ).mpr (Nat.pos_of_ne_zero fun h0 ↦ hne (Fin.ext h0))]
  refine ⟨Z, fun j l₁ l₂ h ↦ Fin.ext (Nat.cast_injective (R := ℝ)
      (by simp only [Z, Matrix.of_apply] at h; linarith)),
    fun l j₁ j₂ h ↦ Fin.ext (Nat.cast_injective (R := ℝ)
      ((div_left_inj₀ (by positivity : ((NA : ℝ) + 1) ≠ 0)).mp
        (by simp only [Z, Matrix.of_apply] at h; linarith))),
    ⟨l₀, hall, by ext d; simp [hall]⟩, ?_, fun score ↦
      ⟨hdirs.comp (maxEntropyAssign dirs score).symm.injective, ?_⟩⟩
  · rw [show (Finset.univ.image fun j ↦ mlBestTemplate Z j) = {l₀} by ext l; simp [hall, eq_comm],
      Finset.card_singleton]
  · ext d; exact ⟨by rintro ⟨j, rfl⟩; exact ⟨_, rfl⟩,
      by rintro ⟨s, rfl⟩; exact ⟨maxEntropyAssign dirs score s, by simp⟩⟩

/-- Optimal in-plane angle and bounded displacement in `Icc 0 (2 * π) ×ˢ freqDisk2D δmax`. -/
def optInPlaneAlign (δmax α β : ℝ) (fA : E2 → ℂ) (ctf : E2 → ℝ) (fF : E3 → ℂ) : ℝ × E2 := by
  classical
  exact if h : ∃ p ∈ Icc 0 (2 * π) ×ˢ freqDisk2D δmax,
      imgTemplateCorr ⟨α, β, p.1⟩ p.2 fA ctf fF = viewingDirCorr δmax α β fA ctf fF
    then Classical.choose h else (0, 0)

private theorem optInPlaneAlign_mem {δmax : ℝ} (hδ : 0 ≤ δmax) (α β : ℝ)
    (fA : E2 → ℂ) (ctf : E2 → ℝ) (fF : E3 → ℂ) :
    (optInPlaneAlign δmax α β fA ctf fF).1 ∈ Icc 0 (2 * π) ∧
      ‖(optInPlaneAlign δmax α β fA ctf fF).2‖ ≤ δmax := by
  classical
  dsimp [optInPlaneAlign]; split_ifs with h
  · exact ⟨(Classical.choose_spec h).1.1,
      (mem_freqDisk2D_iff δmax _).mp (Classical.choose_spec h).1.2⟩
  · exact ⟨⟨le_refl 0, by positivity⟩, by simpa using hδ⟩

/-- Maximum-entropy EMPM pose update assigning each image `j` its permutation-matched viewing
direction together with `δmax`-bounded in-plane parameters. -/
def meAlignPoses {NA : ℕ} (δmax : ℝ) (targetDirs : Fin NA → ℝ × ℝ)
    (fA : Fin NA → E2 → ℂ) (ctf : Fin NA → E2 → ℝ) (fF : E3 → ℂ) (j : Fin NA) :
    EulerAngles × E2 :=
  let d := maxEntropyAssignedDir targetDirs
    (fun dir j' ↦ viewingDirCorr δmax dir.1 dir.2 (fA j') (ctf j') fF) j
  let p := optInPlaneAlign δmax d.1 d.2 (fA j) (ctf j) fF
  (⟨d.1, d.2, p.1⟩, p.2)

/-- Every maximum-entropy EMPM pose update enforces `‖δ_j‖ ≤ δmax`, keeps `γ_j ∈ [0, 2π]`, and
preserves the exact target viewing-direction multiset. -/
theorem meAlignPoses_uniform_and_bounded {NA : ℕ} {δmax : ℝ} (hδ : 0 ≤ δmax)
    (targetDirs : Fin NA → ℝ × ℝ) (fA : Fin NA → E2 → ℂ)
    (ctf : Fin NA → E2 → ℝ) (fF : E3 → ℂ) :
    (∀ j : Fin NA, (meAlignPoses δmax targetDirs fA ctf fF j).1.γ ∈ Icc 0 (2 * π) ∧
      ‖(meAlignPoses δmax targetDirs fA ctf fF j).2‖ ≤ δmax) ∧
    Multiset.map (fun j : Fin NA ↦ ((meAlignPoses δmax targetDirs fA ctf fF j).1.α,
      (meAlignPoses δmax targetDirs fA ctf fF j).1.β)) Finset.univ.val =
      Multiset.map targetDirs Finset.univ.val :=
  ⟨fun _ ↦ optInPlaneAlign_mem hδ _ _ _ _ _, maxEntropyAssignedDir_multiset_eq targetDirs _⟩

end Papers.arxiv_2209_06420
