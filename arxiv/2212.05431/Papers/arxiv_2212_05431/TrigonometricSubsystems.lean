/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grigori A. Karagulyan, "Sharp inequalities
   involving multiplicative chaos sums", arXiv:2212.05431, https://arxiv.org/abs/2212.05431,
   DOI: https://doi.org/10.1007/s10474-024-01451-w. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_05431.ExtremeInequality
public import Papers.arxiv_2212_05431.ChaosDomination

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Trigonometric Subsystems and Orlicz–Luxemburg Bounds

Section 3 (Corollary 3.1, Eq. (3.1)–Eq. (3.3)) of `arXiv:2212.05431`:
- `trigBasis`, `isMultiplicativeSystem_trigLacunary` (lacunary trigonometric systems),
- `cos_two_pi_dyadic_sum_eq_sum_le_two`, `cos_two_pi_sum_eq_avg_finBool`,
  `cos_two_pi_dyadic_sum_eq_avg_roots` (Eq. (3.1) and exact `d`-point root-of-unity
  representation for all `d ≥ 1`),
- `trig_subsystem_luxemburgNormUnit_le`, `trig_subsystem_max_luxemburgNormUnit_le` (`1 ≤ d ≤ 2`,
  constant shift), `trig_subsystem_luxemburgNormUnit_le_of_dyadicWeight_le_one`,
  `trig_subsystem_max_luxemburgNormUnit_le_of_dyadicWeight_le_one` (`d = 1`, arbitrary shifts),
- `trig_subsystem_homog_luxemburgNormUnit_le`, `trig_subsystem_homog_max_luxemburgNormUnit_le`
  (homogeneous `dyadicWeight n = d`, all `d ≥ 1`, exact `2 ^ (d - 1)` constant, full `⨆ m : ℕ`),
- `lagrangeBasisCoeff`, `trigInhomogConst`, `trig_subsystem_all_dim_luxemburgNormUnit_le`,
  `trig_subsystem_all_dim_max_luxemburgNormUnit_le` (inhomogeneous `dyadicWeight n ≤ d`, all
  `d ≥ 1`, explicit constant `trigInhomogConst d`, full `⨆ m : ℕ`),
- `counterexample_trig_subsystem_index_shift`, `counterexample_trig_subsystem_max_index_shift`
  (failure of Eq. (3.2)–Eq. (3.3) for `d = 2` with index-dependent phase shifts);
  see also `Section3Counterexamples.lean` for `counterexample_trig_subsystem_inhomog_uniform_shift`
  (failure of `2 ^ (d - 1)` for inhomogeneous `d = 3` even with zero phase shifts).
-/

public section
open Filter Finset MeasureTheory Set Topology
namespace Papers.arxiv_2212_05431
private noncomputable abbrev unitVol : Measure ℝ := volume.restrict (Ioo 0 1)
section LacunaryTrigMultiplicative

/-- Elementary trigonometric basis function `θ ↦ cos(2π θ)` (`true`) or `sin(2π θ)` (`false`). -/
@[expose] noncomputable def trigBasis (b : Bool) (θ : ℝ) : ℝ :=
  if b then Real.cos (2 * Real.pi * θ) else Real.sin (2 * Real.pi * θ)

@[simp] theorem trigBasis_true (θ : ℝ) : trigBasis true θ = Real.cos (2 * Real.pi * θ) := rfl
@[simp] theorem trigBasis_false (θ : ℝ) : trigBasis false θ = Real.sin (2 * Real.pi * θ) := rfl
theorem measurable_trigBasis (b : Bool) : Measurable (trigBasis b) := by
  cases b <;> [exact Real.measurable_sin.comp (measurable_const.mul measurable_id);
    exact Real.measurable_cos.comp (measurable_const.mul measurable_id)]
theorem abs_trigBasis_le_one (b : Bool) (θ : ℝ) : |trigBasis b θ| ≤ 1 := by
  cases b <;> [exact Real.abs_sin_le_one _; exact Real.abs_cos_le_one _]
theorem measurable_trigLacunary (b : ℕ → Bool) (α : ℕ → ℝ) (k : ℕ) :
    Measurable (fun x ↦ trigBasis (b k) ((2 : ℝ) ^ k * (x + α k))) :=
  (measurable_trigBasis (b k)).comp (measurable_const.mul (measurable_id.add_const (α k)))
theorem abs_trigLacunary_le_one (b : ℕ → Bool) (α : ℕ → ℝ) (k : ℕ) (x : ℝ) :
    |trigBasis (b k) ((2 : ℝ) ^ k * (x + α k))| ≤ 1 := abs_trigBasis_le_one _ _
private theorem integrableOn_Ioo_of_continuous {f : ℝ → ℝ} (hf : Continuous f) :
    IntegrableOn f (Ioo 0 1) volume := by
  rw [← integrableOn_Ioc_iff_integrableOn_Ioo,
    ← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]; exact hf.intervalIntegrable 0 1
private theorem integrableOn_cos_phase (r : ℤ) (φ : ℝ) :
    IntegrableOn (fun x : ℝ ↦ Real.cos (2 * Real.pi * (r : ℝ) * x + φ)) (Ioo 0 1) volume :=
  integrableOn_Ioo_of_continuous (Real.continuous_cos.comp
    ((continuous_const.mul continuous_id).add continuous_const))
private theorem integral_cos_add_phase_Ioo {r : ℤ} (hr : r ≠ 0) (φ : ℝ) :
    ∫ x in Ioo (0 : ℝ) 1, Real.cos (2 * Real.pi * (r : ℝ) * x + φ) = 0 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  have hc : 2 * Real.pi * (r : ℝ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (Int.cast_ne_zero.mpr hr)
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t ↦ Real.sin (2 * Real.pi * (r : ℝ) * t + φ) / (2 * Real.pi * (r : ℝ)))
        (Real.cos (2 * Real.pi * (r : ℝ) * x + φ)) x := fun x _ ↦ by
    simpa [mul_div_cancel_right₀ _ hc] using ((Real.hasDerivAt_sin
      (2 * Real.pi * (r : ℝ) * x + φ)).comp x (((hasDerivAt_id x).const_mul
        (2 * Real.pi * (r : ℝ))).add_const φ)).div_const (2 * Real.pi * (r : ℝ))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ((Real.continuous_cos.comp
      ((continuous_const.mul continuous_id).add continuous_const)).intervalIntegrable 0 1),
    show 2 * Real.pi * (r : ℝ) * 1 + φ = φ + (r : ℝ) * (2 * Real.pi) by ring,
    Real.sin_add_int_mul_two_pi]; simp
private def boolSignInt (σ : Bool) : ℤ := if σ then 1 else -1
private noncomputable def trigWeight (b₀ σ : Bool) : ℂ :=
  if b₀ then (1 / 2 : ℂ) else if σ then 1 / (2 * Complex.I) else -1 / (2 * Complex.I)
private theorem ofReal_trigBasis_eq_sum (b₀ : Bool) (θ : ℝ) :
    ((trigBasis b₀ θ : ℝ) : ℂ) = ∑ σ : Bool, trigWeight b₀ σ *
      Complex.exp (2 * Real.pi * Complex.I * ((boolSignInt σ : ℤ) : ℝ) * (θ : ℂ)) := by
  have hpos : Complex.exp (↑(2 * Real.pi * θ) * Complex.I) =
      Complex.exp (2 * Real.pi * Complex.I * (1 : ℝ) * (θ : ℂ)) := by congr 1; push_cast; ring
  have hneg : Complex.exp (-↑(2 * Real.pi * θ) * Complex.I) =
      Complex.exp (2 * Real.pi * Complex.I * (-1 : ℝ) * (θ : ℂ)) := by congr 1; push_cast; ring
  cases b₀
  · rw [trigBasis_false, Complex.ofReal_sin, Complex.sin, hpos, hneg, Fintype.sum_bool]
    simp only [trigWeight, boolSignInt, Bool.false_eq_true, ↓reduceIte, Int.cast_one, Int.cast_neg,
      Complex.ofReal_neg, Complex.ofReal_one]
    rw [show 2 * ↑Real.pi * Complex.I * (1 : ℂ) * ↑θ = 2 * ↑Real.pi * Complex.I * ↑θ by ring,
      show 2 * ↑Real.pi * Complex.I * (-1 : ℂ) * ↑θ = -(2 * ↑Real.pi * Complex.I * ↑θ) by ring]
    field_simp [Complex.I_ne_zero]; linear_combination
      (Complex.exp (-(2 * Real.pi * Complex.I * ↑θ)) - Complex.exp (2 * Real.pi * Complex.I * ↑θ)) *
        Complex.I_mul_I
  · rw [trigBasis_true, Complex.ofReal_cos, Complex.cos, hpos, hneg, Fintype.sum_bool]
    simp only [trigWeight, boolSignInt, Bool.false_eq_true, ↓reduceIte, Int.cast_one, Int.cast_neg,
      Complex.ofReal_neg, Complex.ofReal_one]; ring
private def lacunaryFreq {A : Finset ℕ} (ε : A → Bool) : ℤ :=
  ∑ k : A, boolSignInt (ε k) * (2 : ℤ) ^ k.1
private noncomputable def lacunaryCoeff (b : ℕ → Bool) (α : ℕ → ℝ) {A : Finset ℕ} (ε : A → Bool) :
    ℂ := (∏ k : A, trigWeight (b k.1) (ε k)) * Complex.exp
  (∑ k : A, 2 * Real.pi * Complex.I * ((boolSignInt (ε k) : ℤ) : ℝ) * ((2 : ℝ) ^ k.1 * α k.1))
private theorem lacunaryFreq_ne_zero {A : Finset ℕ} (hA : A.Nonempty) (ε : A → Bool) :
    lacunaryFreq ε ≠ 0 := by
  let u₀ : A := ⟨A.max' hA, A.max'_mem hA⟩; dsimp only [lacunaryFreq]
  rw [← add_sum_erase Finset.univ _ (Finset.mem_univ u₀)]
  have hsum2 : ∀ a : ℕ, ∑ k ∈ Finset.range a, (2 : ℤ) ^ k = (2 : ℤ) ^ a - 1 := fun a ↦ by
    induction a with | zero => simp | succ a ih => rw [sum_range_succ, ih, pow_succ]; ring
  have habs_t : ∀ k : A, |boolSignInt (ε k) * (2 : ℤ) ^ k.1| = (2 : ℤ) ^ k.1 := fun k ↦ by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < (2 : ℤ) ^ k.1)]
    cases ε k <;> simp [boolSignInt]
  have htail :
      |∑ k ∈ Finset.univ.erase u₀, boolSignInt (ε k) * (2 : ℤ) ^ k.1| ≤ (2 : ℤ) ^ u₀.1 - 1 :=
    (abs_sum_le_sum_abs _ _).trans ((sum_congr rfl fun k _ ↦ habs_t k).trans_le
      (((sum_image (s := Finset.univ.erase u₀) (g := fun k : A ↦ k.1)
          fun _ _ _ _ h ↦ Subtype.ext h).symm).trans_le ((sum_le_sum_of_subset_of_nonneg
        (fun j hj ↦ by
          rcases Finset.mem_image.mp hj with ⟨k, hk, rfl⟩
          exact mem_range.mpr
            (lt_of_le_of_ne (le_max' A k.1 k.2) fun h ↦ (mem_erase.mp hk).1 (Subtype.ext h)))
        (fun _ _ _ ↦ by positivity)).trans_eq (hsum2 u₀.1))))
  intro h0; have habs := congrArg abs (eq_neg_of_add_eq_zero_left h0)
  rw [abs_neg, habs_t u₀] at habs; linarith
private theorem prod_trigLacunary_eq_sum (b : ℕ → Bool) (α : ℕ → ℝ) (A : Finset ℕ) (x : ℝ) :
    prodSubset (fun k x ↦ trigBasis (b k) ((2 : ℝ) ^ k * (x + α k))) A x = ∑ ε : A → Bool,
      ((lacunaryCoeff b α ε).re * Real.cos (2 * Real.pi * (lacunaryFreq ε : ℝ) * x) -
       (lacunaryCoeff b α ε).im * Real.sin (2 * Real.pi * (lacunaryFreq ε : ℝ) * x)) := by
  rw [← Complex.ofReal_re (prodSubset _ A x), prodSubset_def, Complex.ofReal_prod]
  simp_rw [ofReal_trigBasis_eq_sum]; rw [← prod_coe_sort A, Fintype.prod_sum]
  simp_rw [show ∀ ε : A → Bool, (∏ k : A, trigWeight (b k.1) (ε k) * Complex.exp
        (2 * Real.pi * Complex.I * ((boolSignInt (ε k) : ℤ) : ℝ) *
          (((2 : ℝ) ^ k.1 * (x + α k.1) : ℝ) : ℂ))) = lacunaryCoeff b α ε * Complex.exp
      (((2 * Real.pi * (lacunaryFreq ε : ℝ) * x : ℝ) : ℂ) * Complex.I) from fun ε ↦ by
      dsimp only [lacunaryCoeff, lacunaryFreq]; rw [prod_mul_distrib, ← Complex.exp_sum,
        mul_assoc (∏ k : A, trigWeight (b k.1) (ε k)), ← Complex.exp_add]; congr 2; push_cast
      simp_rw [show ∀ k : A, 2 * (Real.pi : ℂ) * Complex.I * ((boolSignInt (ε k) : ℤ) : ℂ) *
            ((2 : ℂ) ^ k.1 * ((x : ℂ) + (α k.1 : ℂ))) = 2 * (Real.pi : ℂ) * Complex.I *
          ((boolSignInt (ε k) : ℤ) : ℂ) * ((2 : ℂ) ^ k.1 * (α k.1 : ℂ)) + (2 * (Real.pi : ℂ) *
            (((boolSignInt (ε k) : ℤ) : ℂ) * (2 : ℂ) ^ k.1)) * (x : ℂ) * Complex.I
          from fun _ ↦ by ring, sum_add_distrib, ← sum_mul, ← mul_sum],
    Complex.re_sum, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- **Lacunary dyadic trigonometric multiplicative systems**: for every `b : ℕ → Bool` and
`α : ℕ → ℝ`, `ψ k x = trigBasis (b k) (2 ^ k * (x + α k))` is a multiplicative system on
`unitIcoMeasure`. -/
theorem isMultiplicativeSystem_trigLacunary (b : ℕ → Bool) (α : ℕ → ℝ) :
    IsMultiplicativeSystem unitIcoMeasure
      (fun k x ↦ trigBasis (b k) ((2 : ℝ) ^ k * (x + α k))) := by
  intro A hA; rw [unitIcoMeasure_def, setIntegral_congr_set Ioo_ae_eq_Ico.symm]
  simp_rw [prod_trigLacunary_eq_sum b α A]
  have hint_c : ∀ (r : ℝ) (m : ℤ), IntegrableOn (fun x : ℝ ↦
      r * Real.cos (2 * Real.pi * (m : ℝ) * x)) (Ioo 0 1) volume := fun _ _ ↦
    integrableOn_Ioo_of_continuous (continuous_const.mul (Real.continuous_cos.comp
      (continuous_const.mul continuous_id)))
  have hint_s : ∀ (r : ℝ) (m : ℤ), IntegrableOn (fun x : ℝ ↦
      r * Real.sin (2 * Real.pi * (m : ℝ) * x)) (Ioo 0 1) volume := fun _ _ ↦
    integrableOn_Ioo_of_continuous (continuous_const.mul (Real.continuous_sin.comp
      (continuous_const.mul continuous_id)))
  rw [integral_finsetSum (s := Finset.univ)
    (f := fun ε : A → Bool ↦ fun x ↦
      (lacunaryCoeff b α ε).re * Real.cos (2 * Real.pi * (lacunaryFreq ε : ℝ) * x) -
      (lacunaryCoeff b α ε).im * Real.sin (2 * Real.pi * (lacunaryFreq ε : ℝ) * x))
    (fun _ _ ↦ Integrable.sub (hint_c _ _) (hint_s _ _))]
  refine sum_eq_zero fun ε _ ↦ ?_; have hm := lacunaryFreq_ne_zero hA ε
  rw [integral_sub (hint_c _ _) (hint_s _ _), integral_const_mul, integral_const_mul,
    (by simpa using integral_cos_add_phase_Ioo hm 0 :
      (∫ x in Ioo (0 : ℝ) 1, Real.cos (2 * Real.pi * (lacunaryFreq ε : ℝ) * x)) = 0),
    show (∫ x in Ioo (0 : ℝ) 1, Real.sin (2 * Real.pi * (lacunaryFreq ε : ℝ) * x)) = 0 by
      rw [show (fun x : ℝ ↦ Real.sin (2 * Real.pi * (lacunaryFreq ε : ℝ) * x)) =
        fun x ↦ Real.cos (2 * Real.pi * (lacunaryFreq ε : ℝ) * x + -(Real.pi / 2)) by
        ext x; rw [← sub_eq_add_neg, Real.cos_sub_pi_div_two]]
      exact integral_cos_add_phase_Ioo hm (-(Real.pi / 2)), mul_zero, mul_zero, sub_self]

end LacunaryTrigMultiplicative

section DyadicCosineDecomposition

/-- Global basis flag for `1 ≤ d ≤ 2` indexed by `τ : Fin (d - 1) → Bool`. -/
def globalTrigFlag (d : ℕ) (τ : Fin (d - 1) → Bool) : Bool :=
  if h : 2 ≤ d then τ ⟨0, by omega⟩ else true

/-- Coefficient in the `2 ^ (d - 1)` decomposition of `cos(2π ∑_{k ∈ A} 2^k (x + α k))`. -/
noncomputable def smallDimTrigCoeff (d : ℕ) (A : Finset ℕ) (τ : Fin (d - 1) → Bool) : ℝ :=
  if A.card = 1 then (if globalTrigFlag d τ then 1 else 0) else if globalTrigFlag d τ then 1 else -1

/-- Sharp `2 ^ (d - 1)` decomposition of `cos(2π ∑_{k ∈ A} 2^k (x + α k))` for `1 ≤ d ≤ 2`. -/
theorem cos_two_pi_dyadic_sum_eq_sum_le_two {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2)
    (A : Finset ℕ) (hAne : A.Nonempty) (hAd : A.card ≤ d) (α : ℕ → ℝ) (x : ℝ) :
    Real.cos (2 * Real.pi * ∑ k ∈ A, (2 : ℝ) ^ k * (x + α k)) = ∑ τ : Fin (d - 1) → Bool,
      smallDimTrigCoeff d A τ *
        ∏ k ∈ A, trigBasis (globalTrigFlag d τ) ((2 : ℝ) ^ k * (x + α k)) := by
  rcases (by have := card_pos.mpr hAne; omega : A.card = 1 ∨ A.card = 2) with hc1 | hc2
  · obtain ⟨k₀, rfl⟩ := card_eq_one.mp hc1
    simp only [sum_singleton, Finset.prod_singleton, smallDimTrigCoeff, Finset.card_singleton,
      ↓reduceIte]
    rcases eq_or_lt_of_le hd1 with rfl | _
    · rw [sum_eq_single (fun _ ↦ true)]
      · simp [globalTrigFlag]
      · exact fun _ _ hne ↦ absurd (by ext i; exact Fin.elim0 ⟨i.1, by omega⟩) hne
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    · have hd2' : d = 2 := (by omega); subst hd2'
      rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) Bool).symm, Fintype.sum_bool]
      simp [globalTrigFlag]
  · have hd2' : d = 2 := (by omega); subst hd2'
    obtain ⟨k₁, k₂, hne, rfl⟩ := card_eq_two.mp hc2
    have hnot : k₁ ∉ ({k₂} : Finset ℕ) := notMem_singleton.mpr hne
    rw [sum_insert hnot, sum_singleton, mul_add (2 * Real.pi), Real.cos_add,
      ← Equiv.sum_comp (Equiv.funUnique (Fin 1) Bool).symm, Fintype.sum_bool]
    simp_rw [prod_insert hnot, Finset.prod_singleton]
    simp [smallDimTrigCoeff, card_insert_of_notMem hnot, globalTrigFlag]; ring

/-- Complex phase weight `1` (`true`) or `i` (`false`). -/
noncomputable def cplxUnitTrig (b : Bool) : ℂ := if b then 1 else Complex.I
theorem norm_cplxUnitTrig (b : Bool) : ‖cplxUnitTrig b‖ = 1 := by cases b <;> simp [cplxUnitTrig]

/-- Uniform average over all global basis assignments `b_trig : Fin N → Bool` of
`cos(2π (∑_{k ∈ A} θ k + φ))` for arbitrary subsets `A ⊆ Fin N` and phase shifts `φ : ℝ`. -/
theorem cos_two_pi_sum_eq_avg_finBool {N : ℕ} (A : Finset (Fin N)) (θ : Fin N → ℝ) (φ : ℝ) :
    Real.cos (2 * Real.pi * (∑ k ∈ A, θ k) + φ) = (1 / (2 : ℝ) ^ (N - A.card)) *
      ∑ b_trig : Fin N → Bool,
        ((∏ k ∈ A, cplxUnitTrig (b_trig k)) * Complex.exp ((φ : ℂ) * Complex.I)).re *
          ∏ k ∈ A, trigBasis (b_trig k) (θ k) := by
  let w : (A → Bool) → ℝ := fun σ ↦
    ((∏ k : A, cplxUnitTrig (σ k)) * Complex.exp ((φ : ℂ) * Complex.I)).re *
      ∏ k : A, trigBasis (σ k) (θ k.1)
  have hcos_A : Real.cos (2 * Real.pi * (∑ k ∈ A, θ k) + φ) = ∑ σ : A → Bool, w σ := by
    have hprod_A : Complex.exp (((2 * Real.pi * (∑ k ∈ A, θ k) + φ : ℝ) : ℂ) * Complex.I) =
        ∑ σ : A → Bool, ((∏ k : A, cplxUnitTrig (σ k)) * Complex.exp ((φ : ℂ) * Complex.I)) *
          ((∏ k : A, trigBasis (σ k) (θ k.1) : ℝ) : ℂ) := by
      rw [show (((2 * Real.pi * (∑ k ∈ A, θ k) + φ : ℝ) : ℂ) * Complex.I) =
          (∑ k ∈ A, ((2 * Real.pi * θ k : ℝ) : ℂ) * Complex.I) + (φ : ℂ) * Complex.I by
            push_cast; rw [mul_sum, add_mul, sum_mul], Complex.exp_add, Complex.exp_sum]
      simp_rw [show ∀ k : Fin N, Complex.exp (((2 * Real.pi * θ k : ℝ) : ℂ) * Complex.I) =
          ∑ σ : Bool, cplxUnitTrig σ * ((trigBasis σ (θ k) : ℝ) : ℂ) from fun k ↦ by
        rw [Complex.exp_mul_I, Fintype.sum_bool]; simp [cplxUnitTrig]; ring]
      rw [← prod_coe_sort A, Fintype.prod_sum, sum_mul]
      exact sum_congr rfl fun σ _ ↦ by rw [prod_mul_distrib, Complex.ofReal_prod]; ring
    rw [show Real.cos (2 * Real.pi * (∑ k ∈ A, θ k) + φ) =
        (Complex.exp (((2 * Real.pi * (∑ k ∈ A, θ k) + φ : ℝ) : ℂ) * Complex.I)).re by
          rw [Complex.exp_mul_I, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
            Complex.cos_ofReal_re, Complex.sin_ofReal_im]; ring, hprod_A, Complex.re_sum]
    exact sum_congr rfl fun σ _ ↦ by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  let e : (Fin N → Bool) ≃ (A → Bool) × ({k : Fin N // k ∉ A} → Bool) :=
    (Equiv.piCongrLeft (fun _ ↦ Bool) (Equiv.sumCompl (· ∈ A))).symm.trans
      (Equiv.sumArrowEquivProdArrow _ _ _)
  rw [hcos_A, ← Equiv.sum_comp e.symm, Fintype.sum_prod_type,
    show (∑ σ : A → Bool, ∑ ψ : {k : Fin N // k ∉ A} → Bool,
        ((∏ k ∈ A, cplxUnitTrig (e.symm (σ, ψ) k)) * Complex.exp ((φ : ℂ) * Complex.I)).re *
          ∏ k ∈ A, trigBasis (e.symm (σ, ψ) k) (θ k)) =
      ∑ σ : A → Bool, (2 : ℝ) ^ (N - A.card) * w σ from sum_congr rfl fun σ _ ↦ by
      simp_rw [show ∀ ψ : {k : Fin N // k ∉ A} → Bool,
          (((∏ k ∈ A, cplxUnitTrig (e.symm (σ, ψ) k)) * Complex.exp ((φ : ℂ) * Complex.I)).re *
            ∏ k ∈ A, trigBasis (e.symm (σ, ψ) k) (θ k)) = w σ from fun ψ ↦ by
        dsimp only [w]; rw [← prod_coe_sort A (fun k ↦ cplxUnitTrig (e.symm (σ, ψ) k)),
          ← prod_coe_sort A (fun k ↦ trigBasis (e.symm (σ, ψ) k) (θ k))]
        simp [e, Equiv.sumArrowEquivProdArrow, Equiv.piCongrLeft]]
      rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype_compl,
        Fintype.card_fin, Fintype.card_coe, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat],
    ← mul_sum, ← mul_assoc, one_div, inv_mul_cancel₀ (by positivity), one_mul]

/-- **Exact `d`-point root-of-unity cosine identity** for all `d ≥ 1` and `A.card = d`:
expresses `cos(2π (∑_{k ∈ A} 2^k) (x + x₀))` as an alternating average of `d` products of
phase-shifted dyadic cosines with total `ℓ^1` weight `2 ^ (d - 1)`. -/
theorem cos_two_pi_dyadic_sum_eq_avg_roots {d : ℕ} (hd : 1 ≤ d)
    (A : Finset ℕ) (hA : A.card = d) (x₀ x : ℝ) :
    Real.cos (2 * Real.pi * (∑ k ∈ A, (2 : ℝ) ^ k) * (x + x₀)) =
      ((2 : ℝ) ^ (d - 1) / (d : ℝ)) *
        ∑ j : Fin d, (-1 : ℝ) ^ j.1 *
          ∏ k ∈ A, Real.cos (2 * Real.pi * (2 : ℝ) ^ k * (x + x₀) +
            Real.pi * (j.1 : ℝ) / (d : ℝ)) := by
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2_ne : (2 : ℂ) ≠ 0 := two_ne_zero
  let α : ℕ → ℝ := fun k ↦ 2 * Real.pi * (2 : ℝ) ^ k * (x + x₀)
  let β : Fin d → ℝ := fun j ↦ Real.pi * (j.1 : ℝ) / (d : ℝ)
  let sgn : Bool → ℂ := fun b ↦ if b then 1 else -1
  let p : (A → Bool) → ℕ := fun σ ↦ (Finset.univ.filter fun k : A ↦ σ k = true).card
  have hα_sum : 2 * Real.pi * (∑ k ∈ A, (2 : ℝ) ^ k) * (x + x₀) = ∑ k ∈ A, α k := by
    dsimp only [α]; rw [mul_sum, sum_mul]
  have hsgn_sum : ∀ σ : A → Bool, ∑ k : A, sgn (σ k) = 2 * (p σ : ℂ) - (d : ℂ) := fun σ ↦ by
    have hpt : ∀ k : A, sgn (σ k) = (if σ k = true then (2 : ℂ) else 0) - 1 := fun k ↦ by
      cases σ k <;> simp [sgn]; norm_num
    simp_rw [hpt, sum_sub_distrib, sum_const, Finset.card_univ, Fintype.card_coe, hA,
      nsmul_eq_mul, mul_one, ← sum_filter, sum_const, nsmul_eq_mul]; dsimp only [p]; ring
  have hcos_exp : ∀ θ : ℝ, ((Real.cos θ : ℝ) : ℂ) =
      (1 / 2 : ℂ) * ∑ b : Bool, Complex.exp (sgn b * (θ : ℂ) * Complex.I) := fun θ ↦ by
    rw [Complex.ofReal_cos, Complex.cos, Fintype.sum_bool]
    simp only [sgn, ↓reduceIte, Bool.false_eq_true, one_mul, neg_one_mul]; ring
  have hprod_j : ∀ j : Fin d, ((∏ k ∈ A, Real.cos (α k + β j) : ℝ) : ℂ) =
      (1 / (2 : ℂ) ^ d) * ∑ σ : A → Bool,
        Complex.exp ((∑ k : A, sgn (σ k) * (α k.1 : ℂ)) * Complex.I) *
          Complex.exp ((2 * (p σ : ℂ) - (d : ℂ)) * (β j : ℂ) * Complex.I) := fun j ↦ by
    rw [Complex.ofReal_prod, ← prod_coe_sort A]
    simp_rw [hcos_exp, prod_mul_distrib, prod_const, Finset.card_univ, Fintype.card_coe, hA,
      one_div_pow, Fintype.prod_sum]
    congr 1; refine sum_congr rfl fun σ _ ↦ ?_
    rw [← Complex.exp_sum, ← Complex.exp_add]; congr 1
    rw [← hsgn_sum σ, sum_mul, sum_mul, sum_mul, ← sum_add_distrib]
    exact sum_congr rfl fun k _ ↦ by push_cast; ring
  have hphase : ∀ (σ : A → Bool) (j : Fin d),
      ((-1 : ℂ) ^ j.1) * Complex.exp ((2 * (p σ : ℂ) - (d : ℂ)) * (β j : ℂ) * Complex.I) =
        (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (p σ : ℂ) / (d : ℂ))) ^ j.1 := fun σ j ↦ by
    rw [show (-1 : ℂ) = Complex.exp ((Real.pi : ℂ) * Complex.I) from Complex.exp_pi_mul_I.symm,
      ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_nat_mul]
    congr 1; dsimp only [β]; push_cast; field_simp [hd_ne]; ring
  have hgeom : ∀ σ : A → Bool,
      ∑ j : Fin d, (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (p σ : ℂ) / (d : ℂ))) ^ j.1 =
        if p σ = 0 ∨ p σ = d then (d : ℂ) else 0 := fun σ ↦ by
    set ζ : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (p σ : ℂ) / (d : ℂ))
    have hp_le : p σ ≤ d := (Finset.card_filter_le _ _).trans_eq (by
      rw [Finset.card_univ, Fintype.card_coe, hA])
    by_cases h0d : p σ = 0 ∨ p σ = d
    · simp only [h0d, ↓reduceIte]
      have hζ1 : ζ = 1 := by
        rcases h0d with h0 | hd'
        · simp [ζ, h0]
        · dsimp only [ζ]; rw [hd', mul_div_cancel_right₀ _ hd_ne,
            show 2 * (Real.pi : ℂ) * Complex.I = (Real.pi : ℂ) * Complex.I +
              (Real.pi : ℂ) * Complex.I by ring, Complex.exp_add, Complex.exp_pi_mul_I]; norm_num
      simp [hζ1]
    · simp only [h0d, ↓reduceIte]
      have hp_pos : 0 < p σ := by omega
      have hp_lt : p σ < d := by omega
      have hζ_ne : ζ ≠ 1 := fun h1 ↦ by
        dsimp only [ζ] at h1
        rw [show 2 * (Real.pi : ℂ) * Complex.I * (p σ : ℂ) / (d : ℂ) =
            ((2 * Real.pi * (p σ : ℝ) / (d : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring] at h1
        obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h1
        have hre : 2 * Real.pi * (p σ : ℝ) / (d : ℝ) = (n : ℝ) * (2 * Real.pi) :=
          Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero (by
            simpa [mul_assoc] using hn :
              ((2 * Real.pi * (p σ : ℝ) / (d : ℝ) : ℝ) : ℂ) * Complex.I =
                ((n : ℝ) * (2 * Real.pi) : ℝ) * Complex.I))
        have hfrac : (p σ : ℝ) / (d : ℝ) = (n : ℝ) :=
          mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero)
            (by rw [mul_div_assoc', hre, mul_comm])
        have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
        have hn1 : (0 : ℤ) < n := by exact_mod_cast (by rw [← hfrac]; positivity : (0 : ℝ) < n)
        have hn2 : n < (1 : ℤ) := by
          exact_mod_cast (by rw [← hfrac, div_lt_one hd_pos]; exact_mod_cast hp_lt : (n : ℝ) < 1)
        omega
      have hζ_pow : ζ ^ d = 1 := by
        dsimp only [ζ]; rw [← Complex.exp_nat_mul,
          show (d : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (p σ : ℂ) / (d : ℂ)) =
            (p σ : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by field_simp [hd_ne],
          Complex.exp_nat_mul, show 2 * (Real.pi : ℂ) * Complex.I =
            (Real.pi : ℂ) * Complex.I + (Real.pi : ℂ) * Complex.I by ring,
          Complex.exp_add, Complex.exp_pi_mul_I]; norm_num
      have hmul : (∑ j : Fin d, ζ ^ j.1) * (ζ - 1) = 0 := by
        rw [Fin.sum_univ_eq_sum_range (fun k ↦ ζ ^ k), geom_sum_mul, hζ_pow, sub_self]
      exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hζ_ne)
  have hAne : Nonempty A := Finset.Nonempty.to_subtype (Finset.card_pos.mp (by omega))
  have htf_ne : (fun _ : A ↦ true) ≠ (fun _ : A ↦ false) := fun h ↦ by
    have := congrFun h (Classical.arbitrary A); simp at this
  have hp_zero_iff : ∀ σ : A → Bool, p σ = 0 ↔ σ = fun _ ↦ false := fun σ ↦ by
    simp only [p, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ, true_implies,
      Bool.not_eq_true]; exact ⟨fun h ↦ funext h, fun h k ↦ congrFun h k⟩
  have hp_d_iff : ∀ σ : A → Bool, p σ = d ↔ σ = fun _ ↦ true := fun σ ↦ by
    rw [← (by rw [Finset.card_univ, Fintype.card_coe, hA] : (Finset.univ : Finset A).card = d)]
    simp only [p, Finset.card_filter_eq_iff, Finset.mem_univ, true_implies]
    exact ⟨fun h ↦ funext h, fun h k ↦ congrFun h k⟩
  have hsum_two : ∑ σ : A → Bool, Complex.exp ((∑ k : A, sgn (σ k) * (α k.1 : ℂ)) * Complex.I) *
        (if p σ = 0 ∨ p σ = d then (d : ℂ) else 0) =
      (d : ℂ) * (Complex.exp (((∑ k ∈ A, α k : ℝ) : ℂ) * Complex.I) +
        Complex.exp (-(((∑ k ∈ A, α k : ℝ) : ℂ) * Complex.I))) := by
    simp_rw [mul_ite, mul_zero]
    rw [← sum_filter, show (Finset.univ.filter fun σ : A → Bool ↦ p σ = 0 ∨ p σ = d) =
        {fun _ ↦ true, fun _ ↦ false} by ext σ; simp [hp_zero_iff, hp_d_iff, or_comm],
      sum_pair htf_ne]
    simp only [sgn, ↓reduceIte, Bool.false_eq_true, one_mul, sum_neg_distrib,
      neg_mul, sum_coe_sort A (fun k ↦ (α k : ℂ)), Complex.ofReal_sum]; ring
  have hsum_j : ∑ j : Fin d, ((-1 : ℂ) ^ j.1) * ((∏ k ∈ A, Real.cos (α k + β j) : ℝ) : ℂ) =
      (1 / (2 : ℂ) ^ d) * ((d : ℂ) * (Complex.exp (((∑ k ∈ A, α k : ℝ) : ℂ) * Complex.I) +
        Complex.exp (-(((∑ k ∈ A, α k : ℝ) : ℂ) * Complex.I)))) := by
    simp_rw [hprod_j, ← mul_assoc ((-1 : ℂ) ^ _), mul_comm ((-1 : ℂ) ^ _) (1 / (2 : ℂ) ^ d),
      mul_assoc (1 / (2 : ℂ) ^ d)]
    rw [← mul_sum]; congr 1
    simp_rw [mul_sum]; rw [sum_comm]
    simp_rw [show ∀ (σ : A → Bool) (j : Fin d), (-1 : ℂ) ^ j.1 *
          (Complex.exp ((∑ k : A, sgn (σ k) * (α k.1 : ℂ)) * Complex.I) *
            Complex.exp ((2 * (p σ : ℂ) - (d : ℂ)) * (β j : ℂ) * Complex.I)) =
        Complex.exp ((∑ k : A, sgn (σ k) * (α k.1 : ℂ)) * Complex.I) *
          (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (p σ : ℂ) / (d : ℂ))) ^ j.1
        from fun σ j ↦ by rw [← hphase σ j]; ring, ← mul_sum, hgeom]
    exact hsum_two
  apply Complex.ofReal_injective
  change ((Real.cos (2 * Real.pi * (∑ k ∈ A, (2 : ℝ) ^ k) * (x + x₀)) : ℝ) : ℂ) =
    ((((2 : ℝ) ^ (d - 1) / (d : ℝ)) * ∑ j : Fin d, (-1 : ℝ) ^ j.1 *
      ∏ k ∈ A, Real.cos (α k + β j) : ℝ) : ℂ)
  rw [hα_sum, Complex.ofReal_cos, Complex.cos, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_pow, Complex.ofReal_ofNat, Complex.ofReal_natCast,
    show ((∑ j : Fin d, (-1 : ℝ) ^ j.1 * ∏ k ∈ A, Real.cos (α k + β j) : ℝ) : ℂ) =
      ∑ j : Fin d, ((-1 : ℂ) ^ j.1) * ((∏ k ∈ A, Real.cos (α k + β j) : ℝ) : ℂ) by
      rw [Complex.ofReal_sum]
      exact sum_congr rfl fun j _ ↦ by push_cast; rfl,
    hsum_j, show (2 : ℂ) ^ d = (2 : ℂ) ^ (d - 1) * 2 by
    rw [← pow_succ, Nat.sub_add_cancel hd]]
  field_simp [hd_ne, h2_ne]

end DyadicCosineDecomposition

section Corollary31
private noncomputable abbrev trigLac (b : ℕ → Bool) (α : ℕ → ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  trigBasis (b k) ((2 : ℝ) ^ k * (x + α k))
private noncomputable abbrev dyadicCos (n : ℕ) (x₀ x : ℝ) : ℝ :=
  Real.cos (2 * Real.pi * (n : ℝ) * (x + x₀))
private noncomputable abbrev familyMaxNorm (Φ : ℝ → ℝ) {J : ℕ} (S_of : Fin (J + 1) → Finset ℕ)
    (c : ℕ → ℝ) (f : ℕ → ℝ → ℝ) : ℝ :=
  luxemburgNormUnit Φ (fun x ↦ ⨆ j : Fin (J + 1), |∑ n ∈ S_of j, c n * f n x|)
private theorem dyadicSupport_subset_range (S : Finset ℕ) :
    ∀ n ∈ S, dyadicSupport n ⊆ Finset.range (S.sup (fun n ↦ Nat.log 2 n + 1) + 1) :=
  fun _ hn _ hk ↦ mem_range.mpr (by
    have := mem_range.mp (mem_filter.mp hk).1; have := le_sup (f := fun n ↦ Nat.log 2 n + 1) hn
    omega)
private theorem dyadicSupport_nonempty_of_pos {n : ℕ} (hn : 1 ≤ n) :
    (dyadicSupport n).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]; intro hemp
  have := dyadicWeight_eq_zero_iff.mp (by simp [dyadicWeight_def, hemp] : dyadicWeight n = 0); omega
private noncomputable abbrev rademacherFin (N : ℕ) (k : Fin N) (x : ℝ) : ℝ :=
  rademacherFun (k.1 + 1) x
private theorem luxemburgNormUnit_abs_eq {Φ : ℝ → ℝ} (hΦ : IsPaperYoungFunction Φ)
    {g : ℝ → ℝ} (hg : Measurable g) (hb : ∃ M : ℝ, ∀ᵐ x ∂unitVol, |g x| ≤ M) :
    luxemburgNormUnit Φ (fun x ↦ |g x|) = luxemburgNormUnit Φ g := le_antisymm
    (luxemburgNormUnit_mono_ae hΦ hg.norm.aestronglyMeasurable hg.aestronglyMeasurable hb
      (Eventually.of_forall fun _ ↦ by simp))
    (luxemburgNormUnit_mono_ae hΦ hg.aestronglyMeasurable hg.norm.aestronglyMeasurable
      (by rcases hb with ⟨M, hM⟩; exact ⟨M, by simpa using hM⟩)
      (Eventually.of_forall fun _ ↦ by simp))
private theorem nonneg_iSup_abs {J : ℕ} (f : Fin (J + 1) → ℝ) : 0 ≤ ⨆ j : Fin (J + 1), |f j| :=
  le_ciSup_of_le (finite_range _).bddAbove (0 : Fin (J + 1)) (abs_nonneg _)
private theorem measurable_iSup_abs_sum {J : ℕ} (S_of : Fin (J + 1) → Finset ℕ)
    (c : ℕ → ℝ) (f : ℕ → ℝ → ℝ) (hf : ∀ n, Measurable (f n)) :
    Measurable (fun x ↦ ⨆ j : Fin (J + 1), |∑ n ∈ S_of j, c n * f n x|) :=
  Measurable.iSup fun _ ↦ (measurable_sum _ fun n _ ↦ measurable_const.mul (hf n)).norm
private theorem bdd_iSup_abs_sum (S : Finset ℕ) {J : ℕ} (S_of : Fin (J + 1) → Finset ℕ)
    (hS_of : ∀ j, S_of j ⊆ S) (c b : ℕ → ℝ) (hcb : ∀ n ∈ S, |c n| ≤ |b n|)
    (f : ℕ → ℝ → ℝ) (hf : ∀ n x, |f n x| ≤ 1) :
    ∃ B : ℝ, ∀ᵐ x ∂unitVol, |⨆ j : Fin (J + 1), (|∑ n ∈ S_of j, c n * f n x|)| ≤ B := by
  refine ⟨∑ n ∈ S, |b n|, Eventually.of_forall fun x ↦ ?_⟩
  rw [abs_of_nonneg (nonneg_iSup_abs _)]; refine ciSup_le fun j ↦ (abs_sum_le_sum_abs _ _).trans
    ((sum_le_sum fun n hn ↦ (abs_mul _ _).trans_le ((mul_le_of_le_one_right (abs_nonneg _)
      (hf n x)).trans (hcb n (hS_of j hn)))).trans (sum_le_sum_of_subset_of_nonneg (hS_of j)
      fun _ _ _ ↦ abs_nonneg _))
private theorem abs_prodSubset_le_one {φ : ℕ → ℝ → ℝ} (hφ_bd : ∀ k x, |φ k x| ≤ 1)
    (A : Finset ℕ) (x : ℝ) : |prodSubset φ A x| ≤ 1 := by
  rw [prodSubset_def, abs_prod]
  exact (prod_induction _ (fun y : ℝ ↦ 0 ≤ y ∧ y ≤ 1)
    (fun _ _ ha hb ↦ ⟨mul_nonneg ha.1 hb.1,
      (mul_le_mul_of_nonneg_right ha.2 hb.1).trans_eq (one_mul _) |>.trans hb.2⟩)
    ⟨zero_le_one, le_rfl⟩ (fun k _ ↦ ⟨abs_nonneg _, hφ_bd k x⟩)).2
private theorem luxemburgNormUnit_le_sum_of_pointwise {Φ : ℝ → ℝ} (hΦ : IsPaperYoungFunction Φ)
    {ι : Type*} (s : Finset ι) {f : ℝ → ℝ} (hf_meas : Measurable f)
    {g : ι → ℝ → ℝ} (hg_meas : ∀ i ∈ s, Measurable (g i)) (hg_nn : ∀ i ∈ s, ∀ x, 0 ≤ g i x)
    (hg_bdd : ∀ i ∈ s, ∃ M : ℝ, ∀ᵐ x ∂unitVol, |g i x| ≤ M)
    (hle : ∀ x : ℝ, |f x| ≤ ∑ i ∈ s, g i x) :
    luxemburgNormUnit Φ f ≤ ∑ i ∈ s, luxemburgNormUnit Φ (g i) := by
  refine (luxemburgNormUnit_mono_ae hΦ hf_meas.aestronglyMeasurable
    (measurable_sum s hg_meas).aestronglyMeasurable ?_ (Eventually.of_forall fun x ↦ by
      rw [abs_of_nonneg (sum_nonneg fun i hi ↦ hg_nn i hi x)]; exact hle x)).trans
    (luxemburgNormUnit_sum_le hΦ s (fun i hi ↦ (hg_meas i hi).aestronglyMeasurable) hg_bdd)
  have hex : ∀ i : s, ∃ M : ℝ, ∀ᵐ x ∂unitVol, |g i.1 x| ≤ M := fun i ↦ hg_bdd i.1 i.2
  choose M hM using hex; refine ⟨∑ i : s, M i, ?_⟩
  filter_upwards [ae_all_iff.mpr hM] with x hx
  exact (abs_sum_le_sum_abs _ _).trans (by
    rw [← sum_coe_sort s (fun i ↦ |g i x|)]; exact sum_le_sum fun i _ ↦ hx i)
private theorem familyMaxNorm_prodSubset_le_walsh {Φ : ℝ → ℝ} (hΦ : IsPaperYoungFunction Φ)
    (S : Finset ℕ) (hS : ∀ n ∈ S, 1 ≤ n) {φ : ℕ → ℝ → ℝ}
    (hφ_meas : ∀ k, Measurable (φ k)) (hφ_bd : ∀ k x, |φ k x| ≤ 1)
    (hφ_mult : IsMultiplicativeSystem unitIcoMeasure φ)
    (c : ℕ → ℝ) {J : ℕ} (S_of : Fin (J + 1) → Finset ℕ) (hS_of : ∀ j, S_of j ⊆ S) :
    familyMaxNorm Φ S_of c (fun n x ↦ prodSubset φ (dyadicSupport n) x) ≤
      familyMaxNorm Φ S_of c walshFun := by
  let eS : Fin S.card ≃ S := S.equivFin.symm
  let A : Fin S.card → Finset ℕ := fun i ↦ dyadicSupport (eS i).1
  have hA : ∀ i : Fin S.card, (A i).Nonempty := fun i ↦
    dyadicSupport_nonempty_of_pos (hS (eS i).1 (eS i).2)
  let coeff : Fin (J + 1) → Fin S.card → ℝ := fun j i ↦ if (eS i).1 ∈ S_of j then c (eS i).1 else 0
  have hprod_meas : ∀ n : ℕ, Measurable (fun x ↦ prodSubset φ (dyadicSupport n) x) := fun n ↦ by
    have : (fun x ↦ prodSubset φ (dyadicSupport n) x) =
        fun x ↦ ∏ k ∈ dyadicSupport n, φ k x := funext fun x ↦ prodSubset_def φ _ x
    rw [this]; exact Finset.measurable_prod _ fun k _ ↦ hφ_meas k
  refine luxemburgNormUnit_le_of_integral_le hΦ
    (measurable_iSup_abs_sum S_of c _ hprod_meas).aestronglyMeasurable
    (measurable_iSup_abs_sum S_of c _ measurable_walshFun).aestronglyMeasurable
    (bdd_iSup_abs_sum S S_of hS_of c c (fun _ _ ↦ le_rfl) _
      fun _ _ ↦ abs_prodSubset_le_one hφ_bd _ _)
    (bdd_iSup_abs_sum S S_of hS_of c c (fun _ _ ↦ le_rfl) _ fun _ _ ↦ by rw [abs_walshFun])
    fun lam hlam ↦ ?_
  let Φ_lam : ℝ → ℝ := fun u ↦ Φ (u / lam)
  have hΦ_lam_conv : ConvexOn ℝ (Ici 0) Φ_lam := ⟨convex_Ici 0, fun x hx y hy u v hu hv huv ↦ by
    have h1 := hΦ.convexOn.2 (mem_Ici.mpr (div_nonneg hx hlam.le))
      (mem_Ici.mpr (div_nonneg hy hlam.le)) hu hv huv
    simp only [smul_eq_mul, Φ_lam] at h1 ⊢; convert h1 using 2; ring⟩
  have hdom := chaos_walshFun_max_convex_domination_of_multiplicative (μ := unitIcoMeasure)
    hφ_meas hφ_bd hφ_mult hA coeff hΦ_lam_conv
    (fun x hx y hy hxy ↦ hΦ.monotoneOn (div_nonneg hx hlam.le) (div_nonneg hy hlam.le)
      (div_le_div_of_nonneg_right hxy hlam.le))
    (fun u hu ↦ hΦ.nonneg (div_nonneg hu hlam.le))
  rw [unitIcoMeasure_def, setIntegral_congr_set Ioo_ae_eq_Ico.symm] at hdom
  have hrew : ∀ (F : ℕ → ℝ) (j : Fin (J + 1)),
      (∑ i : Fin S.card, F (eS i).1 • coeff j i) = ∑ n ∈ S_of j, c n * F n := fun F j ↦ by
    rw [← Equiv.sum_comp eS.symm]
    simp_rw [show ∀ u : S, F (eS (eS.symm u)).1 • coeff j (eS.symm u) =
        if u.1 ∈ S_of j then c u.1 * F u.1 else 0 from fun u ↦ by
      simp only [coeff, Equiv.apply_symm_apply, smul_eq_mul]; split_ifs <;> ring]
    rw [sum_coe_sort S (fun n ↦ if n ∈ S_of j then c n * F n else 0), ← sum_filter,
      filter_mem_eq_inter, Finset.inter_eq_right.mpr (hS_of j)]
  have hL : ∀ x : ℝ, Φ_lam (⨆ j : Fin (J + 1), ‖∑ i : Fin S.card,
        prodSubset φ (A i) x • coeff j i‖) =
      Φ (|⨆ j : Fin (J + 1), (|∑ n ∈ S_of j, c n * prodSubset φ (dyadicSupport n) x|)| / lam) :=
    fun x ↦ by
      rw [abs_of_nonneg (nonneg_iSup_abs _)]; dsimp only [Φ_lam]; congr 2
      refine iSup_congr fun j ↦ ?_; rw [Real.norm_eq_abs]
      exact congrArg abs (hrew (fun n ↦ prodSubset φ (dyadicSupport n) x) j)
  have hR : ∀ x : ℝ, Φ_lam (⨆ j : Fin (J + 1), ‖∑ i : Fin S.card,
        walshFun (∑ k ∈ A i, 2 ^ k) x • coeff j i‖) =
      Φ (|⨆ j : Fin (J + 1), (|∑ n ∈ S_of j, c n * walshFun n x|)| / lam) := fun x ↦ by
    rw [abs_of_nonneg (nonneg_iSup_abs _)]; dsimp only [Φ_lam]; congr 2
    refine iSup_congr fun j ↦ ?_; rw [Real.norm_eq_abs]
    simp_rw [A, sum_two_pow_dyadicSupport]
    exact congrArg abs (hrew (fun n ↦ walshFun n x) j)
  simpa only [hL, hR] using hdom
private theorem chaos_family_trig_luxemburgNormUnit_le {Φ : ℝ → ℝ} (hΦ : IsPaperYoungFunction Φ)
    (S : Finset ℕ) (hS : ∀ n ∈ S, 1 ≤ n) (b_trig : ℕ → Bool) (α : ℕ → ℝ) (c : ℕ → ℝ) {J : ℕ}
    (S_of : Fin (J + 1) → Finset ℕ) (hS_of : ∀ j : Fin (J + 1), S_of j ⊆ S) :
    familyMaxNorm Φ S_of c (fun n x ↦ ∏ k ∈ dyadicSupport n, trigLac b_trig α k x) ≤
      familyMaxNorm Φ S_of c walshFun :=
  familyMaxNorm_prodSubset_le_walsh hΦ S hS (measurable_trigLacunary b_trig α)
    (abs_trigLacunary_le_one b_trig α) (isMultiplicativeSystem_trigLacunary b_trig α) c S_of hS_of
private theorem trig_decomp_luxemburgNormUnit_le {Φ : ℝ → ℝ} (hΦ : IsPaperYoungFunction Φ)
    (S : Finset ℕ) (hS : ∀ n ∈ S, 1 ≤ n) {ι : Type*} [Fintype ι] (b_of : ι → ℕ → Bool) (x₀ : ℝ)
    (c_of : ι → ℕ → ℝ) (B : ℕ → ℝ) (hcB : ∀ τ n, |c_of τ n| ≤ |B n|) {J : ℕ}
    (S_of : Fin (J + 1) → Finset ℕ) (hS_of : ∀ j, S_of j ⊆ S) (f : ℝ → ℝ) (hf_meas : Measurable f)
    (hf_le : ∀ x : ℝ, |f x| ≤ ∑ τ : ι, ⨆ j : Fin (J + 1), |∑ n ∈ S_of j, c_of τ n *
      ∏ k ∈ dyadicSupport n, trigLac (b_of τ) (fun _ ↦ x₀) k x|) :
    luxemburgNormUnit Φ f ≤ ∑ τ : ι, familyMaxNorm Φ S_of (c_of τ) walshFun :=
  (luxemburgNormUnit_le_sum_of_pointwise hΦ Finset.univ hf_meas
    (fun τ _ ↦ measurable_iSup_abs_sum S_of (c_of τ) _ fun _ ↦
      Finset.measurable_prod _ fun k _ ↦ measurable_trigLacunary (b_of τ) (fun _ ↦ x₀) k)
    (fun _ _ _ ↦ nonneg_iSup_abs _)
    (fun τ _ ↦ bdd_iSup_abs_sum S S_of hS_of (c_of τ) B (fun n _ ↦ hcB τ n) _ fun _ _ ↦
      abs_prodSubset_le_one (abs_trigLacunary_le_one (b_of τ) (fun _ ↦ x₀)) _ _)
    hf_le).trans (sum_le_sum fun τ _ ↦
      chaos_family_trig_luxemburgNormUnit_le hΦ S hS (b_of τ) (fun _ ↦ x₀) (c_of τ) S_of hS_of)
private theorem luxemburgNormUnit_family_walsh_even_weight_le {Φ : ℝ → ℝ}
    (hΦ : IsPaperYoungFunction Φ) (S : Finset ℕ) (hS : ∀ n ∈ S, 1 ≤ n ∧ dyadicWeight n ≤ 2)
    (b : ℕ → ℝ) {J : ℕ} (S_of : Fin (J + 1) → Finset ℕ) (hS_of : ∀ j, S_of j ⊆ S) :
    familyMaxNorm Φ S_of (fun n ↦ if dyadicWeight n = 2 then -b n else 0) walshFun ≤
      familyMaxNorm Φ S_of b walshFun := by
  let b₂ : ℕ → ℝ := fun n ↦ if dyadicWeight n = 2 then -b n else 0
  let N : ℕ := S.sup (fun n ↦ Nat.log 2 n + 1) + 1; have hSN := dyadicSupport_subset_range S
  refine luxemburgNormUnit_le_of_integral_le hΦ
    (measurable_iSup_abs_sum S_of b₂ _ measurable_walshFun).aestronglyMeasurable
    (measurable_iSup_abs_sum S_of b _ measurable_walshFun).aestronglyMeasurable
    (bdd_iSup_abs_sum S S_of hS_of b₂ b (fun n _ ↦ by dsimp [b₂]; split_ifs <;> simp) _
      fun n x ↦ by rw [abs_walshFun])
    (bdd_iSup_abs_sum S S_of hS_of b b (fun _ _ ↦ le_rfl) _ fun n x ↦ by rw [abs_walshFun])
    fun lam hlam ↦ ?_
  let idxFin : ℕ → Fin N := fun k ↦ ⟨min k (N - 1), by omega⟩
  have hidx_eq : ∀ n ∈ S, ∀ k ∈ dyadicSupport n, (idxFin k).1 = k := fun n hn k hk ↦ by
    have hkN : k < N := mem_range.mp (hSN n hn hk); simp [idxFin]; omega
  let fW : (ℕ → ℝ) → (Fin N → Bool) → Fin (J + 1) → ℝ := fun c ε j ↦
    ∑ n ∈ S_of j, c n * ∏ k ∈ dyadicSupport n, boolSign (ε (idxFin k))
  let evalW : (ℕ → ℝ) → (Fin N → Bool) → ℝ := fun c ε ↦ ⨆ j : Fin (J + 1), |fW c ε j|
  have hbridge : ∀ (c : ℕ → ℝ) (g : ℝ → ℝ),
      (∀ x : ℝ, g x = ⨆ j : Fin (J + 1), |∑ n ∈ S_of j, c n * walshFun n x|) →
      ∫ x in Ioo (0 : ℝ) 1, Φ (|g x| / lam) =
        (1 / (2 : ℝ) ^ N) * ∑ ε : Fin N → Bool, Φ (evalW c ε / lam) := by
    intro c g hg; let H : (Fin N → ℝ) → ℝ := fun v ↦
      Φ ((⨆ j : Fin (J + 1), |∑ n ∈ S_of j, c n * ∏ k ∈ dyadicSupport n, v (idxFin k)|) / lam)
    simp_rw [show ∀ x : ℝ, Φ (|g x| / lam) = H (fun k : Fin N ↦ rademacherFin N k x) from fun x ↦ by
      rw [abs_of_nonneg (by rw [hg]; exact nonneg_iSup_abs _), hg]; dsimp only [H]; congr 2
      refine iSup_congr fun j ↦ congrArg abs (sum_congr rfl fun n hn ↦ ?_)
      rw [walshFun_eq_prod_dyadicSupport]; congr 1; refine prod_congr rfl fun k hk ↦ ?_
      dsimp only [rademacherFin]; rw [hidx_eq n (hS_of j hn) k hk]]
    exact integral_rademacher_comp_eq_finBool N H
  rw [hbridge b₂ _ (fun _ ↦ rfl), hbridge b _ (fun _ ↦ rfl)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  let negInv : (Fin N → Bool) ≃ (Fin N → Bool) :=
    ⟨fun ε k ↦ !ε k, fun ε k ↦ !ε k, fun ε ↦ by ext k; simp, fun ε ↦ by ext k; simp⟩
  have hpt_ε : ∀ ε : Fin N → Bool, Φ (evalW b₂ ε / lam) ≤
      (1 / 2 : ℝ) * Φ (evalW b ε / lam) + (1 / 2 : ℝ) * Φ (evalW b (negInv ε) / lam) := by
    intro ε; have henn : ∀ c' ε', 0 ≤ evalW c' ε' := fun _ _ ↦ nonneg_iSup_abs _
    have heval_le : evalW b₂ ε ≤ (1 / 2 : ℝ) * evalW b ε + (1 / 2 : ℝ) * evalW b (negInv ε) := by
      refine ciSup_le fun j ↦ ?_
      rw [show fW b₂ ε j = -(1 / 2 : ℝ) * (fW b ε j + fW b (negInv ε) j) by
          dsimp only [fW]; rw [← sum_add_distrib, mul_sum]; refine sum_congr rfl fun n hn ↦ ?_
          have hnS := hS n (hS_of j hn)
          have hneg : (∏ k ∈ dyadicSupport n, boolSign ((negInv ε) (idxFin k))) = (-1 : ℝ) ^
              (dyadicSupport n).card * ∏ k ∈ dyadicSupport n, boolSign (ε (idxFin k)) := by
            simp_rw [show ∀ k, boolSign ((negInv ε) (idxFin k)) = -1 * boolSign (ε (idxFin k)) from
              fun k ↦ by dsimp only [negInv]; cases hε : ε (idxFin k) <;> simp [hε]]
            rw [prod_mul_distrib, prod_const]
          have hne0 : dyadicWeight n ≠ 0 := mt dyadicWeight_eq_zero_iff.mp (by omega)
          rw [hneg]; rcases (by omega : dyadicWeight n = 1 ∨ dyadicWeight n = 2) with hw1 | hw2
          · have hc1 : (dyadicSupport n).card = 1 := hw1
            simp only [b₂, hw1, Nat.reduceEqDiff, ↓reduceIte, hc1, pow_one, zero_mul]; ring
          · have hc2 : (dyadicSupport n).card = 2 := hw2
            simp only [b₂, hw2, ↓reduceIte, hc2, neg_one_sq, one_mul]; ring,
        abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      exact (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num)).trans
        ((mul_le_mul_of_nonneg_left (add_le_add
          (le_ciSup (f := fun j ↦ |fW b ε j|) (finite_range _).bddAbove j)
          (le_ciSup (f := fun j ↦ |fW b (negInv ε) j|) (finite_range _).bddAbove j))
          (by norm_num)).trans_eq (by ring))
    have hc := hΦ.convexOn.2 (mem_Ici.mpr (div_nonneg (henn b ε) hlam.le))
      (mem_Ici.mpr (div_nonneg (henn b (negInv ε)) hlam.le))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hc; exact (hΦ.monotoneOn (div_nonneg (henn b₂ ε) hlam.le)
      (add_nonneg (mul_nonneg (by norm_num) (div_nonneg (henn b ε) hlam.le))
        (mul_nonneg (by norm_num) (div_nonneg (henn b (negInv ε)) hlam.le)))
      (by convert div_le_div_of_nonneg_right heval_le hlam.le using 1; ring)).trans hc
  exact (sum_le_sum fun ε _ ↦ hpt_ε ε).trans_eq (by
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, Equiv.sum_comp negInv (fun ε ↦ Φ (evalW b ε / lam))]
    ring)
private theorem trig_subsystem_family_luxemburgNormUnit_le {Φ : ℝ → ℝ}
    (hΦ : IsPaperYoungFunction Φ) {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2) (S : Finset ℕ)
    (hS : ∀ n ∈ S, 1 ≤ n ∧ dyadicWeight n ≤ d) (b : ℕ → ℝ) (x₀ : ℝ)
    {J : ℕ} (S_of : Fin (J + 1) → Finset ℕ) (hS_of : ∀ j, S_of j ⊆ S) :
    familyMaxNorm Φ S_of b (fun n x ↦ dyadicCos n x₀ x) ≤
      (2 : ℝ) ^ (d - 1) * familyMaxNorm Φ S_of b walshFun := by
  let coeffFn : (Fin (d - 1) → Bool) → ℕ → ℝ :=
    fun τ n ↦ if n ∈ S then b n * smallDimTrigCoeff d (dyadicSupport n) τ else 0
  refine (trig_decomp_luxemburgNormUnit_le hΦ S (fun n hn ↦ (hS n hn).1)
    (fun τ _ ↦ globalTrigFlag d τ) x₀ coeffFn b (fun τ n ↦ by
      dsimp only [coeffFn]; split_ifs
      · exact (abs_mul _ _).trans_le (mul_le_of_le_one_right (abs_nonneg _)
          (by dsimp only [smallDimTrigCoeff]; split_ifs <;> norm_num))
      · simp) S_of hS_of _ (measurable_iSup_abs_sum S_of b _ fun _ ↦
      Real.measurable_cos.comp (measurable_const.mul (measurable_id.add_const x₀)))
    fun x ↦ ?_).trans ?_
  · rw [abs_of_nonneg (nonneg_iSup_abs _)]; refine ciSup_le fun j ↦ ?_
    simp only [Function.comp_apply, Pi.mul_apply, id_eq]
    rw [show (∑ n ∈ S_of j, b n * dyadicCos n x₀ x) = ∑ τ : Fin (d - 1) → Bool,
        ∑ n ∈ S_of j, coeffFn τ n *
          ∏ k ∈ dyadicSupport n, trigLac (fun _ ↦ globalTrigFlag d τ) (fun _ ↦ x₀) k x by
      rw [sum_comm]; refine sum_congr rfl fun n hn ↦ ?_; have hnS := hS_of j hn
      have hn_eq : (n : ℝ) * (x + x₀) = ∑ k ∈ dyadicSupport n, (2 : ℝ) ^ k * (x + x₀) := by
        conv_lhs => rw [← sum_two_pow_dyadicSupport n]
        push_cast; rw [sum_mul]
      dsimp only [dyadicCos, trigLac]
      rw [mul_assoc (2 * Real.pi), hn_eq, cos_two_pi_dyadic_sum_eq_sum_le_two hd1 hd2
        (dyadicSupport n) (dyadicSupport_nonempty_of_pos (hS n hnS).1) (hS n hnS).2
        (fun _ ↦ x₀) x, mul_sum]
      exact sum_congr rfl fun τ _ ↦ by simp only [coeffFn, hnS, ↓reduceIte]; ring]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun τ _ ↦
      le_ciSup (f := fun j : Fin (J + 1) ↦ |∑ n ∈ S_of j, coeffFn τ n *
        ∏ k ∈ dyadicSupport n, trigLac (fun _ ↦ globalTrigFlag d τ) (fun _ ↦ x₀) k x|)
        (finite_range _).bddAbove j)
  · refine (sum_le_sum (g := fun _ ↦ familyMaxNorm Φ S_of b walshFun) fun τ _ ↦ ?_).trans_eq
      (by simp [nsmul_eq_mul, Fintype.card_bool])
    cases hflag : globalTrigFlag d τ
    · rw [show familyMaxNorm Φ S_of (coeffFn τ) walshFun =
        familyMaxNorm Φ S_of (fun n ↦ if dyadicWeight n = 2 then -b n else 0) walshFun by
        dsimp only [familyMaxNorm]; congr 1; ext x; refine iSup_congr fun j ↦ congrArg abs
          (sum_congr rfl fun n hn ↦ ?_)
        have hnS := hS n (hS_of j hn); have hne0 : dyadicWeight n ≠ 0 :=
          mt dyadicWeight_eq_zero_iff.mp (by omega); dsimp only [coeffFn, smallDimTrigCoeff]
        rcases (by omega : dyadicWeight n = 1 ∨ dyadicWeight n = 2) with hw1 | hw2
        · have hc1 : (dyadicSupport n).card = 1 := hw1; simp [hS_of j hn, hc1, hflag, hw1]
        · have hc2 : (dyadicSupport n).card = 2 := hw2; simp [hS_of j hn, hc2, hflag, hw2]]
      exact luxemburgNormUnit_family_walsh_even_weight_le hΦ S
        (fun n hn ↦ ⟨(hS n hn).1, (hS n hn).2.trans hd2⟩) b S_of hS_of
    · rw [show familyMaxNorm Φ S_of (coeffFn τ) walshFun = familyMaxNorm Φ S_of b walshFun by
        dsimp only [familyMaxNorm]; congr 1; ext x; refine iSup_congr fun j ↦ congrArg abs
          (sum_congr rfl fun n hn ↦ by
            dsimp [coeffFn, smallDimTrigCoeff]; simp [hS_of j hn, hflag])]
private theorem measurable_unit_sum (S : Finset ℕ) (b : ℕ → ℝ) (f : ℕ → ℝ → ℝ)
    (hf : ∀ n, Measurable (f n)) : Measurable (fun x ↦ ∑ n ∈ S, b n * f n x) :=
  measurable_sum _ fun n _ ↦ measurable_const.mul (hf n)
private theorem bdd_unit_sum (S : Finset ℕ) (b : ℕ → ℝ) (f : ℕ → ℝ → ℝ) (hf : ∀ n x, |f n x| ≤ 1) :
    ∃ M : ℝ, ∀ᵐ x ∂unitVol, |∑ n ∈ S, b n * f n x| ≤ M :=
  ⟨∑ n ∈ S, |b n|, Eventually.of_forall fun _ ↦ (abs_sum_le_sum_abs _ _).trans (sum_le_sum
    fun n _ ↦ (abs_mul _ _).trans_le (mul_le_of_le_one_right (abs_nonneg _) (hf n _)))⟩
private lemma luxemburgNormUnit_sum_le_of_familyMaxNorm {Φ : ℝ → ℝ} (hΦ : IsPaperYoungFunction Φ)
    (S : Finset ℕ) (b x_shift : ℕ → ℝ) (C : ℝ)
    (h : familyMaxNorm Φ (fun _ : Fin 1 ↦ S) b (fun n x ↦ dyadicCos n (x_shift n) x) ≤
      C * familyMaxNorm Φ (fun _ : Fin 1 ↦ S) b walshFun) :
    luxemburgNormUnit Φ (fun x ↦
        ∑ n ∈ S, b n * Real.cos (2 * Real.pi * (n : ℝ) * (x + x_shift n))) ≤
      C * luxemburgNormUnit Φ (fun x ↦ ∑ n ∈ S, b n * walshFun n x) := by
  simp only [familyMaxNorm, dyadicCos, ciSup_const] at h
  rw [luxemburgNormUnit_abs_eq hΦ
        (measurable_unit_sum S b (fun n x ↦ dyadicCos n (x_shift n) x) fun n ↦
          Real.measurable_cos.comp (measurable_const.mul (measurable_id.add_const (x_shift n))))
        (bdd_unit_sum S b _ fun _ _ ↦ Real.abs_cos_le_one _),
      luxemburgNormUnit_abs_eq hΦ (measurable_unit_sum S b _ measurable_walshFun)
        (bdd_unit_sum S b _ fun _ _ ↦ by rw [abs_walshFun])] at h
  exact h

/-- **Corollary 3.1 (Eq. (3.3))** for maximal partial sums when `1 ≤ d ≤ 2` and constant
phase shift `x₀ : ℝ`, achieving the sharp `2 ^ (d - 1)` constant. -/
theorem trig_subsystem_max_luxemburgNormUnit_le {Φ : ℝ → ℝ} (hΦ : IsPaperYoungFunction Φ)
    {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2) (S : Finset ℕ)
    (hS : ∀ n ∈ S, 1 ≤ n ∧ dyadicWeight n ≤ d) (b : ℕ → ℝ) (x₀ : ℝ) (M : ℕ) :
    luxemburgNormUnit Φ (fun x ↦ ⨆ m : Fin (M + 1),
        |∑ n ∈ S.filter (· ≤ m.1), b n * Real.cos (2 * Real.pi * (n : ℝ) * (x + x₀))|) ≤
      (2 : ℝ) ^ (d - 1) * luxemburgNormUnit Φ (fun x ↦ ⨆ m : Fin (M + 1),
        |∑ n ∈ S.filter (· ≤ m.1), b n * walshFun n x|) :=
  trig_subsystem_family_luxemburgNormUnit_le hΦ hd1 hd2 S hS b x₀
    (fun m : Fin (M + 1) ↦ S.filter (· ≤ m.1)) (fun _ ↦ filter_subset _ _)

/-- **Corollary 3.1 (Eq. (3.2))** for trigonometric subsystems when `1 ≤ d ≤ 2` and constant
phase shift `x₀ : ℝ`, achieving the sharp `2 ^ (d - 1)` constant. -/
theorem trig_subsystem_luxemburgNormUnit_le {Φ : ℝ → ℝ} (hΦ : IsPaperYoungFunction Φ)
    {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2) (S : Finset ℕ)
    (hS : ∀ n ∈ S, 1 ≤ n ∧ dyadicWeight n ≤ d) (b : ℕ → ℝ) (x₀ : ℝ) :
    luxemburgNormUnit Φ (fun x ↦ ∑ n ∈ S, b n * Real.cos (2 * Real.pi * (n : ℝ) * (x + x₀))) ≤
      (2 : ℝ) ^ (d - 1) * luxemburgNormUnit Φ (fun x ↦ ∑ n ∈ S, b n * walshFun n x) :=
  luxemburgNormUnit_sum_le_of_familyMaxNorm hΦ S b (fun _ ↦ x₀) ((2 : ℝ) ^ (d - 1))
    (trig_subsystem_family_luxemburgNormUnit_le hΦ hd1 hd2 S hS b x₀ (J := 0) (fun _ ↦ S)
      (fun _ ↦ Subset.refl S))
private theorem trig_subsystem_family_dyadicWeight_le_one {Φ : ℝ → ℝ} (hΦ : IsPaperYoungFunction Φ)
    (S : Finset ℕ) (hS : ∀ n ∈ S, 1 ≤ n ∧ dyadicWeight n ≤ 1) (b x_shift : ℕ → ℝ)
    {J : ℕ} (S_of : Fin (J + 1) → Finset ℕ) (hS_of : ∀ j, S_of j ⊆ S) :
    familyMaxNorm Φ S_of b (fun n x ↦ dyadicCos n (x_shift n) x) ≤
      familyMaxNorm Φ S_of b walshFun := by
  let α : ℕ → ℝ := fun k ↦ x_shift (2 ^ k)
  have hterm : ∀ n ∈ S, ∀ x : ℝ,
      ∏ k ∈ dyadicSupport n, trigLac (fun _ ↦ true) α k x = dyadicCos n (x_shift n) x := by
    intro n hn x
    have hc1 : (dyadicSupport n).card = 1 := by
      have hpos := card_pos.mpr (dyadicSupport_nonempty_of_pos (hS n hn).1)
      have hle : (dyadicSupport n).card ≤ 1 := (hS n hn).2
      omega
    obtain ⟨k₀, hk₀⟩ := card_eq_one.mp hc1
    have hn_eq : n = 2 ^ k₀ := by
      have hsum := sum_two_pow_dyadicSupport n
      rw [hk₀, sum_singleton] at hsum; exact hsum.symm
    rw [hk₀, Finset.prod_singleton, hn_eq]; simp [trigLac, α, dyadicCos, mul_assoc]
  have hdom := chaos_family_trig_luxemburgNormUnit_le hΦ S (fun n hn ↦ (hS n hn).1)
    (fun _ ↦ true) α b S_of hS_of
  refine le_of_eq_of_le (by
    dsimp only [familyMaxNorm]; congr 1; ext x
    exact iSup_congr fun j ↦ congrArg abs
      (sum_congr rfl fun n hn ↦ congrArg (b n * ·) (hterm n (hS_of j hn) x).symm)) hdom

/-- **Corollary 3.1 (Eq. (3.3)) at `d = 1` with arbitrary index-dependent phase shifts**:
for any subset `S` of powers of two (`1 ≤ n`, `dyadicWeight n ≤ 1`) and arbitrary shifts
`x_shift : ℕ → ℝ`, maximal lacunary cosine partial sums are dominated with sharp constant `1`. -/
theorem trig_subsystem_max_luxemburgNormUnit_le_of_dyadicWeight_le_one {Φ : ℝ → ℝ}
    (hΦ : IsPaperYoungFunction Φ) (S : Finset ℕ) (hS : ∀ n ∈ S, 1 ≤ n ∧ dyadicWeight n ≤ 1)
    (b x_shift : ℕ → ℝ) (M : ℕ) :
    luxemburgNormUnit Φ (fun x ↦ ⨆ m : Fin (M + 1),
        |∑ n ∈ S.filter (· ≤ m.1), b n * Real.cos (2 * Real.pi * (n : ℝ) * (x + x_shift n))|) ≤
      luxemburgNormUnit Φ (fun x ↦ ⨆ m : Fin (M + 1),
        |∑ n ∈ S.filter (· ≤ m.1), b n * walshFun n x|) :=
  trig_subsystem_family_dyadicWeight_le_one hΦ S hS b x_shift
    (fun m : Fin (M + 1) ↦ S.filter (· ≤ m.1)) (fun _ ↦ filter_subset _ _)

/-- **Corollary 3.1 (Eq. (3.2)) at `d = 1` with arbitrary index-dependent phase shifts**:
for any subset `S` of powers of two (`1 ≤ n`, `dyadicWeight n ≤ 1`) and arbitrary shifts
`x_shift : ℕ → ℝ`, lacunary cosine sums are dominated with sharp constant `1`. -/
theorem trig_subsystem_luxemburgNormUnit_le_of_dyadicWeight_le_one {Φ : ℝ → ℝ}
    (hΦ : IsPaperYoungFunction Φ) (S : Finset ℕ) (hS : ∀ n ∈ S, 1 ≤ n ∧ dyadicWeight n ≤ 1)
    (b x_shift : ℕ → ℝ) :
    luxemburgNormUnit Φ (fun x ↦
        ∑ n ∈ S, b n * Real.cos (2 * Real.pi * (n : ℝ) * (x + x_shift n))) ≤
      luxemburgNormUnit Φ (fun x ↦ ∑ n ∈ S, b n * walshFun n x) := by
  simpa only [one_mul] using luxemburgNormUnit_sum_le_of_familyMaxNorm hΦ S b x_shift 1
    (by
      simpa only [one_mul] using
        trig_subsystem_family_dyadicWeight_le_one hΦ S hS b x_shift (J := 0) (fun _ ↦ S)
          (fun _ ↦ Subset.refl S))

private def indexShiftTrigS6 : Finset ℕ :=
  {1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 16, 17, 18, 20, 24, 32, 33, 34, 36, 40, 48}
private def indexShiftTrigSignInt (n : ℕ) : ℤ :=
  if n ∈ ({1, 3, 6, 9, 10, 24, 36, 40, 48} : Finset ℕ) then 1 else -1
private noncomputable abbrev indexShiftTrigShift (n : ℕ) : ℝ :=
  if 0 < indexShiftTrigSignInt n then 0 else 1 / (2 * (n : ℝ))
private theorem dyadicSupport_eq_filter_range6 {n : ℕ} (hn : n < 64) :
    dyadicSupport n = (Finset.range 6).filter (fun k ↦ (n / 2 ^ k) % 2 = 1) := by
  ext k; simp only [dyadicSupport_def, mem_filter, Finset.mem_range]
  refine ⟨fun ⟨_, hmod⟩ ↦ ⟨?_, hmod⟩, fun ⟨_, hmod⟩ ↦ ⟨?_, hmod⟩⟩
  · by_contra hk6; have hlt : n < 2 ^ k := lt_of_lt_of_le hn
      (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) (Nat.le_of_not_lt hk6))
    rw [Nat.div_eq_of_lt hlt] at hmod; simp at hmod
  · have hdiv_pos : 0 < n / 2 ^ k := by by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at hmod
    have hle : 2 ^ k ≤ n := by
      simpa using (Nat.le_div_iff_mul_le (Nat.two_pow_pos k)).mp (Nat.succ_le_of_lt hdiv_pos)
    exact Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by omega) hle)
private theorem indexShiftTrigS6_lt64 : ∀ n ∈ indexShiftTrigS6, n < 64 := by decide
private theorem indexShiftTrigS6_mem (n : ℕ) (hn : n ∈ indexShiftTrigS6) :
    1 ≤ n ∧ dyadicWeight n ≤ 2 := by
  have hall : ∀ m ∈ indexShiftTrigS6,
      1 ≤ m ∧ ((Finset.range 6).filter (fun k ↦ (m / 2 ^ k) % 2 = 1)).card ≤ 2 := by decide
  rw [dyadicWeight_def, dyadicSupport_eq_filter_range6 (indexShiftTrigS6_lt64 n hn)]
  exact hall n hn
private def indexShiftTrigList : List ℕ :=
  [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 16, 17, 18, 20, 24, 32, 33, 34, 36, 40, 48]
private def indexShiftTerm6 (b0 b1 b2 b3 b4 b5 : Bool) (n : ℕ) : ℤ :=
  let s : Bool → ℤ := fun b ↦ if b then 1 else -1
  let bit : ℕ → Bool → ℤ := fun k b ↦ if (n / 2 ^ k) % 2 = 1 then s b else 1
  (if n ∈ ([1, 3, 6, 9, 10, 24, 36, 40, 48] : List ℕ) then (1 : ℤ) else -1) *
    (bit 0 b0 * bit 1 b1 * bit 2 b2 * bit 3 b3 * bit 4 b4 * bit 5 b5)
private theorem indexShiftTrigList_nodup : indexShiftTrigList.Nodup := by decide
private theorem indexShiftTrigS6_filter_eq_take :
    ∀ m : Fin 49, ∃ k : Fin 22,
      indexShiftTrigS6.filter (· ≤ m.1) = (indexShiftTrigList.take k.1).toFinset := by decide
private def checkPrefixBounds (f : ℕ → ℤ) : ℤ → List ℕ → Bool
  | acc, [] => decide (-9 ≤ acc ∧ acc ≤ 9)
  | acc, a :: L => decide (-9 ≤ acc ∧ acc ≤ 9) && checkPrefixBounds f (acc + f a) L
private theorem indexShiftTrigList_scanl_ok :
    ∀ b0 b1 b2 b3 b4 b5 : Bool,
      checkPrefixBounds (indexShiftTerm6 b0 b1 b2 b3 b4 b5) 0 indexShiftTrigList = true := by
  decide
private theorem checkPrefixBounds_take (f : ℕ → ℤ) :
    ∀ (L : List ℕ) (acc : ℤ),
      checkPrefixBounds f acc L = true →
      ∀ k : ℕ, -9 ≤ acc + ((L.take k).map f).sum ∧ acc + ((L.take k).map f).sum ≤ 9
  | [], acc, h, _ => by simpa [checkPrefixBounds] using h
  | a :: L, acc, h, 0 => by
      simp only [checkPrefixBounds, Bool.and_eq_true, decide_eq_true_eq] at h; simpa using h.1
  | a :: L, acc, h, k + 1 => by
      simp only [checkPrefixBounds, Bool.and_eq_true, decide_eq_true_eq] at h
      simpa [add_assoc] using checkPrefixBounds_take f L (acc + f a) h.2 k
private theorem indexShiftTrigS6_walsh_partial_le (m : Fin 49) (x : ℝ) :
    |∑ n ∈ indexShiftTrigS6.filter (· ≤ m.1),
      (indexShiftTrigSignInt n : ℝ) * walshFun n x| ≤ 9 := by
  let b : ℕ → Bool := fun k ↦ decide (rademacherFun (k + 1) x = 1)
  have hr : ∀ k : ℕ, rademacherFun (k + 1) x = if b k then (1 : ℝ) else -1 := fun k ↦ by
    rcases eq_or_eq_neg_of_abs_eq (abs_rademacherFun (k + 1) x) with h1 | hneg <;> simp [b, *]
  have hsgn_eq : ∀ n : ℕ, indexShiftTrigSignInt n =
      if n ∈ ([1, 3, 6, 9, 10, 24, 36, 40, 48] : List ℕ) then (1 : ℤ) else -1 := fun n ↦ by
    simp [indexShiftTrigSignInt]
  have hterm : ∀ n ∈ indexShiftTrigS6.filter (· ≤ m.1),
      (indexShiftTrigSignInt n : ℝ) * walshFun n x =
        (indexShiftTerm6 (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) n : ℝ) := fun n hn ↦ by
    rw [hsgn_eq, walshFun_eq_prod_dyadicSupport,
      dyadicSupport_eq_filter_range6 (indexShiftTrigS6_lt64 n (mem_filter.mp hn).1),
      Finset.prod_filter]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, hr, indexShiftTerm6]
    push_cast; rfl
  obtain ⟨k, hk⟩ := indexShiftTrigS6_filter_eq_take m
  have hbound : |((indexShiftTrigList.take k.1).map
      (indexShiftTerm6 (b 0) (b 1) (b 2) (b 3) (b 4) (b 5))).sum| ≤ 9 := by
    refine abs_le.mpr ?_
    simpa using checkPrefixBounds_take (indexShiftTerm6 (b 0) (b 1) (b 2) (b 3) (b 4) (b 5))
      indexShiftTrigList 0
      (indexShiftTrigList_scanl_ok (b 0) (b 1) (b 2) (b 3) (b 4) (b 5)) k.1
  rw [sum_congr rfl hterm, hk,
    List.sum_toFinset _ (indexShiftTrigList_nodup.sublist (List.take_sublist _ _))]
  have hcast : ((indexShiftTrigList.take k.1).map
      (fun n ↦ (indexShiftTerm6 (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) n : ℝ))).sum =
      (((indexShiftTrigList.take k.1).map
        (indexShiftTerm6 (b 0) (b 1) (b 2) (b 3) (b 4) (b 5))).sum : ℝ) := by
    rw [Int.cast_list_sum, List.map_map]; rfl
  rw [hcast, ← Int.cast_abs]
  exact_mod_cast hbound
private theorem one_sub_sq_div_two_le_cos {t : ℝ} (ht : 0 ≤ t) : 1 - t ^ 2 / 2 ≤ Real.cos t := by
  have hsin : ∀ u : ℝ, 0 ≤ u → Real.sin u ≤ u := fun u hu ↦ by
    have h1 : ∫ s in (0 : ℝ)..u, Real.cos s ∂volume = Real.sin u := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ Real.hasDerivAt_sin s)
        (Real.continuous_cos.intervalIntegrable 0 u), Real.sin_zero, sub_zero]
    have h2 : ∫ _ in (0 : ℝ)..u, (1 : ℝ) ∂volume = u := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
    have hle0 : ∫ s in (0 : ℝ)..u, Real.cos s ∂volume ≤ ∫ _ in (0 : ℝ)..u, (1 : ℝ) ∂volume :=
      intervalIntegral.integral_mono_on hu (Real.continuous_cos.intervalIntegrable 0 u)
        (continuous_const.intervalIntegrable 0 u) fun s _ ↦ Real.cos_le_one s
    linarith
  have hcos : ∫ u in (0 : ℝ)..t, Real.sin u ∂volume = 1 - Real.cos t := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ ↦ (Real.hasDerivAt_cos u).neg.congr_deriv (neg_neg _))
      (Real.continuous_sin.intervalIntegrable 0 t)]
    simp [Pi.neg_apply, sub_eq_add_neg, add_comm]
  have hid : ∫ u in (0 : ℝ)..t, u ∂volume = t ^ 2 / 2 := by
    have hd : ∀ u ∈ uIcc (0 : ℝ) t, HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) u u := fun u _ ↦ by
      simpa [sq, two_mul] using ((hasDerivAt_id u).mul (hasDerivAt_id u)).div_const 2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (continuous_id.intervalIntegrable 0 t)]
    ring
  have hle : ∫ u in (0 : ℝ)..t, Real.sin u ∂volume ≤ ∫ u in (0 : ℝ)..t, u ∂volume :=
    intervalIntegral.integral_mono_on ht (Real.continuous_sin.intervalIntegrable 0 t)
      (continuous_id.intervalIntegrable 0 t) fun u hu ↦ hsin u hu.1
  linarith
private theorem continuous_finsetSum_real {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp only [sum_insert ha]
    exact (hf a (mem_insert_self a s)).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))
private theorem indexShiftTrigS6_cos_sum_lower {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 1024) :
    (20.79 : ℝ) ≤ ∑ n ∈ indexShiftTrigS6, (indexShiftTrigSignInt n : ℝ) *
      Real.cos (2 * Real.pi * (n : ℝ) * (x + indexShiftTrigShift n)) := by
  have hterm : ∀ n ∈ indexShiftTrigS6, (indexShiftTrigSignInt n : ℝ) *
      Real.cos (2 * Real.pi * (n : ℝ) * (x + indexShiftTrigShift n)) =
      Real.cos (2 * Real.pi * (n : ℝ) * x) := fun n hn ↦ by
    have hn1 := (indexShiftTrigS6_mem n hn).1
    have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [indexShiftTrigShift, indexShiftTrigSignInt]
    by_cases hmem : n ∈ ({1, 3, 6, 9, 10, 24, 36, 40, 48} : Finset ℕ)
    · simp [hmem]
    · simp only [hmem, ↓reduceIte, show ¬ ((0 : ℤ) < -1) by omega, Int.cast_neg, Int.cast_one]
      rw [show 2 * Real.pi * (n : ℝ) * (x + 1 / (2 * (n : ℝ))) =
        2 * Real.pi * (n : ℝ) * x + Real.pi by field_simp [hne], Real.cos_add_pi]; ring
  rw [sum_congr rfl fun n hn ↦ hterm n hn]
  have hlow : ∀ n ∈ indexShiftTrigS6,
      1 - 2 * Real.pi ^ 2 * x ^ 2 * (n : ℝ) ^ 2 ≤ Real.cos (2 * Real.pi * (n : ℝ) * x) :=
    fun n _ ↦ by
      linarith [one_sub_sq_div_two_le_cos (by positivity : 0 ≤ 2 * Real.pi * (n : ℝ) * x),
        show (2 * Real.pi * (n : ℝ) * x) ^ 2 / 2 = 2 * Real.pi ^ 2 * x ^ 2 * (n : ℝ) ^ 2 by ring]
  have hcard : (indexShiftTrigS6.card : ℝ) = 21 := by exact_mod_cast (by decide : _ = 21)
  have hsum_sq : (∑ n ∈ indexShiftTrigS6, (n : ℝ) ^ 2) = 10794 := by
    exact_mod_cast (by decide : ∑ n ∈ indexShiftTrigS6, n ^ 2 = 10794)
  have hsum_le := sum_le_sum hlow
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hcard, mul_one, ← mul_sum, hsum_sq] at hsum_le
  have hpx : Real.pi ^ 2 * x ^ 2 ≤ (3.15 : ℝ) ^ 2 * (1 / 1024 : ℝ) ^ 2 := mul_le_mul
    (by nlinarith [Real.pi_lt_d2, Real.pi_pos]) (by nlinarith) (sq_nonneg x) (by norm_num)
  linarith
private theorem indexShiftTrigS6_walsh_max_norm_le :
    luxemburgNormUnit (fun t ↦ t ^ (50 : ℝ)) (fun x ↦ ⨆ m : Fin 49,
      |∑ n ∈ indexShiftTrigS6.filter (· ≤ m.1),
        (indexShiftTrigSignInt n : ℝ) * walshFun n x|) ≤ 9 := by
  let b : ℕ → ℝ := fun n ↦ (indexShiftTrigSignInt n : ℝ)
  let S_of : Fin 49 → Finset ℕ := fun m ↦ indexShiftTrigS6.filter (· ≤ m.1)
  have hW_meas := measurable_iSup_abs_sum S_of b walshFun measurable_walshFun
  have hW_bdd := bdd_iSup_abs_sum indexShiftTrigS6 S_of (fun _ ↦ filter_subset _ _) b b
    (fun _ _ ↦ le_rfl) walshFun fun _ _ ↦ by rw [abs_walshFun]
  rw [luxemburgNormUnit_rpow (by norm_num) hW_meas.aestronglyMeasurable hW_bdd]
  have hpt : ∀ x : ℝ, |⨆ m : Fin 49, (|∑ n ∈ S_of m, b n * walshFun n x|)| ^ (50 : ℝ) ≤
      (9 : ℝ) ^ (50 : ℝ) := fun x ↦ by
    rw [abs_of_nonneg (nonneg_iSup_abs _)]; exact Real.rpow_le_rpow (nonneg_iSup_abs _)
      (ciSup_le fun m ↦ indexShiftTrigS6_walsh_partial_le m x) (by norm_num)
  have hint_le : ∫ x in Ioo (0 : ℝ) 1,
      |⨆ m : Fin 49, (|∑ n ∈ S_of m, b n * walshFun n x|)| ^ (50 : ℝ) ≤ (9 : ℝ) ^ (50 : ℝ) :=
    (integral_mono
      ((integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := (9 : ℝ) ^ (50 : ℝ))).mono'
        (Continuous.rpow_const continuous_abs (fun _ ↦ Or.inr (by norm_num))
          |>.comp_aestronglyMeasurable hW_meas.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]; exact hpt x))
      (integrableOn_const (hs := measure_Ioo_lt_top.ne)) hpt).trans_eq (by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]; simp)
  exact (Real.rpow_le_rpow (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦
    Real.rpow_nonneg (abs_nonneg _) _) hint_le (by norm_num)).trans_eq
    (by rw [← Real.rpow_mul (by norm_num)]; norm_num)
private theorem indexShiftTrigS6_cos_norm_gt :
    18 < luxemburgNormUnit (fun t ↦ t ^ (50 : ℝ)) (fun x ↦ ∑ n ∈ indexShiftTrigS6,
      (indexShiftTrigSignInt n : ℝ) *
        Real.cos (2 * Real.pi * (n : ℝ) * (x + indexShiftTrigShift n))) := by
  let b : ℕ → ℝ := fun n ↦ (indexShiftTrigSignInt n : ℝ)
  let T : ℝ → ℝ := fun x ↦
    ∑ n ∈ indexShiftTrigS6, b n * Real.cos (2 * Real.pi * (n : ℝ) * (x + indexShiftTrigShift n))
  have hT_cont : Continuous T := continuous_finsetSum_real indexShiftTrigS6 fun n _ ↦
    continuous_const.mul
      (Real.continuous_cos.comp (continuous_const.mul (continuous_id.add_const _)))
  rw [luxemburgNormUnit_rpow (by norm_num) hT_cont.measurable.aestronglyMeasurable
    (bdd_unit_sum indexShiftTrigS6 b _ fun _ _ ↦ Real.abs_cos_le_one _)]
  have hsub_int : (1 / 1024 : ℝ) * (20.79 : ℝ) ^ (50 : ℝ) ≤
      ∫ x in Ioo (0 : ℝ) 1, |T x| ^ (50 : ℝ) := by
    rw [show (1 / 1024 : ℝ) * (20.79 : ℝ) ^ (50 : ℝ) =
        ∫ _ in Ioo (0 : ℝ) (1 / 1024), (20.79 : ℝ) ^ (50 : ℝ) by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num)]; simp]
    have hint_T : IntegrableOn (fun x ↦ |T x| ^ (50 : ℝ)) (Ioo 0 1) volume :=
      integrableOn_Ioo_of_continuous
        (Continuous.rpow_const hT_cont.norm fun _ ↦ Or.inr (by norm_num))
    have hsub : Ioo (0 : ℝ) (1 / 1024) ⊆ Ioo (0 : ℝ) 1 :=
      fun _ hx ↦ ⟨hx.1, hx.2.trans (by norm_num)⟩
    exact (setIntegral_mono_on (integrableOn_const (hs := measure_Ioo_lt_top.ne))
      (hint_T.mono_set hsub) measurableSet_Ioo fun x hx ↦
        Real.rpow_le_rpow (by norm_num)
          ((indexShiftTrigS6_cos_sum_lower hx.1.le hx.2.le).trans (le_abs_self (T x)))
          (by norm_num)).trans
      (setIntegral_mono_set hint_T
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
          (Eventually.of_forall hsub))
  have hnum : (18 : ℝ) ^ (50 : ℝ) < (1 / 1024 : ℝ) * (20.79 : ℝ) ^ (50 : ℝ) := by
    rw [show (50 : ℝ) = ((50 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]; norm_num
  exact (show (18 : ℝ) = ((18 : ℝ) ^ (50 : ℝ)) ^ (1 / (50 : ℝ)) by
    rw [← Real.rpow_mul (by norm_num)]; norm_num).trans_lt
    (Real.rpow_lt_rpow (by positivity) (hnum.trans_le hsub_int) (by norm_num))
private theorem indexShiftTrigS6_filter_48 :
    indexShiftTrigS6.filter (· ≤ 48) = indexShiftTrigS6 := by decide

/-- **Counterexample for Corollary 3.1 (Eq. (3.2)) with index-dependent shifts**: For `d = 2`,
allowing index-dependent phase shifts `x_n` invalidates Eq. (3.2) (`|S| = 21`,
`Φ(t) = t ^ 50`: `(2 : ℝ) ^ (2 - 1) * ‖W‖_Φ ≤ 18 < ‖T‖_Φ`). -/
theorem counterexample_trig_subsystem_index_shift :
    ∃ (Φ : ℝ → ℝ) (S : Finset ℕ) (b x_shift : ℕ → ℝ),
      IsPaperYoungFunction Φ ∧ (∀ n ∈ S, 1 ≤ n ∧ dyadicWeight n ≤ 2) ∧
      (2 : ℝ) ^ (2 - 1 : ℕ) * luxemburgNormUnit Φ (fun x ↦ ∑ n ∈ S, b n * walshFun n x) <
        luxemburgNormUnit Φ
          (fun x ↦ ∑ n ∈ S, b n * Real.cos (2 * Real.pi * (n : ℝ) * (x + x_shift n))) := by
  let Φ : ℝ → ℝ := fun t ↦ t ^ (50 : ℝ); let b : ℕ → ℝ := fun n ↦ (indexShiftTrigSignInt n : ℝ)
  let S_of : Fin 49 → Finset ℕ := fun m ↦ indexShiftTrigS6.filter (· ≤ m.1)
  have hΦ : IsPaperYoungFunction Φ := isPaperYoungFunction_rpow (by norm_num)
  refine ⟨Φ, indexShiftTrigS6, b, indexShiftTrigShift, hΦ, indexShiftTrigS6_mem, ?_⟩
  have hW_le : luxemburgNormUnit Φ (fun x ↦ ∑ n ∈ indexShiftTrigS6, b n * walshFun n x) ≤ 9 := by
    refine (luxemburgNormUnit_mono_ae hΦ
      (measurable_unit_sum indexShiftTrigS6 b walshFun measurable_walshFun).aestronglyMeasurable
      (measurable_iSup_abs_sum S_of b walshFun measurable_walshFun).aestronglyMeasurable
      (bdd_iSup_abs_sum indexShiftTrigS6 S_of (fun _ ↦ filter_subset _ _) b b (fun _ _ ↦ le_rfl)
        walshFun fun _ _ ↦ by rw [abs_walshFun]) (Eventually.of_forall fun x ↦ ?_)).trans
      indexShiftTrigS6_walsh_max_norm_le
    have hsup := le_ciSup (finite_range _).bddAbove (⟨48, by omega⟩ : Fin 49)
      (f := fun m : Fin 49 ↦ |∑ n ∈ S_of m, b n * walshFun n x|)
    rw [show S_of ⟨48, by omega⟩ = indexShiftTrigS6 from indexShiftTrigS6_filter_48] at hsup
    exact hsup.trans (le_abs_self _)
  rw [show (2 : ℝ) ^ (2 - 1 : ℕ) = 2 by norm_num]; dsimp only [Φ, b] at hW_le ⊢
  linarith [indexShiftTrigS6_cos_norm_gt]

/-- **Counterexample for Corollary 3.1 (Eq. (3.3)) with index-dependent shifts**: For `d = 2`,
allowing index-dependent phase shifts `x_n` also invalidates the maximal partial-sum bound
Eq. (3.3) (`|S| = 21`, `M = 48`, `Φ(t) = t ^ 50`:
`(2 : ℝ) ^ (2 - 1) * ‖W_max‖_Φ ≤ 18 < ‖T_max‖_Φ`). -/
theorem counterexample_trig_subsystem_max_index_shift :
    ∃ (Φ : ℝ → ℝ) (S : Finset ℕ) (b x_shift : ℕ → ℝ) (M : ℕ),
      IsPaperYoungFunction Φ ∧ (∀ n ∈ S, 1 ≤ n ∧ dyadicWeight n ≤ 2) ∧
      (2 : ℝ) ^ (2 - 1 : ℕ) * luxemburgNormUnit Φ (fun x ↦ ⨆ m : Fin (M + 1),
          |∑ n ∈ S.filter (· ≤ m.1), b n * walshFun n x|) <
        luxemburgNormUnit Φ (fun x ↦ ⨆ m : Fin (M + 1),
          |∑ n ∈ S.filter (· ≤ m.1),
            b n * Real.cos (2 * Real.pi * (n : ℝ) * (x + x_shift n))|) := by
  let Φ : ℝ → ℝ := fun t ↦ t ^ (50 : ℝ); let b : ℕ → ℝ := fun n ↦ (indexShiftTrigSignInt n : ℝ)
  let S_of : Fin 49 → Finset ℕ := fun m ↦ indexShiftTrigS6.filter (· ≤ m.1)
  have hΦ : IsPaperYoungFunction Φ := isPaperYoungFunction_rpow (by norm_num)
  refine ⟨Φ, indexShiftTrigS6, b, indexShiftTrigShift, 48, hΦ, indexShiftTrigS6_mem, ?_⟩
  have hcos_meas : ∀ n : ℕ, Measurable (fun x ↦
      Real.cos (2 * Real.pi * (n : ℝ) * (x + indexShiftTrigShift n))) := fun n ↦
    Real.measurable_cos.comp (measurable_const.mul (measurable_id.add_const _))
  have hT_le : luxemburgNormUnit Φ (fun x ↦
      ∑ n ∈ indexShiftTrigS6,
        b n * Real.cos (2 * Real.pi * (n : ℝ) * (x + indexShiftTrigShift n))) ≤
      luxemburgNormUnit Φ (fun x ↦ ⨆ m : Fin 49,
        |∑ n ∈ S_of m, b n * Real.cos (2 * Real.pi * (n : ℝ) * (x + indexShiftTrigShift n))|) := by
    refine luxemburgNormUnit_mono_ae hΦ
      (measurable_unit_sum indexShiftTrigS6 b _ hcos_meas).aestronglyMeasurable
      (measurable_iSup_abs_sum S_of b _ hcos_meas).aestronglyMeasurable
      (bdd_iSup_abs_sum indexShiftTrigS6 S_of (fun _ ↦ filter_subset _ _) b b (fun _ _ ↦ le_rfl) _
        fun _ _ ↦ Real.abs_cos_le_one _) (Eventually.of_forall fun x ↦ ?_)
    have hsup := le_ciSup (finite_range _).bddAbove (⟨48, by omega⟩ : Fin 49)
      (f := fun m : Fin 49 ↦
        |∑ n ∈ S_of m, b n * Real.cos (2 * Real.pi * (n : ℝ) * (x + indexShiftTrigShift n))|)
    rw [show S_of ⟨48, by omega⟩ = indexShiftTrigS6 from indexShiftTrigS6_filter_48] at hsup
    exact hsup.trans (le_abs_self _)
  rw [show (2 : ℝ) ^ (2 - 1 : ℕ) = 2 by norm_num]; dsimp only [Φ, b, S_of] at hT_le ⊢
  linarith [indexShiftTrigS6_walsh_max_norm_le, indexShiftTrigS6_cos_norm_gt]

private theorem iSup_nat_filter_eq_fin (S : Finset ℕ) (c : ℕ → ℝ) (f : ℕ → ℝ → ℝ) (x : ℝ) :
    (⨆ m : ℕ, |∑ n ∈ S.filter (· ≤ m), c n * f n x|) =
      ⨆ m : Fin (S.sup id + 1), |∑ n ∈ S.filter (· ≤ m.1), c n * f n x| := by
  have hrange :
      Set.range (fun m : ℕ ↦ |∑ n ∈ S.filter (· ≤ m), c n * f n x|) =
        Set.range (fun m : Fin (S.sup id + 1) ↦ |∑ n ∈ S.filter (· ≤ m.1), c n * f n x|) := by
    ext y; simp only [Set.mem_range]
    refine ⟨?_, fun ⟨m, hm⟩ ↦ ⟨m.1, hm⟩⟩
    rintro ⟨m, rfl⟩
    refine ⟨⟨min m (S.sup id), Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩, ?_⟩
    congr 2; ext n; simp only [mem_filter, le_min_iff]
    exact ⟨fun ⟨hn, hnm⟩ ↦ ⟨hn, hnm.1⟩, fun ⟨hn, hnm⟩ ↦ ⟨hn, hnm, le_sup (f := id) hn⟩⟩
  rw [iSup, iSup, hrange]

private theorem trig_subsystem_homog_family_luxemburgNormUnit_le {Φ : ℝ → ℝ}
    (hΦ : IsPaperYoungFunction Φ) {d : ℕ} (hd : 1 ≤ d) (S : Finset ℕ)
    (hS : ∀ n ∈ S, dyadicWeight n = d) (b : ℕ → ℝ) (x₀ : ℝ)
    {J : ℕ} (S_of : Fin (J + 1) → Finset ℕ) (hS_of : ∀ j, S_of j ⊆ S) :
    familyMaxNorm Φ S_of b (fun n x ↦ dyadicCos n x₀ x) ≤
      (2 : ℝ) ^ (d - 1) * familyMaxNorm Φ S_of b walshFun := by
  have hS1 : ∀ n ∈ S, 1 ≤ n := fun n hn ↦ by
    have hne : dyadicWeight n ≠ 0 := by rw [hS n hn]; omega
    have h0 : n ≠ 0 := mt dyadicWeight_eq_zero_iff.mpr hne; omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  let w : ℝ := (2 : ℝ) ^ (d - 1) / (d : ℝ)
  have hw_nn : 0 ≤ w := div_nonneg (by positivity) hd_pos.le
  let α_of : Fin d → ℕ → ℝ := fun r k ↦ x₀ + (r.1 : ℝ) / (2 * (d : ℝ) * (2 : ℝ) ^ k)
  let base : Fin d → ℝ → ℝ := fun r x ↦ ⨆ j : Fin (J + 1), |∑ n ∈ S_of j, b n *
    ∏ k ∈ dyadicSupport n, trigLac (fun _ ↦ true) (α_of r) k x|
  have hcos_pt : ∀ n ∈ S, ∀ x : ℝ, dyadicCos n x₀ x =
      w * ∑ r : Fin d, (-1 : ℝ) ^ r.1 *
        ∏ k ∈ dyadicSupport n, trigLac (fun _ ↦ true) (α_of r) k x := fun n hn x ↦ by
    have hn_eq : (n : ℝ) = ∑ k ∈ dyadicSupport n, (2 : ℝ) ^ k := by
      exact_mod_cast (sum_two_pow_dyadicSupport n).symm
    dsimp only [dyadicCos, w]
    rw [hn_eq, cos_two_pi_dyadic_sum_eq_avg_roots hd (dyadicSupport n) (hS n hn) x₀ x]
    congr 1; refine sum_congr rfl fun r _ ↦ congrArg _ (prod_congr rfl fun k _ ↦ ?_)
    dsimp only [trigLac, α_of, trigBasis_true]
    have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
    congr 1; field_simp [hd_pos.ne', h2k]; ring
  have hmono := luxemburgNormUnit_le_sum_of_pointwise hΦ (Finset.univ : Finset (Fin d))
    (measurable_iSup_abs_sum S_of b (fun n x ↦ dyadicCos n x₀ x) fun _ ↦
      Real.measurable_cos.comp (measurable_const.mul (measurable_id.add_const x₀)))
    (g := fun r x ↦ w * base r x)
    (fun r _ ↦ measurable_const.mul (measurable_iSup_abs_sum S_of b _ fun _ ↦
      Finset.measurable_prod _ fun k _ ↦ measurable_trigLacunary (fun _ ↦ true) (α_of r) k))
    (fun _ _ _ ↦ mul_nonneg hw_nn (nonneg_iSup_abs _))
    (fun r _ ↦ by
      obtain ⟨M, hM⟩ := bdd_iSup_abs_sum S S_of hS_of b b (fun _ _ ↦ le_rfl) _ fun _ _ ↦
        abs_prodSubset_le_one (abs_trigLacunary_le_one (fun _ ↦ true) (α_of r)) _ _
      exact ⟨w * M, hM.mono fun x hx ↦ by
        rw [abs_mul, abs_of_nonneg hw_nn]; exact mul_le_mul_of_nonneg_left hx hw_nn⟩)
    (fun x ↦ by
      rw [abs_of_nonneg (nonneg_iSup_abs _)]; refine ciSup_le fun j ↦ ?_
      have hsum_eq : ∑ n ∈ S_of j, b n * dyadicCos n x₀ x =
          ∑ r : Fin d, (w * (-1 : ℝ) ^ r.1) *
            ∑ n ∈ S_of j, b n * ∏ k ∈ dyadicSupport n, trigLac (fun _ ↦ true) (α_of r) k x := by
        simp_rw [mul_sum]; rw [sum_comm]; refine sum_congr rfl fun n hn ↦ ?_
        rw [hcos_pt n (hS_of j hn) x, mul_sum, mul_sum]
        exact sum_congr rfl fun r _ ↦ by ring
      rw [hsum_eq]; refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r _ ↦ ?_)
      rw [abs_mul, abs_mul, abs_of_nonneg hw_nn, abs_pow, abs_neg, abs_one, one_pow, mul_one]
      exact mul_le_mul_of_nonneg_left (le_ciSup (finite_range _).bddAbove j
        (f := fun j : Fin (J + 1) ↦ |∑ n ∈ S_of j, b n *
          ∏ k ∈ dyadicSupport n, trigLac (fun _ ↦ true) (α_of r) k x|)) hw_nn)
  refine hmono.trans ((sum_le_sum (g := fun _ ↦ w * familyMaxNorm Φ S_of b walshFun)
    fun r _ ↦ ?_).trans_eq ?_)
  · rw [luxemburgNormUnit_smul hΦ w, abs_of_nonneg hw_nn]
    exact mul_le_mul_of_nonneg_left (chaos_family_trig_luxemburgNormUnit_le hΦ S hS1
      (fun _ ↦ true) (α_of r) b S_of hS_of) hw_nn
  · rw [sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
    dsimp only [w]; rw [mul_div_cancel₀ _ hd_pos.ne']

/-- **Homogeneous Corollary 3.1 (Eq. (3.2)) for all `d ≥ 1`**: for any `d ≥ 1`, finite set
`S` of homogeneous dyadic weight `dyadicWeight n = d`, real coefficients `b`, and constant shift
`x₀`, the Luxemburg norm of the cosine sum is bounded by `2 ^ (d - 1)` times the Walsh norm. -/
theorem trig_subsystem_homog_luxemburgNormUnit_le {Φ : ℝ → ℝ} (hΦ : IsPaperYoungFunction Φ)
    {d : ℕ} (hd : 1 ≤ d) (S : Finset ℕ) (hS : ∀ n ∈ S, dyadicWeight n = d)
    (b : ℕ → ℝ) (x₀ : ℝ) :
    luxemburgNormUnit Φ (fun x ↦ ∑ n ∈ S, b n * Real.cos (2 * Real.pi * (n : ℝ) * (x + x₀))) ≤
      (2 : ℝ) ^ (d - 1) * luxemburgNormUnit Φ (fun x ↦ ∑ n ∈ S, b n * walshFun n x) :=
  luxemburgNormUnit_sum_le_of_familyMaxNorm hΦ S b (fun _ ↦ x₀) ((2 : ℝ) ^ (d - 1))
    (trig_subsystem_homog_family_luxemburgNormUnit_le hΦ hd S hS b x₀ (J := 0)
      (fun _ ↦ S) (fun _ ↦ Subset.refl S))

/-- **Homogeneous Corollary 3.1 (Eq. (3.3)) for all `d ≥ 1`**: for any `d ≥ 1`, finite set
`S` of homogeneous dyadic weight `dyadicWeight n = d`, real coefficients `b`, and constant shift
`x₀`, the Luxemburg norm of the maximal partial cosine sum (`⨆ m : ℕ`) is bounded by `2 ^ (d - 1)`
times the corresponding maximal Walsh norm. -/
theorem trig_subsystem_homog_max_luxemburgNormUnit_le {Φ : ℝ → ℝ} (hΦ : IsPaperYoungFunction Φ)
    {d : ℕ} (hd : 1 ≤ d) (S : Finset ℕ) (hS : ∀ n ∈ S, dyadicWeight n = d)
    (b : ℕ → ℝ) (x₀ : ℝ) :
    luxemburgNormUnit Φ (fun x ↦ ⨆ m : ℕ, |∑ n ∈ S.filter (· ≤ m),
        b n * Real.cos (2 * Real.pi * (n : ℝ) * (x + x₀))|) ≤
      (2 : ℝ) ^ (d - 1) * luxemburgNormUnit Φ (fun x ↦ ⨆ m : ℕ, |∑ n ∈ S.filter (· ≤ m),
        b n * walshFun n x|) := by
  have hL : (fun x ↦ ⨆ m : ℕ, |∑ n ∈ S.filter (· ≤ m),
      b n * Real.cos (2 * Real.pi * (n : ℝ) * (x + x₀))|) =
      fun x ↦ ⨆ m : Fin (S.sup id + 1), |∑ n ∈ S.filter (· ≤ m.1), b n * dyadicCos n x₀ x| :=
    funext fun x ↦ iSup_nat_filter_eq_fin S b (fun n y ↦ dyadicCos n x₀ y) x
  have hR : (fun x ↦ ⨆ m : ℕ, |∑ n ∈ S.filter (· ≤ m), b n * walshFun n x|) =
      fun x ↦ ⨆ m : Fin (S.sup id + 1), |∑ n ∈ S.filter (· ≤ m.1), b n * walshFun n x| :=
    funext fun x ↦ iSup_nat_filter_eq_fin S b walshFun x
  rw [hL, hR]
  exact trig_subsystem_homog_family_luxemburgNormUnit_le hΦ hd S hS b x₀
    (fun m : Fin (S.sup id + 1) ↦ S.filter (· ≤ m.1)) (fun _ ↦ filter_subset _ _)

private theorem isMultiplicativeSystem_rademacherFun_unitIco_nat :
    IsMultiplicativeSystem unitIcoMeasure (fun (k : ℕ) x ↦ rademacherFun (k + 1) x) := by
  intro E hE
  rw [unitIcoMeasure_def, setIntegral_congr_set Ioo_ae_eq_Ico.symm, ← unitIntervalVolume_def]
  have hprod : (fun x ↦ prodSubset (fun k y ↦ rademacherFun (k + 1) y) E x) =
      fun x ↦ walshFun (∑ k ∈ E, 2 ^ k) x := by
    ext x; rw [prodSubset_def, prod_rademacherFun_eq_walshFun]
  have hinner : ∫ x, walshFun (∑ k ∈ E, 2 ^ k) x ∂unitIntervalVolume =
      inner ℝ (walshL2 (0 : ℕ)) (walshL2 (∑ k ∈ E, 2 ^ k)) := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [coeFn_walshL2 (0 : ℕ), coeFn_walshL2 (∑ k ∈ E, 2 ^ k)] with x h1 h2
    simp [h1, h2, walshFun_def]
  rw [hprod, hinner, inner_walshL2]; obtain ⟨k₀, hk₀⟩ := hE
  have hne : (0 : ℕ) ≠ ∑ k ∈ E, 2 ^ k := by
    have := lt_of_lt_of_le (Nat.two_pow_pos k₀)
      (single_le_sum (f := fun k : ℕ ↦ 2 ^ k) (fun _ _ ↦ Nat.zero_le _) hk₀); omega
  simp [hne]

private theorem familyMaxNorm_walsh_noise_le {Φ : ℝ → ℝ} (hΦ : IsPaperYoungFunction Φ)
    (S : Finset ℕ) (hS : ∀ n ∈ S, 1 ≤ n) (b : ℕ → ℝ) {t : ℝ} (ht : |t| ≤ 1)
    {J : ℕ} (S_of : Fin (J + 1) → Finset ℕ) (hS_of : ∀ j, S_of j ⊆ S) :
    familyMaxNorm Φ S_of (fun n ↦ t ^ dyadicWeight n * b n) walshFun ≤
      familyMaxNorm Φ S_of b walshFun := by
  let φ : ℕ → ℝ → ℝ := fun k x ↦ t * rademacherFun (k + 1) x
  have hφ_mult : IsMultiplicativeSystem unitIcoMeasure φ := fun E hE ↦ by
    simp_rw [show ∀ x, prodSubset φ E x = t ^ E.card * prodSubset
        (fun k y ↦ rademacherFun (k + 1) y) E x from fun x ↦ by
      simp [φ, prodSubset_def, prod_mul_distrib, prod_const]]
    rw [integral_const_mul, isMultiplicativeSystem_rademacherFun_unitIco_nat E hE, mul_zero]
  have hdom := familyMaxNorm_prodSubset_le_walsh (φ := φ) hΦ S hS
    (fun k ↦ measurable_const.mul (measurable_rademacherFun (k + 1)))
    (fun k x ↦ by rw [abs_mul, abs_rademacherFun, mul_one]; exact ht)
    hφ_mult b S_of hS_of
  refine le_of_eq_of_le ?_ hdom
  dsimp only [familyMaxNorm]; congr 1; ext x; refine iSup_congr fun j ↦ congrArg abs
    (sum_congr rfl fun n _ ↦ ?_)
  rw [prodSubset_def, walshFun_eq_prod_dyadicSupport, dyadicWeight_def]
  simp only [φ, prod_mul_distrib, prod_const]; ring

/-- Coefficient of `X ^ s` in the `j`-th Lagrange basis polynomial on the uniform nodes
`{0, 1 / d, ..., 1} ⊆ [0, 1]`. -/
noncomputable def lagrangeBasisCoeff (d : ℕ) (j : Fin (d + 1)) (s : ℕ) : ℝ :=
  (Lagrange.basis Finset.univ (fun i : Fin (d + 1) ↦ (i.1 : ℝ) / (d : ℝ)) j).coeff s

private theorem sum_lagrangeBasisCoeff_mul_pow {d : ℕ} (hd : 1 ≤ d) {k : ℕ} (hk : k ≤ d)
    (s : ℕ) :
    ∑ j : Fin (d + 1), lagrangeBasisCoeff d j s * ((j.1 : ℝ) / (d : ℝ)) ^ k =
      if k = s then 1 else 0 := by
  let v : Fin (d + 1) → ℝ := fun i ↦ (i.1 : ℝ) / (d : ℝ)
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hv_inj : Set.InjOn v (Finset.univ : Finset (Fin (d + 1))) := fun i _ j _ hij ↦ by
    dsimp only [v] at hij
    have hmul := congrArg (· * (d : ℝ)) hij
    rw [div_mul_cancel₀ _ hd_ne, div_mul_cancel₀ _ hd_ne] at hmul
    exact Fin.ext (Nat.cast_injective hmul)
  have hdeg : ((Polynomial.X : Polynomial ℝ) ^ k).degree <
      ((Finset.univ : Finset (Fin (d + 1))).card : WithBot ℕ) := by
    rw [Polynomial.degree_X_pow, Finset.card_univ, Fintype.card_fin]
    exact_mod_cast (by omega : k < d + 1)
  have hcoeff := congrArg (fun P : Polynomial ℝ ↦ P.coeff s) (Lagrange.eq_interpolate hv_inj hdeg)
  rw [Polynomial.coeff_X_pow] at hcoeff
  have hrhs : (Lagrange.interpolate Finset.univ v
        (fun j ↦ ((Polynomial.X : Polynomial ℝ) ^ k).eval (v j))).coeff s =
      ∑ j : Fin (d + 1), lagrangeBasisCoeff d j s * ((j.1 : ℝ) / (d : ℝ)) ^ k := by
    rw [Lagrange.interpolate_apply, ← Polynomial.lcoeff_apply, map_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.eval_pow, Polynomial.eval_X,
      mul_comm]; rfl
  rw [hrhs] at hcoeff; rw [← hcoeff]; by_cases h : k = s <;> simp [h, eq_comm]

private theorem familyMaxNorm_walsh_homog_proj_le {Φ : ℝ → ℝ} (hΦ : IsPaperYoungFunction Φ)
    {d : ℕ} (hd : 1 ≤ d) (S : Finset ℕ) (hS : ∀ n ∈ S, 1 ≤ n ∧ dyadicWeight n ≤ d)
    (b : ℕ → ℝ) (s : ℕ) {J : ℕ} (S_of : Fin (J + 1) → Finset ℕ) (hS_of : ∀ j, S_of j ⊆ S) :
    familyMaxNorm Φ S_of (fun n ↦ if dyadicWeight n = s then b n else 0) walshFun ≤
      (∑ j : Fin (d + 1), |lagrangeBasisCoeff d j s|) * familyMaxNorm Φ S_of b walshFun := by
  let c_s : ℕ → ℝ := fun n ↦ if dyadicWeight n = s then b n else 0
  let t : Fin (d + 1) → ℝ := fun j ↦ (j.1 : ℝ) / (d : ℝ)
  have ht_bd : ∀ j : Fin (d + 1), |t j| ≤ 1 := fun j ↦ by
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hd_pos.le), div_le_one hd_pos]
    exact_mod_cast Nat.le_of_lt_succ j.2
  let base : Fin (d + 1) → ℝ → ℝ := fun j x ↦ ⨆ m : Fin (J + 1),
    |∑ n ∈ S_of m, (t j ^ dyadicWeight n * b n) * walshFun n x|
  have hmono := luxemburgNormUnit_le_sum_of_pointwise hΦ (Finset.univ : Finset (Fin (d + 1)))
    (measurable_iSup_abs_sum S_of c_s walshFun measurable_walshFun)
    (g := fun j x ↦ |lagrangeBasisCoeff d j s| * base j x)
    (fun j _ ↦ measurable_const.mul (measurable_iSup_abs_sum S_of
      (fun n ↦ t j ^ dyadicWeight n * b n) walshFun measurable_walshFun))
    (fun _ _ _ ↦ mul_nonneg (abs_nonneg _) (nonneg_iSup_abs _))
    (fun j _ ↦ by
      obtain ⟨M, hM⟩ := bdd_iSup_abs_sum S S_of hS_of
        (fun n ↦ t j ^ dyadicWeight n * b n) b (fun n _ ↦ by
          rw [abs_mul, abs_pow]
          exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) (ht_bd j)))
        walshFun fun _ _ ↦ by rw [abs_walshFun]
      exact ⟨|lagrangeBasisCoeff d j s| * M, hM.mono fun x hx ↦ by
        rw [abs_mul, abs_abs]; exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)⟩)
    (fun x ↦ by
      rw [abs_of_nonneg (nonneg_iSup_abs _)]; refine ciSup_le fun m ↦ ?_
      have hsum_eq : ∑ n ∈ S_of m, c_s n * walshFun n x =
          ∑ j : Fin (d + 1), lagrangeBasisCoeff d j s *
            ∑ n ∈ S_of m, (t j ^ dyadicWeight n * b n) * walshFun n x := by
        simp_rw [mul_sum]; rw [sum_comm]; refine sum_congr rfl fun n hn ↦ ?_
        have hmul := congrArg (· * (b n * walshFun n x))
          (sum_lagrangeBasisCoeff_mul_pow hd (hS n (hS_of m hn)).2 s)
        rw [sum_mul] at hmul
        refine (by dsimp only [c_s]; split_ifs <;> simp :
          c_s n * walshFun n x = (if dyadicWeight n = s then (1 : ℝ) else 0) *
            (b n * walshFun n x)).trans (hmul.symm.trans (sum_congr rfl fun j _ ↦ by
          dsimp only [t]; ring))
      rw [hsum_eq]; refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ ↦ ?_)
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (le_ciSup (finite_range _).bddAbove m
        (f := fun m : Fin (J + 1) ↦ |∑ n ∈ S_of m, (t j ^ dyadicWeight n * b n) * walshFun n x|))
        (abs_nonneg _))
  refine hmono.trans ((sum_le_sum fun j _ ↦ ?_).trans_eq (sum_mul _ _ _).symm)
  rw [luxemburgNormUnit_smul hΦ |lagrangeBasisCoeff d j s|, abs_abs]
  exact mul_le_mul_of_nonneg_left
    (familyMaxNorm_walsh_noise_le hΦ S (fun n hn ↦ (hS n hn).1) b (ht_bd j) S_of hS_of)
    (abs_nonneg _)

/-- Explicit constant `∑_{s=1}^{d} 2^{s-1} ∑_{j=0}^{d} |L_{d,j,s}|` for the inhomogeneous
all-dimensional Corollary 3.1 bound, obtained by combining the `s`-point root-of-unity identity with
Lagrange-interpolated noise-operator projections onto homogeneous dyadic weight strata. -/
@[expose] noncomputable def trigInhomogConst (d : ℕ) : ℝ :=
  ∑ s ∈ Finset.Icc 1 d, (2 : ℝ) ^ (s - 1) * ∑ j : Fin (d + 1), |lagrangeBasisCoeff d j s|

/-- Definitional unfolding of `trigInhomogConst`. -/
theorem trigInhomogConst_def (d : ℕ) :
    trigInhomogConst d =
      ∑ s ∈ Finset.Icc 1 d, (2 : ℝ) ^ (s - 1) * ∑ j : Fin (d + 1), |lagrangeBasisCoeff d j s| :=
  rfl

/-- Nonnegativity of `trigInhomogConst d`. -/
theorem trigInhomogConst_nonneg (d : ℕ) : 0 ≤ trigInhomogConst d :=
  sum_nonneg fun _ _ ↦ mul_nonneg (by positivity) (sum_nonneg fun _ _ ↦ abs_nonneg _)

private theorem trig_subsystem_all_dim_family_luxemburgNormUnit_le {Φ : ℝ → ℝ}
    (hΦ : IsPaperYoungFunction Φ) {d : ℕ} (hd : 1 ≤ d) (S : Finset ℕ)
    (hS : ∀ n ∈ S, 1 ≤ n ∧ dyadicWeight n ≤ d) (b : ℕ → ℝ) (x₀ : ℝ)
    {J : ℕ} (S_of : Fin (J + 1) → Finset ℕ) (hS_of : ∀ j, S_of j ⊆ S) :
    familyMaxNorm Φ S_of b (fun n x ↦ dyadicCos n x₀ x) ≤
      trigInhomogConst d * familyMaxNorm Φ S_of b walshFun := by
  let S_stratum : ℕ → Fin (J + 1) → Finset ℕ := fun s j ↦
    (S_of j).filter (fun n ↦ dyadicWeight n = s)
  have hmono := luxemburgNormUnit_le_sum_of_pointwise hΦ (Finset.Icc 1 d)
    (measurable_iSup_abs_sum S_of b (fun n x ↦ dyadicCos n x₀ x) fun _ ↦
      Real.measurable_cos.comp (measurable_const.mul (measurable_id.add_const x₀)))
    (g := fun s x ↦ ⨆ j : Fin (J + 1), |∑ n ∈ S_stratum s j, b n * dyadicCos n x₀ x|)
    (fun s _ ↦ measurable_iSup_abs_sum (S_stratum s) b (fun n x ↦ dyadicCos n x₀ x) fun _ ↦
      Real.measurable_cos.comp (measurable_const.mul (measurable_id.add_const x₀)))
    (fun _ _ _ ↦ nonneg_iSup_abs _)
    (fun s _ ↦ bdd_iSup_abs_sum S (S_stratum s) (fun j ↦ (filter_subset _ _).trans (hS_of j)) b b
      (fun _ _ ↦ le_rfl) _ fun _ _ ↦ Real.abs_cos_le_one _)
    (fun x ↦ by
      rw [abs_of_nonneg (nonneg_iSup_abs _)]; refine ciSup_le fun j ↦ ?_
      have hpart : ∑ n ∈ S_of j, b n * dyadicCos n x₀ x =
          ∑ s ∈ Finset.Icc 1 d, ∑ n ∈ S_stratum s j, b n * dyadicCos n x₀ x := by
        rw [← sum_fiberwise_of_maps_to (t := Finset.Icc 1 d) (g := dyadicWeight)]
        intro n hn; have hnS := hS n (hS_of j hn)
        have hne : dyadicWeight n ≠ 0 := mt dyadicWeight_eq_zero_iff.mp (by omega)
        exact Finset.mem_Icc.mpr ⟨by omega, hnS.2⟩
      rw [hpart]; exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s _ ↦
        le_ciSup (finite_range _).bddAbove j
          (f := fun j : Fin (J + 1) ↦ |∑ n ∈ S_stratum s j, b n * dyadicCos n x₀ x|)))
  refine hmono.trans ((sum_le_sum fun s hs ↦ ?_).trans_eq (by rw [← sum_mul,
    ← trigInhomogConst_def]))
  have hhom := trig_subsystem_homog_family_luxemburgNormUnit_le hΦ (Finset.mem_Icc.mp hs).1
    (S.filter fun n ↦ dyadicWeight n = s) (fun n hn ↦ (mem_filter.mp hn).2) b x₀
    (S_stratum s) (fun j ↦ filter_subset_filter _ (hS_of j))
  rw [show familyMaxNorm Φ (S_stratum s) b walshFun =
      familyMaxNorm Φ S_of (fun n ↦ if dyadicWeight n = s then b n else 0) walshFun by
    dsimp only [familyMaxNorm, S_stratum]; congr 1; ext x; refine iSup_congr fun j ↦ congrArg abs ?_
    rw [sum_filter]; exact sum_congr rfl fun n _ ↦ by split_ifs <;> simp] at hhom
  exact hhom.trans ((mul_le_mul_of_nonneg_left
    (familyMaxNorm_walsh_homog_proj_le hΦ hd S hS b s S_of hS_of) (by positivity)).trans_eq
    (mul_assoc _ _ _).symm)

/-- **Inhomogeneous Corollary 3.1 (Eq. (3.2)) for all `d ≥ 1`**: for any `d ≥ 1`, finite set
`S` with `1 ≤ n` and `dyadicWeight n ≤ d`, real coefficients `b`, and constant shift `x₀`, the
Luxemburg norm of the cosine sum is bounded by `trigInhomogConst d` times the Walsh norm. -/
theorem trig_subsystem_all_dim_luxemburgNormUnit_le {Φ : ℝ → ℝ} (hΦ : IsPaperYoungFunction Φ)
    {d : ℕ} (hd : 1 ≤ d) (S : Finset ℕ) (hS : ∀ n ∈ S, 1 ≤ n ∧ dyadicWeight n ≤ d)
    (b : ℕ → ℝ) (x₀ : ℝ) :
    luxemburgNormUnit Φ (fun x ↦ ∑ n ∈ S, b n * Real.cos (2 * Real.pi * (n : ℝ) * (x + x₀))) ≤
      trigInhomogConst d * luxemburgNormUnit Φ (fun x ↦ ∑ n ∈ S, b n * walshFun n x) :=
  luxemburgNormUnit_sum_le_of_familyMaxNorm hΦ S b (fun _ ↦ x₀) (trigInhomogConst d)
    (trig_subsystem_all_dim_family_luxemburgNormUnit_le hΦ hd S hS b x₀ (J := 0)
      (fun _ ↦ S) (fun _ ↦ Subset.refl S))

/-- **Inhomogeneous Corollary 3.1 (Eq. (3.3)) for all `d ≥ 1`**: for any `d ≥ 1`, finite set
`S` with `1 ≤ n` and `dyadicWeight n ≤ d`, real coefficients `b`, and constant shift `x₀`, the
Luxemburg norm of the maximal partial cosine sum (`⨆ m : ℕ`) is bounded by `trigInhomogConst d`
times the corresponding maximal Walsh norm. -/
theorem trig_subsystem_all_dim_max_luxemburgNormUnit_le {Φ : ℝ → ℝ} (hΦ : IsPaperYoungFunction Φ)
    {d : ℕ} (hd : 1 ≤ d) (S : Finset ℕ) (hS : ∀ n ∈ S, 1 ≤ n ∧ dyadicWeight n ≤ d)
    (b : ℕ → ℝ) (x₀ : ℝ) :
    luxemburgNormUnit Φ (fun x ↦ ⨆ m : ℕ, |∑ n ∈ S.filter (· ≤ m),
        b n * Real.cos (2 * Real.pi * (n : ℝ) * (x + x₀))|) ≤
      trigInhomogConst d * luxemburgNormUnit Φ (fun x ↦ ⨆ m : ℕ, |∑ n ∈ S.filter (· ≤ m),
        b n * walshFun n x|) := by
  have hL : (fun x ↦ ⨆ m : ℕ, |∑ n ∈ S.filter (· ≤ m),
      b n * Real.cos (2 * Real.pi * (n : ℝ) * (x + x₀))|) =
      fun x ↦ ⨆ m : Fin (S.sup id + 1), |∑ n ∈ S.filter (· ≤ m.1), b n * dyadicCos n x₀ x| :=
    funext fun x ↦ iSup_nat_filter_eq_fin S b (fun n y ↦ dyadicCos n x₀ y) x
  have hR : (fun x ↦ ⨆ m : ℕ, |∑ n ∈ S.filter (· ≤ m), b n * walshFun n x|) =
      fun x ↦ ⨆ m : Fin (S.sup id + 1), |∑ n ∈ S.filter (· ≤ m.1), b n * walshFun n x| :=
    funext fun x ↦ iSup_nat_filter_eq_fin S b walshFun x
  rw [hL, hR]
  exact trig_subsystem_all_dim_family_luxemburgNormUnit_le hΦ hd S hS b x₀
    (fun m : Fin (S.sup id + 1) ↦ S.filter (· ≤ m.1)) (fun _ ↦ filter_subset _ _)

end Corollary31

end Papers.arxiv_2212_05431

end
