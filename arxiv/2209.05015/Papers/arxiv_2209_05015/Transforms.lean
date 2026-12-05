module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weijie Yuan, Zhiqiang Wei, Shuangyang Li,
   Robert Schober, Giuseppe Caire, "Orthogonal Time Frequency Space Modulation -- Part III: ISAC
   and Potential Applications", arXiv:2209.05015 (v1), https://arxiv.org/abs/2209.05015.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.CircularConvolution2D
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-!
# Delay-Doppler Symplectic Fourier Transforms and Continuous-Time OTFS I/O

Formalization of the delay-Doppler (DD) to time-frequency (TF) symplectic finite Fourier
transforms, continuous-time Heisenberg modulation and Wigner demodulation, ideal-pulse DD
input-output relations, and rectangular-pulse biorthogonality for OTFS-ISAC.

## Main declarations

* `isfft`, `sfft`, `isfftEquiv`: inverse and forward symplectic finite Fourier transforms on
  `Fin M × Fin N → ℂ`, exact inversion (`sfft_isfft`, `isfft_sfft`), Plancherel identities
  (`sum_norm_sq_isfft`, `sum_norm_sq_sfft`), bridges to `Matrix.unitaryDFT1D` and
  `Matrix.unitaryDFT2D`, and symplectic shift/convolution laws with `Matrix.circShift2D` and
  `Matrix.circConv2D`.
* `ddImpulse`, `norm_isfft_ddImpulse`: uniform time-frequency spreading of DD point impulses.
* `heisenbergMod`, `otfsMod`, `wignerDemod`, `otfsDemod`: continuous-time TF/DD modulation and
  demodulation operators with linearity properties.
* `crossAmbiguity`, `wignerDemod_singlePath`, `otfsDemod_singlePath`,
  `otfsDemod_singlePath_noisy`, `otfsDemod_multiPath`, `otfsDemod_multiPath_noisy`: TF and DD
  single-path and multi-path sensing input-output theorems.
* `rectPulse`, `rectPulse_crossAmbiguity`, `otfsDemod_otfsMod_rectPulse`: rectangular-pulse
  biorthogonality witness establishing non-vacuity of ideal-pulse OTFS recovery.

## Source correspondence

`OTFS_tutorial.tex` (`arXiv:2209.05015v1`):
* Sec. II-A, Eq. (1): `heisenbergMod`, `otfsMod`.
* Sec. II-A, Eq. (5)–(6): `wignerDemod_singlePath`, `otfsDemod_singlePath`,
  `otfsDemod_singlePath_noisy`.
* Sec. II-B, Eq. (8), (10), (11): `otfsDemod_multiPath`, `otfsDemod_multiPath_noisy` (the sensing
  echo phase `exp(2π i ν_{k'} t)` evaluated at `t` rather than `t - τ_{l'}` contributes the
  tap phase factor `exp(2π i ν_{k'} τ_{l'})` multiplying `H_DD (l', k')` inside
  `Matrix.circConv2D`).
* Sec. IV-B: `ddImpulse`, `norm_isfft_ddImpulse`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix Real
open MeasureTheory

namespace Papers.arxiv_2209_05015

section PhaseHelpers

private lemma sqrt_mul_nat_inv (M N : ℕ) :
    (Real.sqrt M : ℂ)⁻¹ * (Real.sqrt N : ℂ)⁻¹ =
      (Real.sqrt ((M * N : ℕ) : ℝ) : ℂ)⁻¹ := by
  rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg M), Complex.ofReal_mul, mul_inv, mul_comm]

private lemma star_exp_neg_div (a b c : ℕ) :
    star (Complex.exp (-(2 * ↑Real.pi * Complex.I * (a : ℂ) * (b : ℂ) / (c : ℂ)))) =
      Complex.exp (2 * ↑Real.pi * Complex.I * (a : ℂ) * (b : ℂ) / (c : ℂ)) := by
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp [Complex.conj_ofReal, map_ofNat]
  ring

private lemma exp_neg_fin_eq {N : ℕ} [NeZero N] (n k : Fin N) :
    Complex.exp (-(2 * ↑Real.pi * Complex.I * ((-n).val : ℂ) * (k.val : ℂ) / (N : ℂ))) =
      Complex.exp (2 * ↑Real.pi * Complex.I * (n.val : ℂ) * (k.val : ℂ) / (N : ℂ)) := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hmod : (n.val + (-n).val) % N = 0 := by
    rw [← Fin.val_add, add_neg_cancel, Fin.val_zero]
  set q : ℕ := (n.val + (-n).val) / N
  have hdiv : n.val + (-n).val = q * N := by
    have h := Nat.mod_add_div (n.val + (-n).val) N
    rw [hmod, zero_add, mul_comm] at h
    exact h.symm
  have hcast : ((-n).val : ℂ) = (q : ℂ) * (N : ℂ) - (n.val : ℂ) := by
    have h1 : ((n.val + (-n).val : ℕ) : ℂ) = ((q * N : ℕ) : ℂ) := congrArg Nat.cast hdiv
    push_cast at h1
    linear_combination h1
  have harg : -(2 * ↑Real.pi * Complex.I * ((-n).val : ℂ) * (k.val : ℂ) / (N : ℂ)) =
      2 * ↑Real.pi * Complex.I * (n.val : ℂ) * (k.val : ℂ) / (N : ℂ) +
        ((-((k.val : ℤ) * (q : ℤ)) : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I) := by
    rw [hcast]
    push_cast
    field_simp [hN]
    ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

end PhaseHelpers

/-! ### Delay-Doppler Symplectic Finite Fourier Transforms -/

section SymplecticFourier

variable {M N : ℕ}

/-- Inverse symplectic finite Fourier transform (ISFFT) mapping a delay-Doppler array
`X : Fin M × Fin N → ℂ` to the time-frequency grid. -/
noncomputable def isfft (X : Fin M × Fin N → ℂ) : Fin M × Fin N → ℂ :=
  fun p ↦ (Real.sqrt ((M * N : ℕ) : ℝ) : ℂ)⁻¹ *
    ∑ k : Fin N, ∑ l : Fin M, X (l, k) *
      Complex.exp (2 * ↑Real.pi * Complex.I *
        ((p.2.val : ℂ) * (k.val : ℂ) / (N : ℂ) - (p.1.val : ℂ) * (l.val : ℂ) / (M : ℂ)))

theorem isfft_def (X : Fin M × Fin N → ℂ) :
    isfft X = fun p ↦ (Real.sqrt ((M * N : ℕ) : ℝ) : ℂ)⁻¹ *
      ∑ k : Fin N, ∑ l : Fin M, X (l, k) *
        Complex.exp (2 * ↑Real.pi * Complex.I *
          ((p.2.val : ℂ) * (k.val : ℂ) / (N : ℂ) - (p.1.val : ℂ) * (l.val : ℂ) / (M : ℂ))) := by
  rfl

@[simp, grind =] theorem isfft_apply (X : Fin M × Fin N → ℂ) (p : Fin M × Fin N) :
    isfft X p = (Real.sqrt ((M * N : ℕ) : ℝ) : ℂ)⁻¹ *
      ∑ k : Fin N, ∑ l : Fin M, X (l, k) *
        Complex.exp (2 * ↑Real.pi * Complex.I *
          ((p.2.val : ℂ) * (k.val : ℂ) / (N : ℂ) - (p.1.val : ℂ) * (l.val : ℂ) / (M : ℂ))) := by
  rfl

/-- Symplectic finite Fourier transform (SFFT) mapping a time-frequency array
`Y : Fin M × Fin N → ℂ` to the delay-Doppler grid. -/
noncomputable def sfft (Y : Fin M × Fin N → ℂ) : Fin M × Fin N → ℂ :=
  fun p ↦ (Real.sqrt ((M * N : ℕ) : ℝ) : ℂ)⁻¹ *
    ∑ n : Fin N, ∑ m : Fin M, Y (m, n) *
      Complex.exp (-2 * ↑Real.pi * Complex.I *
        ((n.val : ℂ) * (p.2.val : ℂ) / (N : ℂ) - (m.val : ℂ) * (p.1.val : ℂ) / (M : ℂ)))

theorem sfft_def (Y : Fin M × Fin N → ℂ) :
    sfft Y = fun p ↦ (Real.sqrt ((M * N : ℕ) : ℝ) : ℂ)⁻¹ *
      ∑ n : Fin N, ∑ m : Fin M, Y (m, n) *
        Complex.exp (-2 * ↑Real.pi * Complex.I *
          ((n.val : ℂ) * (p.2.val : ℂ) / (N : ℂ) - (m.val : ℂ) * (p.1.val : ℂ) / (M : ℂ))) := by
  rfl

@[simp, grind =] theorem sfft_apply (Y : Fin M × Fin N → ℂ) (p : Fin M × Fin N) :
    sfft Y p = (Real.sqrt ((M * N : ℕ) : ℝ) : ℂ)⁻¹ *
      ∑ n : Fin N, ∑ m : Fin M, Y (m, n) *
        Complex.exp (-2 * ↑Real.pi * Complex.I *
          ((n.val : ℂ) * (p.2.val : ℂ) / (N : ℂ) - (m.val : ℂ) * (p.1.val : ℂ) / (M : ℂ))) := by
  rfl

@[simp] theorem isfft_zero : isfft (0 : Fin M × Fin N → ℂ) = 0 := by
  ext p; simp [isfft_apply]

theorem isfft_add (X₁ X₂ : Fin M × Fin N → ℂ) :
    isfft (X₁ + X₂) = isfft X₁ + isfft X₂ := by
  ext p; simp only [isfft_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]

theorem isfft_smul (c : ℂ) (X : Fin M × Fin N → ℂ) :
    isfft (c • X) = c • isfft X := by
  ext p; simp only [isfft_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]; ring

theorem isfft_sum {ι : Type*} (s : Finset ι) (X : ι → Fin M × Fin N → ℂ) :
    isfft (∑ i ∈ s, X i) = ∑ i ∈ s, isfft (X i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [Finset.sum_insert hi, isfft_add, ih]

@[simp] theorem sfft_zero : sfft (0 : Fin M × Fin N → ℂ) = 0 := by
  ext p; simp [sfft_apply]

theorem sfft_add (Y₁ Y₂ : Fin M × Fin N → ℂ) :
    sfft (Y₁ + Y₂) = sfft Y₁ + sfft Y₂ := by
  ext p; simp only [sfft_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]

theorem sfft_smul (c : ℂ) (Y : Fin M × Fin N → ℂ) :
    sfft (c • Y) = c • sfft Y := by
  ext p; simp only [sfft_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]; ring

theorem sfft_sum {ι : Type*} (s : Finset ι) (Y : ι → Fin M × Fin N → ℂ) :
    sfft (∑ i ∈ s, Y i) = ∑ i ∈ s, sfft (Y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [Finset.sum_insert hi, sfft_add, ih]

/-- Matrix representation of `isfft`: applying `Matrix.unitaryDFT1D M` on delay and
`(Matrix.unitaryDFT1D N)ᴴ` on Doppler. -/
theorem isfft_eq_unitaryDFT1D_mul (X : Fin M × Fin N → ℂ) (m : Fin M) (n : Fin N) :
    isfft X (m, n) =
      (Matrix.unitaryDFT1D M * Matrix.of (fun l k ↦ X (l, k)) *
        (Matrix.unitaryDFT1D N)ᴴ) m n := by
  simp only [isfft_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply,
    Matrix.unitaryDFT1D_apply]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [star_mul', star_inv₀, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def,
    star_exp_neg_div, ← sqrt_mul_nat_inv M N,
    show 2 * ↑Real.pi * Complex.I * ((n.val : ℂ) * (k.val : ℂ) / (N : ℂ) -
        (m.val : ℂ) * (l.val : ℂ) / (M : ℂ)) =
      -(2 * ↑Real.pi * Complex.I * (m.val : ℂ) * (l.val : ℂ) / (M : ℂ)) +
        2 * ↑Real.pi * Complex.I * (n.val : ℂ) * (k.val : ℂ) / (N : ℂ) by ring,
    Complex.exp_add]
  ring

/-- Matrix representation of `sfft`: applying `(Matrix.unitaryDFT1D M)ᴴ` on delay and
`Matrix.unitaryDFT1D N` on Doppler. -/
theorem sfft_eq_conjTranspose_unitaryDFT1D_mul (Y : Fin M × Fin N → ℂ) (l : Fin M) (k : Fin N) :
    sfft Y (l, k) =
      ((Matrix.unitaryDFT1D M)ᴴ * Matrix.of (fun m n ↦ Y (m, n)) *
        Matrix.unitaryDFT1D N) l k := by
  simp only [sfft_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply,
    Matrix.unitaryDFT1D_apply]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [star_mul', star_inv₀, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def,
    star_exp_neg_div, ← sqrt_mul_nat_inv M N,
    show -2 * ↑Real.pi * Complex.I * ((n.val : ℂ) * (k.val : ℂ) / (N : ℂ) -
        (m.val : ℂ) * (l.val : ℂ) / (M : ℂ)) =
      2 * ↑Real.pi * Complex.I * (m.val : ℂ) * (l.val : ℂ) / (M : ℂ) +
        -(2 * ↑Real.pi * Complex.I * (n.val : ℂ) * (k.val : ℂ) / (N : ℂ)) by ring,
    Complex.exp_add]
  ring

/-- Bridge between `isfft` and `Matrix.unitaryDFT2D`: `isfft X (m, n)` equals the `(m, -n)` entry
of `Matrix.unitaryDFT2D M N *ᵥ X`. -/
theorem isfft_eq_unitaryDFT2D_mulVec [NeZero N] (X : Fin M × Fin N → ℂ)
    (m : Fin M) (n : Fin N) :
    isfft X (m, n) = (Matrix.unitaryDFT2D M N *ᵥ X) (m, -n) := by
  simp only [isfft_apply, Matrix.mulVec, dotProduct, Matrix.unitaryDFT2D_apply,
    Matrix.unitaryDFT1D_apply]
  rw [Finset.mul_sum]
  conv_rhs => rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hphase := exp_neg_fin_eq n k
  rw [← sqrt_mul_nat_inv M N, hphase,
    show 2 * ↑Real.pi * Complex.I * ((n.val : ℂ) * (k.val : ℂ) / (N : ℂ) -
        (m.val : ℂ) * (l.val : ℂ) / (M : ℂ)) =
      -(2 * ↑Real.pi * Complex.I * (m.val : ℂ) * (l.val : ℂ) / (M : ℂ)) +
        2 * ↑Real.pi * Complex.I * (n.val : ℂ) * (k.val : ℂ) / (N : ℂ) by ring,
    Complex.exp_add]
  ring

/-- Bridge between `sfft` and `(Matrix.unitaryDFT2D M N)ᴴ`. -/
theorem sfft_eq_conjTranspose_unitaryDFT2D_mulVec [NeZero N] (Y : Fin M × Fin N → ℂ)
    (l : Fin M) (k : Fin N) :
    sfft Y (l, k) = ((Matrix.unitaryDFT2D M N)ᴴ *ᵥ (fun p ↦ Y (p.1, -p.2))) (l, k) := by
  simp only [sfft_apply, Matrix.mulVec, dotProduct]
  rw [Finset.mul_sum]
  conv_rhs => rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Fintype.sum_equiv (Equiv.neg (Fin N)) _ _ fun n ↦ ?_
  simp only [Equiv.neg_apply, neg_neg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [Matrix.conjTranspose_apply, Matrix.unitaryDFT2D_apply, Matrix.unitaryDFT1D_apply,
    star_mul', star_inv₀]
  have hstar_sqrt : ∀ c : ℕ, star (Real.sqrt c : ℂ) = (Real.sqrt c : ℂ) := fun c ↦ by
    rw [Complex.star_def, Complex.conj_ofReal]
  have hphase : Complex.exp (-2 * ↑Real.pi * Complex.I * ((n.val : ℂ) * (k.val : ℂ) / (N : ℂ) -
      (m.val : ℂ) * (l.val : ℂ) / (M : ℂ))) =
      Complex.exp (2 * ↑Real.pi * Complex.I * (m.val : ℂ) * (l.val : ℂ) / (M : ℂ)) *
        Complex.exp (-(2 * ↑Real.pi * Complex.I * (n.val : ℂ) * (k.val : ℂ) / (N : ℂ))) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hn_star : star (Complex.exp (-(2 * ↑Real.pi * Complex.I * ((-n).val : ℂ) * (k.val : ℂ) /
      (N : ℂ)))) =
      Complex.exp (-(2 * ↑Real.pi * Complex.I * (n.val : ℂ) * (k.val : ℂ) / (N : ℂ))) := by
    rw [exp_neg_fin_eq n k, Complex.star_def, ← Complex.exp_conj]
    congr 1; simp [Complex.conj_ofReal, map_ofNat]; ring
  rw [hstar_sqrt M, hstar_sqrt N, star_exp_neg_div, hn_star, hphase, ← sqrt_mul_nat_inv M N]
  ring

/-- Left inversion of the symplectic Fourier transform: `sfft (isfft X) = X`. -/
@[simp] theorem sfft_isfft [NeZero M] [NeZero N] (X : Fin M × Fin N → ℂ) :
    sfft (isfft X) = X := by
  ext ⟨l, k⟩
  rw [sfft_eq_conjTranspose_unitaryDFT2D_mulVec]
  have hfun : (fun p : Fin M × Fin N ↦ isfft X (p.1, -p.2)) = Matrix.unitaryDFT2D M N *ᵥ X := by
    ext ⟨m, n⟩
    rw [isfft_eq_unitaryDFT2D_mulVec, neg_neg]
  rw [hfun, Matrix.unitaryDFT2D_conjTranspose_mulVec_self]

/-- Right inversion of the symplectic Fourier transform: `isfft (sfft Y) = Y`. -/
@[simp] theorem isfft_sfft [NeZero M] [NeZero N] (Y : Fin M × Fin N → ℂ) :
    isfft (sfft Y) = Y := by
  ext ⟨m, n⟩
  rw [isfft_eq_unitaryDFT2D_mulVec]
  have hfun : sfft Y = (Matrix.unitaryDFT2D M N)ᴴ *ᵥ (fun p ↦ Y (p.1, -p.2)) := by
    ext ⟨l, k⟩
    exact sfft_eq_conjTranspose_unitaryDFT2D_mulVec Y l k
  rw [hfun, Matrix.unitaryDFT2D_mulVec_conjTranspose_self, neg_neg]

/-- Linear equivalence `(Fin M × Fin N → ℂ) ≃ₗ[ℂ] (Fin M × Fin N → ℂ)` given by `isfft` and
`sfft`. -/
noncomputable def isfftEquiv [NeZero M] [NeZero N] :
    (Fin M × Fin N → ℂ) ≃ₗ[ℂ] (Fin M × Fin N → ℂ) where
  toFun := isfft
  map_add' := isfft_add
  map_smul' := isfft_smul
  invFun := sfft
  left_inv := sfft_isfft
  right_inv := isfft_sfft

@[simp] theorem isfftEquiv_apply [NeZero M] [NeZero N] (X : Fin M × Fin N → ℂ) :
    isfftEquiv X = isfft X := by rfl

@[simp] theorem isfftEquiv_symm_apply [NeZero M] [NeZero N] (Y : Fin M × Fin N → ℂ) :
    isfftEquiv.symm Y = sfft Y := by rfl

/-- Plancherel/Parseval norm-square conservation for `isfft`. -/
theorem sum_norm_sq_isfft [NeZero M] [NeZero N] (X : Fin M × Fin N → ℂ) :
    ∑ p : Fin M × Fin N, ‖isfft X p‖ ^ 2 = ∑ p : Fin M × Fin N, ‖X p‖ ^ 2 := by
  have h1 : ∑ p : Fin M × Fin N, ‖isfft X p‖ ^ 2 =
      ∑ p : Fin M × Fin N, ‖(Matrix.unitaryDFT2D M N *ᵥ X) (p.1, -p.2)‖ ^ 2 :=
    Finset.sum_congr rfl fun ⟨m, n⟩ _ ↦ by rw [isfft_eq_unitaryDFT2D_mulVec]
  rw [h1]
  have h2 : ∑ p : Fin M × Fin N, ‖(Matrix.unitaryDFT2D M N *ᵥ X) (p.1, -p.2)‖ ^ 2 =
      ∑ q : Fin M × Fin N, ‖(Matrix.unitaryDFT2D M N *ᵥ X) q‖ ^ 2 :=
    Fintype.sum_equiv (Equiv.prodCongr (Equiv.refl (Fin M)) (Equiv.neg (Fin N))) _ _ fun _ ↦ rfl
  rw [h2, Matrix.sum_norm_sq_unitaryDFT2D_mulVec]

/-- Plancherel/Parseval norm-square conservation for `sfft`. -/
theorem sum_norm_sq_sfft [NeZero M] [NeZero N] (Y : Fin M × Fin N → ℂ) :
    ∑ p : Fin M × Fin N, ‖sfft Y p‖ ^ 2 = ∑ p : Fin M × Fin N, ‖Y p‖ ^ 2 := by
  have h := sum_norm_sq_isfft (sfft Y)
  rw [isfft_sfft] at h
  exact h.symm

/-- Symplectic Fourier shift property relating `Matrix.circShift2D` to TF phase modulation. -/
theorem isfft_circShift2D [NeZero M] [NeZero N] (s : Fin M × Fin N)
    (X : Fin M × Fin N → ℂ) (m : Fin M) (n : Fin N) :
    isfft (Matrix.circShift2D s X) (m, n) =
      Complex.exp (2 * ↑Real.pi * Complex.I * ((n.val : ℂ) * (s.2.val : ℂ) / (N : ℂ) -
        (m.val : ℂ) * (s.1.val : ℂ) / (M : ℂ))) * isfft X (m, n) := by
  rw [isfft_eq_unitaryDFT2D_mulVec, isfft_eq_unitaryDFT2D_mulVec,
    Matrix.unitaryDFT2D_mulVec_circShift2D]
  congr 1
  dsimp only
  have hphase := exp_neg_fin_eq n s.2
  rw [show Complex.exp (-(2 * ↑Real.pi * Complex.I * (m.val : ℂ) * (s.1.val : ℂ) / (M : ℂ)) -
        2 * ↑Real.pi * Complex.I * ((-n).val : ℂ) * (s.2.val : ℂ) / (N : ℂ)) =
      Complex.exp (-(2 * ↑Real.pi * Complex.I * (m.val : ℂ) * (s.1.val : ℂ) / (M : ℂ))) *
        Complex.exp (-(2 * ↑Real.pi * Complex.I * ((-n).val : ℂ) * (s.2.val : ℂ) / (N : ℂ))) by
      rw [← Complex.exp_add]; congr 1,
    hphase, ← Complex.exp_add]
  congr 1; ring

/-- Dual symplectic shift property: multiplying a TF array by the symplectic phase produces a 2D
circular shift in the DD domain under `sfft`. -/
theorem sfft_mul_phase_shift [NeZero M] [NeZero N] (s : Fin M × Fin N)
    (Y : Fin M × Fin N → ℂ) (p : Fin M × Fin N) :
    sfft (fun q ↦ Y q * Complex.exp (2 * ↑Real.pi * Complex.I *
        ((q.2.val : ℂ) * (s.2.val : ℂ) / (N : ℂ) - (q.1.val : ℂ) * (s.1.val : ℂ) / (M : ℂ)))) p =
      Matrix.circShift2D s (sfft Y) p := by
  have hfun : (fun q ↦ Y q * Complex.exp (2 * ↑Real.pi * Complex.I *
      ((q.2.val : ℂ) * (s.2.val : ℂ) / (N : ℂ) - (q.1.val : ℂ) * (s.1.val : ℂ) / (M : ℂ)))) =
      isfft (Matrix.circShift2D s (sfft Y)) := by
    ext ⟨m, n⟩
    rw [isfft_circShift2D, isfft_sfft]
    ring
  rw [hfun, sfft_isfft]

/-- Symplectic Fourier circular convolution theorem via `Matrix.circConv2D`. -/
theorem isfft_circConv2D [NeZero M] [NeZero N] (H X : Fin M × Fin N → ℂ) (p : Fin M × Fin N) :
    isfft (Matrix.circConv2D H X) p =
      (Real.sqrt ((M * N : ℕ) : ℝ) : ℂ) * (isfft H p * isfft X p) := by
  rcases p with ⟨m, n⟩
  rw [isfft_eq_unitaryDFT2D_mulVec, isfft_eq_unitaryDFT2D_mulVec, isfft_eq_unitaryDFT2D_mulVec,
    Matrix.unitaryDFT2D_mulVec_circConv2D]
  dsimp only
  rw [Complex.real_smul]

/-- Delay-Doppler point impulse supported at `(l₀, k₀)`. -/
def ddImpulse (M N : ℕ) (l₀ : Fin M) (k₀ : Fin N) : Fin M × Fin N → ℂ :=
  fun p ↦ if p = (l₀, k₀) then 1 else 0

theorem ddImpulse_def (M N : ℕ) (l₀ : Fin M) (k₀ : Fin N) :
    ddImpulse M N l₀ k₀ = fun p ↦ if p = (l₀, k₀) then 1 else 0 := by rfl

@[simp, grind =] theorem ddImpulse_apply (M N : ℕ) (l₀ : Fin M) (k₀ : Fin N)
    (p : Fin M × Fin N) :
    ddImpulse M N l₀ k₀ p = if p = (l₀, k₀) then 1 else 0 := by rfl

/-- Explicit ISFFT of a delay-Doppler point impulse. -/
theorem isfft_ddImpulse (M N : ℕ) (l₀ : Fin M) (k₀ : Fin N) (m : Fin M) (n : Fin N) :
    isfft (ddImpulse M N l₀ k₀) (m, n) =
      (Real.sqrt ((M * N : ℕ) : ℝ) : ℂ)⁻¹ *
        Complex.exp (2 * ↑Real.pi * Complex.I *
          ((n.val : ℂ) * (k₀.val : ℂ) / (N : ℂ) - (m.val : ℂ) * (l₀.val : ℂ) / (M : ℂ))) := by
  simp only [isfft_apply, ddImpulse_apply, Prod.mk.injEq, ite_mul, one_mul, zero_mul]
  congr 1
  have hinner : ∀ k : Fin N,
      (∑ l : Fin M, if l = l₀ ∧ k = k₀ then
        Complex.exp (2 * ↑Real.pi * Complex.I *
          ((n.val : ℂ) * (k.val : ℂ) / (N : ℂ) - (m.val : ℂ) * (l.val : ℂ) / (M : ℂ)))
        else 0) =
      if k = k₀ then
        Complex.exp (2 * ↑Real.pi * Complex.I *
          ((n.val : ℂ) * (k₀.val : ℂ) / (N : ℂ) - (m.val : ℂ) * (l₀.val : ℂ) / (M : ℂ)))
      else 0 := fun k ↦ by
    by_cases hk : k = k₀
    · subst hk; simp [Finset.sum_ite_eq']
    · simp [hk]
  simp_rw [hinner]
  simp

/-- Full time-frequency diversity / uniform spreading of any delay-Doppler point impulse:
every TF bin has constant magnitude `(Real.sqrt (M * N))⁻¹`. -/
theorem norm_isfft_ddImpulse (M N : ℕ) (l₀ : Fin M) (k₀ : Fin N) (m : Fin M) (n : Fin N) :
    ‖isfft (ddImpulse M N l₀ k₀) (m, n)‖ = (Real.sqrt ((M : ℝ) * (N : ℝ)))⁻¹ := by
  rw [isfft_ddImpulse, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), Nat.cast_mul]
  have hexp : Complex.exp (2 * ↑Real.pi * Complex.I * ((n.val : ℂ) * (k₀.val : ℂ) / (N : ℂ) -
      (m.val : ℂ) * (l₀.val : ℂ) / (M : ℂ))) =
      Complex.exp (((2 * Real.pi * ((n.val : ℝ) * (k₀.val : ℝ) / (N : ℝ) -
        (m.val : ℝ) * (l₀.val : ℝ) / (M : ℝ)) : ℝ) : ℂ) * Complex.I) := by
    congr 1; push_cast; ring
  rw [hexp, Complex.norm_exp_ofReal_mul_I, mul_one]

end SymplecticFourier

/-! ### Heisenberg Modulation and Wigner Demodulation -/

section ModulationDemodulation

variable {M N : ℕ}

/-- Continuous-time Heisenberg multicarrier modulation mapping a TF grid `XTF` to a continuous
time-domain waveform using transmit shaping pulse `gtx`. -/
noncomputable def heisenbergMod (T Δf : ℝ) (gtx : ℝ → ℂ) (XTF : Fin M × Fin N → ℂ)
    (t : ℝ) : ℂ :=
  ∑ n : Fin N, ∑ m : Fin M, XTF (m, n) * gtx (t - (n.val : ℝ) * T) *
    Complex.exp (2 * ↑Real.pi * Complex.I * (m.val : ℂ) * (Δf : ℂ) *
      ((t : ℂ) - (n.val : ℂ) * (T : ℂ)))

theorem heisenbergMod_def (T Δf : ℝ) (gtx : ℝ → ℂ) (XTF : Fin M × Fin N → ℂ) :
    heisenbergMod T Δf gtx XTF = fun t ↦ ∑ n : Fin N, ∑ m : Fin M,
      XTF (m, n) * gtx (t - (n.val : ℝ) * T) *
        Complex.exp (2 * ↑Real.pi * Complex.I * (m.val : ℂ) * (Δf : ℂ) *
          ((t : ℂ) - (n.val : ℂ) * (T : ℂ))) := by
  rfl

@[simp, grind =] theorem heisenbergMod_apply (T Δf : ℝ) (gtx : ℝ → ℂ)
    (XTF : Fin M × Fin N → ℂ) (t : ℝ) :
    heisenbergMod T Δf gtx XTF t = ∑ n : Fin N, ∑ m : Fin M,
      XTF (m, n) * gtx (t - (n.val : ℝ) * T) *
        Complex.exp (2 * ↑Real.pi * Complex.I * (m.val : ℂ) * (Δf : ℂ) *
          ((t : ℂ) - (n.val : ℂ) * (T : ℂ))) := by
  rfl

@[simp] theorem heisenbergMod_zero (T Δf : ℝ) (gtx : ℝ → ℂ) :
    heisenbergMod (M := M) (N := N) T Δf gtx 0 = 0 := by
  ext t; simp [heisenbergMod_apply]

theorem heisenbergMod_add (T Δf : ℝ) (gtx : ℝ → ℂ) (X₁ X₂ : Fin M × Fin N → ℂ) :
    heisenbergMod T Δf gtx (X₁ + X₂) =
      heisenbergMod T Δf gtx X₁ + heisenbergMod T Δf gtx X₂ := by
  ext t; simp only [heisenbergMod_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem heisenbergMod_smul (T Δf : ℝ) (gtx : ℝ → ℂ) (c : ℂ) (X : Fin M × Fin N → ℂ) :
    heisenbergMod T Δf gtx (c • X) = c • heisenbergMod T Δf gtx X := by
  ext t; simp only [heisenbergMod_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]

theorem heisenbergMod_sum {ι : Type*} (T Δf : ℝ) (gtx : ℝ → ℂ)
    (s : Finset ι) (X : ι → Fin M × Fin N → ℂ) :
    heisenbergMod T Δf gtx (∑ i ∈ s, X i) = ∑ i ∈ s, heisenbergMod T Δf gtx (X i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [Finset.sum_insert hi, heisenbergMod_add, ih]

/-- Continuous-time OTFS modulation composing ISFFT with Heisenberg multicarrier modulation. -/
noncomputable def otfsMod (T Δf : ℝ) (gtx : ℝ → ℂ) (XDD : Fin M × Fin N → ℂ) (t : ℝ) : ℂ :=
  heisenbergMod T Δf gtx (isfft XDD) t

theorem otfsMod_def (T Δf : ℝ) (gtx : ℝ → ℂ) (XDD : Fin M × Fin N → ℂ) :
    otfsMod T Δf gtx XDD = heisenbergMod T Δf gtx (isfft XDD) := by rfl

@[simp, grind =] theorem otfsMod_apply (T Δf : ℝ) (gtx : ℝ → ℂ)
    (XDD : Fin M × Fin N → ℂ) (t : ℝ) :
    otfsMod T Δf gtx XDD t = heisenbergMod T Δf gtx (isfft XDD) t := by rfl

@[simp] theorem otfsMod_zero (T Δf : ℝ) (gtx : ℝ → ℂ) :
    otfsMod (M := M) (N := N) T Δf gtx 0 = 0 := by
  simp [otfsMod_def]

theorem otfsMod_add (T Δf : ℝ) (gtx : ℝ → ℂ) (X₁ X₂ : Fin M × Fin N → ℂ) :
    otfsMod T Δf gtx (X₁ + X₂) = otfsMod T Δf gtx X₁ + otfsMod T Δf gtx X₂ := by
  simp [otfsMod_def, isfft_add, heisenbergMod_add]

theorem otfsMod_smul (T Δf : ℝ) (gtx : ℝ → ℂ) (c : ℂ) (X : Fin M × Fin N → ℂ) :
    otfsMod T Δf gtx (c • X) = c • otfsMod T Δf gtx X := by
  simp [otfsMod_def, isfft_smul, heisenbergMod_smul]

theorem otfsMod_sum {ι : Type*} (T Δf : ℝ) (gtx : ℝ → ℂ)
    (s : Finset ι) (X : ι → Fin M × Fin N → ℂ) :
    otfsMod T Δf gtx (∑ i ∈ s, X i) = ∑ i ∈ s, otfsMod T Δf gtx (X i) := by
  simp [otfsMod_def, isfft_sum, heisenbergMod_sum]

/-- Continuous-time Wigner demodulation projecting a received waveform `r` onto the TF grid
using receive filter `grx`. -/
noncomputable def wignerDemod (T Δf : ℝ) (grx : ℝ → ℂ) (r : ℝ → ℂ)
    (p : Fin M × Fin N) : ℂ :=
  ∫ t : ℝ, r t * star (grx (t - (p.2.val : ℝ) * T)) *
    Complex.exp (-2 * ↑Real.pi * Complex.I * (p.1.val : ℂ) * (Δf : ℂ) *
      ((t : ℂ) - (p.2.val : ℂ) * (T : ℂ)))

theorem wignerDemod_def (T Δf : ℝ) (grx : ℝ → ℂ) (r : ℝ → ℂ) :
    wignerDemod (M := M) (N := N) T Δf grx r = fun p ↦
      ∫ t : ℝ, r t * star (grx (t - (p.2.val : ℝ) * T)) *
        Complex.exp (-2 * ↑Real.pi * Complex.I * (p.1.val : ℂ) * (Δf : ℂ) *
          ((t : ℂ) - (p.2.val : ℂ) * (T : ℂ))) := by
  rfl

@[simp, grind =] theorem wignerDemod_apply (T Δf : ℝ) (grx : ℝ → ℂ) (r : ℝ → ℂ)
    (p : Fin M × Fin N) :
    wignerDemod T Δf grx r p =
      ∫ t : ℝ, r t * star (grx (t - (p.2.val : ℝ) * T)) *
        Complex.exp (-2 * ↑Real.pi * Complex.I * (p.1.val : ℂ) * (Δf : ℂ) *
          ((t : ℂ) - (p.2.val : ℂ) * (T : ℂ))) := by
  rfl

@[simp] theorem wignerDemod_zero (T Δf : ℝ) (grx : ℝ → ℂ) :
    wignerDemod (M := M) (N := N) T Δf grx 0 = 0 := by
  ext p; simp [wignerDemod_apply]

theorem wignerDemod_add (T Δf : ℝ) (grx r₁ r₂ : ℝ → ℂ)
    (h₁ : ∀ p : Fin M × Fin N, Integrable (fun t : ℝ ↦ r₁ t *
      star (grx (t - (p.2.val : ℝ) * T)) *
      Complex.exp (-2 * ↑Real.pi * Complex.I * (p.1.val : ℂ) * (Δf : ℂ) *
        ((t : ℂ) - (p.2.val : ℂ) * (T : ℂ)))))
    (h₂ : ∀ p : Fin M × Fin N, Integrable (fun t : ℝ ↦ r₂ t *
      star (grx (t - (p.2.val : ℝ) * T)) *
      Complex.exp (-2 * ↑Real.pi * Complex.I * (p.1.val : ℂ) * (Δf : ℂ) *
        ((t : ℂ) - (p.2.val : ℂ) * (T : ℂ))))) :
    wignerDemod (M := M) (N := N) T Δf grx (r₁ + r₂) =
      wignerDemod (M := M) (N := N) T Δf grx r₁ +
        wignerDemod (M := M) (N := N) T Δf grx r₂ := by
  ext p
  simp only [wignerDemod_apply, Pi.add_apply]
  have hfun : (fun t : ℝ ↦ (r₁ t + r₂ t) * star (grx (t - (p.2.val : ℝ) * T)) *
      Complex.exp (-2 * ↑Real.pi * Complex.I * (p.1.val : ℂ) * (Δf : ℂ) *
        ((t : ℂ) - (p.2.val : ℂ) * (T : ℂ)))) =
      (fun t : ℝ ↦ r₁ t * star (grx (t - (p.2.val : ℝ) * T)) *
        Complex.exp (-2 * ↑Real.pi * Complex.I * (p.1.val : ℂ) * (Δf : ℂ) *
          ((t : ℂ) - (p.2.val : ℂ) * (T : ℂ))) +
        r₂ t * star (grx (t - (p.2.val : ℝ) * T)) *
          Complex.exp (-2 * ↑Real.pi * Complex.I * (p.1.val : ℂ) * (Δf : ℂ) *
            ((t : ℂ) - (p.2.val : ℂ) * (T : ℂ)))) := by
    ext t; ring
  rw [hfun, integral_add (h₁ p) (h₂ p)]

theorem wignerDemod_smul (T Δf : ℝ) (grx : ℝ → ℂ) (c : ℂ) (r : ℝ → ℂ) :
    wignerDemod (M := M) (N := N) T Δf grx (c • r) =
      c • wignerDemod (M := M) (N := N) T Δf grx r := by
  ext p
  simp only [wignerDemod_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact integral_const_mul c _

theorem wignerDemod_sum {ι : Type*} (T Δf : ℝ) (grx : ℝ → ℂ)
    (s : Finset ι) (r : ι → ℝ → ℂ)
    (hr : ∀ i ∈ s, ∀ p : Fin M × Fin N, Integrable (fun t : ℝ ↦ r i t *
      star (grx (t - (p.2.val : ℝ) * T)) *
      Complex.exp (-2 * ↑Real.pi * Complex.I * (p.1.val : ℂ) * (Δf : ℂ) *
        ((t : ℂ) - (p.2.val : ℂ) * (T : ℂ))))) :
    wignerDemod (M := M) (N := N) T Δf grx (fun t ↦ ∑ i ∈ s, r i t) =
      ∑ i ∈ s, wignerDemod (M := M) (N := N) T Δf grx (r i) := by
  ext p
  simp only [wignerDemod_apply, Finset.sum_apply, Finset.sum_mul]
  exact integral_finsetSum s fun i hi ↦ hr i hi p

/-- Continuous-time OTFS demodulation composing Wigner demodulation with SFFT. -/
noncomputable def otfsDemod (T Δf : ℝ) (grx : ℝ → ℂ) (r : ℝ → ℂ) : Fin M × Fin N → ℂ :=
  sfft (wignerDemod T Δf grx r)

theorem otfsDemod_def (T Δf : ℝ) (grx : ℝ → ℂ) (r : ℝ → ℂ) :
    otfsDemod (M := M) (N := N) T Δf grx r = sfft (wignerDemod T Δf grx r) := by rfl

@[simp, grind =] theorem otfsDemod_apply (T Δf : ℝ) (grx : ℝ → ℂ) (r : ℝ → ℂ)
    (p : Fin M × Fin N) :
    otfsDemod T Δf grx r p = sfft (wignerDemod T Δf grx r) p := by rfl

@[simp] theorem otfsDemod_zero (T Δf : ℝ) (grx : ℝ → ℂ) :
    otfsDemod (M := M) (N := N) T Δf grx 0 = 0 := by
  simp [otfsDemod_def]

theorem otfsDemod_add (T Δf : ℝ) (grx r₁ r₂ : ℝ → ℂ)
    (h₁ : ∀ p : Fin M × Fin N, Integrable (fun t : ℝ ↦ r₁ t *
      star (grx (t - (p.2.val : ℝ) * T)) *
      Complex.exp (-2 * ↑Real.pi * Complex.I * (p.1.val : ℂ) * (Δf : ℂ) *
        ((t : ℂ) - (p.2.val : ℂ) * (T : ℂ)))))
    (h₂ : ∀ p : Fin M × Fin N, Integrable (fun t : ℝ ↦ r₂ t *
      star (grx (t - (p.2.val : ℝ) * T)) *
      Complex.exp (-2 * ↑Real.pi * Complex.I * (p.1.val : ℂ) * (Δf : ℂ) *
        ((t : ℂ) - (p.2.val : ℂ) * (T : ℂ))))) :
    otfsDemod (M := M) (N := N) T Δf grx (r₁ + r₂) =
      otfsDemod (M := M) (N := N) T Δf grx r₁ +
        otfsDemod (M := M) (N := N) T Δf grx r₂ := by
  rw [otfsDemod_def, otfsDemod_def, otfsDemod_def,
    wignerDemod_add (M := M) (N := N) T Δf grx r₁ r₂ h₁ h₂, sfft_add]

theorem otfsDemod_smul (T Δf : ℝ) (grx : ℝ → ℂ) (c : ℂ) (r : ℝ → ℂ) :
    otfsDemod (M := M) (N := N) T Δf grx (c • r) =
      c • otfsDemod (M := M) (N := N) T Δf grx r := by
  simp [otfsDemod_def, wignerDemod_smul, sfft_smul]

theorem otfsDemod_sum {ι : Type*} (T Δf : ℝ) (grx : ℝ → ℂ)
    (s : Finset ι) (r : ι → ℝ → ℂ)
    (hr : ∀ i ∈ s, ∀ p : Fin M × Fin N, Integrable (fun t : ℝ ↦ r i t *
      star (grx (t - (p.2.val : ℝ) * T)) *
      Complex.exp (-2 * ↑Real.pi * Complex.I * (p.1.val : ℂ) * (Δf : ℂ) *
        ((t : ℂ) - (p.2.val : ℂ) * (T : ℂ))))) :
    otfsDemod (M := M) (N := N) T Δf grx (fun t ↦ ∑ i ∈ s, r i t) =
      ∑ i ∈ s, otfsDemod (M := M) (N := N) T Δf grx (r i) := by
  rw [otfsDemod_def, wignerDemod_sum (M := M) (N := N) T Δf grx s r hr, sfft_sum]
  rfl

end ModulationDemodulation

/-! ### Cross-Ambiguity Integral and Ideal-Pulse OTFS Input-Output Theorems -/

section InputOutput

variable {M N : ℕ}

/-- Continuous-time cross-ambiguity integral between transmit pulse `gtx` and receive pulse
`grx` at delay offset `τ` and Doppler offset `ν`. -/
noncomputable def crossAmbiguity (grx gtx : ℝ → ℂ) (τ ν : ℝ) : ℂ :=
  ∫ u : ℝ, gtx u * star (grx (u - τ)) *
    Complex.exp (-2 * ↑Real.pi * Complex.I * (ν : ℂ) * (u : ℂ))

theorem crossAmbiguity_def (grx gtx : ℝ → ℂ) (τ ν : ℝ) :
    crossAmbiguity grx gtx τ ν =
      ∫ u : ℝ, gtx u * star (grx (u - τ)) *
        Complex.exp (-2 * ↑Real.pi * Complex.I * (ν : ℂ) * (u : ℂ)) := by
  rfl

@[simp, grind =] theorem crossAmbiguity_apply (grx gtx : ℝ → ℂ) (τ ν : ℝ) :
    crossAmbiguity grx gtx τ ν =
      ∫ u : ℝ, gtx u * star (grx (u - τ)) *
        Complex.exp (-2 * ↑Real.pi * Complex.I * (ν : ℂ) * (u : ℂ)) := by
  rfl

private lemma singlePath_term_eq (T Δf τ ν : ℝ) (hTΔf : T * Δf = 1) (α : ℂ)
    (gtx grx : ℝ → ℂ) (XTF : Fin M × Fin N → ℂ) (m m' : Fin M) (n n' : Fin N) (u : ℝ) :
    (α * (XTF (m', n') * gtx u *
      Complex.exp (2 * ↑Real.pi * Complex.I * (m'.val : ℂ) * (Δf : ℂ) * (u : ℂ))) *
      Complex.exp (2 * ↑Real.pi * Complex.I * (ν : ℂ) * ((u : ℂ) + (n'.val : ℂ) * (T : ℂ))) *
      star (grx (u + τ + (n'.val : ℝ) * T - (n.val : ℝ) * T)) *
      Complex.exp (-2 * ↑Real.pi * Complex.I * (m.val : ℂ) * (Δf : ℂ) *
        ((u : ℂ) + (τ : ℂ) + (n'.val : ℂ) * (T : ℂ) - (n.val : ℂ) * (T : ℂ)))) =
      (α * XTF (m', n') * Complex.exp (2 * ↑Real.pi * Complex.I *
        ((ν : ℂ) * (n'.val : ℂ) * (T : ℂ) - (m.val : ℂ) * (Δf : ℂ) * (τ : ℂ)))) *
      (gtx u * star (grx (u - (((n.val : ℝ) - (n'.val : ℝ)) * T - τ))) *
        Complex.exp (-2 * ↑Real.pi * Complex.I *
          (((m.val : ℂ) - (m'.val : ℂ)) * (Δf : ℂ) - (ν : ℂ)) * (u : ℂ))) := by
  have hgrx : u + τ + (n'.val : ℝ) * T - (n.val : ℝ) * T =
      u - (((n.val : ℝ) - (n'.val : ℝ)) * T - τ) := by ring
  have hTΔfC : (T : ℂ) * (Δf : ℂ) = 1 := by exact_mod_cast hTΔf
  have hexp :
      Complex.exp (2 * ↑Real.pi * Complex.I * (m'.val : ℂ) * (Δf : ℂ) * (u : ℂ)) *
        Complex.exp (2 * ↑Real.pi * Complex.I * (ν : ℂ) * ((u : ℂ) + (n'.val : ℂ) * (T : ℂ))) *
        Complex.exp (-2 * ↑Real.pi * Complex.I * (m.val : ℂ) * (Δf : ℂ) *
          ((u : ℂ) + (τ : ℂ) + (n'.val : ℂ) * (T : ℂ) - (n.val : ℂ) * (T : ℂ))) =
        Complex.exp (2 * ↑Real.pi * Complex.I *
          ((ν : ℂ) * (n'.val : ℂ) * (T : ℂ) - (m.val : ℂ) * (Δf : ℂ) * (τ : ℂ))) *
          Complex.exp (-2 * ↑Real.pi * Complex.I *
            (((m.val : ℂ) - (m'.val : ℂ)) * (Δf : ℂ) - (ν : ℂ)) * (u : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    have hsplit :
        2 * ↑Real.pi * Complex.I * (m'.val : ℂ) * (Δf : ℂ) * (u : ℂ) +
          2 * ↑Real.pi * Complex.I * (ν : ℂ) * ((u : ℂ) + (n'.val : ℂ) * (T : ℂ)) +
          -2 * ↑Real.pi * Complex.I * (m.val : ℂ) * (Δf : ℂ) *
            ((u : ℂ) + (τ : ℂ) + (n'.val : ℂ) * (T : ℂ) - (n.val : ℂ) * (T : ℂ)) =
          (2 * ↑Real.pi * Complex.I *
            ((ν : ℂ) * (n'.val : ℂ) * (T : ℂ) - (m.val : ℂ) * (Δf : ℂ) * (τ : ℂ)) +
            -2 * ↑Real.pi * Complex.I *
              (((m.val : ℂ) - (m'.val : ℂ)) * (Δf : ℂ) - (ν : ℂ)) * (u : ℂ)) +
            (((m.val : ℤ) * ((n.val : ℤ) - (n'.val : ℤ)) : ℤ) : ℂ) *
              (2 * ↑Real.pi * Complex.I) := by
      push_cast
      linear_combination (2 * ↑Real.pi * Complex.I * (m.val : ℂ) *
        ((n.val : ℂ) - (n'.val : ℂ))) * hTΔfC
    rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hgrx]
  calc α * (XTF (m', n') * gtx u *
        Complex.exp (2 * ↑Real.pi * Complex.I * (m'.val : ℂ) * (Δf : ℂ) * (u : ℂ))) *
        Complex.exp (2 * ↑Real.pi * Complex.I * (ν : ℂ) * ((u : ℂ) + (n'.val : ℂ) * (T : ℂ))) *
        star (grx (u - (((n.val : ℝ) - (n'.val : ℝ)) * T - τ))) *
        Complex.exp (-2 * ↑Real.pi * Complex.I * (m.val : ℂ) * (Δf : ℂ) *
          ((u : ℂ) + (τ : ℂ) + (n'.val : ℂ) * (T : ℂ) - (n.val : ℂ) * (T : ℂ)))
      = α * XTF (m', n') * gtx u * star (grx (u - (((n.val : ℝ) - (n'.val : ℝ)) * T - τ))) *
          (Complex.exp (2 * ↑Real.pi * Complex.I * (m'.val : ℂ) * (Δf : ℂ) * (u : ℂ)) *
            Complex.exp (2 * ↑Real.pi * Complex.I * (ν : ℂ) *
              ((u : ℂ) + (n'.val : ℂ) * (T : ℂ))) *
            Complex.exp (-2 * ↑Real.pi * Complex.I * (m.val : ℂ) * (Δf : ℂ) *
              ((u : ℂ) + (τ : ℂ) + (n'.val : ℂ) * (T : ℂ) - (n.val : ℂ) * (T : ℂ)))) := by
        ring
    _ = (α * XTF (m', n') * Complex.exp (2 * ↑Real.pi * Complex.I *
          ((ν : ℂ) * (n'.val : ℂ) * (T : ℂ) - (m.val : ℂ) * (Δf : ℂ) * (τ : ℂ)))) *
          (gtx u * star (grx (u - (((n.val : ℝ) - (n'.val : ℝ)) * T - τ))) *
            Complex.exp (-2 * ↑Real.pi * Complex.I *
              (((m.val : ℂ) - (m'.val : ℂ)) * (Δf : ℂ) - (ν : ℂ)) * (u : ℂ))) := by
        rw [hexp]; ring

private lemma integrable_wignerDemod_singlePath_term (T Δf τ ν : ℝ) (hTΔf : T * Δf = 1) (α : ℂ)
    (gtx grx : ℝ → ℂ) (XTF : Fin M × Fin N → ℂ) (m m' : Fin M) (n n' : Fin N)
    (hint : Integrable (fun u : ℝ ↦
      gtx u * star (grx (u - (((n.val : ℝ) - (n'.val : ℝ)) * T - τ))) *
      Complex.exp (-2 * ↑Real.pi * Complex.I *
        (((m.val : ℂ) - (m'.val : ℂ)) * (Δf : ℂ) - (ν : ℂ)) * (u : ℂ)))) :
    Integrable (fun t : ℝ ↦
      (α * (XTF (m', n') * gtx (t - τ - (n'.val : ℝ) * T) *
        Complex.exp (2 * ↑Real.pi * Complex.I * (m'.val : ℂ) * (Δf : ℂ) *
          ((t : ℂ) - (τ : ℂ) - (n'.val : ℂ) * (T : ℂ)))) *
        Complex.exp (2 * ↑Real.pi * Complex.I * (ν : ℂ) * ((t : ℂ) - (τ : ℂ)))) *
        star (grx (t - (n.val : ℝ) * T)) *
        Complex.exp (-2 * ↑Real.pi * Complex.I * (m.val : ℂ) * (Δf : ℂ) *
          ((t : ℂ) - (n.val : ℂ) * (T : ℂ)))) := by
  have hscaled := hint.const_mul (α * XTF (m', n') * Complex.exp (2 * ↑Real.pi * Complex.I *
    ((ν : ℂ) * (n'.val : ℂ) * (T : ℂ) - (m.val : ℂ) * (Δf : ℂ) * (τ : ℂ))))
  have heq : (fun u : ℝ ↦ (α * XTF (m', n') * Complex.exp (2 * ↑Real.pi * Complex.I *
        ((ν : ℂ) * (n'.val : ℂ) * (T : ℂ) - (m.val : ℂ) * (Δf : ℂ) * (τ : ℂ)))) *
        (gtx u * star (grx (u - (((n.val : ℝ) - (n'.val : ℝ)) * T - τ))) *
          Complex.exp (-2 * ↑Real.pi * Complex.I *
            (((m.val : ℂ) - (m'.val : ℂ)) * (Δf : ℂ) - (ν : ℂ)) * (u : ℂ)))) =
      (fun u : ℝ ↦ (α * (XTF (m', n') * gtx u *
        Complex.exp (2 * ↑Real.pi * Complex.I * (m'.val : ℂ) * (Δf : ℂ) * (u : ℂ))) *
        Complex.exp (2 * ↑Real.pi * Complex.I * (ν : ℂ) *
          ((u : ℂ) + (n'.val : ℂ) * (T : ℂ))) *
        star (grx (u + τ + (n'.val : ℝ) * T - (n.val : ℝ) * T)) *
        Complex.exp (-2 * ↑Real.pi * Complex.I * (m.val : ℂ) * (Δf : ℂ) *
          ((u : ℂ) + (τ : ℂ) + (n'.val : ℂ) * (T : ℂ) - (n.val : ℂ) * (T : ℂ))))) := by
    ext u; exact (singlePath_term_eq T Δf τ ν hTΔf α gtx grx XTF m m' n n' u).symm
  rw [heq] at hscaled
  have hshift := hscaled.comp_add_right (-(τ + (n'.val : ℝ) * T))
  refine hshift.congr (Filter.Eventually.of_forall fun t ↦ ?_)
  have ht1 : t + -(τ + (n'.val : ℝ) * T) = t - τ - (n'.val : ℝ) * T := by ring
  have ht2 : t + -(τ + (n'.val : ℝ) * T) + τ + (n'.val : ℝ) * T - (n.val : ℝ) * T =
      t - (n.val : ℝ) * T := by ring
  dsimp only
  rw [ht2, ht1]
  simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_natCast]
  have ha : (t : ℂ) - (τ : ℂ) - (n'.val : ℂ) * (T : ℂ) + (n'.val : ℂ) * (T : ℂ) =
      (t : ℂ) - (τ : ℂ) := by ring
  have hb : (t : ℂ) - (τ : ℂ) - (n'.val : ℂ) * (T : ℂ) + (τ : ℂ) + (n'.val : ℂ) * (T : ℂ) -
      (n.val : ℂ) * (T : ℂ) = (t : ℂ) - (n.val : ℂ) * (T : ℂ) := by ring
  rw [ha, hb]

/-- Integrability of the Wigner demodulation integrand for a single-path delay-Doppler shifted
Heisenberg-modulated signal. -/
theorem integrable_wignerDemod_singlePath (T Δf τ ν : ℝ) (hTΔf : T * Δf = 1) (α : ℂ)
    (gtx grx : ℝ → ℂ) (XTF : Fin M × Fin N → ℂ)
    (hint : ∀ n n' : Fin N, ∀ m m' : Fin M,
      Integrable (fun u : ℝ ↦ gtx u * star (grx (u - (((n.val : ℝ) - (n'.val : ℝ)) * T - τ))) *
        Complex.exp (-2 * ↑Real.pi * Complex.I *
          (((m.val : ℂ) - (m'.val : ℂ)) * (Δf : ℂ) - (ν : ℂ)) * (u : ℂ))))
    (p : Fin M × Fin N) :
    Integrable (fun t : ℝ ↦
      (α * heisenbergMod T Δf gtx XTF (t - τ) *
        Complex.exp (2 * ↑Real.pi * Complex.I * (ν : ℂ) * ((t : ℂ) - (τ : ℂ)))) *
        star (grx (t - (p.2.val : ℝ) * T)) *
        Complex.exp (-2 * ↑Real.pi * Complex.I * (p.1.val : ℂ) * (Δf : ℂ) *
          ((t : ℂ) - (p.2.val : ℂ) * (T : ℂ)))) := by
  have hexpand : (fun t : ℝ ↦
      (α * heisenbergMod T Δf gtx XTF (t - τ) *
        Complex.exp (2 * ↑Real.pi * Complex.I * (ν : ℂ) * ((t : ℂ) - (τ : ℂ)))) *
        star (grx (t - (p.2.val : ℝ) * T)) *
        Complex.exp (-2 * ↑Real.pi * Complex.I * (p.1.val : ℂ) * (Δf : ℂ) *
          ((t : ℂ) - (p.2.val : ℂ) * (T : ℂ)))) =
      (fun t : ℝ ↦ ∑ n' : Fin N, ∑ m' : Fin M,
        (α * (XTF (m', n') * gtx (t - τ - (n'.val : ℝ) * T) *
          Complex.exp (2 * ↑Real.pi * Complex.I * (m'.val : ℂ) * (Δf : ℂ) *
            ((t : ℂ) - (τ : ℂ) - (n'.val : ℂ) * (T : ℂ)))) *
          Complex.exp (2 * ↑Real.pi * Complex.I * (ν : ℂ) * ((t : ℂ) - (τ : ℂ)))) *
          star (grx (t - (p.2.val : ℝ) * T)) *
          Complex.exp (-2 * ↑Real.pi * Complex.I * (p.1.val : ℂ) * (Δf : ℂ) *
            ((t : ℂ) - (p.2.val : ℂ) * (T : ℂ)))) := by
    ext t
    simp only [heisenbergMod_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n' _ ↦ Finset.sum_congr rfl fun m' _ ↦ by push_cast; ring
  rw [hexpand]
  refine integrable_finsetSum _ fun n' _ ↦ integrable_finsetSum _ fun m' _ ↦
    integrable_wignerDemod_singlePath_term T Δf τ ν hTΔf α gtx grx XTF p.1 m' p.2 n'
      (hint p.2 n' p.1 m')

/-- Time-frequency channel input-output relation under ideal pulse biorthogonality: a single
delay-Doppler path `(τ, ν)` acts diagonally on the TF grid with phase
`exp(2π i (ν n T - m Δf τ))`. -/
theorem wignerDemod_singlePath (T Δf τ ν : ℝ) (hTΔf : T * Δf = 1) (α : ℂ)
    (gtx grx : ℝ → ℂ) (XTF : Fin M × Fin N → ℂ)
    (hint : ∀ n n' : Fin N, ∀ m m' : Fin M,
      Integrable (fun u : ℝ ↦ gtx u * star (grx (u - (((n.val : ℝ) - (n'.val : ℝ)) * T - τ))) *
        Complex.exp (-2 * ↑Real.pi * Complex.I *
          (((m.val : ℂ) - (m'.val : ℂ)) * (Δf : ℂ) - (ν : ℂ)) * (u : ℂ))))
    (hbi : ∀ n n' : Fin N, ∀ m m' : Fin M,
      crossAmbiguity grx gtx (((n.val : ℝ) - (n'.val : ℝ)) * T - τ)
        (((m.val : ℝ) - (m'.val : ℝ)) * Δf - ν) = if n = n' ∧ m = m' then 1 else 0)
    (m : Fin M) (n : Fin N) :
    wignerDemod T Δf grx (fun t ↦ α * heisenbergMod T Δf gtx XTF (t - τ) *
        Complex.exp (2 * ↑Real.pi * Complex.I * (ν : ℂ) * ((t : ℂ) - (τ : ℂ)))) (m, n) =
      α * XTF (m, n) * Complex.exp (2 * ↑Real.pi * Complex.I *
        ((ν : ℂ) * (n.val : ℂ) * (T : ℂ) - (m.val : ℂ) * (Δf : ℂ) * (τ : ℂ))) := by
  simp only [wignerDemod_apply, heisenbergMod_apply, Finset.mul_sum, Finset.sum_mul,
    Complex.ofReal_sub]
  have hterm_int : ∀ n' : Fin N, ∀ m' : Fin M,
      Integrable (fun t : ℝ ↦
        (α * (XTF (m', n') * gtx (t - τ - (n'.val : ℝ) * T) *
          Complex.exp (2 * ↑Real.pi * Complex.I * (m'.val : ℂ) * (Δf : ℂ) *
            ((t : ℂ) - (τ : ℂ) - (n'.val : ℂ) * (T : ℂ)))) *
          Complex.exp (2 * ↑Real.pi * Complex.I * (ν : ℂ) * ((t : ℂ) - (τ : ℂ)))) *
          star (grx (t - (n.val : ℝ) * T)) *
          Complex.exp (-2 * ↑Real.pi * Complex.I * (m.val : ℂ) * (Δf : ℂ) *
            ((t : ℂ) - (n.val : ℂ) * (T : ℂ)))) := fun n' m' ↦
    integrable_wignerDemod_singlePath_term T Δf τ ν hTΔf α gtx grx XTF m m' n n' (hint n n' m m')
  have heq_integrand : (fun t : ℝ ↦ ∑ n' : Fin N, ∑ m' : Fin M,
      α * (XTF (m', n') * gtx (t - τ - (n'.val : ℝ) * T) *
        Complex.exp (2 * ↑Real.pi * Complex.I * (m'.val : ℂ) * (Δf : ℂ) *
          (((t : ℂ) - (τ : ℂ)) - (n'.val : ℂ) * (T : ℂ)))) *
        Complex.exp (2 * ↑Real.pi * Complex.I * (ν : ℂ) * ((t : ℂ) - (τ : ℂ))) *
        star (grx (t - (n.val : ℝ) * T)) *
        Complex.exp (-2 * ↑Real.pi * Complex.I * (m.val : ℂ) * (Δf : ℂ) *
          ((t : ℂ) - (n.val : ℂ) * (T : ℂ)))) =
      (fun t : ℝ ↦ ∑ n' : Fin N, ∑ m' : Fin M,
        (α * (XTF (m', n') * gtx (t - τ - (n'.val : ℝ) * T) *
          Complex.exp (2 * ↑Real.pi * Complex.I * (m'.val : ℂ) * (Δf : ℂ) *
            ((t : ℂ) - (τ : ℂ) - (n'.val : ℂ) * (T : ℂ)))) *
          Complex.exp (2 * ↑Real.pi * Complex.I * (ν : ℂ) * ((t : ℂ) - (τ : ℂ)))) *
          star (grx (t - (n.val : ℝ) * T)) *
          Complex.exp (-2 * ↑Real.pi * Complex.I * (m.val : ℂ) * (Δf : ℂ) *
            ((t : ℂ) - (n.val : ℂ) * (T : ℂ)))) := by
    ext t; rfl
  rw [heq_integrand, integral_finsetSum _ fun n' _ ↦ integrable_finsetSum _ fun m' _ ↦
    hterm_int n' m']
  have hinner : ∀ n' : Fin N,
      (∫ t : ℝ, ∑ m' : Fin M,
        (α * (XTF (m', n') * gtx (t - τ - (n'.val : ℝ) * T) *
          Complex.exp (2 * ↑Real.pi * Complex.I * (m'.val : ℂ) * (Δf : ℂ) *
            ((t : ℂ) - (τ : ℂ) - (n'.val : ℂ) * (T : ℂ)))) *
          Complex.exp (2 * ↑Real.pi * Complex.I * (ν : ℂ) * ((t : ℂ) - (τ : ℂ)))) *
          star (grx (t - (n.val : ℝ) * T)) *
          Complex.exp (-2 * ↑Real.pi * Complex.I * (m.val : ℂ) * (Δf : ℂ) *
            ((t : ℂ) - (n.val : ℂ) * (T : ℂ)))) =
      ∑ m' : Fin M, (if n = n' ∧ m = m' then
        α * XTF (m', n') * Complex.exp (2 * ↑Real.pi * Complex.I *
          ((ν : ℂ) * (n'.val : ℂ) * (T : ℂ) - (m.val : ℂ) * (Δf : ℂ) * (τ : ℂ))) else 0) := by
    intro n'
    rw [integral_finsetSum _ fun m' _ ↦ hterm_int n' m']
    refine Finset.sum_congr rfl fun m' _ ↦ ?_
    rw [← integral_add_right_eq_self _ (τ + (n'.val : ℝ) * T)]
    have hshift_eq : (fun u : ℝ ↦
        (α * (XTF (m', n') * gtx (u + (τ + (n'.val : ℝ) * T) - τ - (n'.val : ℝ) * T) *
          Complex.exp (2 * ↑Real.pi * Complex.I * (m'.val : ℂ) * (Δf : ℂ) *
            (((u + (τ + (n'.val : ℝ) * T) : ℝ) : ℂ) - (τ : ℂ) - (n'.val : ℂ) * (T : ℂ)))) *
          Complex.exp (2 * ↑Real.pi * Complex.I * (ν : ℂ) *
            (((u + (τ + (n'.val : ℝ) * T) : ℝ) : ℂ) - (τ : ℂ)))) *
          star (grx (u + (τ + (n'.val : ℝ) * T) - (n.val : ℝ) * T)) *
          Complex.exp (-2 * ↑Real.pi * Complex.I * (m.val : ℂ) * (Δf : ℂ) *
            (((u + (τ + (n'.val : ℝ) * T) : ℝ) : ℂ) - (n.val : ℂ) * (T : ℂ)))) =
        (fun u : ℝ ↦ (α * XTF (m', n') * Complex.exp (2 * ↑Real.pi * Complex.I *
          ((ν : ℂ) * (n'.val : ℂ) * (T : ℂ) - (m.val : ℂ) * (Δf : ℂ) * (τ : ℂ)))) *
          (gtx u * star (grx (u - (((n.val : ℝ) - (n'.val : ℝ)) * T - τ))) *
            Complex.exp (-2 * ↑Real.pi * Complex.I *
              (((m.val : ℂ) - (m'.val : ℂ)) * (Δf : ℂ) - (ν : ℂ)) * (u : ℂ)))) := by
      ext u
      have h1 : u + (τ + (n'.val : ℝ) * T) - τ - (n'.val : ℝ) * T = u := by ring
      have h2 : u + (τ + (n'.val : ℝ) * T) - (n.val : ℝ) * T =
          u + τ + (n'.val : ℝ) * T - (n.val : ℝ) * T := by ring
      have h3 : ((u + (τ + (n'.val : ℝ) * T) : ℝ) : ℂ) - (τ : ℂ) - (n'.val : ℂ) * (T : ℂ) =
          (u : ℂ) := by push_cast; ring
      have h4 : ((u + (τ + (n'.val : ℝ) * T) : ℝ) : ℂ) - (τ : ℂ) =
          (u : ℂ) + (n'.val : ℂ) * (T : ℂ) := by push_cast; ring
      have h5 : ((u + (τ + (n'.val : ℝ) * T) : ℝ) : ℂ) - (n.val : ℂ) * (T : ℂ) =
          (u : ℂ) + (τ : ℂ) + (n'.val : ℂ) * (T : ℂ) - (n.val : ℂ) * (T : ℂ) := by
        push_cast; ring
      rw [h1, h2, h3, h4, h5]
      exact singlePath_term_eq T Δf τ ν hTΔf α gtx grx XTF m m' n n' u
    rw [hshift_eq, integral_const_mul,
      show (∫ u : ℝ, gtx u * star (grx (u - (((n.val : ℝ) - (n'.val : ℝ)) * T - τ))) *
          Complex.exp (-2 * ↑Real.pi * Complex.I *
            (((m.val : ℂ) - (m'.val : ℂ)) * (Δf : ℂ) - (ν : ℂ)) * (u : ℂ))) =
        crossAmbiguity grx gtx (((n.val : ℝ) - (n'.val : ℝ)) * T - τ)
          (((m.val : ℝ) - (m'.val : ℝ)) * Δf - ν) by rw [crossAmbiguity_apply]; push_cast; rfl,
      hbi n n' m m']
    split_ifs <;> simp
  simp_rw [hinner]
  rw [Finset.sum_comm]
  have hcollapse : ∀ m' : Fin M,
      (∑ n' : Fin N, if n = n' ∧ m = m' then
        α * XTF (m', n') * Complex.exp (2 * ↑Real.pi * Complex.I *
          ((ν : ℂ) * (n'.val : ℂ) * (T : ℂ) - (m.val : ℂ) * (Δf : ℂ) * (τ : ℂ))) else 0) =
      if m = m' then α * XTF (m', n) * Complex.exp (2 * ↑Real.pi * Complex.I *
        ((ν : ℂ) * (n.val : ℂ) * (T : ℂ) - (m.val : ℂ) * (Δf : ℂ) * (τ : ℂ))) else 0 :=
    fun m' ↦ by
      by_cases hm : m = m'
      · simp [hm]
      · simp [hm]
  simp_rw [hcollapse]
  simp

/-- Ideal-pulse single-path OTFS delay-Doppler input-output theorem: an on-grid channel tap
`(l₀, k₀)` induces a 2D circular shift `(l - l₀, k - k₀)` in the delay-Doppler domain. -/
theorem otfsDemod_singlePath [NeZero M] [NeZero N] (T Δf : ℝ) (hT : 0 < T) (hΔf : 0 < Δf)
    (hTΔf : T * Δf = 1) (l₀ : Fin M) (k₀ : Fin N) (τ ν : ℝ)
    (hτ : τ = (l₀.val : ℝ) / ((M : ℝ) * Δf)) (hν : ν = (k₀.val : ℝ) / ((N : ℝ) * T))
    (α : ℂ) (gtx grx : ℝ → ℂ) (XDD : Fin M × Fin N → ℂ)
    (hint : ∀ n n' : Fin N, ∀ m m' : Fin M,
      Integrable (fun u : ℝ ↦ gtx u * star (grx (u - (((n.val : ℝ) - (n'.val : ℝ)) * T - τ))) *
        Complex.exp (-2 * ↑Real.pi * Complex.I *
          (((m.val : ℂ) - (m'.val : ℂ)) * (Δf : ℂ) - (ν : ℂ)) * (u : ℂ))))
    (hbi : ∀ n n' : Fin N, ∀ m m' : Fin M,
      crossAmbiguity grx gtx (((n.val : ℝ) - (n'.val : ℝ)) * T - τ)
        (((m.val : ℝ) - (m'.val : ℝ)) * Δf - ν) = if n = n' ∧ m = m' then 1 else 0)
    (l : Fin M) (k : Fin N) :
    otfsDemod T Δf grx (fun t ↦ α * otfsMod T Δf gtx XDD (t - τ) *
        Complex.exp (2 * ↑Real.pi * Complex.I * (ν : ℂ) * ((t : ℂ) - (τ : ℂ)))) (l, k) =
      α * XDD (l - l₀, k - k₀) := by
  have hw : wignerDemod T Δf grx (fun t ↦ α * otfsMod T Δf gtx XDD (t - τ) *
      Complex.exp (2 * ↑Real.pi * Complex.I * (ν : ℂ) * ((t : ℂ) - (τ : ℂ)))) =
      fun q ↦ (α * isfft XDD q) * Complex.exp (2 * ↑Real.pi * Complex.I *
        ((q.2.val : ℂ) * (k₀.val : ℂ) / (N : ℂ) - (q.1.val : ℂ) * (l₀.val : ℂ) / (M : ℂ))) := by
    ext ⟨m, n⟩
    rw [otfsMod_def, wignerDemod_singlePath T Δf τ ν hTΔf α gtx grx (isfft XDD) hint hbi m n]
    have hT0 : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
    have hΔf0 : (Δf : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔf.ne'
    have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    rw [hτ, hν]
    have hphase : Complex.exp (2 * ↑Real.pi * Complex.I *
        ((((k₀.val : ℝ) / ((N : ℝ) * T) : ℝ) : ℂ) * (n.val : ℂ) * (T : ℂ) -
          (m.val : ℂ) * (Δf : ℂ) * (((l₀.val : ℝ) / ((M : ℝ) * Δf) : ℝ) : ℂ))) =
        Complex.exp (2 * ↑Real.pi * Complex.I *
          ((n.val : ℂ) * (k₀.val : ℂ) / (N : ℂ) - (m.val : ℂ) * (l₀.val : ℂ) / (M : ℂ))) := by
      congr 1; push_cast; field_simp [hT0, hΔf0, hM0, hN0]
    rw [hphase]
  rw [otfsDemod_apply, hw, sfft_mul_phase_shift (l₀, k₀) (fun q ↦ α * isfft XDD q) (l, k)]
  change Matrix.circShift2D (l₀, k₀) (sfft (α • isfft XDD)) (l, k) = α * XDD (l - l₀, k - k₀)
  rw [sfft_smul, sfft_isfft, Matrix.circShift2D_apply, Pi.smul_apply, smul_eq_mul]

/-- Noisy ideal-pulse single-path OTFS delay-Doppler input-output theorem. -/
theorem otfsDemod_singlePath_noisy [NeZero M] [NeZero N] (T Δf : ℝ) (hT : 0 < T) (hΔf : 0 < Δf)
    (hTΔf : T * Δf = 1) (l₀ : Fin M) (k₀ : Fin N) (τ ν : ℝ)
    (hτ : τ = (l₀.val : ℝ) / ((M : ℝ) * Δf)) (hν : ν = (k₀.val : ℝ) / ((N : ℝ) * T))
    (α : ℂ) (gtx grx : ℝ → ℂ) (XDD : Fin M × Fin N → ℂ) (z : ℝ → ℂ)
    (hint : ∀ n n' : Fin N, ∀ m m' : Fin M,
      Integrable (fun u : ℝ ↦ gtx u * star (grx (u - (((n.val : ℝ) - (n'.val : ℝ)) * T - τ))) *
        Complex.exp (-2 * ↑Real.pi * Complex.I *
          (((m.val : ℂ) - (m'.val : ℂ)) * (Δf : ℂ) - (ν : ℂ)) * (u : ℂ))))
    (hbi : ∀ n n' : Fin N, ∀ m m' : Fin M,
      crossAmbiguity grx gtx (((n.val : ℝ) - (n'.val : ℝ)) * T - τ)
        (((m.val : ℝ) - (m'.val : ℝ)) * Δf - ν) = if n = n' ∧ m = m' then 1 else 0)
    (hz : ∀ p : Fin M × Fin N, Integrable (fun t : ℝ ↦ z t *
      star (grx (t - (p.2.val : ℝ) * T)) *
      Complex.exp (-2 * ↑Real.pi * Complex.I * (p.1.val : ℂ) * (Δf : ℂ) *
        ((t : ℂ) - (p.2.val : ℂ) * (T : ℂ)))))
    (l : Fin M) (k : Fin N) :
    otfsDemod T Δf grx (fun t ↦ α * otfsMod T Δf gtx XDD (t - τ) *
        Complex.exp (2 * ↑Real.pi * Complex.I * (ν : ℂ) * ((t : ℂ) - (τ : ℂ))) + z t) (l, k) =
      α * XDD (l - l₀, k - k₀) + otfsDemod T Δf grx z (l, k) := by
  have hsig : ∀ p : Fin M × Fin N, Integrable (fun t : ℝ ↦
      (α * otfsMod T Δf gtx XDD (t - τ) *
        Complex.exp (2 * ↑Real.pi * Complex.I * (ν : ℂ) * ((t : ℂ) - (τ : ℂ)))) *
        star (grx (t - (p.2.val : ℝ) * T)) *
        Complex.exp (-2 * ↑Real.pi * Complex.I * (p.1.val : ℂ) * (Δf : ℂ) *
          ((t : ℂ) - (p.2.val : ℂ) * (T : ℂ)))) :=
    integrable_wignerDemod_singlePath T Δf τ ν hTΔf α gtx grx (isfft XDD) hint
  have hadd := otfsDemod_add (M := M) (N := N) T Δf grx
    (fun t ↦ α * otfsMod T Δf gtx XDD (t - τ) *
      Complex.exp (2 * ↑Real.pi * Complex.I * (ν : ℂ) * ((t : ℂ) - (τ : ℂ)))) z hsig hz
  have hpt := congrFun hadd (l, k)
  change otfsDemod T Δf grx ((fun t ↦ α * otfsMod T Δf gtx XDD (t - τ) *
    Complex.exp (2 * ↑Real.pi * Complex.I * (ν : ℂ) * ((t : ℂ) - (τ : ℂ)))) + z) (l, k) = _
  rw [hpt, Pi.add_apply,
    otfsDemod_singlePath T Δf hT hΔf hTΔf l₀ k₀ τ ν hτ hν α gtx grx XDD hint hbi l k]

/-- Multi-path sensing delay-Doppler input-output relation on a finite tap support: when each
sensing tap `(l', k')` modulates `s(t - τ_{l'}) * exp(2π i ν_{k'} t)`, evaluating the Doppler
exponent at `t` contributes the phase `exp(2π i ν_{k'} τ_{l'})` to `H_DD (l', k')`, and the DD
output equals `Matrix.circConv2D` of the phase-adjusted kernel with `XDD`. -/
theorem otfsDemod_multiPath_support [NeZero M] [NeZero N] (T Δf : ℝ) (hT : 0 < T) (hΔf : 0 < Δf)
    (hTΔf : T * Δf = 1) (gtx grx : ℝ → ℂ) (H_DD XDD : Fin M × Fin N → ℂ)
    (hint : ∀ p : Fin M × Fin N, H_DD p ≠ 0 →
      ∀ n n' : Fin N, ∀ m m' : Fin M,
        Integrable (fun u : ℝ ↦ gtx u * star (grx (u - (((n.val : ℝ) - (n'.val : ℝ)) * T -
          (p.1.val : ℝ) / ((M : ℝ) * Δf)))) *
          Complex.exp (-2 * ↑Real.pi * Complex.I *
            (((m.val : ℂ) - (m'.val : ℂ)) * (Δf : ℂ) -
              (((p.2.val : ℝ) / ((N : ℝ) * T) : ℝ) : ℂ)) * (u : ℂ))))
    (hbi : ∀ p : Fin M × Fin N, H_DD p ≠ 0 →
      ∀ n n' : Fin N, ∀ m m' : Fin M,
        crossAmbiguity grx gtx (((n.val : ℝ) - (n'.val : ℝ)) * T -
          (p.1.val : ℝ) / ((M : ℝ) * Δf))
          (((m.val : ℝ) - (m'.val : ℝ)) * Δf - (p.2.val : ℝ) / ((N : ℝ) * T)) =
          if n = n' ∧ m = m' then 1 else 0) :
    otfsDemod T Δf grx (fun t ↦ ∑ p : Fin M × Fin N,
        H_DD p * otfsMod T Δf gtx XDD (t - (p.1.val : ℝ) / ((M : ℝ) * Δf)) *
          Complex.exp (2 * ↑Real.pi * Complex.I *
            (((p.2.val : ℝ) / ((N : ℝ) * T) : ℝ) : ℂ) * (t : ℂ))) =
      Matrix.circConv2D (fun p ↦ H_DD p * Complex.exp (2 * ↑Real.pi * Complex.I *
        (((p.2.val : ℝ) / ((N : ℝ) * T) : ℝ) : ℂ) *
        (((p.1.val : ℝ) / ((M : ℝ) * Δf) : ℝ) : ℂ))) XDD := by
  classical
  let τ : Fin M → ℝ := fun l' ↦ (l'.val : ℝ) / ((M : ℝ) * Δf)
  let ν : Fin N → ℝ := fun k' ↦ (k'.val : ℝ) / ((N : ℝ) * T)
  let α : Fin M × Fin N → ℂ := fun p ↦ H_DD p *
    Complex.exp (2 * ↑Real.pi * Complex.I * (ν p.2 : ℂ) * (τ p.1 : ℂ))
  let rTerm : Fin M × Fin N → ℝ → ℂ := fun p t ↦
    α p * otfsMod T Δf gtx XDD (t - τ p.1) *
      Complex.exp (2 * ↑Real.pi * Complex.I * (ν p.2 : ℂ) * ((t : ℂ) - (τ p.1 : ℂ)))
  have hsum_eq : (fun t : ℝ ↦ ∑ p : Fin M × Fin N,
      H_DD p * otfsMod T Δf gtx XDD (t - τ p.1) *
        Complex.exp (2 * ↑Real.pi * Complex.I * (ν p.2 : ℂ) * (t : ℂ))) =
      (fun t : ℝ ↦ ∑ p : Fin M × Fin N, rTerm p t) := by
    ext t
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    dsimp only [rTerm, α]
    rw [show 2 * ↑Real.pi * Complex.I * (ν p.2 : ℂ) * (t : ℂ) =
      2 * ↑Real.pi * Complex.I * (ν p.2 : ℂ) * (τ p.1 : ℂ) +
        2 * ↑Real.pi * Complex.I * (ν p.2 : ℂ) * ((t : ℂ) - (τ p.1 : ℂ)) by ring,
      Complex.exp_add]
    ring
  have hr_int : ∀ p ∈ (Finset.univ : Finset (Fin M × Fin N)), ∀ q : Fin M × Fin N,
      Integrable (fun t : ℝ ↦ rTerm p t * star (grx (t - (q.2.val : ℝ) * T)) *
        Complex.exp (-2 * ↑Real.pi * Complex.I * (q.1.val : ℂ) * (Δf : ℂ) *
          ((t : ℂ) - (q.2.val : ℂ) * (T : ℂ)))) := by
    intro p _ q
    by_cases hp : H_DD p = 0
    · have hzero : (fun t : ℝ ↦ rTerm p t * star (grx (t - (q.2.val : ℝ) * T)) *
          Complex.exp (-2 * ↑Real.pi * Complex.I * (q.1.val : ℂ) * (Δf : ℂ) *
            ((t : ℂ) - (q.2.val : ℂ) * (T : ℂ)))) = 0 := by
        ext t; simp [rTerm, α, hp]
      rw [hzero]
      exact integrable_zero _ _ _
    · exact integrable_wignerDemod_singlePath T Δf (τ p.1) (ν p.2) hTΔf (α p) gtx grx
        (isfft XDD) (hint p hp) q
  rw [hsum_eq, otfsDemod_sum (M := M) (N := N) T Δf grx Finset.univ rTerm hr_int]
  ext ⟨l, k⟩
  simp only [Finset.sum_apply, Matrix.circConv2D_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases hp : H_DD p = 0
  · have hzero : rTerm p = 0 := by ext t; simp [rTerm, α, hp]
    simp [hzero, hp]
  · exact otfsDemod_singlePath T Δf hT hΔf hTΔf p.1 p.2 (τ p.1) (ν p.2) rfl rfl
      (α p) gtx grx XDD (hint p hp) (hbi p hp) l k

/-- Multi-path sensing delay-Doppler circular convolution theorem under uniform ideal-pulse
biorthogonality across the `M × N` delay-Doppler grid. -/
theorem otfsDemod_multiPath [NeZero M] [NeZero N] (T Δf : ℝ) (hT : 0 < T) (hΔf : 0 < Δf)
    (hTΔf : T * Δf = 1) (gtx grx : ℝ → ℂ) (H_DD XDD : Fin M × Fin N → ℂ)
    (hint : ∀ l' : Fin M, ∀ k' : Fin N, ∀ n n' : Fin N, ∀ m m' : Fin M,
      Integrable (fun u : ℝ ↦ gtx u * star (grx (u - (((n.val : ℝ) - (n'.val : ℝ)) * T -
        (l'.val : ℝ) / ((M : ℝ) * Δf)))) *
        Complex.exp (-2 * ↑Real.pi * Complex.I *
          (((m.val : ℂ) - (m'.val : ℂ)) * (Δf : ℂ) -
            (((k'.val : ℝ) / ((N : ℝ) * T) : ℝ) : ℂ)) * (u : ℂ))))
    (hbi : ∀ l' : Fin M, ∀ k' : Fin N, ∀ n n' : Fin N, ∀ m m' : Fin M,
      crossAmbiguity grx gtx (((n.val : ℝ) - (n'.val : ℝ)) * T -
        (l'.val : ℝ) / ((M : ℝ) * Δf))
        (((m.val : ℝ) - (m'.val : ℝ)) * Δf - (k'.val : ℝ) / ((N : ℝ) * T)) =
        if n = n' ∧ m = m' then 1 else 0) :
    otfsDemod T Δf grx (fun t ↦ ∑ k' : Fin N, ∑ l' : Fin M,
        H_DD (l', k') * otfsMod T Δf gtx XDD (t - (l'.val : ℝ) / ((M : ℝ) * Δf)) *
          Complex.exp (2 * ↑Real.pi * Complex.I *
            (((k'.val : ℝ) / ((N : ℝ) * T) : ℝ) : ℂ) * (t : ℂ))) =
      Matrix.circConv2D (fun p ↦ H_DD p * Complex.exp (2 * ↑Real.pi * Complex.I *
        (((p.2.val : ℝ) / ((N : ℝ) * T) : ℝ) : ℂ) *
        (((p.1.val : ℝ) / ((M : ℝ) * Δf) : ℝ) : ℂ))) XDD := by
  have hsum : (fun t : ℝ ↦ ∑ k' : Fin N, ∑ l' : Fin M,
      H_DD (l', k') * otfsMod T Δf gtx XDD (t - (l'.val : ℝ) / ((M : ℝ) * Δf)) *
        Complex.exp (2 * ↑Real.pi * Complex.I *
          (((k'.val : ℝ) / ((N : ℝ) * T) : ℝ) : ℂ) * (t : ℂ))) =
      (fun t : ℝ ↦ ∑ p : Fin M × Fin N,
        H_DD p * otfsMod T Δf gtx XDD (t - (p.1.val : ℝ) / ((M : ℝ) * Δf)) *
          Complex.exp (2 * ↑Real.pi * Complex.I *
            (((p.2.val : ℝ) / ((N : ℝ) * T) : ℝ) : ℂ) * (t : ℂ))) := by
    ext t
    rw [Finset.sum_comm]
    exact (Fintype.sum_prod_type (fun p : Fin M × Fin N ↦
      H_DD p * otfsMod T Δf gtx XDD (t - (p.1.val : ℝ) / ((M : ℝ) * Δf)) *
        Complex.exp (2 * ↑Real.pi * Complex.I *
          (((p.2.val : ℝ) / ((N : ℝ) * T) : ℝ) : ℂ) * (t : ℂ)))).symm
  rw [hsum]
  exact otfsDemod_multiPath_support T Δf hT hΔf hTΔf gtx grx H_DD XDD
    (fun p _ ↦ hint p.1 p.2) (fun p _ ↦ hbi p.1 p.2)

/-- Noisy multi-path sensing delay-Doppler input-output theorem with composite antenna gain `G_a`
and additive noise `w`. -/
theorem otfsDemod_multiPath_noisy [NeZero M] [NeZero N] (T Δf : ℝ) (hT : 0 < T) (hΔf : 0 < Δf)
    (hTΔf : T * Δf = 1) (G_a : ℂ) (gtx grx : ℝ → ℂ) (H_DD XDD : Fin M × Fin N → ℂ)
    (w : ℝ → ℂ)
    (hint : ∀ l' : Fin M, ∀ k' : Fin N, ∀ n n' : Fin N, ∀ m m' : Fin M,
      Integrable (fun u : ℝ ↦ gtx u * star (grx (u - (((n.val : ℝ) - (n'.val : ℝ)) * T -
        (l'.val : ℝ) / ((M : ℝ) * Δf)))) *
        Complex.exp (-2 * ↑Real.pi * Complex.I *
          (((m.val : ℂ) - (m'.val : ℂ)) * (Δf : ℂ) -
            (((k'.val : ℝ) / ((N : ℝ) * T) : ℝ) : ℂ)) * (u : ℂ))))
    (hbi : ∀ l' : Fin M, ∀ k' : Fin N, ∀ n n' : Fin N, ∀ m m' : Fin M,
      crossAmbiguity grx gtx (((n.val : ℝ) - (n'.val : ℝ)) * T -
        (l'.val : ℝ) / ((M : ℝ) * Δf))
        (((m.val : ℝ) - (m'.val : ℝ)) * Δf - (k'.val : ℝ) / ((N : ℝ) * T)) =
        if n = n' ∧ m = m' then 1 else 0)
    (hw : ∀ p : Fin M × Fin N, Integrable (fun t : ℝ ↦ w t *
      star (grx (t - (p.2.val : ℝ) * T)) *
      Complex.exp (-2 * ↑Real.pi * Complex.I * (p.1.val : ℂ) * (Δf : ℂ) *
        ((t : ℂ) - (p.2.val : ℂ) * (T : ℂ)))))
    (l : Fin M) (k : Fin N) :
    otfsDemod T Δf grx (fun t ↦ G_a * (∑ k' : Fin N, ∑ l' : Fin M,
        H_DD (l', k') * otfsMod T Δf gtx XDD (t - (l'.val : ℝ) / ((M : ℝ) * Δf)) *
          Complex.exp (2 * ↑Real.pi * Complex.I *
            (((k'.val : ℝ) / ((N : ℝ) * T) : ℝ) : ℂ) * (t : ℂ))) + w t) (l, k) =
      G_a * Matrix.circConv2D (fun p ↦ H_DD p * Complex.exp (2 * ↑Real.pi * Complex.I *
        (((p.2.val : ℝ) / ((N : ℝ) * T) : ℝ) : ℂ) *
        (((p.1.val : ℝ) / ((M : ℝ) * Δf) : ℝ) : ℂ))) XDD (l, k) +
        otfsDemod T Δf grx w (l, k) := by
  let raw : ℝ → ℂ := fun t ↦ ∑ k' : Fin N, ∑ l' : Fin M,
    H_DD (l', k') * otfsMod T Δf gtx XDD (t - (l'.val : ℝ) / ((M : ℝ) * Δf)) *
      Complex.exp (2 * ↑Real.pi * Complex.I * (((k'.val : ℝ) / ((N : ℝ) * T) : ℝ) : ℂ) * (t : ℂ))
  let sig : ℝ → ℂ := G_a • raw
  have hsig_eq : sig = fun t ↦ ∑ p : Fin M × Fin N,
      (G_a * H_DD p * Complex.exp (2 * ↑Real.pi * Complex.I *
        (((p.2.val : ℝ) / ((N : ℝ) * T) : ℝ) : ℂ) * (((p.1.val : ℝ) / ((M : ℝ) * Δf) : ℝ) : ℂ))) *
        otfsMod T Δf gtx XDD (t - (p.1.val : ℝ) / ((M : ℝ) * Δf)) *
        Complex.exp (2 * ↑Real.pi * Complex.I *
          (((p.2.val : ℝ) / ((N : ℝ) * T) : ℝ) : ℂ) *
          ((t : ℂ) - (((p.1.val : ℝ) / ((M : ℝ) * Δf) : ℝ) : ℂ))) := by
    ext t
    simp only [sig, raw, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm, ← Fintype.sum_prod_type (fun p : Fin M × Fin N ↦
      H_DD p * otfsMod T Δf gtx XDD (t - (p.1.val : ℝ) / ((M : ℝ) * Δf)) *
        Complex.exp (2 * ↑Real.pi * Complex.I *
          (((p.2.val : ℝ) / ((N : ℝ) * T) : ℝ) : ℂ) * (t : ℂ))), Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [show 2 * ↑Real.pi * Complex.I * (((p.2.val : ℝ) / ((N : ℝ) * T) : ℝ) : ℂ) * (t : ℂ) =
      2 * ↑Real.pi * Complex.I * (((p.2.val : ℝ) / ((N : ℝ) * T) : ℝ) : ℂ) *
        (((p.1.val : ℝ) / ((M : ℝ) * Δf) : ℝ) : ℂ) +
      2 * ↑Real.pi * Complex.I * (((p.2.val : ℝ) / ((N : ℝ) * T) : ℝ) : ℂ) *
        ((t : ℂ) - (((p.1.val : ℝ) / ((M : ℝ) * Δf) : ℝ) : ℂ)) by ring,
      Complex.exp_add]
    ring
  have hsig_int : ∀ q : Fin M × Fin N, Integrable (fun t : ℝ ↦
      sig t * star (grx (t - (q.2.val : ℝ) * T)) *
      Complex.exp (-2 * ↑Real.pi * Complex.I * (q.1.val : ℂ) * (Δf : ℂ) *
        ((t : ℂ) - (q.2.val : ℂ) * (T : ℂ)))) := by
    intro q
    have hexp : (fun t : ℝ ↦ sig t * star (grx (t - (q.2.val : ℝ) * T)) *
        Complex.exp (-2 * ↑Real.pi * Complex.I * (q.1.val : ℂ) * (Δf : ℂ) *
          ((t : ℂ) - (q.2.val : ℂ) * (T : ℂ)))) =
        (fun t : ℝ ↦ ∑ p : Fin M × Fin N,
          ((G_a * H_DD p * Complex.exp (2 * ↑Real.pi * Complex.I *
            (((p.2.val : ℝ) / ((N : ℝ) * T) : ℝ) : ℂ) *
            (((p.1.val : ℝ) / ((M : ℝ) * Δf) : ℝ) : ℂ))) *
            otfsMod T Δf gtx XDD (t - (p.1.val : ℝ) / ((M : ℝ) * Δf)) *
            Complex.exp (2 * ↑Real.pi * Complex.I *
              (((p.2.val : ℝ) / ((N : ℝ) * T) : ℝ) : ℂ) *
              ((t : ℂ) - (((p.1.val : ℝ) / ((M : ℝ) * Δf) : ℝ) : ℂ)))) *
            star (grx (t - (q.2.val : ℝ) * T)) *
            Complex.exp (-2 * ↑Real.pi * Complex.I * (q.1.val : ℂ) * (Δf : ℂ) *
              ((t : ℂ) - (q.2.val : ℂ) * (T : ℂ)))) := by
      ext t; rw [hsig_eq]; simp only [Finset.sum_mul]
    rw [hexp]
    refine integrable_finsetSum _ fun p _ ↦
      integrable_wignerDemod_singlePath T Δf ((p.1.val : ℝ) / ((M : ℝ) * Δf))
        ((p.2.val : ℝ) / ((N : ℝ) * T)) hTΔf _ gtx grx (isfft XDD) (hint p.1 p.2) q
  have hadd := congrFun (otfsDemod_add (M := M) (N := N) T Δf grx sig w hsig_int hw) (l, k)
  have hmain := congrFun (otfsDemod_multiPath T Δf hT hΔf hTΔf gtx grx H_DD XDD hint hbi) (l, k)
  change otfsDemod T Δf grx (sig + w) (l, k) = _
  rw [hadd, Pi.add_apply, otfsDemod_smul, Pi.smul_apply, smul_eq_mul, hmain]

end InputOutput

/-! ### Rectangular-Pulse Biorthogonality Witness -/

section RectangularPulse

variable {M N : ℕ}

/-- Normalized rectangular shaping pulse on `[0, T)` with unit $L^2$-energy for `T > 0`. -/
noncomputable def rectPulse (T : ℝ) : ℝ → ℂ :=
  fun t ↦ if 0 ≤ t ∧ t < T then (((Real.sqrt T)⁻¹ : ℝ) : ℂ) else 0

theorem rectPulse_def (T : ℝ) :
    rectPulse T = fun t ↦ if 0 ≤ t ∧ t < T then (((Real.sqrt T)⁻¹ : ℝ) : ℂ) else 0 := by rfl

@[simp, grind =] theorem rectPulse_apply (T t : ℝ) :
    rectPulse T t = if 0 ≤ t ∧ t < T then (((Real.sqrt T)⁻¹ : ℝ) : ℂ) else 0 := by rfl

private lemma rectPulse_prod_eq {T : ℝ} (hT : 0 < T) (n n' : Fin N) (u : ℝ) :
    rectPulse T u * star (rectPulse T (u - ((n.val : ℝ) - (n'.val : ℝ)) * T)) =
      if n = n' then
        Set.indicator (Set.Ico 0 T) (fun _ ↦ ((T⁻¹ : ℝ) : ℂ)) u
      else 0 := by
  by_cases hn : n = n'
  · subst hn
    simp only [↓reduceIte, sub_self, zero_mul, sub_zero, rectPulse_apply, Set.indicator_apply,
      Set.mem_Ico]
    split_ifs with h
    · rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
        Real.mul_self_sqrt hT.le]
    · simp
  · simp only [hn, ↓reduceIte, rectPulse_apply]
    split_ifs with h1 h2
    · exfalso
      have hne : n.val ≠ n'.val := fun h ↦ hn (Fin.ext h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : (n.val : ℝ) + 1 ≤ (n'.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        have hshift : u - ((n.val : ℝ) - (n'.val : ℝ)) * T ≥ T := by nlinarith
        linarith [h2.2]
      · have hle : (n'.val : ℝ) + 1 ≤ (n.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
        have hshift : u - ((n.val : ℝ) - (n'.val : ℝ)) * T < 0 := by nlinarith
        linarith [h2.1]
    · simp
    · simp
    · simp

private lemma rectPulse_integrand_eq {T : ℝ} (hT : 0 < T) (Δf : ℝ) (n n' : Fin N)
    (m m' : Fin M) :
    (fun u : ℝ ↦ rectPulse T u *
      star (rectPulse T (u - ((n.val : ℝ) - (n'.val : ℝ)) * T)) *
      Complex.exp (-2 * ↑Real.pi * Complex.I *
        (((m.val : ℂ) - (m'.val : ℂ)) * (Δf : ℂ)) * (u : ℂ))) =
      if n = n' then
        Set.indicator (Set.Ico 0 T) (fun u : ℝ ↦ ((T⁻¹ : ℝ) : ℂ) *
          Complex.exp (-2 * ↑Real.pi * Complex.I *
            (((m.val : ℂ) - (m'.val : ℂ)) * (Δf : ℂ)) * (u : ℂ)))
      else 0 := by
  ext u
  rw [rectPulse_prod_eq hT n n' u]
  split_ifs with hn
  · simp [Set.indicator_apply]
  · simp

/-- Integrability of the cross-ambiguity integrand for `rectPulse T`. -/
theorem integrable_crossAmbiguity_rectPulse {T : ℝ} (hT : 0 < T) (Δf : ℝ)
    (n n' : Fin N) (m m' : Fin M) :
    Integrable (fun u : ℝ ↦ rectPulse T u *
      star (rectPulse T (u - (((n.val : ℝ) - (n'.val : ℝ)) * T - 0))) *
      Complex.exp (-2 * ↑Real.pi * Complex.I *
        (((m.val : ℂ) - (m'.val : ℂ)) * (Δf : ℂ) - (0 : ℂ)) * (u : ℂ))) := by
  simp only [sub_zero]
  rw [rectPulse_integrand_eq hT Δf n n' m m']
  split_ifs with hn
  · rw [integrable_indicator_iff measurableSet_Ico]
    have hcont : Continuous (fun u : ℝ ↦ ((T⁻¹ : ℝ) : ℂ) *
        Complex.exp (-2 * ↑Real.pi * Complex.I *
          (((m.val : ℂ) - (m'.val : ℂ)) * (Δf : ℂ)) * (u : ℂ))) := by fun_prop
    exact (hcont.continuousOn.integrableOn_Icc).mono_set Set.Ico_subset_Icc_self
  · exact integrable_zero _ _ _

/-- Exact time-frequency biorthogonality of `rectPulse T` on the TF lattice when `T * Δf = 1`. -/
theorem rectPulse_crossAmbiguity {T Δf : ℝ} (hT : 0 < T) (hTΔf : T * Δf = 1)
    (n n' : Fin N) (m m' : Fin M) :
    crossAmbiguity (rectPulse T) (rectPulse T)
        (((n.val : ℝ) - (n'.val : ℝ)) * T) (((m.val : ℝ) - (m'.val : ℝ)) * Δf) =
      if n = n' ∧ m = m' then 1 else 0 := by
  rw [crossAmbiguity_apply]
  have heq : (fun u : ℝ ↦ rectPulse T u *
      star (rectPulse T (u - ((n.val : ℝ) - (n'.val : ℝ)) * T)) *
      Complex.exp (-2 * ↑Real.pi * Complex.I *
        ((((m.val : ℝ) - (m'.val : ℝ)) * Δf : ℝ) : ℂ) * (u : ℂ))) =
      (fun u : ℝ ↦ rectPulse T u *
        star (rectPulse T (u - ((n.val : ℝ) - (n'.val : ℝ)) * T)) *
        Complex.exp (-2 * ↑Real.pi * Complex.I *
          (((m.val : ℂ) - (m'.val : ℂ)) * (Δf : ℂ)) * (u : ℂ))) := by
    ext u; push_cast; rfl
  rw [heq, rectPulse_integrand_eq hT Δf n n' m m']
  by_cases hn : n = n'
  · subst hn
    simp only [↓reduceIte, true_and]
    by_cases hm : m = m'
    · subst hm
      simp only [↓reduceIte, sub_self, zero_mul, mul_zero, Complex.exp_zero, mul_one,
        integral_indicator measurableSet_Ico, setIntegral_const,
        Real.volume_real_Ico_of_le hT.le, sub_zero, Complex.real_smul, ← Complex.ofReal_mul,
        mul_inv_cancel₀ hT.ne', Complex.ofReal_one]
    · simp only [hm, ↓reduceIte]
      rw [integral_indicator measurableSet_Ico, setIntegral_congr_set Ico_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_const_mul]
      set c : ℂ := -2 * ↑Real.pi * Complex.I * (((m.val : ℂ) - (m'.val : ℂ)) * (Δf : ℂ))
      have hΔf0 : (Δf : ℂ) ≠ 0 := by
        intro h0
        have h0r : Δf = 0 := Complex.ofReal_eq_zero.mp h0
        rw [h0r, mul_zero] at hTΔf
        norm_num at hTΔf
      have hm0 : (m.val : ℂ) - (m'.val : ℂ) ≠ 0 := by
        intro h0
        apply hm
        apply Fin.ext
        have hsub : (((m.val : ℤ) - (m'.val : ℤ) : ℤ) : ℂ) = 0 := by push_cast; exact h0
        have hsubZ : (m.val : ℤ) - (m'.val : ℤ) = 0 := Int.cast_eq_zero.mp hsub
        omega
      have hc : c ≠ 0 := by
        simp only [c]
        refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ?_) Complex.I_ne_zero)
          (mul_ne_zero hm0 hΔf0)
        exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hint_eq : (∫ x in (0 : ℝ)..T,
          Complex.exp (-2 * ↑Real.pi * Complex.I *
            (((m.val : ℂ) - (m'.val : ℂ)) * (Δf : ℂ)) * (x : ℂ))) =
          ∫ x in (0 : ℝ)..T, Complex.exp (c * (x : ℂ)) := rfl
      rw [hint_eq, integral_exp_mul_complex hc]
      have hTΔfC : (T : ℂ) * (Δf : ℂ) = 1 := by exact_mod_cast hTΔf
      have hcT : c * (T : ℂ) = ((-((m.val : ℤ) - (m'.val : ℤ)) : ℤ) : ℂ) *
          (2 * ↑Real.pi * Complex.I) := by
        simp only [c]
        push_cast
        linear_combination -(2 * ↑Real.pi * Complex.I * ((m.val : ℂ) - (m'.val : ℂ))) * hTΔfC
      rw [hcT, Complex.exp_int_mul_two_pi_mul_I, Complex.ofReal_zero, mul_zero,
        Complex.exp_zero, sub_self, zero_div, mul_zero]
  · simp [hn]

/-- Rectangular-pulse non-vacuity witness: for any `T > 0` and `Δf` with `T * Δf = 1`,
`otfsDemod T Δf (rectPulse T) (otfsMod T Δf (rectPulse T) XDD) = XDD`. -/
theorem otfsDemod_otfsMod_rectPulse [NeZero M] [NeZero N] {T Δf : ℝ} (hT : 0 < T)
    (hTΔf : T * Δf = 1) (XDD : Fin M × Fin N → ℂ) :
    otfsDemod T Δf (rectPulse T) (otfsMod T Δf (rectPulse T) XDD) = XDD := by
  have hΔf : 0 < Δf := by nlinarith
  have hbi : ∀ n n' : Fin N, ∀ m m' : Fin M,
      crossAmbiguity (rectPulse T) (rectPulse T) (((n.val : ℝ) - (n'.val : ℝ)) * T - 0)
        (((m.val : ℝ) - (m'.val : ℝ)) * Δf - 0) = if n = n' ∧ m = m' then 1 else 0 := by
    intro n n' m m'
    simp only [sub_zero]
    exact rectPulse_crossAmbiguity hT hTΔf n n' m m'
  have hint : ∀ n n' : Fin N, ∀ m m' : Fin M,
      Integrable (fun u : ℝ ↦ rectPulse T u *
        star (rectPulse T (u - (((n.val : ℝ) - (n'.val : ℝ)) * T - 0))) *
        Complex.exp (-2 * ↑Real.pi * Complex.I *
          (((m.val : ℂ) - (m'.val : ℂ)) * (Δf : ℂ) - (0 : ℂ)) * (u : ℂ))) :=
    fun n n' m m' ↦ integrable_crossAmbiguity_rectPulse hT Δf n n' m m'
  ext ⟨l, k⟩
  have hsingle := otfsDemod_singlePath T Δf hT hΔf hTΔf 0 0 0 0 (by simp) (by simp) 1
    (rectPulse T) (rectPulse T) XDD hint hbi l k
  rw [show (fun t : ℝ ↦ 1 * otfsMod T Δf (rectPulse T) XDD (t - 0) *
      Complex.exp (2 * ↑Real.pi * Complex.I * ((0 : ℝ) : ℂ) * ((t : ℂ) - ((0 : ℝ) : ℂ)))) =
      otfsMod T Δf (rectPulse T) XDD by ext t; simp] at hsingle
  simpa using hsingle

/-- Non-vacuity witness on non-trivial grid dimensions `M ≥ 2, N ≥ 2`. -/
theorem exists_rectPulse_otfs_recovery (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (XDD : Fin M × Fin N → ℂ) :
    otfsDemod 1 1 (rectPulse 1) (otfsMod 1 1 (rectPulse 1) XDD) = XDD := by
  have : NeZero M := ⟨by omega⟩
  have : NeZero N := ⟨by omega⟩
  exact otfsDemod_otfsMod_rectPulse zero_lt_one (mul_one 1) XDD

end RectangularPulse

end Papers.arxiv_2209_05015
