module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco J. Vielma-Leal, Ademir Pastor,
   "Exact Controllability and Stabilization for Linear Dispersive PDE’s on the Two-Dimensional
   Torus", arXiv:2210.09130, https://arxiv.org/abs/2210.09130, DOI:
   https://doi.org/10.1137/22m1529361. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Semigroups.RapidStabilization.Basic
public import Papers.arxiv_2210_09130.StripOperators

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Caratheodory

/-!
# Dispersive Well-Posedness and Unitary Propagator

Fourier multiplier symbols `b` of order `r - 1` (`r ≥ 1`), the spatial operators `L` and `∂_x L`,
the unitary propagator `U(t)` on `H_p^s(𝕋²)`, and free and non-homogeneous well-posedness
(Theorem 3.1, Remark 3.2, Lemma 3.3, Theorem 3.4) under standard Lean axioms, formalizing Section 3
of `arXiv:2210.09130`.

## Main declarations

* Symbols & spatial operators: `Papers.arxiv_2210_09130.dispersionEigenvalue`,
  `Papers.arxiv_2210_09130.IsOrderMultiplier`, `Papers.arxiv_2210_09130.opL`,
  `Papers.arxiv_2210_09130.dxL`, `Papers.arxiv_2210_09130.inner_dxL_skew`.
* Unitary propagator & free IVP: `Papers.arxiv_2210_09130.phaseGroup`,
  `Papers.arxiv_2210_09130.dispersiveGroup`,
  `Papers.arxiv_2210_09130.isUnitary_dispersiveGroup`,
  `Papers.arxiv_2210_09130.dispersiveGroup_remark`,
  `Papers.arxiv_2210_09130.wellPosedness_free`.
* Controlled IVP: `Papers.arxiv_2210_09130.stripOpGLp`,
  `Papers.arxiv_2210_09130.controlledEvolution`,
  `Papers.arxiv_2210_09130.controlledEvolution_coeff_zero`,
  `Papers.arxiv_2210_09130.wellPosedness_controlled`.

## Source correspondence

* `Control_Stab_2D_BO2022_submitted.tex`: Section 1
  (`\eqref{symbol}`–`\eqref{Scont}`, `(H1)`) and Section 3 Theorem 3.1,
  Remark 3.2, Lemma 3.3, and Theorem 3.4.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter MeasureTheory Semigroups.RapidStabilization Set TauCeti.Semigroups Topology
open scoped ComplexConjugate ENNReal InnerProductSpace

namespace Papers.arxiv_2210_09130

/-! ### 1. Dispersive Multiplier Symbols `b` and Spatial Operators `L`, `∂_x L` -/

/-- Dispersion eigenvalue sequence `λ_k := k₁ b(k)` associated with symbol `b : ℤ × ℤ → ℝ`
(`(H1)`). -/
def dispersionEigenvalue (b : ℤ × ℤ → ℝ) (k : ℤ × ℤ) : ℝ := (k.1 : ℝ) * b k

theorem dispersionEigenvalue_def (b : ℤ × ℤ → ℝ) (k : ℤ × ℤ) :
    dispersionEigenvalue b k = (k.1 : ℝ) * b k := by rfl

@[simp, grind =] theorem dispersionEigenvalue_zero_fst (b : ℤ × ℤ → ℝ) (k₂ : ℤ) :
    dispersionEigenvalue b (0, k₂) = 0 := by simp [dispersionEigenvalue_def]

/-- Fourier multiplier symbol `b : ℤ × ℤ → ℝ` of order `r - 1` with `r ≥ 1`
(`\eqref{symbol}`–`\eqref{Scont}`): `|b(k)| ≤ C |k|^{r - 1}` for all `|k| ≥ N₀`. -/
structure IsOrderMultiplier (b : ℤ × ℤ → ℝ) (r : ℝ) : Prop where
  /-- Order parameter satisfies `r ≥ 1`. -/
  one_le_order : 1 ≤ r
  /-- High-frequency growth bound `|b(k)| ≤ C |k|^{r - 1}` for `|k| ≥ N₀`. -/
  bound : ∃ C > 0, ∃ N₀ ≥ (0 : ℝ), ∀ k : ℤ × ℤ, N₀ ≤ freqNorm k →
    |b k| ≤ C * freqNorm k ^ (r - 1)

theorem isOrderMultiplier_def (b : ℤ × ℤ → ℝ) (r : ℝ) : IsOrderMultiplier b r ↔
    1 ≤ r ∧ ∃ C > 0, ∃ N₀ ≥ (0 : ℝ), ∀ k : ℤ × ℤ, N₀ ≤ freqNorm k →
      |b k| ≤ C * freqNorm k ^ (r - 1) :=
  ⟨fun h ↦ ⟨h.one_le_order, h.bound⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

theorem isOrderMultiplier_iff (b : ℤ × ℤ → ℝ) (r : ℝ) : IsOrderMultiplier b r ↔
    1 ≤ r ∧ ∃ C > 0, ∃ N₀ ≥ (0 : ℝ), ∀ k : ℤ × ℤ, N₀ ≤ freqNorm k →
      |b k| ≤ C * freqNorm k ^ (r - 1) :=
  isOrderMultiplier_def b r

/-- Every multiplier of order `r - 1` (`r ≥ 1`) satisfies a global bound
`|b(k)| ≤ M (1 + |k|)^{r - 1}` for all `k ∈ ℤ²`. -/
theorem IsOrderMultiplier.exists_abs_le_one_add_freqNorm {b : ℤ × ℤ → ℝ} {r : ℝ}
    (hb : IsOrderMultiplier b r) :
    ∃ M > 0, ∀ k : ℤ × ℤ, |b k| ≤ M * (1 + freqNorm k) ^ (r - 1) := by
  rcases hb.bound with ⟨C, hC, N₀, hN₀, hbound⟩
  have hr0 : 0 ≤ r - 1 := sub_nonneg.2 hb.one_le_order
  let R : ℤ := ⌈N₀⌉
  let S : Finset (ℤ × ℤ) := Finset.Icc (-R) R ×ˢ Finset.Icc (-R) R
  let B : ℝ := ∑ j ∈ S, |b j|
  have hB_nonneg : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine ⟨C + B + 1, by positivity, fun k ↦ ?_⟩
  have hone_rpow : 1 ≤ (1 + freqNorm k) ^ (r - 1) :=
    Real.one_le_rpow (one_le_one_add_freqNorm k) hr0
  have hrp_pos : 0 ≤ (1 + freqNorm k) ^ (r - 1) := le_trans zero_le_one hone_rpow
  by_cases hk : N₀ ≤ freqNorm k
  · have hle : freqNorm k ^ (r - 1) ≤ (1 + freqNorm k) ^ (r - 1) :=
      Real.rpow_le_rpow (freqNorm_nonneg k) (by linarith) hr0
    calc |b k| ≤ C * freqNorm k ^ (r - 1) := hbound k hk
      _ ≤ C * (1 + freqNorm k) ^ (r - 1) := mul_le_mul_of_nonneg_left hle hC.le
      _ ≤ (C + B + 1) * (1 + freqNorm k) ^ (r - 1) :=
          mul_le_mul_of_nonneg_right (by linarith) hrp_pos
  · push Not at hk
    have hkR : freqNorm k ≤ (R : ℝ) := hk.le.trans (Int.le_ceil N₀)
    have hk1 : -R ≤ k.1 ∧ k.1 ≤ R := by
      have h1 : |(k.1 : ℝ)| ≤ (R : ℝ) := (abs_fst_le_freqNorm k).trans hkR
      exact ⟨by exact_mod_cast (abs_le.1 h1).1, by exact_mod_cast (abs_le.1 h1).2⟩
    have hk2 : -R ≤ k.2 ∧ k.2 ≤ R := by
      have h2 : |(k.2 : ℝ)| ≤ (R : ℝ) := (abs_snd_le_freqNorm k).trans hkR
      exact ⟨by exact_mod_cast (abs_le.1 h2).1, by exact_mod_cast (abs_le.1 h2).2⟩
    have hmem : k ∈ S :=
      Finset.mem_product.2 ⟨Finset.mem_Icc.2 hk1, Finset.mem_Icc.2 hk2⟩
    have hleB : |b k| ≤ B :=
      Finset.single_le_sum (f := fun j ↦ |b j|) (fun _ _ ↦ abs_nonneg _) hmem
    calc |b k| ≤ B * 1 := by rw [mul_one]; exact hleB
      _ ≤ B * (1 + freqNorm k) ^ (r - 1) := mul_le_mul_of_nonneg_left hone_rpow hB_nonneg
      _ ≤ (C + B + 1) * (1 + freqNorm k) ^ (r - 1) :=
          mul_le_mul_of_nonneg_right (by linarith) hrp_pos

/-- Global growth bound `|λ_k| = |k₁ b(k)| ≤ M (1 + |k|)^r` for all `k ∈ ℤ²`. -/
theorem IsOrderMultiplier.exists_abs_dispersionEigenvalue_le {b : ℤ × ℤ → ℝ} {r : ℝ}
    (hb : IsOrderMultiplier b r) :
    ∃ M > 0, ∀ k : ℤ × ℤ, |dispersionEigenvalue b k| ≤ M * (1 + freqNorm k) ^ r := by
  obtain ⟨M, hM, hbound⟩ := hb.exists_abs_le_one_add_freqNorm
  refine ⟨M, hM, fun k ↦ ?_⟩
  have hpos : 0 < 1 + freqNorm k := zero_lt_one.trans_le (one_le_one_add_freqNorm k)
  have hk1 : |(k.1 : ℝ)| ≤ 1 + freqNorm k :=
    (abs_fst_le_freqNorm k).trans (by linarith [freqNorm_nonneg k])
  calc |dispersionEigenvalue b k| = |(k.1 : ℝ)| * |b k| := by
        rw [dispersionEigenvalue_def, abs_mul]
    _ ≤ (1 + freqNorm k) * (M * (1 + freqNorm k) ^ (r - 1)) :=
        mul_le_mul hk1 (hbound k) (abs_nonneg _) hpos.le
    _ = M * ((1 + freqNorm k) ^ (1 : ℝ) * (1 + freqNorm k) ^ (r - 1)) := by
        rw [Real.rpow_one]; ring
    _ = M * (1 + freqNorm k) ^ r := by
        rw [← Real.rpow_add hpos, add_sub_cancel]

private theorem sobolevWeight_mul_opL_le {b : ℤ × ℤ → ℝ} {r M : ℝ}
    (hbound : ∀ k : ℤ × ℤ, |b k| ≤ M * (1 + freqNorm k) ^ (r - 1)) (s : ℝ)
    (u : TorusSobolev2 s) (k : ℤ × ℤ) :
    sobolevWeight (s - (r - 1)) k * ‖(b k : ℂ) * u.coeff k‖ ≤
      M * (sobolevWeight s k * ‖u.coeff k‖) := by
  have hpos : 0 < 1 + freqNorm k := zero_lt_one.trans_le (one_le_one_add_freqNorm k)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, sobolevWeight_def, sobolevWeight_def]
  calc 2 * Real.pi * (1 + freqNorm k) ^ (s - (r - 1)) * (|b k| * ‖u.coeff k‖)
      ≤ 2 * Real.pi * (1 + freqNorm k) ^ (s - (r - 1)) *
          (M * (1 + freqNorm k) ^ (r - 1) * ‖u.coeff k‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hbound k) (norm_nonneg _))
          (mul_nonneg Real.two_pi_pos.le (Real.rpow_nonneg hpos.le _))
    _ = M * (2 * Real.pi * ((1 + freqNorm k) ^ (s - (r - 1)) *
          (1 + freqNorm k) ^ (r - 1)) * ‖u.coeff k‖) := by ring
    _ = M * (2 * Real.pi * (1 + freqNorm k) ^ s * ‖u.coeff k‖) := by
        rw [← Real.rpow_add hpos, sub_add_cancel]

/-- Bounded Fourier multiplier operator `L : H_p^s(𝕋²) →L[ℂ] H_p^{s - (r - 1)}(𝕋²)`
(`\eqref{symbol}`). -/
def opL (b : ℤ × ℤ → ℝ) {r : ℝ} (hb : IsOrderMultiplier b r) (s : ℝ) :
    TorusSobolev2 s →L[ℂ] TorusSobolev2 (s - (r - 1)) :=
  let hM := hb.exists_abs_le_one_add_freqNorm
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨fun k ↦ (b k : ℂ) * u.coeff k,
        memℓp_of_forall_le hM.choose_spec.1.le
          (sobolevWeight_mul_opL_le hM.choose_spec.2 s u)⟩
      map_add' := fun _ _ ↦ by ext k; simp [mul_add]
      map_smul' := fun _ _ ↦ by ext k; simp [mul_left_comm] }
    hM.choose fun u ↦ norm_le_of_forall_le hM.choose_spec.1.le
      (sobolevWeight_mul_opL_le hM.choose_spec.2 s u)

theorem opL_def (b : ℤ × ℤ → ℝ) {r : ℝ} (hb : IsOrderMultiplier b r) (s : ℝ)
    (u : TorusSobolev2 s) (k : ℤ × ℤ) :
    (opL b hb s u).coeff k = (b k : ℂ) * u.coeff k := by rfl

@[simp, grind =] theorem opL_coeff (b : ℤ × ℤ → ℝ) {r : ℝ} (hb : IsOrderMultiplier b r) (s : ℝ)
    (u : TorusSobolev2 s) (k : ℤ × ℤ) :
    (opL b hb s u).coeff k = (b k : ℂ) * u.coeff k := by rfl

/-- Symmetry of `L` with respect to the `L_p^2(𝕋²)` inner product on `H_p^{r - 1}(𝕋²)`
(Section 1, `L121`). -/
theorem inner_opL_symm (b : ℤ × ℤ → ℝ) {r : ℝ} (hb : IsOrderMultiplier b r)
    (φ ψ : TorusSobolev2 (r - 1)) :
    ⟪inclusion (by linarith : (0 : ℝ) ≤ (r - 1) - (r - 1)) (opL b hb (r - 1) φ),
      inclusion (sub_nonneg.2 hb.one_le_order) ψ⟫_ℂ =
    ⟪inclusion (sub_nonneg.2 hb.one_le_order) φ,
      inclusion (by linarith : (0 : ℝ) ≤ (r - 1) - (r - 1)) (opL b hb (r - 1) ψ)⟫_ℂ := by
  rw [inner_eq_tsum, inner_eq_tsum]; congr 1; refine tsum_congr fun k ↦ ?_
  simp only [inclusion_coeff, opL_coeff, map_mul, Complex.conj_ofReal]; ring

private theorem sobolevWeight_mul_dxL_le {b : ℤ × ℤ → ℝ} {r M : ℝ}
    (hbound : ∀ k : ℤ × ℤ, |dispersionEigenvalue b k| ≤ M * (1 + freqNorm k) ^ r) (s : ℝ)
    (u : TorusSobolev2 s) (k : ℤ × ℤ) :
    sobolevWeight (s - r) k * ‖Complex.I * (dispersionEigenvalue b k : ℂ) * u.coeff k‖ ≤
      M * (sobolevWeight s k * ‖u.coeff k‖) := by
  have hpos : 0 < 1 + freqNorm k := zero_lt_one.trans_le (one_le_one_add_freqNorm k)
  rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    sobolevWeight_def, sobolevWeight_def]
  calc 2 * Real.pi * (1 + freqNorm k) ^ (s - r) * (|dispersionEigenvalue b k| * ‖u.coeff k‖)
      ≤ 2 * Real.pi * (1 + freqNorm k) ^ (s - r) *
          (M * (1 + freqNorm k) ^ r * ‖u.coeff k‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hbound k) (norm_nonneg _))
          (mul_nonneg Real.two_pi_pos.le (Real.rpow_nonneg hpos.le _))
    _ = M * (2 * Real.pi * ((1 + freqNorm k) ^ (s - r) *
          (1 + freqNorm k) ^ r) * ‖u.coeff k‖) := by ring
    _ = M * (2 * Real.pi * (1 + freqNorm k) ^ s * ‖u.coeff k‖) := by
        rw [← Real.rpow_add hpos, sub_add_cancel]

/-- Spatial dispersive operator `∂_x L : H_p^s(𝕋²) →L[ℂ] H_p^{s - r}(𝕋²)` with Fourier symbol
`i λ_k = i k₁ b(k)`. -/
def dxL (b : ℤ × ℤ → ℝ) {r : ℝ} (hb : IsOrderMultiplier b r) (s : ℝ) :
    TorusSobolev2 s →L[ℂ] TorusSobolev2 (s - r) :=
  let hM := hb.exists_abs_dispersionEigenvalue_le
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨fun k ↦ Complex.I * (dispersionEigenvalue b k : ℂ) * u.coeff k,
        memℓp_of_forall_le hM.choose_spec.1.le
          (sobolevWeight_mul_dxL_le hM.choose_spec.2 s u)⟩
      map_add' := fun _ _ ↦ by ext k; simp [mul_add]
      map_smul' := fun _ _ ↦ by ext k; simp [mul_left_comm] }
    hM.choose fun u ↦ norm_le_of_forall_le hM.choose_spec.1.le
      (sobolevWeight_mul_dxL_le hM.choose_spec.2 s u)

theorem dxL_def (b : ℤ × ℤ → ℝ) {r : ℝ} (hb : IsOrderMultiplier b r) (s : ℝ)
    (u : TorusSobolev2 s) (k : ℤ × ℤ) :
    (dxL b hb s u).coeff k = Complex.I * (dispersionEigenvalue b k : ℂ) * u.coeff k := by rfl

@[simp, grind =] theorem dxL_coeff (b : ℤ × ℤ → ℝ) {r : ℝ} (hb : IsOrderMultiplier b r) (s : ℝ)
    (u : TorusSobolev2 s) (k : ℤ × ℤ) :
    (dxL b hb s u).coeff k = Complex.I * (dispersionEigenvalue b k : ℂ) * u.coeff k := by rfl

/-- Eigenvalue identity `(H1)`: `∂_x L ψ_k = i λ_k ψ_k`. -/
@[simp, grind =] theorem dxL_psiMode (b : ℤ × ℤ → ℝ) {r : ℝ} (hb : IsOrderMultiplier b r)
    (s : ℝ) (k : ℤ × ℤ) :
    dxL b hb s (psiMode s k) = (Complex.I * (dispersionEigenvalue b k : ℂ)) • psiMode (s - r) k :=
  by
    ext j; simp only [dxL_coeff, smul_coeff, psiMode_coeff]
    by_cases h : j = k
    · subst h; simp only [↓reduceIte]
    · simp [h]

/-- Skew-symmetry `(∂_x L φ, ψ)_{H^{s-r}} = -(φ, ∂_x L ψ)_{H^{s-r}}` on `H_p^s(𝕋²)` (`L473`). -/
theorem inner_dxL_skew (b : ℤ × ℤ → ℝ) {r : ℝ} (hb : IsOrderMultiplier b r) (s : ℝ)
    (φ ψ : TorusSobolev2 s) :
    let hinc : s - r ≤ s := by linarith [hb.one_le_order]
    ⟪dxL b hb s φ, inclusion hinc ψ⟫_ℂ = -⟪inclusion hinc φ, dxL b hb s ψ⟫_ℂ := by
  intro hinc
  rw [inner_eq_tsum, inner_eq_tsum, ← mul_neg, ← tsum_neg]; congr 1; refine tsum_congr fun k ↦ ?_
  simp only [dxL_coeff, inclusion_coeff, map_mul, Complex.conj_I, Complex.conj_ofReal]; ring

/-! ### 2. Unitary Propagator `U(t)` and Free Well-Posedness (Theorem 3.1 & Remark 3.2) -/

private theorem norm_exp_I_mul_real (ξ t : ℝ) :
    ‖Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ))‖ = 1 := by
  have heq : Complex.I * (ξ : ℂ) * (t : ℂ) = ((ξ * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [heq, Complex.norm_exp_ofReal_mul_I]

private theorem norm_exp_I_sub_one_le (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ≤ |θ| := by
  have hexp : Complex.exp (Complex.I * (θ : ℂ)) - 1 =
      ((Real.cos θ - 1 : ℝ) : ℂ) + ((Real.sin θ : ℝ) : ℂ) * Complex.I := by
    rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast; ring
  have htrig : (Real.cos θ - 1) ^ 2 + Real.sin θ ^ 2 = 4 * Real.sin (θ / 2) ^ 2 := by
    have h2 : θ = 2 * (θ / 2) := by ring
    conv_lhs => rw [h2, Real.cos_two_mul', Real.sin_two_mul]
    have hsc := Real.sin_sq_add_cos_sq (θ / 2)
    nlinarith [sq_nonneg (Real.sin (θ / 2)), sq_nonneg (Real.cos (θ / 2))]
  have hsq : ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ^ 2 ≤ |θ| ^ 2 := by
    rw [hexp, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I, htrig, sq_abs]
    have hsin : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
      rw [← sq_abs (Real.sin (θ / 2)), ← sq_abs (θ / 2)]
      exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
    linarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (abs_nonneg _) two_ne_zero).1 hsq

/-- Bounded linear phase-multiplier map `u ↦ (e^{i λ_k t} û(k))` on `TorusSobolev2 s`. -/
def phaseMap (lam : ℤ × ℤ → ℝ) (s : ℝ) (t : ℝ) : TorusSobolev2 s →L[ℂ] TorusSobolev2 s :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨fun k ↦ Complex.exp (Complex.I * (lam k : ℂ) * (t : ℂ)) * u.coeff k,
        memℓp_of_forall_le zero_le_one fun k ↦ by
          rw [norm_mul, norm_exp_I_mul_real, one_mul, one_mul]⟩
      map_add' := fun _ _ ↦ by ext k; simp [mul_add]
      map_smul' := fun _ _ ↦ by ext k; simp [mul_left_comm] }
    1 fun u ↦ norm_le_of_forall_le zero_le_one fun k ↦ by
      change sobolevWeight s k * ‖Complex.exp (Complex.I * (lam k : ℂ) * (t : ℂ)) * u.coeff k‖ ≤ _
      rw [norm_mul, norm_exp_I_mul_real, one_mul, one_mul]

@[simp, grind =] theorem phaseMap_coeff (lam : ℤ × ℤ → ℝ) (s : ℝ) (t : ℝ) (u : TorusSobolev2 s)
    (k : ℤ × ℤ) :
    (phaseMap lam s t u).coeff k =
      Complex.exp (Complex.I * (lam k : ℂ) * (t : ℂ)) * u.coeff k := by rfl

/-- Strongly continuous unitary phase group `(U_λ(t) u)̂(k) = e^{i λ_k t} û(k)` on
`TorusSobolev2 s`. -/
def phaseGroup (lam : ℤ × ℤ → ℝ) (s : ℝ) : StronglyContinuousGroup (TorusSobolev2 s) where
  toFun t := (phaseMap lam s t).restrictScalars ℝ
  map_zero' := by ext u k; change (phaseMap lam s 0 u).coeff k = u.coeff k; simp
  map_add' t₁ t₂ := by
    ext u k
    change (phaseMap lam s (t₁ + t₂) u).coeff k =
      (phaseMap lam s t₁ (phaseMap lam s t₂ u)).coeff k
    simp only [phaseMap_coeff, Complex.ofReal_add, mul_add, Complex.exp_add, mul_assoc]
  continuousAt_zero' u := by
    change ContinuousAt (fun t : ℝ ↦ phaseMap lam s t u) 0
    have h0 : phaseMap lam s 0 u = u := by ext k; simp
    rw [ContinuousAt, h0]
    refine tendsto_of_tendsto_coeff
      ((hasSum_sq_sobolevWeight_mul_norm_coeff u).summable.mul_left 4) (fun k ↦ ?_)
      (Filter.Eventually.of_forall fun t k ↦ ?_)
    · have hc : Continuous (fun t : ℝ ↦
          Complex.exp (Complex.I * (lam k : ℂ) * (t : ℂ)) * u.coeff k) :=
        (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal)).mul continuous_const
      exact hc.tendsto' 0 (u.coeff k) (by simp)
    · simp only [phaseMap_coeff, show Complex.exp (Complex.I * (lam k : ℂ) * (t : ℂ)) *
          u.coeff k - u.coeff k =
        (Complex.exp (Complex.I * (lam k : ℂ) * (t : ℂ)) - 1) * u.coeff k by ring, norm_mul]
      have hle2 : ‖Complex.exp (Complex.I * (lam k : ℂ) * (t : ℂ)) - 1‖ ≤ 2 :=
        (norm_sub_le _ _).trans (by rw [norm_exp_I_mul_real, norm_one]; norm_num)
      have hprod : sobolevWeight s k *
          (‖Complex.exp (Complex.I * (lam k : ℂ) * (t : ℂ)) - 1‖ * ‖u.coeff k‖) ≤
          2 * (sobolevWeight s k * ‖u.coeff k‖) := by
        calc sobolevWeight s k *
              (‖Complex.exp (Complex.I * (lam k : ℂ) * (t : ℂ)) - 1‖ * ‖u.coeff k‖)
            = ‖Complex.exp (Complex.I * (lam k : ℂ) * (t : ℂ)) - 1‖ *
                (sobolevWeight s k * ‖u.coeff k‖) := by ring
          _ ≤ 2 * (sobolevWeight s k * ‖u.coeff k‖) :=
              mul_le_mul_of_nonneg_right hle2
                (mul_nonneg (sobolevWeight_nonneg s k) (norm_nonneg _))
      calc (sobolevWeight s k *
            (‖Complex.exp (Complex.I * (lam k : ℂ) * (t : ℂ)) - 1‖ * ‖u.coeff k‖)) ^ 2
          ≤ (2 * (sobolevWeight s k * ‖u.coeff k‖)) ^ 2 :=
            pow_le_pow_left₀ (by positivity [sobolevWeight_nonneg s k]) hprod 2
        _ = 4 * (sobolevWeight s k * ‖u.coeff k‖) ^ 2 := by ring

theorem phaseGroup_def (lam : ℤ × ℤ → ℝ) (s : ℝ) (t : ℝ) (u : TorusSobolev2 s) :
    phaseGroup lam s t u = phaseMap lam s t u := by rfl

@[simp, grind =] theorem phaseGroup_coeff (lam : ℤ × ℤ → ℝ) (s : ℝ) (t : ℝ) (u : TorusSobolev2 s)
    (k : ℤ × ℤ) :
    (phaseGroup lam s t u).coeff k =
      Complex.exp (Complex.I * (lam k : ℂ) * (t : ℂ)) * u.coeff k := by rfl

/-- `phaseGroup lam s` is unitary on `TorusSobolev2 s`. -/
theorem isUnitary_phaseGroup (lam : ℤ × ℤ → ℝ) (s : ℝ) : (phaseGroup lam s).IsUnitary :=
  StronglyContinuousGroup.IsUnitary.intro fun t u v ↦ by
    rw [inner_eq_tsum, inner_eq_tsum]; congr 1; refine tsum_congr fun k ↦ ?_
    simp only [phaseGroup_coeff, map_mul]
    have hunit : starRingEnd ℂ (Complex.exp (Complex.I * (lam k : ℂ) * (t : ℂ))) *
        Complex.exp (Complex.I * (lam k : ℂ) * (t : ℂ)) = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_exp_I_mul_real]; simp
    calc (((1 + freqNorm k) ^ (2 * s) : ℝ) : ℂ) *
          (starRingEnd ℂ (Complex.exp (Complex.I * (lam k : ℂ) * (t : ℂ))) *
            starRingEnd ℂ (u.coeff k)) *
          (Complex.exp (Complex.I * (lam k : ℂ) * (t : ℂ)) * v.coeff k)
        = (starRingEnd ℂ (Complex.exp (Complex.I * (lam k : ℂ) * (t : ℂ))) *
            Complex.exp (Complex.I * (lam k : ℂ) * (t : ℂ))) *
          ((((1 + freqNorm k) ^ (2 * s) : ℝ) : ℂ) * starRingEnd ℂ (u.coeff k) * v.coeff k) := by
          ring
      _ = (((1 + freqNorm k) ^ (2 * s) : ℝ) : ℂ) * starRingEnd ℂ (u.coeff k) * v.coeff k := by
          rw [hunit, one_mul]

@[simp, grind =] theorem phaseGroup_psiMode (lam : ℤ × ℤ → ℝ) (s : ℝ) (t : ℝ) (k : ℤ × ℤ) :
    phaseGroup lam s t (psiMode s k) =
      Complex.exp (Complex.I * (lam k : ℂ) * (t : ℂ)) • psiMode s k := by
  ext j; simp only [phaseGroup_coeff, smul_coeff, psiMode_coeff]
  by_cases h : j = k <;> [subst h; skip] <;> simp [*]

theorem phaseGroup_constSobolev {lam : ℤ × ℤ → ℝ} (h0 : lam (0, 0) = 0) (s : ℝ) (t : ℝ) (c : ℂ) :
    phaseGroup lam s t (constSobolev s c) = constSobolev s c := by
  ext k; simp only [phaseGroup_coeff, constSobolev_coeff]
  by_cases hk : k = (0, 0)
  · subst hk; simp [h0]
  · simp [hk]

theorem phaseGroup_mem_zeroMeanSubspace (lam : ℤ × ℤ → ℝ) (s : ℝ) (t : ℝ) {u : TorusSobolev2 s}
    (hu : u ∈ zeroMeanSubspace s) : phaseGroup lam s t u ∈ zeroMeanSubspace s := by
  rw [mem_zeroMeanSubspace] at hu ⊢; simp [hu]

@[simp, grind =] theorem inclusion_phaseGroup (lam : ℤ × ℤ → ℝ) {s₂ s₁ : ℝ} (h : s₂ ≤ s₁) (t : ℝ)
    (u : TorusSobolev2 s₁) :
    inclusion h (phaseGroup lam s₁ t u) = phaseGroup lam s₂ t (inclusion h u) := by ext k; simp

theorem swapSobolev_phaseGroup (lam : ℤ × ℤ → ℝ) (s : ℝ) (t : ℝ) (u : TorusSobolev2 s) :
    swapSobolev s (phaseGroup lam s t u) =
      phaseGroup (fun k ↦ lam k.swap) s t (swapSobolev s u) := by ext k; simp

/-- Unitary dispersive propagator `U(t) := e^{∂_x L t}` on `H_p^s(𝕋²)` (Remark 3.2). -/
def dispersiveGroup (b : ℤ × ℤ → ℝ) (s : ℝ) : StronglyContinuousGroup (TorusSobolev2 s) :=
  phaseGroup (dispersionEigenvalue b) s

theorem dispersiveGroup_def (b : ℤ × ℤ → ℝ) (s : ℝ) :
    dispersiveGroup b s = phaseGroup (dispersionEigenvalue b) s := by rfl

@[simp, grind =] theorem dispersiveGroup_coeff (b : ℤ × ℤ → ℝ) (s : ℝ) (t : ℝ)
    (u : TorusSobolev2 s) (k : ℤ × ℤ) :
    (dispersiveGroup b s t u).coeff k =
      Complex.exp (Complex.I * (dispersionEigenvalue b k : ℂ) * (t : ℂ)) * u.coeff k := by rfl

theorem isUnitary_dispersiveGroup (b : ℤ × ℤ → ℝ) (s : ℝ) : (dispersiveGroup b s).IsUnitary :=
  isUnitary_phaseGroup (dispersionEigenvalue b) s

@[simp, grind =] theorem dispersiveGroup_psiMode (b : ℤ × ℤ → ℝ) (s : ℝ) (t : ℝ) (k : ℤ × ℤ) :
    dispersiveGroup b s t (psiMode s k) =
      Complex.exp (Complex.I * (dispersionEigenvalue b k : ℂ) * (t : ℂ)) • psiMode s k :=
  phaseGroup_psiMode (dispersionEigenvalue b) s t k

@[simp, grind =] theorem dispersiveGroup_constSobolev (b : ℤ × ℤ → ℝ) (s : ℝ) (t : ℝ) (c : ℂ) :
    dispersiveGroup b s t (constSobolev s c) = constSobolev s c :=
  phaseGroup_constSobolev (dispersionEigenvalue_zero_fst b 0) s t c

theorem dispersiveGroup_mem_zeroMeanSubspace (b : ℤ × ℤ → ℝ) (s : ℝ) (t : ℝ)
    {u : TorusSobolev2 s} (hu : u ∈ zeroMeanSubspace s) :
    dispersiveGroup b s t u ∈ zeroMeanSubspace s :=
  phaseGroup_mem_zeroMeanSubspace (dispersionEigenvalue b) s t hu

@[simp, grind =] theorem inclusion_dispersiveGroup (b : ℤ × ℤ → ℝ) {s₂ s₁ : ℝ} (h : s₂ ≤ s₁)
    (t : ℝ) (u : TorusSobolev2 s₁) :
    inclusion h (dispersiveGroup b s₁ t u) = dispersiveGroup b s₂ t (inclusion h u) := by
  ext k; simp

/-- Remark 3.2 (`L480–495`): Fourier expansion, distributional series convergence, and adjoint
identity `U(t)* = U(-t)` of the dispersive propagator. -/
theorem dispersiveGroup_remark (b : ℤ × ℤ → ℝ) (s : ℝ) (t : ℝ) (u₀ : TorusSobolev2 s) :
    (∀ k : ℤ × ℤ, (dispersiveGroup b s t u₀).coeff k =
      Complex.exp (Complex.I * (dispersionEigenvalue b k : ℂ) * (t : ℂ)) * u₀.coeff k) ∧
    HasSum (fun k : ℤ × ℤ ↦
      ((2 * Real.pi : ℂ) *
        (Complex.exp (Complex.I * (dispersionEigenvalue b k : ℂ) * (t : ℂ)) * u₀.coeff k)) •
        psiMode s k) (dispersiveGroup b s t u₀) ∧
    (∀ φ : ℤ × ℤ → ℂ, IsRapidlyDecreasingSeq φ →
      HasSum (fun k : ℤ × ℤ ↦
        Complex.exp (Complex.I * (dispersionEigenvalue b k : ℂ) * (t : ℂ)) *
          u₀.coeff k * φ k)
        (seqPairing (dispersiveGroup b s t u₀).coeff φ)) ∧
    (unitaryCLM (dispersiveGroup b s) (isUnitary_dispersiveGroup b s) t).adjoint =
      unitaryCLM (dispersiveGroup b s) (isUnitary_dispersiveGroup b s) (-t) :=
  ⟨fun k ↦ rfl, hasSum_psiMode s (dispersiveGroup b s t u₀),
   fun φ hφ ↦ by
     rw [seqPairing_def]
     exact (summable_mul_of_slowGrowth_of_rapidlyDecreasing
       (isSlowGrowthSeq_coeff (dispersiveGroup b s t u₀)) hφ).hasSum,
   adjoint_unitaryCLM (dispersiveGroup b s) (isUnitary_dispersiveGroup b s) t⟩

/-- Classical time differentiability `∂_t (U(t) u₀) = ∂_x L (U(t) u₀)` in `H_p^{s - r}(𝕋²)` for
every `t ∈ ℝ` (existence half of Theorem 3.1). -/
theorem hasDerivAt_inclusion_dispersiveGroup (b : ℤ × ℤ → ℝ) {r : ℝ} (hb : IsOrderMultiplier b r)
    (s : ℝ) (u₀ : TorusSobolev2 s) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦
      inclusion (by linarith [hb.one_le_order] : s - r ≤ s) (dispersiveGroup b s τ u₀))
      (dxL b hb s (dispersiveGroup b s t u₀)) t := by
  set hinc : s - r ≤ s := by linarith [hb.one_le_order]
  set w : TorusSobolev2 s := dispersiveGroup b s t u₀
  obtain ⟨M, hM, hbound⟩ := hb.exists_abs_dispersionEigenvalue_le
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine tendsto_of_tendsto_coeff
    ((hasSum_sq_sobolevWeight_mul_norm_coeff w).summable.mul_left ((2 * M) ^ 2))
    (fun k ↦ ?_) (Filter.eventually_of_mem self_mem_nhdsWithin fun h hh k ↦ ?_)
  · have hscalar : HasDerivAt
        (fun τ : ℝ ↦ Complex.exp (Complex.I * (dispersionEigenvalue b k : ℂ) * (τ : ℂ)) *
          w.coeff k)
        (Complex.I * (dispersionEigenvalue b k : ℂ) * w.coeff k) 0 := by
      have hexp := ((hasDerivAt_id' (0 : ℝ)).ofReal_comp.const_mul
        (Complex.I * (dispersionEigenvalue b k : ℂ))).cexp.mul_const (w.coeff k)
      convert hexp using 1
      push_cast; simp only [mul_zero, Complex.exp_zero]; ring
    rw [hasDerivAt_iff_tendsto_slope_zero] at hscalar
    refine hscalar.congr fun h ↦ ?_
    simp only [zero_add, real_smul_coeff, sub_coeff, inclusion_coeff, dispersiveGroup_coeff,
      Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
    rw [show t + h = h + t by ring, Complex.ofReal_add, mul_add, Complex.exp_add]
    simp only [Complex.real_smul, w, dispersiveGroup_coeff]; ring
  · have hh0 : h ≠ 0 := hh
    have hpos : 0 < 1 + freqNorm k := zero_lt_one.trans_le (one_le_one_add_freqNorm k)
    have hquot : ‖(h⁻¹ : ℝ) •
        (Complex.exp (Complex.I * (dispersionEigenvalue b k : ℂ) * (h : ℂ)) - 1)‖ ≤
        |dispersionEigenvalue b k| := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv,
        show Complex.I * (dispersionEigenvalue b k : ℂ) * (h : ℂ) =
          Complex.I * ((dispersionEigenvalue b k * h : ℝ) : ℂ) by push_cast; ring]
      calc |h|⁻¹ * ‖Complex.exp (Complex.I * ((dispersionEigenvalue b k * h : ℝ) : ℂ)) - 1‖
          ≤ |h|⁻¹ * |dispersionEigenvalue b k * h| :=
            mul_le_mul_of_nonneg_left (norm_exp_I_sub_one_le _) (inv_nonneg.2 (abs_nonneg h))
        _ = |dispersionEigenvalue b k| := by
            rw [abs_mul, mul_comm |dispersionEigenvalue b k|, ← mul_assoc,
              inv_mul_cancel₀ (abs_ne_zero.2 hh0), one_mul]
    have hdiff : ((h⁻¹ • (inclusion hinc (dispersiveGroup b s (t + h) u₀) -
          inclusion hinc (dispersiveGroup b s t u₀))).coeff k - (dxL b hb s w).coeff k) =
        ((h⁻¹ : ℝ) • (Complex.exp (Complex.I * (dispersionEigenvalue b k : ℂ) * (h : ℂ)) - 1) -
          Complex.I * (dispersionEigenvalue b k : ℂ)) * w.coeff k := by
      simp only [real_smul_coeff, sub_coeff, inclusion_coeff, dispersiveGroup_coeff, dxL_coeff,
        Complex.real_smul, w]
      rw [show t + h = h + t by ring, Complex.ofReal_add, mul_add, Complex.exp_add]; ring
    have hnorm_le : ‖(h⁻¹ : ℝ) •
        (Complex.exp (Complex.I * (dispersionEigenvalue b k : ℂ) * (h : ℂ)) - 1) -
        Complex.I * (dispersionEigenvalue b k : ℂ)‖ ≤ 2 * |dispersionEigenvalue b k| :=
      (norm_sub_le _ _).trans (by
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
        linarith [hquot])
    have hterm : sobolevWeight (s - r) k *
        ‖(h⁻¹ • (inclusion hinc (dispersiveGroup b s (t + h) u₀) -
          inclusion hinc (dispersiveGroup b s t u₀))).coeff k - (dxL b hb s w).coeff k‖ ≤
        (2 * M) * (sobolevWeight s k * ‖w.coeff k‖) := by
      rw [hdiff, norm_mul, sobolevWeight_def, sobolevWeight_def]
      calc 2 * Real.pi * (1 + freqNorm k) ^ (s - r) *
            (‖(h⁻¹ : ℝ) • (Complex.exp (Complex.I * (dispersionEigenvalue b k : ℂ) * (h : ℂ)) - 1) -
              Complex.I * (dispersionEigenvalue b k : ℂ)‖ * ‖w.coeff k‖)
          ≤ 2 * Real.pi * (1 + freqNorm k) ^ (s - r) *
              (2 * (M * (1 + freqNorm k) ^ r) * ‖w.coeff k‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (hnorm_le.trans
                (mul_le_mul_of_nonneg_left (hbound k) zero_le_two)) (norm_nonneg _))
              (mul_nonneg Real.two_pi_pos.le (Real.rpow_nonneg hpos.le _))
        _ = (2 * M) * (2 * Real.pi * ((1 + freqNorm k) ^ (s - r) * (1 + freqNorm k) ^ r) *
              ‖w.coeff k‖) := by ring
        _ = (2 * M) * (2 * Real.pi * (1 + freqNorm k) ^ s * ‖w.coeff k‖) := by
            rw [← Real.rpow_add hpos, sub_add_cancel]
    calc (sobolevWeight (s - r) k *
          ‖(h⁻¹ • (inclusion hinc (dispersiveGroup b s (t + h) u₀) -
            inclusion hinc (dispersiveGroup b s t u₀))).coeff k - (dxL b hb s w).coeff k‖) ^ 2
        ≤ ((2 * M) * (sobolevWeight s k * ‖w.coeff k‖)) ^ 2 :=
          pow_le_pow_left₀ (by positivity [sobolevWeight_nonneg (s - r) k]) hterm 2
      _ = (2 * M) ^ 2 * (sobolevWeight s k * ‖w.coeff k‖) ^ 2 := by ring

/-- Theorem 3.1 (`\label{wellpose}`, `\eqref{weelph2}`): global existence and uniqueness of
solutions `u ∈ C(ℝ; H_p^s(𝕋²))` to `∂_t u = ∂_x L u` in `H_p^{s - r}(𝕋²)` with `u(0) = u₀`. -/
theorem wellPosedness_free (b : ℤ × ℤ → ℝ) {r : ℝ} (hb : IsOrderMultiplier b r) (s : ℝ)
    (u₀ : TorusSobolev2 s) :
    let hinc : s - r ≤ s := by linarith [hb.one_le_order]
    ∃! u : ℝ → TorusSobolev2 s,
      Continuous u ∧
      (∀ t : ℝ, HasDerivAt (fun τ ↦ inclusion hinc (u τ)) (dxL b hb s (u t)) t) ∧
      u 0 = u₀ := by
  intro hinc
  refine ⟨fun t ↦ dispersiveGroup b s t u₀,
    ⟨continuous_unitaryCLM_apply (dispersiveGroup b s) (isUnitary_dispersiveGroup b s) u₀,
     hasDerivAt_inclusion_dispersiveGroup b hb s u₀,
     (dispersiveGroup b s).map_zero_apply u₀⟩, ?_⟩
  rintro v ⟨_hv_cont, hv_deriv, hv0⟩
  ext t k
  have hfk (τ : ℝ) : HasDerivAt (fun θ : ℝ ↦ (v θ).coeff k)
      (Complex.I * (dispersionEigenvalue b k : ℂ) * (v τ).coeff k) τ := by
    have hcomp := ((coeffCLM (s - r) k).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt τ
      (hv_deriv τ)
    simpa only [Function.comp_def, ContinuousLinearMap.coe_restrictScalars', coeffCLM_apply,
      inclusion_coeff, dxL_coeff] using hcomp
  let F : ℝ → ℂ := fun τ ↦
    Complex.exp (-Complex.I * (dispersionEigenvalue b k : ℂ) * (τ : ℂ)) * (v τ).coeff k
  have hF_deriv (τ : ℝ) : HasDerivAt F 0 τ := by
    have hexp : HasDerivAt
        (fun θ : ℝ ↦ Complex.exp ((-Complex.I * (dispersionEigenvalue b k : ℂ)) * (θ : ℂ)))
        (Complex.exp ((-Complex.I * (dispersionEigenvalue b k : ℂ)) * (τ : ℂ)) *
          ((-Complex.I * (dispersionEigenvalue b k : ℂ)) * 1)) τ :=
      ((hasDerivAt_id' τ).ofReal_comp.const_mul (-Complex.I * (dispersionEigenvalue b k : ℂ))).cexp
    have hprod := hexp.mul (hfk τ)
    convert hprod using 1
    ring
  have hconst : F t = F 0 :=
    is_const_of_deriv_eq_zero (fun τ ↦ (hF_deriv τ).differentiableAt)
      (fun τ ↦ (hF_deriv τ).deriv) t 0
  have hFt : Complex.exp (-Complex.I * (dispersionEigenvalue b k : ℂ) * (t : ℂ)) * (v t).coeff k =
      u₀.coeff k := by
    simpa [F, hv0] using hconst
  calc (v t).coeff k
      = Complex.exp (Complex.I * (dispersionEigenvalue b k : ℂ) * (t : ℂ)) *
          (Complex.exp (-Complex.I * (dispersionEigenvalue b k : ℂ) * (t : ℂ)) *
            (v t).coeff k) := by
        rw [← mul_assoc, ← Complex.exp_add, show Complex.I * (dispersionEigenvalue b k : ℂ) *
          (t : ℂ) + -Complex.I * (dispersionEigenvalue b k : ℂ) * (t : ℂ) = 0 by ring,
          Complex.exp_zero, one_mul]
    _ = (dispersiveGroup b s t u₀).coeff k := by rw [hFt, dispersiveGroup_coeff]

/-! ### 3. Time-Dependent Strip Operator (Lemma 3.3) & Controlled IVP (Theorem 3.4) -/

/-- Lemma 3.3: bounded linear lift of `G` to `L²([0, T]; H_p^s(𝕋²))`. -/
def stripOpGLp {g₁ g₂ : Circle2Pi → ℝ} (hg₁ : IsStripWeight g₁) (hg₂ : IsStripWeight g₂)
    (s : ℝ) (T : ℝ) :
    Lp (TorusSobolev2 s) 2 (volume.restrict (Set.Icc 0 T)) →L[ℂ]
      Lp (TorusSobolev2 s) 2 (volume.restrict (Set.Icc 0 T)) :=
  (stripOpG hg₁ hg₂ s).compLpL 2 (volume.restrict (Set.Icc 0 T))

theorem stripOpGLp_def {g₁ g₂ : Circle2Pi → ℝ} (hg₁ : IsStripWeight g₁) (hg₂ : IsStripWeight g₂)
    (s : ℝ) (T : ℝ) :
    stripOpGLp hg₁ hg₂ s T =
      (stripOpG hg₁ hg₂ s).compLpL 2 (volume.restrict (Set.Icc 0 T)) := by rfl

theorem coeFn_stripOpGLp {g₁ g₂ : Circle2Pi → ℝ} (hg₁ : IsStripWeight g₁) (hg₂ : IsStripWeight g₂)
    (s : ℝ) (T : ℝ)
    (h : Lp (TorusSobolev2 s) 2 (volume.restrict (Set.Icc 0 T))) :
    ∀ᵐ t ∂volume.restrict (Set.Icc 0 T),
      stripOpGLp hg₁ hg₂ s T h t = stripOpG hg₁ hg₂ s (h t) :=
  (stripOpG hg₁ hg₂ s).coeFn_compLp h

/-- Lemma 3.3: explicit boundedness `‖G h‖_{L²([0, T]; H_p^s)} ≤ C ‖h‖_{L²}` for
all `s : ℝ` (including `s ≥ 0`) and `T : ℝ` (including `T > 0`). -/
theorem exists_norm_stripOpGLp_le {g₁ g₂ : Circle2Pi → ℝ} (hg₁ : IsStripWeight g₁)
    (hg₂ : IsStripWeight g₂) (s : ℝ) (T : ℝ) :
    ∃ C > 0, ∀ h : Lp (TorusSobolev2 s) 2 (volume.restrict (Set.Icc 0 T)),
      ‖stripOpGLp hg₁ hg₂ s T h‖ ≤ C * ‖h‖ :=
  ⟨‖stripOpGLp hg₁ hg₂ s T‖ + 1, by positivity, fun h ↦
    (ContinuousLinearMap.le_opNorm _ h).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg h))⟩

/-- Mild Duhamel trajectory `u(t) = U(t) u₀ + ∫₀^t U(t - τ) G(h(τ)) dτ` of the controlled
dispersive IVP `\eqref{pcont}`. -/
def controlledEvolution {g₁ g₂ : Circle2Pi → ℝ} (hg₁ : IsStripWeight g₁) (hg₂ : IsStripWeight g₂)
    (b : ℤ × ℤ → ℝ) (s : ℝ) (u₀ : TorusSobolev2 s) (h : ℝ → TorusSobolev2 s)
    (t : ℝ) : TorusSobolev2 s :=
  Semigroups.mildEvolution (dispersiveGroup b s) (isUnitary_dispersiveGroup b s)
    (stripOpG hg₁ hg₂ s) u₀ h t

theorem controlledEvolution_def {g₁ g₂ : Circle2Pi → ℝ} (hg₁ : IsStripWeight g₁)
    (hg₂ : IsStripWeight g₂) (b : ℤ × ℤ → ℝ) (s : ℝ) (u₀ : TorusSobolev2 s)
    (h : ℝ → TorusSobolev2 s) (t : ℝ) :
    controlledEvolution hg₁ hg₂ b s u₀ h t =
      Semigroups.mildEvolution (dispersiveGroup b s) (isUnitary_dispersiveGroup b s)
        (stripOpG hg₁ hg₂ s) u₀ h t := by rfl

/-- Interval integrability of the unitary Duhamel integrand `τ ↦ U_λ(r - τ) (B (h τ))` on `0..t`
for `t ∈ [0, T]` and `h ∈ L²([0, T]; E)`. -/
theorem intervalIntegrable_phaseGroup_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (lam : ℤ × ℤ → ℝ) (s : ℝ) (B : E →L[ℂ] TorusSobolev2 s) {T t : ℝ} (ht : t ∈ Set.Icc 0 T)
    {h : ℝ → E} (hh : MemLp h 2 (volume.restrict (Set.Icc 0 T))) (r : ℝ) :
    IntervalIntegrable
      (fun τ ↦ unitaryCLM (phaseGroup lam s) (isUnitary_phaseGroup lam s) (r - τ) (B (h τ)))
      volume 0 t := by
  have : IsFiniteMeasure (volume.restrict (Set.Icc 0 T)) := ⟨by simp⟩
  have hL1 : IntegrableOn (fun τ ↦ B (h τ)) (Set.Icc 0 T) volume :=
    B.integrable_comp (hh.integrable one_le_two)
  have hmeas : AEStronglyMeasurable
      (fun τ ↦ unitaryCLM (phaseGroup lam s) (isUnitary_phaseGroup lam s) (r - τ) (B (h τ)))
      (volume.restrict (Set.Icc 0 T)) :=
    hL1.aestronglyMeasurable.apply_of_forall_of_continuousAt
      (g := fun τ z ↦ unitaryCLM (phaseGroup lam s) (isUnitary_phaseGroup lam s) (r - τ) z)
      (fun z ↦ ((continuous_unitaryCLM_apply (phaseGroup lam s)
        (isUnitary_phaseGroup lam s) z).comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable)
      (ae_of_all _ fun τ ↦
        (unitaryCLM (phaseGroup lam s)
          (isUnitary_phaseGroup lam s) (r - τ)).continuous.continuousAt)
  have hint_T : IntegrableOn
      (fun τ ↦ unitaryCLM (phaseGroup lam s) (isUnitary_phaseGroup lam s) (r - τ) (B (h τ)))
      (Set.Icc 0 T) volume :=
    hL1.norm.mono' hmeas (ae_of_all _ fun τ ↦ by
      rw [norm_unitaryCLM_apply])
  have huIcc : Set.uIcc 0 t ⊆ Set.Icc 0 T := by
    rw [Set.uIcc_of_le ht.1]; exact Set.Icc_subset_Icc_right ht.2
  exact IntegrableOn.intervalIntegrable (hint_T.mono_set huIcc)

/-- Mass conservation `(u(t))̂(0, 0) = u₀̂(0, 0)` along `controlledEvolution` (`\eqref{wcont}`). -/
theorem controlledEvolution_coeff_zero {g₁ g₂ : Circle2Pi → ℝ} (hg₁ : IsStripWeight g₁)
    (hg₂ : IsStripWeight g₂) (b : ℤ × ℤ → ℝ) (s : ℝ) {T : ℝ}
    (u₀ : TorusSobolev2 s) {h : ℝ → TorusSobolev2 s}
    (hh : MemLp h 2 (volume.restrict (Set.Icc 0 T))) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    (controlledEvolution hg₁ hg₂ b s u₀ h t).coeff (0, 0) = u₀.coeff (0, 0) := by
  have hint := intervalIntegrable_phaseGroup_apply (dispersionEigenvalue b) s
    (stripOpG hg₁ hg₂ s) ht hh t
  rw [controlledEvolution_def, Semigroups.mildEvolution_apply, ← coeffCLM_apply, map_add,
    ← ContinuousLinearMap.intervalIntegral_comp_comm (coeffCLM s (0, 0))
      (by simpa only [dispersiveGroup_def] using hint)]
  simp [unitaryCLM_apply]

private theorem scalar_duhamel_integral_eq (lam : ℝ) {t : ℝ} (ht : 0 ≤ t) {f : ℝ → ℂ}
    (hf : IntegrableOn f (Set.Icc 0 t) volume) :
    Complex.I * (lam : ℂ) *
      (∫ τ in (0 : ℝ)..t,
        ∫ σ in (0 : ℝ)..τ, Complex.exp (Complex.I * (lam : ℂ) * ((τ - σ : ℝ) : ℂ)) * f σ) =
      (∫ σ in (0 : ℝ)..t, Complex.exp (Complex.I * (lam : ℂ) * ((t - σ : ℝ) : ℂ)) * f σ) -
        ∫ σ in (0 : ℝ)..t, f σ := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioc 0 t)) := ⟨by simp⟩
  have hf_ioc : Integrable f (volume.restrict (Set.Ioc 0 t)) := hf.mono_set Set.Ioc_subset_Icc_self
  let S : Set (ℝ × ℝ) := {p | p.2 < p.1}
  let g0 : ℝ × ℝ → ℂ := fun p ↦
    Complex.I * (lam : ℂ) * Complex.exp (Complex.I * (lam : ℂ) * ((p.1 - p.2 : ℝ) : ℂ)) * f p.2
  let K : ℝ × ℝ → ℂ := S.indicator g0
  have hK_meas : AEStronglyMeasurable K
      ((volume.restrict (Set.Ioc 0 t)).prod (volume.restrict (Set.Ioc 0 t))) := by
    have hc : Continuous (fun p : ℝ × ℝ ↦
        Complex.I * (lam : ℂ) * Complex.exp (Complex.I * (lam : ℂ) * ((p.1 - p.2 : ℝ) : ℂ))) :=
      continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_fst.sub continuous_snd))))
    have hg0 : AEStronglyMeasurable g0
        ((volume.restrict (Set.Ioc 0 t)).prod (volume.restrict (Set.Ioc 0 t))) :=
      hc.aestronglyMeasurable.mul
        (hf_ioc.aestronglyMeasurable.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_snd)
    exact hg0.indicator (measurableSet_lt measurable_snd measurable_fst)
  have hK_int : Integrable K
      ((volume.restrict (Set.Ioc 0 t)).prod (volume.restrict (Set.Ioc 0 t))) := by
    refine ((integrable_const (|lam| : ℝ)).mul_prod hf_ioc.norm).mono' hK_meas
      (ae_of_all _ fun p ↦ ?_)
    dsimp only [K, g0, S]
    by_cases hp : p.2 < p.1
    · rw [Set.indicator_of_mem hp, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs, norm_exp_I_mul_real, mul_one]
    · rw [Set.indicator_of_notMem hp, norm_zero]; exact mul_nonneg (abs_nonneg _) (norm_nonneg _)
  have hlhs : ∫ p, K p ∂((volume.restrict (Set.Ioc 0 t)).prod (volume.restrict (Set.Ioc 0 t))) =
      Complex.I * (lam : ℂ) *
        ∫ τ in (0 : ℝ)..t,
          ∫ σ in (0 : ℝ)..τ, Complex.exp (Complex.I * (lam : ℂ) * ((τ - σ : ℝ) : ℂ)) * f σ := by
    rw [integral_prod K hK_int, intervalIntegral.integral_of_le ht, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ ?_
    rw [intervalIntegral.integral_of_le hτ.1.le, ← integral_const_mul]
    conv_rhs => rw [MeasureTheory.integral_Ioc_eq_integral_Ioo]
    rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioo]
    congr 1; ext σ
    by_cases hστ : σ < τ
    · by_cases h0 : 0 < σ
      · have h1 : σ ∈ Set.Ioc 0 t := ⟨h0, hστ.le.trans hτ.2⟩
        have h2 : σ ∈ Set.Ioo 0 τ := ⟨h0, hστ⟩
        simp only [Set.indicator_of_mem h1, Set.indicator_of_mem h2, K, g0, S,
          Set.indicator_of_mem (show (τ, σ) ∈ S from hστ)]; ring
      · simp [Set.indicator_of_notMem (fun h : σ ∈ Set.Ioc 0 t ↦ h0 h.1),
          Set.indicator_of_notMem (fun h : σ ∈ Set.Ioo 0 τ ↦ h0 h.1)]
    · simp [Set.indicator_of_notMem (fun h : σ ∈ Set.Ioo 0 τ ↦ hστ h.2), K, S,
        Set.indicator_of_notMem (show (τ, σ) ∉ S from hστ)]
  have hrhs : ∫ p, K p ∂((volume.restrict (Set.Ioc 0 t)).prod (volume.restrict (Set.Ioc 0 t))) =
      (∫ σ in (0 : ℝ)..t, Complex.exp (Complex.I * (lam : ℂ) * ((t - σ : ℝ) : ℂ)) * f σ) -
        ∫ σ in (0 : ℝ)..t, f σ := by
    have hexp_int : IntegrableOn
        (fun σ : ℝ ↦ Complex.exp (Complex.I * (lam : ℂ) * ((t - σ : ℝ) : ℂ)) * f σ)
        (Set.Ioc 0 t) volume := by
      have hc : Continuous (fun σ : ℝ ↦
          Complex.exp (Complex.I * (lam : ℂ) * ((t - σ : ℝ) : ℂ))) :=
        Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp
            (continuous_const.sub continuous_id)))
      refine hf_ioc.norm.mono' (hc.aestronglyMeasurable.mul hf_ioc.aestronglyMeasurable)
        (ae_of_all _ fun σ ↦ ?_)
      rw [norm_mul, norm_exp_I_mul_real, one_mul]
    rw [integral_prod_symm K hK_int, intervalIntegral.integral_of_le ht,
      intervalIntegral.integral_of_le ht, ← integral_sub hexp_int hf_ioc]
    refine setIntegral_congr_fun measurableSet_Ioc fun σ hσ ↦ ?_
    have hftc : ∫ τ in Set.Ioc σ t,
        Complex.I * (lam : ℂ) * Complex.exp (Complex.I * (lam : ℂ) * ((τ - σ : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (lam : ℂ) * ((t - σ : ℝ) : ℂ)) - 1 := by
      rw [← intervalIntegral.integral_of_le hσ.2]
      have hd (τ : ℝ) : HasDerivAt
          (fun θ : ℝ ↦ Complex.exp (Complex.I * (lam : ℂ) * ((θ - σ : ℝ) : ℂ)))
          (Complex.I * (lam : ℂ) * Complex.exp (Complex.I * (lam : ℂ) * ((τ - σ : ℝ) : ℂ))) τ := by
        have hexp := (((hasDerivAt_id' τ).sub_const σ).ofReal_comp.const_mul
          (Complex.I * (lam : ℂ))).cexp
        convert hexp using 1
        push_cast; ring
      simpa [sub_self] using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hd τ)
        ((continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp
            (continuous_id.sub continuous_const))))).intervalIntegrable σ t)
    have hrewrite : ∫ τ in Set.Ioc 0 t, K (τ, σ) =
        (∫ τ in Set.Ioc σ t,
          Complex.I * (lam : ℂ) * Complex.exp (Complex.I * (lam : ℂ) * ((τ - σ : ℝ) : ℂ))) *
          f σ := by
      rw [← integral_mul_const, ← integral_indicator measurableSet_Ioc,
        ← integral_indicator measurableSet_Ioc]
      congr 1; ext τ
      by_cases hστ : σ < τ
      · by_cases hτt : τ ≤ t
        · have h1 : τ ∈ Set.Ioc 0 t := ⟨hσ.1.trans hστ, hτt⟩
          have h2 : τ ∈ Set.Ioc σ t := ⟨hστ, hτt⟩
          simp [Set.indicator_of_mem h1, Set.indicator_of_mem h2, K, g0, S,
            Set.indicator_of_mem (show (τ, σ) ∈ S from hστ)]
        · simp [Set.indicator_of_notMem (fun h : τ ∈ Set.Ioc 0 t ↦ hτt h.2),
            Set.indicator_of_notMem (fun h : τ ∈ Set.Ioc σ t ↦ hτt h.2)]
      · simp [Set.indicator_of_notMem (fun h : τ ∈ Set.Ioc σ t ↦ hστ h.1), K, S,
          Set.indicator_of_notMem (show (τ, σ) ∉ S from hστ)]
    rw [hrewrite, hftc, sub_mul, one_mul]
  exact hlhs.symm.trans hrhs

/-- Theorem 3.4 (`L516–531`): for `T > 0`, all `s : ℝ` (including `s ≥ 0`), `u₀ ∈ H_p^s(𝕋²)`,
and `h ∈ L²([0, T]; H_p^s(𝕋²))`, `controlledEvolution` is the unique trajectory on `[0, T]` in
`C([0, T]; H_p^s(𝕋²))` solving `∂_t u = ∂_x L u + G h` in `H_p^{s - r}(𝕋²)` with `u(0) = u₀`. -/
theorem wellPosedness_controlled {g₁ g₂ : Circle2Pi → ℝ} (hg₁ : IsStripWeight g₁)
    (hg₂ : IsStripWeight g₂) (b : ℤ × ℤ → ℝ) {r : ℝ} (hb : IsOrderMultiplier b r)
    (s : ℝ) {T : ℝ} (hT : 0 < T) (u₀ : TorusSobolev2 s)
    (h : Lp (TorusSobolev2 s) 2 (volume.restrict (Set.Icc 0 T))) :
    let hinc : s - r ≤ s := by linarith [hb.one_le_order]
    let u := controlledEvolution hg₁ hg₂ b s u₀ h
    ContinuousOn u (Set.Icc 0 T) ∧ u 0 = u₀ ∧
    (∀ t ∈ Set.Icc 0 T,
      inclusion hinc (u t) = inclusion hinc u₀ +
        ∫ τ in (0 : ℝ)..t,
          (dxL b hb s (u τ) + inclusion hinc (stripOpG hg₁ hg₂ s (h τ)))) ∧
    (∀ v : ℝ → TorusSobolev2 s,
      ContinuousOn v (Set.Icc 0 T) → v 0 = u₀ →
      (∀ t ∈ Set.Icc 0 T,
        inclusion hinc (v t) = inclusion hinc u₀ +
          ∫ τ in (0 : ℝ)..t,
            (dxL b hb s (v τ) + inclusion hinc (stripOpG hg₁ hg₂ s (h τ)))) →
      ∀ t ∈ Set.Icc 0 T, v t = u t) := by
  intro hinc u
  have : IsFiniteMeasure (volume.restrict (Set.Icc 0 T)) := ⟨by simp⟩
  have hh_mem : MemLp h 2 (volume.restrict (Set.Icc 0 T)) := Lp.memLp h
  have hh_int : IntegrableOn h (Set.Icc 0 T) volume := hh_mem.integrable one_le_two
  have hu_cont : ContinuousOn u (Set.Icc 0 T) :=
    Semigroups.continuousOn_mildEvolution (dispersiveGroup b s) (isUnitary_dispersiveGroup b s)
      (stripOpG hg₁ hg₂ s) u₀ hh_mem
  have hu0 : u 0 = u₀ :=
    Semigroups.mildEvolution_zero_time (dispersiveGroup b s) (isUnitary_dispersiveGroup b s)
      (stripOpG hg₁ hg₂ s) u₀ h
  have hB_int {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
      IntervalIntegrable (fun τ ↦ inclusion hinc (stripOpG hg₁ hg₂ s (h τ))) volume 0 t := by
    have huIcc : Set.uIcc 0 t ⊆ Set.Icc 0 T := by
      rw [Set.uIcc_of_le ht.1]; exact Set.Icc_subset_Icc_right ht.2
    have hint_comp : IntegrableOn (fun τ ↦ inclusion hinc (stripOpG hg₁ hg₂ s (h τ)))
        (Set.uIcc 0 t) volume := by
      simpa only [IntegrableOn, ContinuousLinearMap.comp_apply] using
        ((inclusion hinc).comp (stripOpG hg₁ hg₂ s)).integrable_comp (hh_int.mono_set huIcc)
    exact IntegrableOn.intervalIntegrable hint_comp
  have hu_pde (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
      inclusion hinc (u t) = inclusion hinc u₀ +
        ∫ τ in (0 : ℝ)..t, (dxL b hb s (u τ) + inclusion hinc (stripOpG hg₁ hg₂ s (h τ))) := by
    have hdx_int : IntervalIntegrable (fun τ ↦ dxL b hb s (u τ)) volume 0 t :=
      ((dxL b hb s).continuous.comp_continuousOn
        (hu_cont.mono (Set.Icc_subset_Icc_right ht.2))).intervalIntegrable_of_Icc ht.1
    ext k
    rw [add_coeff, inclusion_coeff, inclusion_coeff,
      intervalIntegral.integral_add hdx_int (hB_int ht),
      ← coeffCLM_apply (s - r) k, map_add,
      ← ContinuousLinearMap.intervalIntegral_comp_comm (coeffCLM (s - r) k) hdx_int,
      ← ContinuousLinearMap.intervalIntegral_comp_comm (coeffCLM (s - r) k) (hB_int ht)]
    have hu_coeff {τ : ℝ} (hτ : τ ∈ Set.Icc 0 T) :
        (u τ).coeff k =
          Complex.exp (Complex.I * (dispersionEigenvalue b k : ℂ) * (τ : ℂ)) * u₀.coeff k +
            ∫ σ in (0 : ℝ)..τ,
              Complex.exp (Complex.I * (dispersionEigenvalue b k : ℂ) * ((τ - σ : ℝ) : ℂ)) *
                (stripOpG hg₁ hg₂ s (h σ)).coeff k := by
      have hduh_int := intervalIntegrable_phaseGroup_apply (dispersionEigenvalue b) s
        (stripOpG hg₁ hg₂ s) hτ hh_mem τ
      rw [show u τ = controlledEvolution hg₁ hg₂ b s u₀ h τ from rfl, controlledEvolution_def,
        Semigroups.mildEvolution_apply, ← coeffCLM_apply s k, map_add,
        ← ContinuousLinearMap.intervalIntegral_comp_comm (coeffCLM s k)
          (by simpa only [dispersiveGroup_def] using hduh_int)]
      simp [unitaryCLM_apply]
    have hfk_int : IntegrableOn (fun σ ↦ (stripOpG hg₁ hg₂ s (h σ)).coeff k)
        (Set.Icc 0 t) volume := by
      simpa only [IntegrableOn, ContinuousLinearMap.comp_apply, coeffCLM_apply] using
        ((coeffCLM s k).comp (stripOpG hg₁ hg₂ s)).integrable_comp
          (hh_int.mono_set (Set.Icc_subset_Icc_right ht.2))
    have hsplit : (∫ τ in (0 : ℝ)..t, coeffCLM (s - r) k (dxL b hb s (u τ))) =
        (∫ τ in (0 : ℝ)..t,
          Complex.I * (dispersionEigenvalue b k : ℂ) *
            (Complex.exp (Complex.I * (dispersionEigenvalue b k : ℂ) * (τ : ℂ)) * u₀.coeff k)) +
        Complex.I * (dispersionEigenvalue b k : ℂ) *
          ∫ τ in (0 : ℝ)..t,
            ∫ σ in (0 : ℝ)..τ,
              Complex.exp (Complex.I * (dispersionEigenvalue b k : ℂ) * ((τ - σ : ℝ) : ℂ)) *
                (stripOpG hg₁ hg₂ s (h σ)).coeff k := by
      have hi1 : IntervalIntegrable
          (fun τ : ℝ ↦ Complex.I * (dispersionEigenvalue b k : ℂ) *
            (Complex.exp (Complex.I * (dispersionEigenvalue b k : ℂ) * (τ : ℂ)) * u₀.coeff k))
          volume 0 t :=
        (continuous_const.mul
          ((Complex.continuous_exp.comp
            (continuous_const.mul Complex.continuous_ofReal)).mul
            continuous_const)).intervalIntegrable 0 t
      have htot : IntervalIntegrable
          (fun τ : ℝ ↦ coeffCLM (s - r) k (dxL b hb s (u τ))) volume 0 t := by
        have hc : ContinuousOn (fun τ ↦ coeffCLM (s - r) k (dxL b hb s (u τ)))
            (Set.Icc 0 t) := by
          simpa only [Function.comp_def, ContinuousLinearMap.comp_apply] using
            ((coeffCLM (s - r) k).comp (dxL b hb s)).continuous.comp_continuousOn
              (hu_cont.mono (Set.Icc_subset_Icc_right ht.2))
        exact hc.intervalIntegrable_of_Icc ht.1
      have hcongr : Set.EqOn
          (fun τ : ℝ ↦ coeffCLM (s - r) k (dxL b hb s (u τ)))
          (fun τ : ℝ ↦
            Complex.I * (dispersionEigenvalue b k : ℂ) *
              (Complex.exp (Complex.I * (dispersionEigenvalue b k : ℂ) * (τ : ℂ)) * u₀.coeff k) +
            Complex.I * (dispersionEigenvalue b k : ℂ) *
              ∫ σ in (0 : ℝ)..τ,
                Complex.exp (Complex.I * (dispersionEigenvalue b k : ℂ) * ((τ - σ : ℝ) : ℂ)) *
                  (stripOpG hg₁ hg₂ s (h σ)).coeff k) (Set.uIcc 0 t) := by
        rw [Set.uIcc_of_le ht.1]
        intro τ hτ
        simp only [coeffCLM_apply, dxL_coeff, hu_coeff ⟨hτ.1, hτ.2.trans ht.2⟩, mul_add]
      have hi2 := (htot.congr (hcongr.mono Set.uIoc_subset_uIcc)).sub hi1
      rw [intervalIntegral.integral_congr hcongr,
        intervalIntegral.integral_add hi1 (by simpa using hi2)]
      congr 1
      exact intervalIntegral.integral_const_mul _ _
    have hftc0 : (∫ τ in (0 : ℝ)..t,
        Complex.I * (dispersionEigenvalue b k : ℂ) *
          (Complex.exp (Complex.I * (dispersionEigenvalue b k : ℂ) * (τ : ℂ)) * u₀.coeff k)) =
        (Complex.exp (Complex.I * (dispersionEigenvalue b k : ℂ) * (t : ℂ)) - 1) * u₀.coeff k := by
      have hd (τ : ℝ) : HasDerivAt
          (fun θ : ℝ ↦ Complex.exp (Complex.I * (dispersionEigenvalue b k : ℂ) * (θ : ℂ)) *
            u₀.coeff k)
          (Complex.I * (dispersionEigenvalue b k : ℂ) *
            (Complex.exp (Complex.I * (dispersionEigenvalue b k : ℂ) * (τ : ℂ)) *
              u₀.coeff k)) τ := by
        have hexp := ((hasDerivAt_id' τ).ofReal_comp.const_mul
          (Complex.I * (dispersionEigenvalue b k : ℂ))).cexp.mul_const (u₀.coeff k)
        convert hexp using 1
        push_cast; ring
      simpa [sub_mul, one_mul] using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hd τ)
        ((continuous_const.mul
          ((Complex.continuous_exp.comp
            (continuous_const.mul Complex.continuous_ofReal)).mul
            continuous_const)).intervalIntegrable 0 t)
    rw [hu_coeff ht, hsplit, hftc0, scalar_duhamel_integral_eq _ ht.1 hfk_int]
    have hb_simp : (∫ τ in (0 : ℝ)..t,
        coeffCLM (s - r) k (inclusion hinc (stripOpG hg₁ hg₂ s (h τ)))) =
        ∫ σ in (0 : ℝ)..t, (stripOpG hg₁ hg₂ s (h σ)).coeff k := by
      refine intervalIntegral.integral_congr fun σ _ ↦ ?_
      simp
    rw [hb_simp]; ring
  refine ⟨hu_cont, hu0, hu_pde, fun v hv_cont hv0 hv_pde t ht ↦ ?_⟩
  let w : ℝ → TorusSobolev2 s := fun τ ↦ v τ - u τ
  have hw_cont : ContinuousOn w (Set.Icc 0 T) := hv_cont.sub hu_cont
  have hw0 : w 0 = 0 := by simp [w, hv0, hu0]
  suffices hzero : w t = 0 from sub_eq_zero.1 hzero
  ext k; rw [zero_coeff]
  have hw_coeff_cont : ContinuousOn (fun τ ↦ (w τ).coeff k) (Set.Icc 0 T) := by
    simpa only [Function.comp_def, coeffCLM_apply] using
      (coeffCLM s k).continuous.comp_continuousOn hw_cont
  let g : ℝ → ℂ := fun τ ↦ Complex.I * (dispersionEigenvalue b k : ℂ) * (w τ).coeff k
  have hg_cont : ContinuousOn g (Set.Icc 0 T) := continuousOn_const.mul hw_coeff_cont
  have hw_int_eq (τ : ℝ) (hτ : τ ∈ Set.Icc 0 T) :
      (w τ).coeff k = ∫ σ in (0 : ℝ)..τ, g σ := by
    have h1 := congrArg (coeffCLM (s - r) k) (hv_pde τ hτ)
    have h2 := congrArg (coeffCLM (s - r) k) (hu_pde τ hτ)
    have hdx_v : IntervalIntegrable (fun σ ↦ dxL b hb s (v σ)) volume 0 τ :=
      ((dxL b hb s).continuous.comp_continuousOn
        (hv_cont.mono (Set.Icc_subset_Icc_right hτ.2))).intervalIntegrable_of_Icc hτ.1
    have hdx_u : IntervalIntegrable (fun σ ↦ dxL b hb s (u σ)) volume 0 τ :=
      ((dxL b hb s).continuous.comp_continuousOn
        (hu_cont.mono (Set.Icc_subset_Icc_right hτ.2))).intervalIntegrable_of_Icc hτ.1
    have hdx_vk : IntervalIntegrable (fun σ ↦ (dxL b hb s (v σ)).coeff k) volume 0 τ := by
      have hc : ContinuousOn (fun σ ↦ (dxL b hb s (v σ)).coeff k) (Set.Icc 0 τ) := by
        simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, coeffCLM_apply] using
          ((coeffCLM (s - r) k).comp (dxL b hb s)).continuous.comp_continuousOn
            (hv_cont.mono (Set.Icc_subset_Icc_right hτ.2))
      exact hc.intervalIntegrable_of_Icc hτ.1
    have hdx_uk : IntervalIntegrable (fun σ ↦ (dxL b hb s (u σ)).coeff k) volume 0 τ := by
      have hc : ContinuousOn (fun σ ↦ (dxL b hb s (u σ)).coeff k) (Set.Icc 0 τ) := by
        simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, coeffCLM_apply] using
          ((coeffCLM (s - r) k).comp (dxL b hb s)).continuous.comp_continuousOn
            (hu_cont.mono (Set.Icc_subset_Icc_right hτ.2))
      exact hc.intervalIntegrable_of_Icc hτ.1
    rw [map_add, intervalIntegral.integral_add hdx_v (hB_int hτ), map_add,
      ← ContinuousLinearMap.intervalIntegral_comp_comm (coeffCLM (s - r) k) hdx_v] at h1
    rw [map_add, intervalIntegral.integral_add hdx_u (hB_int hτ), map_add,
      ← ContinuousLinearMap.intervalIntegral_comp_comm (coeffCLM (s - r) k) hdx_u] at h2
    have hsub := congrArg₂ (· - ·) h1 h2
    simp only [coeffCLM_apply, inclusion_coeff] at hsub
    have hcancel : ((v τ).coeff k - (u τ).coeff k) =
        (∫ σ in (0 : ℝ)..τ, (dxL b hb s (v σ)).coeff k) -
          ∫ σ in (0 : ℝ)..τ, (dxL b hb s (u σ)).coeff k := by
      calc (v τ).coeff k - (u τ).coeff k = _ := hsub
        _ = _ := by ring
    rw [show (w τ).coeff k = (v τ).coeff k - (u τ).coeff k from rfl, hcancel,
      ← intervalIntegral.integral_sub hdx_vk hdx_uk]
    exact intervalIntegral.integral_congr fun σ _ ↦ by
      simp only [dxL_coeff, g, w, sub_coeff]; ring
  let F : ℝ → ℂ := fun τ ↦
    Complex.exp (-Complex.I * (dispersionEigenvalue b k : ℂ) * (τ : ℂ)) * (w τ).coeff k
  have hF_cont : ContinuousOn F (Set.Icc 0 T) :=
    ((Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).continuousOn).mul hw_coeff_cont
  have hF_deriv_ioo (τ : ℝ) (hτ : τ ∈ Set.Ioo 0 T) : HasDerivAt F 0 τ := by
    have hnhds : Set.Icc 0 T ∈ 𝓝 τ := Icc_mem_nhds hτ.1 hτ.2
    have hg_int : IntervalIntegrable g volume 0 τ :=
      (hg_cont.mono (Set.Icc_subset_Icc_right hτ.2.le)).intervalIntegrable_of_Icc hτ.1.le
    have hg_meas : StronglyMeasurableAtFilter g (𝓝 τ) volume :=
      AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem
        (hg_cont.aestronglyMeasurable measurableSet_Icc) hnhds
    have hg_at : ContinuousAt g τ := (hg_cont τ ⟨hτ.1.le, hτ.2.le⟩).continuousAt hnhds
    have hint_deriv : HasDerivAt (fun θ ↦ ∫ σ in (0 : ℝ)..θ, g σ) (g τ) τ :=
      intervalIntegral.integral_hasDerivAt_right hg_int hg_meas hg_at
    have hw_deriv : HasDerivAt (fun θ ↦ (w θ).coeff k) (g τ) τ :=
      hint_deriv.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem hnhds fun θ hθ ↦ hw_int_eq θ hθ)
    have hexp := ((hasDerivAt_id' τ).ofReal_comp.const_mul
      (-Complex.I * (dispersionEigenvalue b k : ℂ))).cexp
    have hprod := hexp.mul hw_deriv
    convert hprod using 1
    simp only [g]; push_cast; ring
  have hF_ioo_const (x y : ℝ) (hx : x ∈ Set.Ioo 0 T) (hy : y ∈ Set.Ioo 0 T) : F x = F y :=
    IsOpen.is_const_of_deriv_eq_zero isOpen_Ioo isPreconnected_Ioo
      (fun τ hτ ↦ (hF_deriv_ioo τ hτ).differentiableAt.differentiableWithinAt)
      (fun τ hτ ↦ (hF_deriv_ioo τ hτ).deriv) hx hy
  have hmid : (T / 2 : ℝ) ∈ Set.Ioo 0 T := ⟨by linarith, by linarith⟩
  have hF_eq_mid : Set.EqOn F (fun _ ↦ F (T / 2)) (Set.Icc 0 T) :=
    Set.EqOn.of_subset_closure (fun τ hτ ↦ hF_ioo_const τ (T / 2) hτ hmid)
      hF_cont continuousOn_const Set.Ioo_subset_Icc_self (closure_Ioo hT.ne).symm.subset
  have hFt : F t = 0 := by
    rw [hF_eq_mid ht, ← hF_eq_mid ⟨le_rfl, hT.le⟩]
    simp [F, hw0]
  exact (mul_eq_zero.1 hFt).resolve_left (Complex.exp_ne_zero _)

end Papers.arxiv_2210_09130
