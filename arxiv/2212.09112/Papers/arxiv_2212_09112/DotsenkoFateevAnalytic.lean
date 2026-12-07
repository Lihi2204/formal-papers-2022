module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yury A. Neretin, "On the Dotsenko-Fateev
   complex twin of the Selberg integral and its extensions", arXiv:2212.09112 (arXiv:2212.09112v2),
   https://arxiv.org/abs/2212.09112, DOI: https://doi.org/10.1007/s11139-023-00804-3. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_09112.TrapezoidDefs

import PaperLib.Analysis.SpecialFunctions.SelbergIntegral.Cluster
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.SpecialFunctions.Gamma.Order

/-!
# Forrester–Warnaar Analyticity, Nonvanishing, and Sine-Reflection for Dotsenko–Fateev Integrals

Develops the full Forrester–Warnaar convergence, complex-analytic continuation apparatus,
$\Gamma^{\mathbb{C}}$ nonvanishing, $\theta = 0$ product evaluation, and classical Selberg
sine-reflection factorization for the Dotsenko–Fateev–Aomoto integral from Neretin
(`arXiv:2212.09112v2`):

1. **Forrester–Warnaar integrability and narrow-domain bridge**:
   `integrable_dotsenkoFateevIntegrand`, `integrable_dotsenkoFateevClassicalIntegrand`,
   `isDotsenkoFateevConv_ofComplex_iff`, and `isNeretinTrapezoidConv_self_of_dotsenkoFateev_pos`.
2. **Exact product evaluation at $\theta = 0$**:
   `dotsenkoFateevIntegral_theta_zero_eq_betaC` and `dotsenkoFateevIntegral_theta_zero`.
3. **Holomorphicity, $\Gamma^{\mathbb{C}}$ nonvanishing, and preconnected shift domains**:
   `dfShiftExp`, `analyticAt_dotsenkoFateevIntegral_dfShiftExp`,
   `differentiableAt_dotsenkoFateevIntegral_dfShiftExp`,
   `floor_mem_Ioo_of_dotsenkoFateevConv`, `floor_nsmul_mem_Ioo_neg_one_one_of_dotsenkoFateevConv`,
   `gammaC_mul_ne_zero_of_dotsenkoFateevConv`, `dotsenkoFateevRHS_ne_zero_of_dotsenkoFateevConv`,
   `analyticAt_gammaC_nsmul_dfShiftExp`, `analyticAt_dotsenkoFateevRHS_dfShiftExp`, and
   `exists_preconnected_open_dfShift_domain`.
4. **Classical Selberg RHS and Dotsenko–Fateev sine-reflection factorization**:
   `selbergClassicalRHS`, `gammaC_ofComplex_ne_zero_of_sin_ne_zero`,
   `dotsenkoFateevRHS_ofComplex_eq_sin_mul_selbergClassicalRHS_sq`,
   `dotsenkoFateevRHS_ofComplex_eq_sin_mul_selbergClassicalRHS_sq_of_two_le`, and
   `dotsenkoFateevRHS_ofComplex_eq_sin_mul_selbergClassicalRHS_sq_of_conv`.

## Main declarations

- `Papers.arxiv_2212_09112.integrable_dotsenkoFateevIntegrand`,
  `Papers.arxiv_2212_09112.integrable_dotsenkoFateevClassicalIntegrand`,
  `Papers.arxiv_2212_09112.isDotsenkoFateevConv_ofComplex_iff`,
  `Papers.arxiv_2212_09112.isNeretinTrapezoidConv_self_of_dotsenkoFateev_pos`.
- `Papers.arxiv_2212_09112.dotsenkoFateevIntegral_theta_zero_eq_betaC`,
  `Papers.arxiv_2212_09112.dotsenkoFateevIntegral_theta_zero`.
- `Papers.arxiv_2212_09112.dfShiftExp`,
  `Papers.arxiv_2212_09112.analyticAt_dotsenkoFateevIntegral_dfShiftExp`,
  `Papers.arxiv_2212_09112.differentiableAt_dotsenkoFateevIntegral_dfShiftExp`,
  `Papers.arxiv_2212_09112.floor_mem_Ioo_of_dotsenkoFateevConv`,
  `Papers.arxiv_2212_09112.floor_nsmul_mem_Ioo_neg_one_one_of_dotsenkoFateevConv`,
  `Papers.arxiv_2212_09112.gammaC_mul_ne_zero_of_dotsenkoFateevConv`,
  `Papers.arxiv_2212_09112.dotsenkoFateevRHS_ne_zero_of_dotsenkoFateevConv`,
  `Papers.arxiv_2212_09112.analyticAt_gammaC_nsmul_dfShiftExp`,
  `Papers.arxiv_2212_09112.analyticAt_dotsenkoFateevRHS_dfShiftExp`,
  `Papers.arxiv_2212_09112.exists_preconnected_open_dfShift_domain`.
- `Papers.arxiv_2212_09112.selbergClassicalRHS`,
  `Papers.arxiv_2212_09112.gammaC_ofComplex_ne_zero_of_sin_ne_zero`,
  `dotsenkoFateevRHS_ofComplex_eq_sin_mul_selbergClassicalRHS_sq`,
  `dotsenkoFateevRHS_ofComplex_eq_sin_mul_selbergClassicalRHS_sq_of_two_le`,
  `dotsenkoFateevRHS_ofComplex_eq_sin_mul_selbergClassicalRHS_sq_of_conv`.

## Source correspondence

- Yu. A. Neretin, *On the Dotsenko-Fateev complex twin of the Selberg integral and its
  extensions*, `arXiv:2212.09112v2`: `\label{eq:selberg}`,
  `\label{eq:ds-convergence-1}`–`\label{eq:ds-convergence-3}`, and Remark a).

## Formalization Notes

- In `arXiv:2212.09112v2`, Eq. writes `\sin\pi(\sigma + (j - 1)\gamma)` in the
  numerator, a typographic slip for `\sin\pi(\sigma + (j - 1)\theta)`.
-/

public section

namespace Papers.arxiv_2212_09112

open Complex Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal Real

/-! ### Private helpers -/

private lemma ae_fin_complex_nondegenerate_df (n : ℕ) :
    ∀ᵐ z : Fin n → ℂ, (∀ k, z k ≠ 0) ∧ (∀ k, z k ≠ 1) ∧ (∀ k l, k < l → z k ≠ z l) := by
  have h0 : ∀ᵐ z : Fin n → ℂ, ∀ k : Fin n, z k ≠ 0 := by
    rw [volume_pi]
    exact ae_all_iff.mpr fun k ↦ Measure.ae_eval_ne (fun _ : Fin n ↦ (volume : Measure ℂ)) k 0
  have h1 : ∀ᵐ z : Fin n → ℂ, ∀ k : Fin n, z k ≠ 1 := by
    rw [volume_pi]
    exact ae_all_iff.mpr fun k ↦ Measure.ae_eval_ne (fun _ : Fin n ↦ (volume : Measure ℂ)) k 1
  have hdiag : ∀ᵐ z : Fin n → ℂ, ∀ k l : Fin n, k < l → z k ≠ z l := by
    rw [ae_all_iff]; intro k; rw [ae_all_iff]; intro l
    by_cases hkl : k < l
    · refine Eventually.mono ?_ (fun _ hz _ ↦ hz)
      let L : (Fin n → ℂ) →ₗ[ℝ] ℂ :=
        (LinearMap.proj k : (Fin n → ℂ) →ₗ[ℂ] ℂ).restrictScalars ℝ -
          (LinearMap.proj l : (Fin n → ℂ) →ₗ[ℂ] ℂ).restrictScalars ℝ
      have hker : LinearMap.ker L ≠ ⊤ := fun htop ↦ by
        have hmem : Pi.single k (1 : ℂ) ∈ LinearMap.ker L := htop ▸ trivial
        rw [LinearMap.mem_ker] at hmem; simp [L, hkl.ne'] at hmem
      have hvol : volume (LinearMap.ker L : Set (Fin n → ℂ)) = 0 := by
        rw [volume_pi]; exact Measure.addHaar_submodule _ L.ker hker
      rw [ae_iff]; convert hvol using 2; ext z; simp [L, LinearMap.mem_ker, sub_eq_zero]
    · exact Eventually.of_forall fun _ h ↦ False.elim (hkl h)
  exact h0.and (h1.and hdiag)

private lemma analyticAt_finset_prod {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} {z₀ : ℂ}
    (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) z₀) :
    AnalyticAt ℂ (fun z ↦ ∏ i ∈ s, f i z) z₀ := by
  classical
  induction s using Finset.induction with
  | empty => simpa using analyticAt_const
  | @insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma aestronglyMeasurable_deriv_complex_param {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {F : ℂ → α → ℂ} (hmeas : ∀ w : ℂ, Measurable (F w))
    (hdiff : ∀ z : α, Differentiable ℂ (fun ζ ↦ F ζ z)) (w : ℂ) :
    AEStronglyMeasurable (fun z ↦ deriv (fun ζ ↦ F ζ z) w) μ := by
  let u : ℕ → ℂ := fun k ↦ ((k + 1 : ℕ) : ℂ)⁻¹
  have hu_ne : ∀ k : ℕ, u k ≠ 0 := fun k ↦
    inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))
  have hu_tendsto : Tendsto u atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall hu_ne⟩
    have hreal : Tendsto (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ)⁻¹ : ℝ)) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    have hcomp := (Complex.continuous_ofReal.tendsto 0).comp hreal
    simpa [u, Function.comp_def] using hcomp
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun (k : ℕ) (z : α) ↦ (u k)⁻¹ * (F (w + u k) z - F w z))
    (fun k ↦ (((hmeas (w + u k)).sub (hmeas w)).const_mul (u k)⁻¹).aestronglyMeasurable) ?_
  refine Eventually.of_forall fun z ↦ ?_
  simpa [smul_eq_mul, Function.comp_def] using
    ((hdiff z w).hasDerivAt.tendsto_slope_zero.comp hu_tendsto)

/-! ### 1. Full Forrester–Warnaar Integrability and Narrow-Domain Bridge -/

/-- Under `IsDotsenkoFateevConv n σ τ θ`, `dotsenkoFateevIntegrand n σ τ θ` is integrable on
`Fin n → ℂ` with respect to Lebesgue volume (`\label{eq:ds-convergence-1}`–
`\label{eq:ds-convergence-3}`). -/
theorem integrable_dotsenkoFateevIntegrand {n : ℕ} {σ τ θ : FieldExponent}
    (h : IsDotsenkoFateevConv n σ τ θ) :
    Integrable (dotsenkoFateevIntegrand n σ τ θ) volume := by
  obtain ⟨hn, hσ, hτ, hθ, hσθ, hτθ, hστθ₁, hστθ₂⟩ := h
  have hn_pos : 0 < n := by omega
  have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
  have hn2 : ((2 * (n - 1) : ℕ) : ℝ) = 2 * ((n : ℝ) - 1) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, hn1]
  rw [FieldExponent.floor_add, FieldExponent.floor_nsmul, hn1] at hσθ hτθ
  rw [FieldExponent.floor_add, FieldExponent.floor_add, FieldExponent.floor_nsmul, hn1] at hστθ₁
  rw [FieldExponent.floor_add, FieldExponent.floor_add, FieldExponent.floor_nsmul, hn2] at hστθ₂
  have hdom : Integrable (Complex.dotsenkoFateevAbsKernel σ.floor τ.floor θ.floor n) volume :=
    Complex.integrable_dotsenkoFateevAbsKernel hn_pos hσ hτ
      (by simpa [neg_div] using hθ) hσθ hτθ hστθ₂ hστθ₁
  refine hdom.mono' (measurable_dotsenkoFateevIntegrand n σ τ θ).aestronglyMeasurable ?_
  filter_upwards [ae_fin_complex_nondegenerate_df n] with z ⟨hz0, hz1, hzz⟩
  rw [norm_dotsenkoFateevIntegrand σ τ θ hz0 hz1 hzz, Complex.dotsenkoFateevAbsKernel_def]

/-- Characterization of `IsDotsenkoFateevConv` on diagonal complex exponents
`FieldExponent.ofComplex` in terms of real parts. -/
theorem isDotsenkoFateevConv_ofComplex_iff (n : ℕ) (σ τ θ : ℂ) :
    IsDotsenkoFateevConv n (FieldExponent.ofComplex σ) (FieldExponent.ofComplex τ)
        (FieldExponent.ofComplex θ) ↔
      1 ≤ n ∧ 0 < σ.re ∧ 0 < τ.re ∧ -(1 / (n : ℝ)) < θ.re ∧
        0 < σ.re + (n - 1 : ℝ) * θ.re ∧ 0 < τ.re + (n - 1 : ℝ) * θ.re ∧
        σ.re + τ.re + (n - 1 : ℝ) * θ.re < 1 ∧
        σ.re + τ.re + 2 * (n - 1 : ℝ) * θ.re < 1 := by
  by_cases hn : 1 ≤ n
  · have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
    have hn2 : ((2 * (n - 1) : ℕ) : ℝ) = 2 * ((n : ℝ) - 1) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, hn1]
    rw [isDotsenkoFateevConv_iff]
    simp [hn, hn1, hn2]
  · rw [isDotsenkoFateevConv_iff]
    simp [hn]

/-- Under the Forrester–Warnaar real-part inequalities (`\label{eq:ds-convergence-1}`–
`\label{eq:ds-convergence-3}`), `dotsenkoFateevClassicalIntegrand n σ τ θ` is integrable on
`Fin n → ℂ` with respect to Lebesgue volume. -/
theorem integrable_dotsenkoFateevClassicalIntegrand {n : ℕ} {σ τ θ : ℂ} (hn : 1 ≤ n)
    (hσ : 0 < σ.re) (hτ : 0 < τ.re) (hθ : -(1 / (n : ℝ)) < θ.re)
    (hσθ : 0 < σ.re + (n - 1 : ℝ) * θ.re) (hτθ : 0 < τ.re + (n - 1 : ℝ) * θ.re)
    (hστθ₁ : σ.re + τ.re + (n - 1 : ℝ) * θ.re < 1)
    (hστθ₂ : σ.re + τ.re + 2 * (n - 1 : ℝ) * θ.re < 1) :
    Integrable (dotsenkoFateevClassicalIntegrand n σ τ θ) volume := by
  have hconv : IsDotsenkoFateevConv n (FieldExponent.ofComplex σ)
      (FieldExponent.ofComplex τ) (FieldExponent.ofComplex θ) :=
    (isDotsenkoFateevConv_ofComplex_iff n σ τ θ).mpr
      ⟨hn, hσ, hτ, hθ, hσθ, hτθ, hστθ₁, hστθ₂⟩
  exact (integrable_dotsenkoFateevIntegrand hconv).congr
    (dotsenkoFateevClassicalIntegrand_eq_ofComplex_ae n σ τ θ).symm

/-- Narrow-domain bridge (`m = n ≥ 2`): when `IsDotsenkoFateevConv n σ τ θ` holds together with
`0 < θ.floor`, the trapezoid sufficient convergence predicate `IsNeretinTrapezoidConv n n`
holds. -/
theorem isNeretinTrapezoidConv_self_of_dotsenkoFateev_pos {n : ℕ} {σ τ θ : FieldExponent}
    (hn : 2 ≤ n) (h : IsDotsenkoFateevConv n σ τ θ) (hθ : 0 < θ.floor) :
    IsNeretinTrapezoidConv n n (fun _ ↦ σ) (fun _ ↦ τ) θ
      (fun j ↦ False.elim (by have := j.isLt; omega)) := by
  obtain ⟨_, hσ, hτ, _, _, _, _, hστθ₂⟩ := h
  refine ⟨⟨by omega, le_rfl, fun _ ↦ hσ, fun _ ↦ hτ,
      fun j _ ↦ False.elim (by have := j.isLt; omega),
      fun j ↦ False.elim (by have := j.isLt; omega)⟩, hθ, ?_, fun _ ↦ hστθ₂⟩
  rw [FieldExponent.floor_add, FieldExponent.floor_add, FieldExponent.floor_nsmul] at hστθ₂
  rw [FieldExponent.floor_nsmul]
  have hn_le : (n : ℝ) ≤ ((2 * (n - 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * (n - 1))
  nlinarith

/-! ### 2. Exact Product Evaluation at `θ = 0` -/

/-- At `θ = 0`, `dotsenkoFateevIntegral n σ τ 0` factors into the `n`-th power of the complex
beta integral `(π : ℂ) * betaC σ τ`. -/
theorem dotsenkoFateevIntegral_theta_zero_eq_betaC (n : ℕ) (σ τ : FieldExponent) :
    dotsenkoFateevIntegral n σ τ 0 = ((π : ℂ) * betaC σ τ) ^ n := by
  rw [dotsenkoFateevIntegral_def]
  have hae : dotsenkoFateevIntegrand n σ τ 0 =ᵐ[volume]
      fun z : Fin n → ℂ ↦ ∏ j : Fin n, betaCIntegrand σ τ (z j) := by
    filter_upwards [ae_fin_complex_nondegenerate_df n] with z ⟨_, _, hzz⟩
    rw [dotsenkoFateevIntegrand_def, smul_zero]
    have hprod : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, fieldPow (z i - z j) 0) = 1 :=
      Finset.prod_eq_one fun i _ ↦ Finset.prod_eq_one fun j hj ↦
        fieldPow_zero_right (sub_ne_zero.mpr (hzz i j (Finset.mem_Ioi.mp hj)))
    rw [hprod, mul_one]
    exact Finset.prod_congr rfl fun j _ ↦ (betaCIntegrand_def σ τ (z j)).symm
  rw [integral_congr_ae hae, MeasureTheory.integral_fintype_prod_volume_eq_pow, Fintype.card_fin]
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  congr 1
  rw [betaC_def]; field_simp [hpi]

/-- At `θ = 0`, when `0 < σ.floor`, `0 < τ.floor`, and `(σ + τ).floor < 1`,
`dotsenkoFateevIntegral n σ τ 0` equals
`((π : ℂ) * (gammaC σ * gammaC τ / gammaC (σ + τ))) ^ n`. -/
theorem dotsenkoFateevIntegral_theta_zero (n : ℕ) {σ τ : FieldExponent}
    (hσ : 0 < σ.floor) (hτ : 0 < τ.floor) (hστ : (σ + τ).floor < 1) :
    dotsenkoFateevIntegral n σ τ 0 =
      ((π : ℂ) * (gammaC σ * gammaC τ / gammaC (σ + τ))) ^ n := by
  rw [dotsenkoFateevIntegral_theta_zero_eq_betaC, betaC_eq_gammaC_mul_gammaC_div hσ hτ hστ]

/-! ### 3. Holomorphicity, Nonvanishing, and Preconnected Shift Domains -/

/-- One-parameter complex affine shift `α + FieldExponent.ofComplex ((d : ℂ) * s)` inside a fixed
spin fiber of `FieldExponent`. -/
noncomputable def dfShiftExp (α : FieldExponent) (d : ℝ) (s : ℂ) : FieldExponent :=
  α + FieldExponent.ofComplex ((d : ℂ) * s)

/-- Unfolding identity for `dfShiftExp`. -/
theorem dfShiftExp_def (α : FieldExponent) (d : ℝ) (s : ℂ) :
    dfShiftExp α d s = α + FieldExponent.ofComplex ((d : ℂ) * s) := by rfl

@[simp]
theorem floor_dfShiftExp (α : FieldExponent) (d : ℝ) (s : ℂ) :
    (dfShiftExp α d s).floor = α.floor + d * s.re := by
  simp [dfShiftExp]

@[simp]
theorem dfShiftExp_diff (α : FieldExponent) (d : ℝ) (s : ℂ) :
    (dfShiftExp α d s).diff = α.diff := by
  simp [dfShiftExp]

@[simp]
theorem dfShiftExp_fst (α : FieldExponent) (d : ℝ) (s : ℂ) :
    (dfShiftExp α d s).fst = α.fst + (d : ℂ) * s := by
  simp [dfShiftExp]

@[simp]
theorem dfShiftExp_snd (α : FieldExponent) (d : ℝ) (s : ℂ) :
    (dfShiftExp α d s).snd = α.snd + (d : ℂ) * s := by
  simp [dfShiftExp]

@[simp]
theorem dfShiftExp_zero (α : FieldExponent) (d : ℝ) :
    dfShiftExp α d 0 = α := by
  simp [dfShiftExp]

/-- Additivity of `dfShiftExp` in the base exponent and slope. -/
theorem dfShiftExp_add (α β : FieldExponent) (d₁ d₂ : ℝ) (s : ℂ) :
    dfShiftExp α d₁ s + dfShiftExp β d₂ s = dfShiftExp (α + β) (d₁ + d₂) s := by
  ext
  · simp only [FieldExponent.add_fst, dfShiftExp_fst, ofReal_add]; ring
  · simp

/-- Compatibility of `dfShiftExp` with `ℕ`-scalar multiplication. -/
theorem nsmul_dfShiftExp (k : ℕ) (α : FieldExponent) (d : ℝ) (s : ℂ) :
    k • dfShiftExp α d s = dfShiftExp (k • α) ((k : ℝ) * d) s := by
  ext
  · simp only [FieldExponent.nsmul_fst, dfShiftExp_fst, ofReal_mul, ofReal_natCast]; ring
  · simp

/-- Compatibility of `dfShiftExp` with `FieldExponent.conj`. -/
theorem conj_dfShiftExp (α : FieldExponent) (d : ℝ) (s : ℂ) :
    (dfShiftExp α d s).conj = dfShiftExp α.conj d s := by
  ext <;> simp

private lemma analyticAt_fieldPow_dfShiftExp_sub (z : ℂ) (α β : FieldExponent) (d : ℝ) (s₀ : ℂ) :
    AnalyticAt ℂ (fun s ↦ fieldPow z (dfShiftExp α d s - β)) s₀ := by
  have heq : (fun s : ℂ ↦ fieldPow z (dfShiftExp α d s - β)) =
      fun s : ℂ ↦ fieldPow z (FieldExponent.ofComplex ((d : ℂ) * s) + (α - β)) := by
    ext s; congr 1; ext
    · simp only [FieldExponent.sub_fst, dfShiftExp_fst, FieldExponent.add_fst,
        FieldExponent.ofComplex_fst]; ring
    · simp
  rw [heq]
  exact (analyticAt_fieldPow_ofComplex_add z (α - β) ((d : ℂ) * s₀)).comp
    (analyticAt_const.mul analyticAt_id)

private lemma analyticAt_dotsenkoFateevIntegrand_dfShiftExp (n : ℕ)
    (σ₀ τ₀ θ₀ : FieldExponent) (dσ dτ dθ : ℝ) (z : Fin n → ℂ) (s₀ : ℂ) :
    AnalyticAt ℂ (fun s ↦ dotsenkoFateevIntegrand n (dfShiftExp σ₀ dσ s)
      (dfShiftExp τ₀ dτ s) (dfShiftExp θ₀ dθ s) z) s₀ := by
  simp_rw [dotsenkoFateevIntegrand_def, nsmul_dfShiftExp]
  refine (analyticAt_finset_prod Finset.univ fun j _ ↦
    (analyticAt_fieldPow_dfShiftExp_sub (z j) σ₀ FieldExponent.unit dσ s₀).mul
      (analyticAt_fieldPow_dfShiftExp_sub (1 - z j) τ₀ FieldExponent.unit dτ s₀)).mul ?_
  refine analyticAt_finset_prod Finset.univ fun i _ ↦
    analyticAt_finset_prod (Finset.Ioi i) fun j _ ↦ ?_
  simpa using analyticAt_fieldPow_dfShiftExp_sub (z i - z j) ((2 : ℕ) • θ₀) 0
    (((2 : ℕ) : ℝ) * dθ) s₀

/-- Complex analyticity of `s ↦ dotsenkoFateevIntegral n (dfShiftExp σ₀ dσ s)
(dfShiftExp τ₀ dτ s) (dfShiftExp θ₀ dθ s)` at any parameter `s₀` inside the Forrester–Warnaar
domain `IsDotsenkoFateevConv`. -/
theorem analyticAt_dotsenkoFateevIntegral_dfShiftExp {n : ℕ}
    {σ₀ τ₀ θ₀ : FieldExponent} {dσ dτ dθ : ℝ} {s₀ : ℂ}
    (h : IsDotsenkoFateevConv n (dfShiftExp σ₀ dσ s₀)
      (dfShiftExp τ₀ dτ s₀) (dfShiftExp θ₀ dθ s₀)) :
    AnalyticAt ℂ (fun s ↦ dotsenkoFateevIntegral n (dfShiftExp σ₀ dσ s)
      (dfShiftExp τ₀ dτ s) (dfShiftExp θ₀ dθ s)) s₀ := by
  let F : ℂ → (Fin n → ℂ) → ℂ := fun s z ↦
    dotsenkoFateevIntegrand n (dfShiftExp σ₀ dσ s) (dfShiftExp τ₀ dτ s) (dfShiftExp θ₀ dθ s) z
  obtain ⟨hn, hσ, hτ, hθ, hσθ, hτθ, hστθ₁, hστθ₂⟩ := h
  have hn_pos : 0 < n := by omega
  have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
  have hn2 : ((2 * (n - 1) : ℕ) : ℝ) = 2 * ((n : ℝ) - 1) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, hn1]
  let σc : ℝ := (dfShiftExp σ₀ dσ s₀).floor
  let τc : ℝ := (dfShiftExp τ₀ dτ s₀).floor
  let θc : ℝ := (dfShiftExp θ₀ dθ s₀).floor
  rw [FieldExponent.floor_add, FieldExponent.floor_nsmul, hn1] at hσθ hτθ
  rw [FieldExponent.floor_add, FieldExponent.floor_add, FieldExponent.floor_nsmul, hn1] at hστθ₁
  rw [FieldExponent.floor_add, FieldExponent.floor_add, FieldExponent.floor_nsmul, hn2] at hστθ₂
  have hθ' : 0 < θc + (1 : ℝ) / n := by linarith
  let η : ℝ := min (min σc τc) (min (θc + (1 : ℝ) / n)
    (min (σc + ((n : ℝ) - 1) * θc) (min (τc + ((n : ℝ) - 1) * θc)
      (min (1 - (σc + τc + ((n : ℝ) - 1) * θc)) (1 - (σc + τc + 2 * ((n : ℝ) - 1) * θc))))))
  have hη_pos : 0 < η := by
    refine lt_min (lt_min hσ hτ) (lt_min hθ' (lt_min hσθ (lt_min hτθ (lt_min ?_ ?_)))) <;> linarith
  let δ : ℝ := η / (2 * (n : ℝ) + 2)
  have hδ_pos : 0 < δ := div_pos hη_pos (by positivity)
  have hδ_mul : (2 * (n : ℝ) + 1) * δ < η := by
    dsimp [δ]
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    linarith
  have hη1 : η ≤ σc := (min_le_left _ _).trans (min_le_left _ _)
  have hη2 : η ≤ τc := (min_le_left _ _).trans (min_le_right _ _)
  have hη3 : η ≤ θc + (1 : ℝ) / n := (min_le_right _ _).trans (min_le_left _ _)
  have hη4 : η ≤ σc + ((n : ℝ) - 1) * θc :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hη5 : η ≤ τc + ((n : ℝ) - 1) * θc :=
    (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hη6 : η ≤ 1 - (σc + τc + ((n : ℝ) - 1) * θc) :=
    ((((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans
      (min_le_right _ _)).trans (min_le_left _ _)
  have hη7 : η ≤ 1 - (σc + τc + 2 * ((n : ℝ) - 1) * θc) :=
    ((((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans
      (min_le_right _ _)).trans (min_le_right _ _)
  have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  obtain ⟨g, hg_int, hg_dom⟩ := Complex.exists_integrable_dom_dotsenkoFateev hn_pos
    (σ₀ := σc - δ) (σ₁ := σc + δ) (τ₀ := τc - δ) (τ₁ := τc + δ) (θ₀ := θc - δ) (θ₁ := θc + δ)
    (by linarith)
    (by nlinarith) (by nlinarith) (by rw [neg_div]; nlinarith)
    (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith)
  let M : ℝ := |dσ| + |dτ| + |dθ| + 1
  have hM_pos : 0 < M := by positivity
  let r : ℝ := δ / (2 * M)
  have hr_pos : 0 < r := div_pos hδ_pos (by positivity)
  have hbox : ∀ ζ ∈ Metric.closedBall s₀ (2 * r),
      (dfShiftExp σ₀ dσ ζ).floor ∈ Icc (σc - δ) (σc + δ) ∧
      (dfShiftExp τ₀ dτ ζ).floor ∈ Icc (τc - δ) (τc + δ) ∧
      (dfShiftExp θ₀ dθ ζ).floor ∈ Icc (θc - δ) (θc + δ) := by
    intro ζ hζ
    have hre : |ζ.re - s₀.re| ≤ δ / M := by
      have hdist : ‖ζ - s₀‖ ≤ 2 * r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hζ
      have h1 : |ζ.re - s₀.re| ≤ ‖ζ - s₀‖ := by
        simpa [sub_re] using Complex.abs_re_le_norm (ζ - s₀)
      have h2r : 2 * r = δ / M := by dsimp [r]; field_simp [hM_pos.ne']
      linarith
    have hM_cancel : M * (δ / M) = δ := mul_div_cancel₀ δ hM_pos.ne'
    have hbd : ∀ (α : FieldExponent) (d : ℝ), |d| ≤ M →
        (dfShiftExp α d ζ).floor ∈ Icc ((dfShiftExp α d s₀).floor - δ)
          ((dfShiftExp α d s₀).floor + δ) := fun α d hd ↦ by
      have hdiff : |(dfShiftExp α d ζ).floor - (dfShiftExp α d s₀).floor| ≤ δ := by
        rw [floor_dfShiftExp, floor_dfShiftExp,
          show α.floor + d * ζ.re - (α.floor + d * s₀.re) = d * (ζ.re - s₀.re) by ring, abs_mul]
        calc |d| * |ζ.re - s₀.re| ≤ M * (δ / M) :=
              mul_le_mul hd hre (abs_nonneg _) hM_pos.le
          _ = δ := hM_cancel
      exact ⟨by linarith [(abs_le.mp hdiff).1], by linarith [(abs_le.mp hdiff).2]⟩
    exact ⟨hbd σ₀ dσ (by dsimp [M]; linarith [abs_nonneg dτ, abs_nonneg dθ]),
      hbd τ₀ dτ (by dsimp [M]; linarith [abs_nonneg dσ, abs_nonneg dθ]),
      hbd θ₀ dθ (by dsimp [M]; linarith [abs_nonneg dσ, abs_nonneg dτ])⟩
  have hF_diff : ∀ z : Fin n → ℂ, Differentiable ℂ (fun ζ ↦ F ζ z) := fun z ζ ↦
    (analyticAt_dotsenkoFateevIntegrand_dfShiftExp n σ₀ τ₀ θ₀ dσ dτ dθ z ζ).differentiableAt
  have hF_meas : ∀ ζ : ℂ, Measurable (F ζ) := fun ζ ↦
    measurable_dotsenkoFateevIntegrand n _ _ _
  have hdiffOn : DifferentiableOn ℂ (fun s ↦ ∫ z, F s z) (Metric.ball s₀ r) := by
    intro w hw
    let ρ : ℝ := r / 2
    have hρ : 0 < ρ := half_pos hr_pos
    have hsub : ∀ x ∈ Metric.ball w ρ, ∀ ζ ∈ Metric.sphere x ρ,
        ζ ∈ Metric.closedBall s₀ (2 * r) := by
      intro x hx ζ hζ
      rw [Metric.mem_closedBall]
      have hx' : dist x w < ρ := Metric.mem_ball.mp hx
      have hζ' : dist ζ x = ρ := Metric.mem_sphere.mp hζ
      have hw' : dist w s₀ < r := Metric.mem_ball.mp hw
      calc dist ζ s₀ ≤ dist ζ x + dist x w + dist w s₀ := dist_triangle4 ζ x w s₀
        _ ≤ 2 * r := by dsimp [ρ] at *; linarith
    have hw_int : Integrable (F w) volume := by
      have hw_cb : w ∈ Metric.closedBall s₀ (2 * r) := by
        rw [Metric.mem_closedBall]
        linarith [Metric.mem_ball.mp hw, hr_pos]
      obtain ⟨hb1, hb2, hb3⟩ := hbox w hw_cb
      refine hg_int.mono' (hF_meas w).aestronglyMeasurable ?_
      filter_upwards [ae_fin_complex_nondegenerate_df n] with z ⟨hz0, hz1, hzz⟩
      rw [norm_dotsenkoFateevIntegrand _ _ _ hz0 hz1 hzz, ← Complex.dotsenkoFateevAbsKernel_def]
      exact hg_dom hb1 hb2 hb3 z
    have hderiv_at := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (s := Metric.ball w ρ) (x₀ := w) (F := F)
      (F' := fun x z ↦ deriv (fun ζ ↦ F ζ z) x) (bound := fun z ↦ g z / ρ)
      (Metric.ball_mem_nhds w hρ)
      (Eventually.of_forall fun x ↦ (hF_meas x).aestronglyMeasurable)
      hw_int
      (aestronglyMeasurable_deriv_complex_param hF_meas hF_diff w)
      ?_ (hg_int.div_const ρ)
      (Eventually.of_forall fun z x _ ↦ (hF_diff z x).hasDerivAt)).2
    · exact hderiv_at.differentiableAt.differentiableWithinAt
    · filter_upwards [ae_fin_complex_nondegenerate_df n] with z ⟨hz0, hz1, hzz⟩ x hx
      refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ
        (hF_diff z).diffContOnCl fun ζ hζ ↦ ?_
      obtain ⟨hb1, hb2, hb3⟩ := hbox ζ (hsub x hx ζ hζ)
      rw [norm_dotsenkoFateevIntegrand _ _ _ hz0 hz1 hzz, ← Complex.dotsenkoFateevAbsKernel_def]
      exact hg_dom hb1 hb2 hb3 z
  exact (hdiffOn.analyticOnNhd Metric.isOpen_ball) s₀ (Metric.mem_ball_self hr_pos)

/-- Complex differentiability of `s ↦ dotsenkoFateevIntegral n (dfShiftExp σ₀ dσ s)
(dfShiftExp τ₀ dτ s) (dfShiftExp θ₀ dθ s)` at any parameter `s₀` satisfying
`IsDotsenkoFateevConv`. -/
theorem differentiableAt_dotsenkoFateevIntegral_dfShiftExp {n : ℕ}
    {σ₀ τ₀ θ₀ : FieldExponent} {dσ dτ dθ : ℝ} {s₀ : ℂ}
    (h : IsDotsenkoFateevConv n (dfShiftExp σ₀ dσ s₀)
      (dfShiftExp τ₀ dτ s₀) (dfShiftExp θ₀ dθ s₀)) :
    DifferentiableAt ℂ (fun s ↦ dotsenkoFateevIntegral n (dfShiftExp σ₀ dσ s)
      (dfShiftExp τ₀ dτ s) (dfShiftExp θ₀ dθ s)) s₀ :=
  (analyticAt_dotsenkoFateevIntegral_dfShiftExp h).differentiableAt

/-- For `2 ≤ n` and `IsDotsenkoFateevConv n σ τ θ`, the `FieldExponent.floor` weights of
`σ + j.1 • θ`, `τ + j.1 • θ`, and `σ + τ + (n + j.1 - 1) • θ` all lie in `(0, 1)`. -/
theorem floor_mem_Ioo_of_dotsenkoFateevConv {n : ℕ} {σ τ θ : FieldExponent}
    (hn : 2 ≤ n) (h : IsDotsenkoFateevConv n σ τ θ) (j : Fin n) :
    (0 < (σ + j.1 • θ).floor ∧ (σ + j.1 • θ).floor < 1) ∧
      (0 < (τ + j.1 • θ).floor ∧ (τ + j.1 • θ).floor < 1) ∧
      (0 < (σ + τ + (n + j.1 - 1) • θ).floor ∧ (σ + τ + (n + j.1 - 1) • θ).floor < 1) := by
  obtain ⟨_, hσ, hτ, _, hσθ, hτθ, hστθ₁, hστθ₂⟩ := h
  rw [FieldExponent.floor_add, FieldExponent.floor_nsmul] at hσθ hτθ
  rw [FieldExponent.floor_add, FieldExponent.floor_add, FieldExponent.floor_nsmul] at hστθ₁ hστθ₂
  have hj_le : (j.1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by have := j.isLt; omega)
  have hj_nn : (0 : ℝ) ≤ j.1 := Nat.cast_nonneg j.1
  have hmid_lo : ((n - 1 : ℕ) : ℝ) ≤ ((n + j.1 - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega)
  have hmid_hi : ((n + j.1 - 1 : ℕ) : ℝ) ≤ ((2 * (n - 1) : ℕ) : ℝ) := by
    exact_mod_cast (by have := j.isLt; omega)
  have h2mul : ((2 * (n - 1) : ℕ) : ℝ) = 2 * ((n - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_ofNat]
  rw [h2mul] at hστθ₂ hmid_hi
  simp only [FieldExponent.floor_add, FieldExponent.floor_nsmul]
  rcases le_or_gt 0 θ.floor with hθ_nn | hθ_neg
  · refine ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩,
      ⟨by nlinarith, by nlinarith⟩⟩
  · refine ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩,
      ⟨by nlinarith, by nlinarith⟩⟩

/-- For `2 ≤ n`, `IsDotsenkoFateevConv n σ τ θ`, and `k ≤ n`, `(k • θ).floor ∈ (-1, 1)`. -/
theorem floor_nsmul_mem_Ioo_neg_one_one_of_dotsenkoFateevConv {n k : ℕ} {σ τ θ : FieldExponent}
    (hn : 2 ≤ n) (h : IsDotsenkoFateevConv n σ τ θ) (hkn : k ≤ n) :
    -1 < (k • θ).floor ∧ (k • θ).floor < 1 := by
  obtain ⟨_, hσ, hτ, hθ_lo, _, _, _, hστθ₂⟩ := h
  rw [FieldExponent.floor_add, FieldExponent.floor_add, FieldExponent.floor_nsmul] at hστθ₂
  rw [FieldExponent.floor_nsmul]
  have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hk_le : (k : ℝ) ≤ n := by exact_mod_cast hkn
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn_le2 : (n : ℝ) ≤ ((2 * (n - 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * (n - 1))
  have hn_mul : -1 < (n : ℝ) * θ.floor := by
    have h1 : (n : ℝ) * (-(1 / (n : ℝ))) = -1 := by field_simp [hn_pos.ne']
    nlinarith
  rcases le_or_gt 0 θ.floor with hθ_nn | hθ_neg
  · exact ⟨by nlinarith, by nlinarith⟩
  · exact ⟨by nlinarith, by nlinarith⟩

private lemma nsmul_fst_ne_neg_nat_of_diff_nonneg {n k : ℕ} {θ : FieldExponent}
    (hn : 2 ≤ n) (hθ_lo : -(1 / (n : ℝ)) < θ.floor) (hθ_ne : θ ≠ 0)
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (hd : 0 ≤ θ.diff) (m : ℕ) :
    (k • θ).fst ≠ -(m : ℂ) := by
  intro hm
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hθ_half : -(1 / 2 : ℝ) < θ.floor := by
    have hdiv : 1 / (n : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hn2
    linarith
  rcases eq_or_lt_of_le hd with hd0 | hd_pos
  · rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · simp only [FieldExponent.nsmul_fst, Nat.cast_zero, neg_zero, mul_eq_zero] at hm
      have hfst0 : θ.fst = 0 := hm.resolve_left (Nat.cast_ne_zero.mpr (by omega))
      exact hθ_ne (FieldExponent.ext hfst0 hd0.symm)
    · have hk_le : (k : ℝ) ≤ n := by exact_mod_cast hkn
      have hn_mul : -1 < (n : ℝ) * θ.floor := by
        have h1 : (n : ℝ) * (-(1 / (n : ℝ))) = -1 := by field_simp [hn_pos.ne']
        nlinarith
      have hk_gt : -1 < (k : ℝ) * θ.floor := by
        rcases le_or_gt 0 θ.floor with hnn | hneg
        · have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; nlinarith
        · nlinarith
      have hfl : (k : ℝ) * θ.floor = -(m : ℝ) := by
        have hre := congrArg Complex.re hm
        simp only [FieldExponent.nsmul_fst, mul_re, natCast_re, natCast_im, zero_mul, sub_zero,
          neg_re] at hre
        have hθfl : θ.floor = θ.fst.re := by
          rw [FieldExponent.floor_eq_fst_sub, ← hd0]; simp
        rw [← hθfl] at hre
        exact hre
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm_pos
      linarith
  · have hd1 : (1 : ℝ) ≤ θ.diff := by exact_mod_cast (show (1 : ℤ) ≤ θ.diff by omega)
    have hfst_pos : 0 < θ.fst.re := by
      have hfl := FieldExponent.floor_eq_fst_sub θ
      linarith
    have hk_pos : (0 : ℝ) < k := by positivity
    have hre := congrArg Complex.re hm
    simp only [FieldExponent.nsmul_fst, mul_re, natCast_re, natCast_im, zero_mul, sub_zero,
      neg_re] at hre
    have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith

private lemma gammaC_mul_ne_zero_of_diff_nonneg {n k : ℕ} {θ : FieldExponent}
    (hn : 2 ≤ n) (hθ_lo : -(1 / (n : ℝ)) < θ.floor) (hfl_hi : (k • θ).floor < 1)
    (hθ : θ ≠ 0) (hk1 : 1 ≤ k) (hkn : k ≤ n) (hd : 0 ≤ θ.diff) :
    gammaC (k • θ) ≠ 0 := by
  have hkd : 0 ≤ (k • θ).diff := by
    rw [FieldExponent.nsmul_diff]; exact mul_nonneg (Int.natCast_nonneg k) hd
  rw [gammaC_eq_fst_div_of_diff_nonneg hkd]
  have hfst : Gamma (k • θ).fst ≠ 0 :=
    Gamma_ne_zero (nsmul_fst_ne_neg_nat_of_diff_nonneg hn hθ_lo hθ hk1 hkn hd)
  have hsnd_re : 0 < (1 - (k • θ).snd).re := by
    have hkd_r : (0 : ℝ) ≤ (k • θ).diff := by exact_mod_cast hkd
    have hsnd : (k • θ).snd.re = (k • θ).floor - ((k • θ).diff : ℝ) / 2 := by
      rw [FieldExponent.floor_def, FieldExponent.snd_def, sub_re, intCast_re]; ring
    simp only [sub_re, one_re]; linarith
  exact mul_ne_zero (zpow_ne_zero _ I_ne_zero)
    (div_ne_zero hfst (Gamma_ne_zero_of_re_pos hsnd_re))

/-- Nonvanishing of `gammaC (k • θ)` for `2 ≤ n`, `1 ≤ k ≤ n`, `IsDotsenkoFateevConv n σ τ θ`,
and `θ ≠ 0`. -/
theorem gammaC_mul_ne_zero_of_dotsenkoFateevConv {n k : ℕ} {σ τ θ : FieldExponent}
    (hn : 2 ≤ n) (h : IsDotsenkoFateevConv n σ τ θ) (hθ : θ ≠ 0) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    gammaC (k • θ) ≠ 0 := by
  have hfl := floor_nsmul_mem_Ioo_neg_one_one_of_dotsenkoFateevConv hn h hkn
  by_cases hd : 0 ≤ θ.diff
  · exact gammaC_mul_ne_zero_of_diff_nonneg hn h.2.2.2.1 hfl.2 hθ hk1 hkn hd
  · have hdc : 0 ≤ θ.conj.diff := by rw [FieldExponent.conj_diff]; omega
    have hθc : θ.conj ≠ 0 := fun hc ↦ hθ (by rw [← FieldExponent.conj_conj θ, hc]; simp)
    have hconj_nsmul : (k • θ).conj = k • θ.conj := by ext <;> simp
    rw [← gammaC_conj (k • θ), hconj_nsmul]
    exact gammaC_mul_ne_zero_of_diff_nonneg hn
      (by simpa only [FieldExponent.floor_conj] using h.2.2.2.1)
      (by simpa only [← hconj_nsmul, FieldExponent.floor_conj] using hfl.2)
      hθc hk1 hkn hdc

/-- Nonvanishing of `dotsenkoFateevRHS n σ τ θ` for `2 ≤ n`, `IsDotsenkoFateevConv n σ τ θ`, and
`θ ≠ 0`. -/
theorem dotsenkoFateevRHS_ne_zero_of_dotsenkoFateevConv {n : ℕ} {σ τ θ : FieldExponent}
    (hn : 2 ≤ n) (h : IsDotsenkoFateevConv n σ τ θ) (hθ : θ ≠ 0) :
    dotsenkoFateevRHS n σ τ θ ≠ 0 := by
  rw [dotsenkoFateevRHS_def]
  refine mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
    (pow_ne_zero n (ofReal_ne_zero.mpr Real.pi_ne_zero))) ?_
  rw [Finset.prod_ne_zero_iff]
  intro j _
  obtain ⟨h1, h2, h3⟩ := floor_mem_Ioo_of_dotsenkoFateevConv hn h j
  have hθ1 : gammaC θ ≠ 0 := by
    simpa using gammaC_mul_ne_zero_of_dotsenkoFateevConv hn h hθ le_rfl (by omega)
  refine div_ne_zero (mul_ne_zero (mul_ne_zero
      (gammaC_ne_zero_of_floor_mem_Ioo h1.1 h1.2)
      (gammaC_ne_zero_of_floor_mem_Ioo h2.1 h2.2))
      (gammaC_mul_ne_zero_of_dotsenkoFateevConv hn h hθ (by omega) (by have := j.isLt; omega)))
    (mul_ne_zero (gammaC_ne_zero_of_floor_mem_Ioo h3.1 h3.2) hθ1)

private lemma analyticAt_gammaC_dfShiftExp_of_floor_pos (α : FieldExponent) (d : ℝ) {s₀ : ℂ}
    (h0 : 0 < (dfShiftExp α d s₀).floor) :
    AnalyticAt ℂ (fun s ↦ gammaC (dfShiftExp α d s)) s₀ := by
  have heq : (fun s : ℂ ↦ gammaC (dfShiftExp α d s)) =
      fun s : ℂ ↦ gammaC (FieldExponent.ofComplex ((d : ℂ) * s) + α) := by
    ext s; rw [dfShiftExp_def, add_comm]
  rw [heq]
  have h0' : 0 < (FieldExponent.ofComplex ((d : ℂ) * s₀) + α).floor := by
    rwa [add_comm, ← dfShiftExp_def]
  exact (analyticAt_gammaC_ofComplex_add α h0').comp
    (analyticAt_const.mul analyticAt_id)

private lemma analyticAt_gammaC_nsmul_dfShiftExp_of_diff_nonneg {n k : ℕ}
    {θ₀ : FieldExponent} {dθ : ℝ} {s₀ : ℂ}
    (hn : 2 ≤ n) (hlo : -(1 / (n : ℝ)) < (dfShiftExp θ₀ dθ s₀).floor)
    (hθ : dfShiftExp θ₀ dθ s₀ ≠ 0) (hk1 : 1 ≤ k) (hkn : k ≤ n) (hd : 0 ≤ θ₀.diff) :
    AnalyticAt ℂ (fun s ↦ gammaC (k • dfShiftExp θ₀ dθ s)) s₀ := by
  have hkd : ∀ s : ℂ, 0 ≤ (k • dfShiftExp θ₀ dθ s).diff := fun s ↦ by
    rw [FieldExponent.nsmul_diff, dfShiftExp_diff]
    exact mul_nonneg (Int.natCast_nonneg k) hd
  have hfun : (fun s : ℂ ↦ gammaC (k • dfShiftExp θ₀ dθ s)) = fun s : ℂ ↦
      I ^ ((k : ℤ) * θ₀.diff) *
        (Gamma ((k : ℂ) * θ₀.fst + (((k : ℝ) * dθ : ℝ) : ℂ) * s) *
          (Gamma (1 - ((k : ℂ) * θ₀.snd + (((k : ℝ) * dθ : ℝ) : ℂ) * s)))⁻¹) := by
    ext s
    rw [gammaC_eq_fst_div_of_diff_nonneg (hkd s), nsmul_dfShiftExp]
    simp [div_eq_mul_inv]
  rw [hfun]
  have hfst_ne : ∀ m : ℕ, (k : ℂ) * θ₀.fst + (((k : ℝ) * dθ : ℝ) : ℂ) * s₀ ≠ -(m : ℂ) := by
    have heq : (k : ℂ) * θ₀.fst + (((k : ℝ) * dθ : ℝ) : ℂ) * s₀ =
        (k • dfShiftExp θ₀ dθ s₀).fst := by rw [nsmul_dfShiftExp]; simp
    rw [heq]
    exact nsmul_fst_ne_neg_nat_of_diff_nonneg hn hlo hθ hk1 hkn (by simpa using hd)
  have hlin1 : AnalyticAt ℂ
      (fun s : ℂ ↦ (k : ℂ) * θ₀.fst + (((k : ℝ) * dθ : ℝ) : ℂ) * s) s₀ :=
    analyticAt_const.add (analyticAt_const.mul analyticAt_id)
  have hlin2 : AnalyticAt ℂ
      (fun s : ℂ ↦ 1 - ((k : ℂ) * θ₀.snd + (((k : ℝ) * dθ : ℝ) : ℂ) * s)) s₀ :=
    analyticAt_const.sub (analyticAt_const.add (analyticAt_const.mul analyticAt_id))
  exact analyticAt_const.mul ((AnalyticAt.comp (g := Gamma)
      (f := fun s : ℂ ↦ (k : ℂ) * θ₀.fst + (((k : ℝ) * dθ : ℝ) : ℂ) * s)
      (analyticAt_Gamma hfst_ne) hlin1).mul
    (AnalyticAt.comp (g := fun z : ℂ ↦ (Gamma z)⁻¹)
      (f := fun s : ℂ ↦ 1 - ((k : ℂ) * θ₀.snd + (((k : ℝ) * dθ : ℝ) : ℂ) * s))
      (differentiable_one_div_Gamma.analyticAt _) hlin2))

/-- Complex analyticity of `s ↦ gammaC (k • dfShiftExp θ₀ dθ s)` at `s₀` when `2 ≤ n`, `1 ≤ k ≤ n`,
`IsDotsenkoFateevConv` holds at `s₀`, and `dfShiftExp θ₀ dθ s₀ ≠ 0`. -/
theorem analyticAt_gammaC_nsmul_dfShiftExp {n k : ℕ}
    {σ₀ τ₀ θ₀ : FieldExponent} {dσ dτ dθ : ℝ} {s₀ : ℂ}
    (hn : 2 ≤ n)
    (h : IsDotsenkoFateevConv n (dfShiftExp σ₀ dσ s₀)
      (dfShiftExp τ₀ dτ s₀) (dfShiftExp θ₀ dθ s₀))
    (hθ : dfShiftExp θ₀ dθ s₀ ≠ 0) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    AnalyticAt ℂ (fun s ↦ gammaC (k • dfShiftExp θ₀ dθ s)) s₀ := by
  by_cases hd : 0 ≤ θ₀.diff
  · exact analyticAt_gammaC_nsmul_dfShiftExp_of_diff_nonneg hn h.2.2.2.1 hθ hk1 hkn hd
  · have hdc : 0 ≤ θ₀.conj.diff := by rw [FieldExponent.conj_diff]; omega
    have hθc : dfShiftExp θ₀.conj dθ s₀ ≠ 0 := fun hc ↦ hθ <| by
      rw [← FieldExponent.conj_conj (dfShiftExp θ₀ dθ s₀), conj_dfShiftExp, hc]; simp
    have hlo : -(1 / (n : ℝ)) < (dfShiftExp θ₀.conj dθ s₀).floor := by
      rw [← conj_dfShiftExp, FieldExponent.floor_conj]; exact h.2.2.2.1
    have heq : (fun s : ℂ ↦ gammaC (k • dfShiftExp θ₀ dθ s)) =
        fun s : ℂ ↦ gammaC (k • dfShiftExp θ₀.conj dθ s) := by
      ext s
      have hconj_eq : (k • dfShiftExp θ₀ dθ s).conj = k • dfShiftExp θ₀.conj dθ s := by
        ext <;> simp
      rw [← gammaC_conj (k • dfShiftExp θ₀ dθ s), hconj_eq]
    rw [heq]
    exact analyticAt_gammaC_nsmul_dfShiftExp_of_diff_nonneg hn hlo hθc hk1 hkn hdc

/-- Complex analyticity of `s ↦ dotsenkoFateevRHS n (dfShiftExp σ₀ dσ s) (dfShiftExp τ₀ dτ s)
(dfShiftExp θ₀ dθ s)` at any parameter `s₀` with `2 ≤ n`, `IsDotsenkoFateevConv` at `s₀`, and
`dfShiftExp θ₀ dθ s₀ ≠ 0`. -/
theorem analyticAt_dotsenkoFateevRHS_dfShiftExp {n : ℕ}
    {σ₀ τ₀ θ₀ : FieldExponent} {dσ dτ dθ : ℝ} {s₀ : ℂ}
    (hn : 2 ≤ n)
    (h : IsDotsenkoFateevConv n (dfShiftExp σ₀ dσ s₀)
      (dfShiftExp τ₀ dτ s₀) (dfShiftExp θ₀ dθ s₀))
    (hθ : dfShiftExp θ₀ dθ s₀ ≠ 0) :
    AnalyticAt ℂ (fun s ↦ dotsenkoFateevRHS n (dfShiftExp σ₀ dσ s)
      (dfShiftExp τ₀ dτ s) (dfShiftExp θ₀ dθ s)) s₀ := by
  simp_rw [dotsenkoFateevRHS_def]
  refine analyticAt_const.mul (analyticAt_finset_prod Finset.univ fun j _ ↦ ?_)
  obtain ⟨h1, h2, h3⟩ := floor_mem_Ioo_of_dotsenkoFateevConv hn h j
  have ha1 : AnalyticAt ℂ (fun s ↦ gammaC (dfShiftExp σ₀ dσ s + j.1 • dfShiftExp θ₀ dθ s)) s₀ := by
    simp_rw [nsmul_dfShiftExp, dfShiftExp_add]
    exact analyticAt_gammaC_dfShiftExp_of_floor_pos _ _
      (by simpa [nsmul_dfShiftExp, dfShiftExp_add] using h1.1)
  have ha2 : AnalyticAt ℂ (fun s ↦ gammaC (dfShiftExp τ₀ dτ s + j.1 • dfShiftExp θ₀ dθ s)) s₀ := by
    simp_rw [nsmul_dfShiftExp, dfShiftExp_add]
    exact analyticAt_gammaC_dfShiftExp_of_floor_pos _ _
      (by simpa [nsmul_dfShiftExp, dfShiftExp_add] using h2.1)
  have ha3 : AnalyticAt ℂ (fun s ↦ gammaC ((j.1 + 1) • dfShiftExp θ₀ dθ s)) s₀ :=
    analyticAt_gammaC_nsmul_dfShiftExp hn h hθ (by omega) (by have := j.isLt; omega)
  have hb1 : AnalyticAt ℂ (fun s ↦ gammaC (dfShiftExp σ₀ dσ s + dfShiftExp τ₀ dτ s +
      (n + j.1 - 1) • dfShiftExp θ₀ dθ s)) s₀ := by
    simp_rw [nsmul_dfShiftExp, dfShiftExp_add]
    exact analyticAt_gammaC_dfShiftExp_of_floor_pos _ _
      (by simpa [nsmul_dfShiftExp, dfShiftExp_add] using h3.1)
  have hb2 : AnalyticAt ℂ (fun s ↦ gammaC (dfShiftExp θ₀ dθ s)) s₀ := by
    simpa using analyticAt_gammaC_nsmul_dfShiftExp hn h hθ le_rfl (by omega)
  have hb_ne : gammaC (dfShiftExp σ₀ dσ s₀ + dfShiftExp τ₀ dτ s₀ +
        (n + j.1 - 1) • dfShiftExp θ₀ dθ s₀) * gammaC (dfShiftExp θ₀ dθ s₀) ≠ 0 :=
    mul_ne_zero (gammaC_ne_zero_of_floor_mem_Ioo h3.1 h3.2)
      (by simpa using gammaC_mul_ne_zero_of_dotsenkoFateevConv hn h hθ le_rfl (by omega))
  exact ((ha1.mul ha2).mul ha3).div (hb1.mul hb2) hb_ne

private def complexRect (a₁ b₁ a₂ b₂ : ℝ) : Set ℂ :=
  {s : ℂ | s.re ∈ Ioo a₁ b₁ ∧ s.im ∈ Ioo a₂ b₂}

private lemma isOpen_complexRect (a₁ b₁ a₂ b₂ : ℝ) : IsOpen (complexRect a₁ b₁ a₂ b₂) :=
  (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_Ioo.preimage Complex.continuous_im)

private lemma convex_complexRect (a₁ b₁ a₂ b₂ : ℝ) : Convex ℝ (complexRect a₁ b₁ a₂ b₂) := by
  intro x hx y hy u v hu hv huv
  have hre := convex_Ioo a₁ b₁ hx.1 hy.1 hu hv huv
  have him := convex_Ioo a₂ b₂ hx.2 hy.2 hu hv huv
  simp only [smul_eq_mul] at hre him
  refine ⟨?_, ?_⟩
  · simpa only [add_re, real_smul, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero] using hre
  · simpa only [add_im, real_smul, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero] using him

private lemma isPreconnected_complexRect (a₁ b₁ a₂ b₂ : ℝ) :
    IsPreconnected (complexRect a₁ b₁ a₂ b₂) :=
  (convex_complexRect a₁ b₁ a₂ b₂).isPreconnected

private lemma ball_one_subset_complexRect {a₁ b₁ a₂ b₂ r : ℝ}
    (ha₁ : a₁ ≤ 1 - r) (hb₁ : 1 + r ≤ b₁) (ha₂ : a₂ ≤ -r) (hb₂ : r ≤ b₂) :
    Metric.ball (1 : ℂ) r ⊆ complexRect a₁ b₁ a₂ b₂ := by
  intro s hs
  have hd : ‖s - 1‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hs
  have hre := (Complex.abs_re_le_norm (s - 1)).trans_lt hd
  have him := (Complex.abs_im_le_norm (s - 1)).trans_lt hd
  simp only [sub_re, one_re, sub_im, one_im, sub_zero] at hre him
  exact ⟨⟨by linarith [(abs_lt.mp hre).1], by linarith [(abs_lt.mp hre).2]⟩,
    ⟨by linarith [(abs_lt.mp him).1], by linarith [(abs_lt.mp him).2]⟩⟩

private lemma isDotsenkoFateevConv_target_point {n : ℕ} (hn : 2 ≤ n)
    (σ₀ τ₀ θ₀ : FieldExponent) :
    let dσ := (1 / 8 : ℝ) - σ₀.floor
    let dτ := (1 / 8 : ℝ) - τ₀.floor
    let dθ := 1 / (4 * (n : ℝ)) - θ₀.floor
    IsDotsenkoFateevConv n (dfShiftExp σ₀ dσ 1) (dfShiftExp τ₀ dτ 1) (dfShiftExp θ₀ dθ 1) := by
  intro dσ dτ dθ
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn1_le : ((n - 1 : ℕ) : ℝ) < n := by exact_mod_cast (by omega : n - 1 < n)
  have hn1_nn : (0 : ℝ) ≤ (n - 1 : ℕ) := Nat.cast_nonneg _
  have hfl_σ : (dfShiftExp σ₀ dσ 1).floor = 1 / 8 := by simp [dσ]
  have hfl_τ : (dfShiftExp τ₀ dτ 1).floor = 1 / 8 := by simp [dτ]
  have hfl_θ : (dfShiftExp θ₀ dθ 1).floor = 1 / (4 * (n : ℝ)) := by simp [dθ]
  have hdiv1 : ((n - 1 : ℕ) : ℝ) * (1 / (4 * (n : ℝ))) < 1 / 4 := by
    rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hdiv_nn : 0 ≤ ((n - 1 : ℕ) : ℝ) * (1 / (4 * (n : ℝ))) := by positivity
  refine ⟨by omega, by rw [hfl_σ]; norm_num, by rw [hfl_τ]; norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hfl_θ]; linarith [one_div_pos.mpr hn_pos, show (0 : ℝ) < 1 / (4 * (n : ℝ)) by positivity]
  · rw [FieldExponent.floor_add, FieldExponent.floor_nsmul, hfl_σ, hfl_θ]; linarith
  · rw [FieldExponent.floor_add, FieldExponent.floor_nsmul, hfl_τ, hfl_θ]; linarith
  · rw [FieldExponent.floor_add, FieldExponent.floor_add, FieldExponent.floor_nsmul,
      hfl_σ, hfl_τ, hfl_θ]; linarith
  · rw [FieldExponent.floor_add, FieldExponent.floor_add, FieldExponent.floor_nsmul,
      Nat.cast_mul, Nat.cast_ofNat, hfl_σ, hfl_τ, hfl_θ]; linarith

/-- Given `2 ≤ n`, `IsDotsenkoFateevConv n σ₀ τ₀ θ₀`, and `θ₀ ≠ 0`, along the affine segment from
`(σ₀, τ₀, θ₀)` (`s = 0`) to a positive-coupling point (`s = 1`) with `θ_1.floor = 1 / (4 * n) > 0`,
there exists an open preconnected domain `Ω ⊆ ℂ` containing `0` and an open ball around `1` on
which `IsDotsenkoFateevConv` and `dfShiftExp θ₀ dθ s ≠ 0` hold everywhere, with positive coupling
floor on the ball around `1` (Remark a)). -/
theorem exists_preconnected_open_dfShift_domain {n : ℕ} {σ₀ τ₀ θ₀ : FieldExponent}
    (hn : 2 ≤ n) (h0 : IsDotsenkoFateevConv n σ₀ τ₀ θ₀) (hθ₀ : θ₀ ≠ 0) :
    let dσ := (1 / 8 : ℝ) - σ₀.floor
    let dτ := (1 / 8 : ℝ) - τ₀.floor
    let dθ := 1 / (4 * (n : ℝ)) - θ₀.floor
    ∃ (Ω : Set ℂ) (r : ℝ), IsOpen Ω ∧ IsPreconnected Ω ∧ 0 < r ∧ (0 : ℂ) ∈ Ω ∧
      Metric.ball (1 : ℂ) r ⊆ Ω ∧
      (∀ s ∈ Ω, IsDotsenkoFateevConv n (dfShiftExp σ₀ dσ s) (dfShiftExp τ₀ dτ s)
          (dfShiftExp θ₀ dθ s) ∧ dfShiftExp θ₀ dθ s ≠ 0) ∧
      (∀ s ∈ Metric.ball (1 : ℂ) r, 0 < (dfShiftExp θ₀ dθ s).floor) := by
  intro dσ dτ dθ
  have h_at_0 : IsDotsenkoFateevConv n (dfShiftExp σ₀ dσ 0) (dfShiftExp τ₀ dτ 0)
      (dfShiftExp θ₀ dθ 0) := by simpa using h0
  have h_at_1 : IsDotsenkoFateevConv n (dfShiftExp σ₀ dσ 1) (dfShiftExp τ₀ dτ 1)
      (dfShiftExp θ₀ dθ 1) := isDotsenkoFateevConv_target_point hn σ₀ τ₀ θ₀
  have h_re_conv : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s : ℂ, s.re = t →
      IsDotsenkoFateevConv n (dfShiftExp σ₀ dσ s) (dfShiftExp τ₀ dτ s) (dfShiftExp θ₀ dθ s) := by
    intro t ⟨ht0, ht1⟩ s hts
    obtain ⟨_, a1, a2, a3, a4, a5, a6, a7⟩ := h_at_0
    obtain ⟨_, b1, b2, b3, b4, b5, b6, b7⟩ := h_at_1
    simp only [floor_dfShiftExp, zero_re, mul_zero, add_zero, FieldExponent.floor_add,
      FieldExponent.floor_nsmul] at a1 a2 a3 a4 a5 a6 a7
    simp only [floor_dfShiftExp, one_re, mul_one, FieldExponent.floor_add,
      FieldExponent.floor_nsmul] at b1 b2 b3 b4 b5 b6 b7
    rcases eq_or_lt_of_le ht0 with rfl | ht0'
    · refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp only [floor_dfShiftExp, hts, FieldExponent.floor_add, FieldExponent.floor_nsmul] <;>
        linarith
    · refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp only [floor_dfShiftExp, hts, FieldExponent.floor_add, FieldExponent.floor_nsmul] <;>
        nlinarith
  let U : Set ℝ :=
    {t : ℝ | 0 < σ₀.floor + dσ * t ∧ 0 < τ₀.floor + dτ * t ∧
      -(1 / (n : ℝ)) < θ₀.floor + dθ * t ∧
      0 < (σ₀.floor + dσ * t) + ((n - 1 : ℕ) : ℝ) * (θ₀.floor + dθ * t) ∧
      0 < (τ₀.floor + dτ * t) + ((n - 1 : ℕ) : ℝ) * (θ₀.floor + dθ * t) ∧
      (σ₀.floor + dσ * t) + (τ₀.floor + dτ * t) + ((n - 1 : ℕ) : ℝ) * (θ₀.floor + dθ * t) < 1 ∧
      (σ₀.floor + dσ * t) + (τ₀.floor + dτ * t) +
        ((2 * (n - 1) : ℕ) : ℝ) * (θ₀.floor + dθ * t) < 1}
  have hcont_aff : ∀ a b : ℝ, Continuous (fun t : ℝ ↦ a + b * t) := fun a b ↦
    continuous_const.add (continuous_const.mul continuous_id)
  have hopen_U : IsOpen U := by
    refine (isOpen_lt continuous_const (hcont_aff _ _)).inter <|
      (isOpen_lt continuous_const (hcont_aff _ _)).inter <|
      (isOpen_lt continuous_const (hcont_aff _ _)).inter <|
      (isOpen_lt continuous_const
        ((hcont_aff _ _).add (continuous_const.mul (hcont_aff _ _)))).inter <|
      (isOpen_lt continuous_const
        ((hcont_aff _ _).add (continuous_const.mul (hcont_aff _ _)))).inter <|
      (isOpen_lt (((hcont_aff _ _).add (hcont_aff _ _)).add
        (continuous_const.mul (hcont_aff _ _))) continuous_const).inter <|
      isOpen_lt (((hcont_aff _ _).add (hcont_aff _ _)).add
        (continuous_const.mul (hcont_aff _ _))) continuous_const
  have h0_mem : (0 : ℝ) ∈ U := by
    obtain ⟨_, c1, c2, c3, c4, c5, c6, c7⟩ := h_at_0
    simp only [floor_dfShiftExp, zero_re, mul_zero, add_zero, FieldExponent.floor_add,
      FieldExponent.floor_nsmul] at c1 c2 c3 c4 c5 c6 c7
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith⟩
  let U₁ : Set ℝ := U ∩ {t : ℝ | 0 < θ₀.floor + dθ * t}
  have hopen_U₁ : IsOpen U₁ := hopen_U.inter (isOpen_lt continuous_const (hcont_aff _ _))
  have h1_mem : (1 : ℝ) ∈ U₁ := by
    obtain ⟨_, c1, c2, c3, c4, c5, c6, c7⟩ := h_at_1
    simp only [floor_dfShiftExp, one_re, mul_one, FieldExponent.floor_add,
      FieldExponent.floor_nsmul] at c1 c2 c3 c4 c5 c6 c7
    refine ⟨⟨by linarith, by linarith, by linarith, by linarith, by linarith,
        by linarith, by linarith⟩, ?_⟩
    have hn_pos : (0 : ℝ) < n := by positivity
    change 0 < θ₀.floor + dθ * 1
    have heq : θ₀.floor + dθ * 1 = 1 / (4 * (n : ℝ)) := by dsimp [dθ]; ring
    rw [heq]; positivity
  obtain ⟨ε₀, hε₀_pos, hε₀⟩ := Metric.isOpen_iff.mp hopen_U 0 h0_mem
  obtain ⟨ε₁, hε₁_pos, hε₁⟩ := Metric.isOpen_iff.mp hopen_U₁ 1 h1_mem
  let ε : ℝ := min (1 / 2) (min (ε₀ / 2) (ε₁ / 2))
  have hε_pos : 0 < ε := lt_min (by norm_num) (lt_min (half_pos hε₀_pos) (half_pos hε₁_pos))
  have hε_half : ε ≤ 1 / 2 := min_le_left _ _
  have hε_le0 : ε < ε₀ :=
    (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hε₀_pos))
  have hε_le1 : ε < ε₁ :=
    (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hε₁_pos))
  have hU_to_conv : ∀ s : ℂ, s.re ∈ U →
      IsDotsenkoFateevConv n (dfShiftExp σ₀ dσ s) (dfShiftExp τ₀ dτ s) (dfShiftExp θ₀ dθ s) := by
    intro s ⟨c1, c2, c3, c4, c5, c6, c7⟩
    refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [floor_dfShiftExp, FieldExponent.floor_add, FieldExponent.floor_nsmul] <;>
      assumption
  have hstrip_conv : ∀ s : ℂ, s.re ∈ Ioo (-ε) (1 + ε) →
      IsDotsenkoFateevConv n (dfShiftExp σ₀ dσ s) (dfShiftExp τ₀ dτ s) (dfShiftExp θ₀ dθ s) := by
    intro s ⟨hs1, hs2⟩
    by_cases hlo : s.re < 0
    · exact hU_to_conv s (hε₀ (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_neg hlo]; linarith))
    · by_cases hhi : 1 < s.re
      · exact hU_to_conv s (hε₁ (by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]; linarith)).1
      · exact h_re_conv s.re ⟨by linarith, by linarith⟩ s rfl
  have hpos_near_1 : ∀ s : ℂ, |s.re - 1| < ε → 0 < (dfShiftExp θ₀ dθ s).floor := by
    intro s hs
    have hmem := (hε₁ (show s.re ∈ Metric.ball 1 ε₁ by
      rw [Metric.mem_ball, Real.dist_eq]; linarith)).2
    simpa only [floor_dfShiftExp, mem_ofPred_eq] using hmem
  have hball_pos : ∀ {r : ℝ}, r ≤ ε → ∀ s ∈ Metric.ball (1 : ℂ) r,
      0 < (dfShiftExp θ₀ dθ s).floor := by
    intro r hr_le s hs
    have hd : ‖s - 1‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hs
    have hre := (Complex.abs_re_le_norm (s - 1)).trans_lt hd
    simp only [sub_re, one_re] at hre
    exact hpos_near_1 s (by linarith)
  by_cases htriv : θ₀.diff ≠ 0 ∨ dθ = 0
  · refine ⟨complexRect (-ε) (1 + ε) (-1) 1, ε / 2, isOpen_complexRect _ _ _ _,
      isPreconnected_complexRect _ _ _ _, half_pos hε_pos, ?_,
      ball_one_subset_complexRect (by linarith) (by linarith) (by linarith) (by linarith),
      fun s hs ↦ ⟨hstrip_conv s hs.1, ?_⟩, hball_pos (by linarith)⟩
    · simp only [complexRect, mem_ofPred_eq, mem_Ioo, zero_re, zero_im]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by norm_num, by norm_num⟩⟩
    · rcases htriv with hdiff | hdθ
      · intro hc; exact hdiff (by simpa using congrArg FieldExponent.diff hc)
      · simpa [dfShiftExp, hdθ] using hθ₀
  · push Not at htriv
    obtain ⟨hdiff0, hdθ⟩ := htriv
    have hdθ_c : (dθ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hdθ
    let s_bad : ℂ := -θ₀.fst / (dθ : ℂ)
    have hne_of_ne_bad : ∀ s : ℂ, s ≠ s_bad → dfShiftExp θ₀ dθ s ≠ 0 := by
      intro s hs hzero
      apply hs
      have hfst := congrArg FieldExponent.fst hzero
      simp only [dfShiftExp_fst, FieldExponent.zero_fst] at hfst
      dsimp [s_bad]
      rw [eq_div_iff hdθ_c]
      linear_combination hfst
    have hfst0_ne : θ₀.fst ≠ 0 := fun hfst0 ↦ hθ₀ (FieldExponent.ext hfst0 hdiff0)
    have hs_bad_ne_0 : s_bad ≠ 0 := div_ne_zero (neg_ne_zero.mpr hfst0_ne) hdθ_c
    have hs_bad_ne_1 : s_bad ≠ 1 := by
      intro h1
      have hfst1 : (dfShiftExp θ₀ dθ 1).fst = 0 := by
        simp only [dfShiftExp_fst, mul_one]
        have hmul : -θ₀.fst = (dθ : ℂ) := by
          dsimp [s_bad] at h1
          rwa [div_eq_iff hdθ_c, one_mul] at h1
        linear_combination -hmul
      have hzero1 : dfShiftExp θ₀ dθ 1 = 0 :=
        FieldExponent.ext hfst1 (by simp [hdiff0])
      have hpos1 : 0 < (dfShiftExp θ₀ dθ 1).floor := hpos_near_1 1 (by simp [hε_pos])
      rw [hzero1, FieldExponent.floor_zero] at hpos1
      exact lt_irrefl 0 hpos1
    by_cases him_bad : s_bad.im ≠ 0
    · let b : ℝ := |s_bad.im| / 2
      have hb_pos : 0 < b := half_pos (abs_pos.mpr him_bad)
      let r : ℝ := min (ε / 2) (b / 2)
      have hr_pos : 0 < r := lt_min (half_pos hε_pos) (half_pos hb_pos)
      have hr_le_ε : r ≤ ε / 2 := min_le_left _ _
      have hr_le_b : r ≤ b / 2 := min_le_right _ _
      refine ⟨complexRect (-ε) (1 + ε) (-b) b, r, isOpen_complexRect _ _ _ _,
        isPreconnected_complexRect _ _ _ _, hr_pos, ?_,
        ball_one_subset_complexRect (by linarith) (by linarith) (by linarith) (by linarith),
        fun s hs ↦ ⟨hstrip_conv s hs.1, hne_of_ne_bad s ?_⟩, hball_pos (by linarith)⟩
      · simp only [complexRect, mem_ofPred_eq, mem_Ioo, zero_re, zero_im]
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      · rintro rfl
        have hlt : |s_bad.im| < b := abs_lt.mpr hs.2
        dsimp [b] at hlt; linarith [abs_pos.mpr him_bad]
    · push Not at him_bad
      have hre_ne_0 : s_bad.re ≠ 0 := fun hr0 ↦ hs_bad_ne_0 (Complex.ext hr0 him_bad)
      have hre_ne_1 : s_bad.re - 1 ≠ 0 := fun hr1 ↦ hs_bad_ne_1
        (Complex.ext (by simp [sub_eq_zero.mp hr1]) (by simp [him_bad]))
      let η : ℝ := min ε (min (|s_bad.re| / 2) (|s_bad.re - 1| / 2))
      have hη_pos : 0 < η := lt_min hε_pos
        (lt_min (half_pos (abs_pos.mpr hre_ne_0)) (half_pos (abs_pos.mpr hre_ne_1)))
      have hη_le_ε : η ≤ ε := min_le_left _ _
      have hη_le_0 : η ≤ |s_bad.re| / 2 := (min_le_right _ _).trans (min_le_left _ _)
      have hη_le_1 : η ≤ |s_bad.re - 1| / 2 := (min_le_right _ _).trans (min_le_right _ _)
      let R₀ : Set ℂ := complexRect (-η) η (-1) 2
      let R_mid : Set ℂ := complexRect (-η) (1 + η) (1 / 2) 2
      let R₁ : Set ℂ := complexRect (1 - η) (1 + η) (-1) 2
      let Ω : Set ℂ := (R₀ ∪ R_mid) ∪ R₁
      have hI_R0 : (I : ℂ) ∈ R₀ := by
        simp only [R₀, complexRect, mem_ofPred_eq, mem_Ioo, I_re, I_im]
        exact ⟨⟨by linarith, by linarith⟩, ⟨by norm_num, by norm_num⟩⟩
      have hI_Rmid : (I : ℂ) ∈ R_mid := by
        simp only [R_mid, complexRect, mem_ofPred_eq, mem_Ioo, I_re, I_im]
        exact ⟨⟨by linarith, by linarith⟩, ⟨by norm_num, by norm_num⟩⟩
      have h1I_Rmid : (1 + I : ℂ) ∈ R_mid := by
        simp only [R_mid, complexRect, mem_ofPred_eq, mem_Ioo, add_re, one_re, I_re, add_zero,
          add_im, one_im, I_im, zero_add]
        exact ⟨⟨by linarith, by linarith⟩, ⟨by norm_num, by norm_num⟩⟩
      have h1I_R1 : (1 + I : ℂ) ∈ R₁ := by
        simp only [R₁, complexRect, mem_ofPred_eq, mem_Ioo, add_re, one_re, I_re, add_zero,
          add_im, one_im, I_im, zero_add]
        exact ⟨⟨by linarith, by linarith⟩, ⟨by norm_num, by norm_num⟩⟩
      have hopen_Ω : IsOpen Ω :=
        ((isOpen_complexRect _ _ _ _).union (isOpen_complexRect _ _ _ _)).union
          (isOpen_complexRect _ _ _ _)
      have hconn_Ω : IsPreconnected Ω :=
        ((isPreconnected_complexRect _ _ _ _).union I hI_R0 hI_Rmid
          (isPreconnected_complexRect _ _ _ _)).union (1 + I) (Or.inr h1I_Rmid) h1I_R1
          (isPreconnected_complexRect _ _ _ _)
      let r : ℝ := η / 2
      have hr_pos : 0 < r := half_pos hη_pos
      have hr_le_half : r ≤ 1 / 2 := by dsimp [r]; linarith
      refine ⟨Ω, r, hopen_Ω, hconn_Ω, hr_pos, ?_, ?_, ?_, hball_pos (by dsimp [r]; linarith)⟩
      · left; left
        simp only [R₀, complexRect, mem_ofPred_eq, mem_Ioo, zero_re, zero_im]
        exact ⟨⟨by linarith, by linarith⟩, ⟨by norm_num, by norm_num⟩⟩
      · intro s hs
        right
        exact ball_one_subset_complexRect (by dsimp [r]; linarith)
          (by dsimp [r]; linarith) (by linarith) (by linarith) hs
      · intro s hs
        rcases hs with (hs0 | hsm) | hs1
        · refine ⟨hstrip_conv s ⟨by linarith [hs0.1.1], by linarith [hs0.1.2]⟩,
            hne_of_ne_bad s ?_⟩
          rintro rfl
          have hlt : |s_bad.re| < η := abs_lt.mpr hs0.1
          linarith [abs_pos.mpr hre_ne_0]
        · refine ⟨hstrip_conv s ⟨by linarith [hsm.1.1], by linarith [hsm.1.2]⟩,
            hne_of_ne_bad s ?_⟩
          rintro rfl
          linarith [hsm.2.1, him_bad]
        · refine ⟨hstrip_conv s ⟨by linarith [hs1.1.1], by linarith [hs1.1.2]⟩,
            hne_of_ne_bad s ?_⟩
          rintro rfl
          have hlt : |s_bad.re - 1| < η :=
            abs_lt.mpr ⟨by linarith [hs1.1.1], by linarith [hs1.1.2]⟩
          linarith [abs_pos.mpr hre_ne_1]

/-! ### 4. Classical Selberg RHS and Sine-Reflection Formula -/

/-- Closed-form right-hand side of the classical Selberg integral. -/
noncomputable def selbergClassicalRHS (n : ℕ) (σ τ θ : ℂ) : ℂ :=
  (n.factorial : ℂ) * ∏ k : Fin n,
    (Gamma (σ + (k.1 : ℂ) * θ) * Gamma (τ + (k.1 : ℂ) * θ) *
        Gamma (((k.1 + 1 : ℕ) : ℂ) * θ)) /
      (Gamma (σ + τ + ((n + k.1 - 1 : ℕ) : ℂ) * θ) * Gamma θ)

/-- Unfolding identity for `selbergClassicalRHS`. -/
theorem selbergClassicalRHS_def (n : ℕ) (σ τ θ : ℂ) :
    selbergClassicalRHS n σ τ θ =
      (n.factorial : ℂ) * ∏ k : Fin n,
        (Gamma (σ + (k.1 : ℂ) * θ) * Gamma (τ + (k.1 : ℂ) * θ) *
            Gamma (((k.1 + 1 : ℕ) : ℂ) * θ)) /
          (Gamma (σ + τ + ((n + k.1 - 1 : ℕ) : ℂ) * θ) * Gamma θ) := by rfl

@[simp]
theorem selbergClassicalRHS_zero (σ τ θ : ℂ) : selbergClassicalRHS 0 σ τ θ = 1 := by
  rw [selbergClassicalRHS_def]; simp

private lemma ne_neg_nat_of_sin_mul_pi_ne_zero {z : ℂ} (h : sin ((π : ℂ) * z) ≠ 0) (m : ℕ) :
    z ≠ -(m : ℂ) := by
  rintro rfl
  refine h ?_
  rw [mul_neg, sin_neg, neg_eq_zero, mul_comm]
  exact sin_nat_mul_pi m

private lemma gammaC_ofComplex_eq_sq_mul_sin {z : ℂ} (hz : ∀ m : ℕ, z ≠ -(m : ℂ)) :
    gammaC (FieldExponent.ofComplex z) =
      Gamma z ^ 2 * sin ((π : ℂ) * z) / (π : ℂ) := by
  rw [gammaC_eq_sin_reflection (by simpa using hz) (by simpa using hz)]
  simp only [FieldExponent.ofComplex_diff, zpow_zero, FieldExponent.ofComplex_fst,
    FieldExponent.ofComplex_snd]
  ring

/-- Whenever `sin (π * z) ≠ 0`, `z ∉ ℤ` and hence `gammaC (FieldExponent.ofComplex z) ≠ 0`. -/
theorem gammaC_ofComplex_ne_zero_of_sin_ne_zero {z : ℂ} (hsin : sin ((π : ℂ) * z) ≠ 0) :
    gammaC (FieldExponent.ofComplex z) ≠ 0 := by
  rw [gammaC_ofComplex_eq_sq_mul_sin (ne_neg_nat_of_sin_mul_pi_ne_zero hsin)]
  exact div_ne_zero
    (mul_ne_zero (pow_ne_zero 2 (Gamma_ne_zero (ne_neg_nat_of_sin_mul_pi_ne_zero hsin))) hsin)
    (ofReal_ne_zero.mpr Real.pi_ne_zero)

/-- Dotsenko–Fateev sine-reflection factorization: away from nonpositive
integer poles of the numerator Gamma factors and integer zeros of the denominator sine factors,
`dotsenkoFateevRHS` at diagonal complex exponents factors into the classical sine product times
`selbergClassicalRHS n σ τ θ ^ 2 / n!`. -/
theorem dotsenkoFateevRHS_ofComplex_eq_sin_mul_selbergClassicalRHS_sq (n : ℕ) {σ τ θ : ℂ}
    (hσ : ∀ j : Fin n, ∀ m : ℕ, σ + (j.1 : ℂ) * θ ≠ -(m : ℂ))
    (hτ : ∀ j : Fin n, ∀ m : ℕ, τ + (j.1 : ℂ) * θ ≠ -(m : ℂ))
    (hθ_mul : ∀ j : Fin n, ∀ m : ℕ, ((j.1 + 1 : ℕ) : ℂ) * θ ≠ -(m : ℂ))
    (hsin_sum : ∀ j : Fin n, sin ((π : ℂ) * (σ + τ + ((n + j.1 - 1 : ℕ) : ℂ) * θ)) ≠ 0)
    (hsin_θ : sin ((π : ℂ) * θ) ≠ 0) :
    dotsenkoFateevRHS n (FieldExponent.ofComplex σ) (FieldExponent.ofComplex τ)
        (FieldExponent.ofComplex θ) =
      (1 / (n.factorial : ℂ)) *
        (∏ j : Fin n,
          (sin ((π : ℂ) * (σ + (j.1 : ℂ) * θ)) * sin ((π : ℂ) * (τ + (j.1 : ℂ) * θ)) *
              sin ((π : ℂ) * (((j.1 + 1 : ℕ) : ℂ) * θ))) /
            (sin ((π : ℂ) * (σ + τ + ((n + j.1 - 1 : ℕ) : ℂ) * θ)) * sin ((π : ℂ) * θ))) *
        selbergClassicalRHS n σ τ θ ^ 2 := by
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hn_fac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hnsmul : ∀ (k : ℕ) (c : ℂ),
      k • FieldExponent.ofComplex c = FieldExponent.ofComplex ((k : ℂ) * c) := fun k c ↦ by
    ext <;> simp
  rw [dotsenkoFateevRHS_def, selbergClassicalRHS_def, mul_pow, ← Finset.prod_pow]
  have hterm : ∀ j : Fin n,
      (gammaC (FieldExponent.ofComplex σ + j.1 • FieldExponent.ofComplex θ) *
          gammaC (FieldExponent.ofComplex τ + j.1 • FieldExponent.ofComplex θ) *
          gammaC ((j.1 + 1) • FieldExponent.ofComplex θ)) /
        (gammaC (FieldExponent.ofComplex σ + FieldExponent.ofComplex τ +
            (n + j.1 - 1) • FieldExponent.ofComplex θ) *
          gammaC (FieldExponent.ofComplex θ)) =
      ((π : ℂ))⁻¹ *
        ((sin ((π : ℂ) * (σ + (j.1 : ℂ) * θ)) * sin ((π : ℂ) * (τ + (j.1 : ℂ) * θ)) *
            sin ((π : ℂ) * (((j.1 + 1 : ℕ) : ℂ) * θ))) /
          (sin ((π : ℂ) * (σ + τ + ((n + j.1 - 1 : ℕ) : ℂ) * θ)) * sin ((π : ℂ) * θ))) *
        ((Gamma (σ + (j.1 : ℂ) * θ) * Gamma (τ + (j.1 : ℂ) * θ) *
            Gamma (((j.1 + 1 : ℕ) : ℂ) * θ)) /
          (Gamma (σ + τ + ((n + j.1 - 1 : ℕ) : ℂ) * θ) * Gamma θ)) ^ 2 := by
    intro j
    simp only [hnsmul, ← FieldExponent.ofComplex_add, Nat.cast_add, Nat.cast_one]
    have hd_ne := ne_neg_nat_of_sin_mul_pi_ne_zero (hsin_sum j)
    have hθ_ne := ne_neg_nat_of_sin_mul_pi_ne_zero hsin_θ
    have hGd : Gamma (σ + τ + ((n + j.1 - 1 : ℕ) : ℂ) * θ) ≠ 0 := Gamma_ne_zero hd_ne
    have hGθ : Gamma θ ≠ 0 := Gamma_ne_zero hθ_ne
    have hs_d := hsin_sum j
    rw [gammaC_ofComplex_eq_sq_mul_sin (hσ j), gammaC_ofComplex_eq_sq_mul_sin (hτ j),
      gammaC_ofComplex_eq_sq_mul_sin (by simpa [Nat.cast_add, Nat.cast_one] using hθ_mul j),
      gammaC_ofComplex_eq_sq_mul_sin hd_ne, gammaC_ofComplex_eq_sq_mul_sin hθ_ne]
    field_simp [hpi, hGd, hGθ, hs_d, hsin_θ]
  rw [Finset.prod_congr rfl fun j _ ↦ hterm j]
  simp_rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    inv_pow]
  field_simp [hpi, hn_fac]
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun _ _ ↦ by ring

/-- Inside the Forrester–Warnaar convergence domain `IsDotsenkoFateevConv` for `2 ≤ n` and
`θ ≠ 0`, all Gamma poles and denominator sine zeros are automatically avoided, so the
Dotsenko–Fateev sine-reflection factorization holds unconditionally. -/
theorem dotsenkoFateevRHS_ofComplex_eq_sin_mul_selbergClassicalRHS_sq_of_two_le
    {n : ℕ} {σ τ θ : ℂ} (hn : 2 ≤ n)
    (h : IsDotsenkoFateevConv n (FieldExponent.ofComplex σ) (FieldExponent.ofComplex τ)
      (FieldExponent.ofComplex θ))
    (hθ : θ ≠ 0) :
    dotsenkoFateevRHS n (FieldExponent.ofComplex σ) (FieldExponent.ofComplex τ)
        (FieldExponent.ofComplex θ) =
      (1 / (n.factorial : ℂ)) *
        (∏ j : Fin n,
          (sin ((π : ℂ) * (σ + (j.1 : ℂ) * θ)) * sin ((π : ℂ) * (τ + (j.1 : ℂ) * θ)) *
              sin ((π : ℂ) * (((j.1 + 1 : ℕ) : ℂ) * θ))) /
            (sin ((π : ℂ) * (σ + τ + ((n + j.1 - 1 : ℕ) : ℂ) * θ)) * sin ((π : ℂ) * θ))) *
        selbergClassicalRHS n σ τ θ ^ 2 := by
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hθ_exp_ne : FieldExponent.ofComplex θ ≠ 0 := fun hc ↦
    hθ (by simpa using congrArg FieldExponent.fst hc)
  refine dotsenkoFateevRHS_ofComplex_eq_sin_mul_selbergClassicalRHS_sq n ?_ ?_ ?_ ?_ ?_
  · intro j m hm
    obtain ⟨h1, _, _⟩ := floor_mem_Ioo_of_dotsenkoFateevConv hn h j
    have hre := congrArg Complex.re hm
    simp only [neg_re, natCast_re] at hre
    have hfl : (FieldExponent.ofComplex σ + j.1 • FieldExponent.ofComplex θ).floor =
        (σ + (j.1 : ℂ) * θ).re := by simp [FieldExponent.floor_add, FieldExponent.floor_nsmul]
    linarith [h1.1, Nat.cast_nonneg (α := ℝ) m]
  · intro j m hm
    obtain ⟨_, h2, _⟩ := floor_mem_Ioo_of_dotsenkoFateevConv hn h j
    have hre := congrArg Complex.re hm
    simp only [neg_re, natCast_re] at hre
    have hfl : (FieldExponent.ofComplex τ + j.1 • FieldExponent.ofComplex θ).floor =
        (τ + (j.1 : ℂ) * θ).re := by simp [FieldExponent.floor_add, FieldExponent.floor_nsmul]
    linarith [h2.1, Nat.cast_nonneg (α := ℝ) m]
  · intro j m hm
    have hne := nsmul_fst_ne_neg_nat_of_diff_nonneg hn h.2.2.2.1 hθ_exp_ne
      (k := j.1 + 1) (by omega) (by have := j.isLt; omega) (by simp) m
    exact hne (by simpa using hm)
  · intro j hsin0
    obtain ⟨_, _, h3⟩ := floor_mem_Ioo_of_dotsenkoFateevConv hn h j
    obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.mp hsin0
    have heq : σ + τ + ((n + j.1 - 1 : ℕ) : ℂ) * θ = (k : ℂ) :=
      mul_left_cancel₀ hpi (by simpa [mul_comm] using hk)
    have hre : (σ + τ + ((n + j.1 - 1 : ℕ) : ℂ) * θ).re = (k : ℝ) := by rw [heq, intCast_re]
    have hfl : (FieldExponent.ofComplex σ + FieldExponent.ofComplex τ +
          (n + j.1 - 1) • FieldExponent.ofComplex θ).floor =
        (σ + τ + ((n + j.1 - 1 : ℕ) : ℂ) * θ).re := by
      simp [FieldExponent.floor_add, FieldExponent.floor_nsmul]
    have hk0 : (0 : ℤ) < k := by exact_mod_cast (show (0 : ℝ) < k by linarith [h3.1])
    have hk1 : k < (1 : ℤ) := by exact_mod_cast (show (k : ℝ) < 1 by linarith [h3.2])
    omega
  · intro hsin0
    have hfl := floor_nsmul_mem_Ioo_neg_one_one_of_dotsenkoFateevConv hn h (k := 1) (by omega)
    simp only [one_smul, FieldExponent.floor_ofComplex] at hfl
    obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.mp hsin0
    have heq : θ = (k : ℂ) := mul_left_cancel₀ hpi (by simpa [mul_comm] using hk)
    have hre : θ.re = (k : ℝ) := by rw [heq, intCast_re]
    have hk_lo : (-1 : ℤ) < k := by exact_mod_cast (show (-1 : ℝ) < k by linarith [hfl.1])
    have hk_hi : k < (1 : ℤ) := by exact_mod_cast (show (k : ℝ) < 1 by linarith [hfl.2])
    have hk0 : k = 0 := by omega
    exact hθ (by rw [heq, hk0, Int.cast_zero])

/-- Inside the Forrester–Warnaar convergence domain `IsDotsenkoFateevConv` for all `1 ≤ n`
whenever `sin (π * θ) ≠ 0`, the Dotsenko–Fateev sine-reflection factorization
holds unconditionally (covering `n = 1` as well as `2 ≤ n`). -/
theorem dotsenkoFateevRHS_ofComplex_eq_sin_mul_selbergClassicalRHS_sq_of_conv
    {n : ℕ} {σ τ θ : ℂ}
    (h : IsDotsenkoFateevConv n (FieldExponent.ofComplex σ) (FieldExponent.ofComplex τ)
      (FieldExponent.ofComplex θ))
    (hsin : sin ((π : ℂ) * θ) ≠ 0) :
    dotsenkoFateevRHS n (FieldExponent.ofComplex σ) (FieldExponent.ofComplex τ)
        (FieldExponent.ofComplex θ) =
      (1 / (n.factorial : ℂ)) *
        (∏ j : Fin n,
          (sin ((π : ℂ) * (σ + (j.1 : ℂ) * θ)) * sin ((π : ℂ) * (τ + (j.1 : ℂ) * θ)) *
              sin ((π : ℂ) * (((j.1 + 1 : ℕ) : ℂ) * θ))) /
            (sin ((π : ℂ) * (σ + τ + ((n + j.1 - 1 : ℕ) : ℂ) * θ)) * sin ((π : ℂ) * θ))) *
        selbergClassicalRHS n σ τ θ ^ 2 := by
  have hn1 : 1 ≤ n := h.1
  rcases eq_or_lt_of_le hn1 with rfl | hn2
  · have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    have hσ_pos : 0 < σ.re := by simpa using h.2.1
    have hτ_pos : 0 < τ.re := by simpa using h.2.2.1
    have hsum_lt : (σ + τ).re < 1 := by
      have hst := h.2.2.2.2.2.2.1
      simpa [FieldExponent.floor_add] using hst
    refine dotsenkoFateevRHS_ofComplex_eq_sin_mul_selbergClassicalRHS_sq 1 ?_ ?_ ?_ ?_ hsin
    · intro j m hm
      fin_cases j
      have hre := congrArg Complex.re hm
      simp only [CharP.cast_eq_zero, zero_mul, add_zero, neg_re, natCast_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) m]
    · intro j m hm
      fin_cases j
      have hre := congrArg Complex.re hm
      simp only [CharP.cast_eq_zero, zero_mul, add_zero, neg_re, natCast_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) m]
    · intro j m hm
      fin_cases j
      exact ne_neg_nat_of_sin_mul_pi_ne_zero hsin m (by simpa using hm)
    · intro j hsin0
      fin_cases j
      simp only [add_zero, Nat.sub_self, CharP.cast_eq_zero, zero_mul] at hsin0
      obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.mp hsin0
      have heq : σ + τ = (k : ℂ) := mul_left_cancel₀ hpi (by simpa [mul_comm] using hk)
      have hre : (σ + τ).re = (k : ℝ) := by rw [heq, intCast_re]
      have hsum_pos : 0 < (σ + τ).re := by rw [add_re]; linarith
      have hk0 : (0 : ℤ) < k := by exact_mod_cast (show (0 : ℝ) < k by linarith)
      have hk1 : k < (1 : ℤ) := by exact_mod_cast (show (k : ℝ) < 1 by linarith)
      omega
  · refine dotsenkoFateevRHS_ofComplex_eq_sin_mul_selbergClassicalRHS_sq_of_two_le hn2 h ?_
    rintro rfl
    exact hsin (by simp)

end Papers.arxiv_2212_09112
