module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Doowon Koh, "Restriction estimates for the
   flat disks over finite fields", arXiv:2208.07784, https://arxiv.org/abs/2208.07784, DOI:
   https://doi.org/10.1016/j.jmaa.2022.126714. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_07784.SurfaceFourier
public import Papers.arxiv_2208_07784.NecessaryConditions

import PaperLib.Analysis.FiniteFieldRestriction.VarietyRestriction
import Mathlib.Tactic.Positivity

/-!
# Sharp $L^2 \to L^r$ Restriction Estimates for the Flat Disk (`arXiv:2208.07784`)

Sharp $L^2 \to L^{(2n+4)/(n-2)}$ flat-disk extension estimates ($n = 2d \ge 4$) and endpoint
sharpness, proved under standard Lean axioms.

## Main declarations
- Harmonic analysis: `sum_norm_ffDFT_sq`, `plancherel_ffDFT`, `ffDFT_ffConv`, `ffNormConv`,
  `riesz_thorin_finite`, `riesz_thorin_counting`, `young_conv_one_top`, `young_conv_le`,
  `variety_RR_star_eq`, `flatDisk_RR_star_conv`, `ffDFT_flatDisk_surfaceMeasure`.
- Decomposition & bounds: `kernelPiece`, `flatDisk_RR_star_decomp`, `ffDFT_kernelPiece_eq`,
  `ffConv_kernelPiece_two_bound`, `ffConv_kernelPiece_five_bound`, `ffConv_kernelPiece_four_bound`.
- Main theorems & witnesses: `flatDisk_restriction_L2`, `flatDisk_sharp_L2_extension`,
  `flatDisk_sharp_L2_extension_range`, `flatDisk_sharp_L2_extension_uniform`,
  `flatDisk_sharp_segment_point`, `flatDisk_L2_endpoint_sharp`, and `ZMod 3` witnesses.

## Source correspondence
`arXiv:2208.07784v2` (`main.tex:153-159, 279-281, 446-639`): `Theorem \ref{mainI}`,
`Remark \ref{sharpexa}`, `Section 4.1` (`\eqref{norconv}`, `Theorem \ref{tmR}`, `\eqref{RR}`,
`\eqref{RRR}`), `Section 4.2` (`Theorem \ref{mainII}`, `\eqref{FirC}`, `\eqref{SecC}`), and
`Section 4.3` (`\eqref{asbefore}`, `\eqref{FL2}`, `\eqref{K2EK}`, `\eqref{K2E}`, `\eqref{maxI}`,
`\eqref{maxII}`, `\eqref{Claim1}`, `\eqref{Claim2}`, `\eqref{FirCT}`, `\eqref{SecCT}`,
`\eqref{Claim11}`, `\eqref{Claim21}`).

## Formalization Notes
None; downstream $L^2$ proofs use only $|(d\sigma)^\vee(m)| = q^{(1-d)/2}$ on $\Omega_4$.
-/

public section

namespace Papers.arxiv_2208_07784

open FiniteFieldRestriction
open scoped BigOperators ENNReal NNReal

/-! ### 1. Standard Harmonic Analysis Tools -/

section HarmonicAnalysisTools

/-- Squared Plancherel sum identity on $F^n$:
$\sum_{x \in F^n} |\widehat{g}(x)|^2 = |F|^n \sum_{m \in F^n} |g(m)|^2$. -/
theorem sum_norm_ffDFT_sq {F : Type*} [CommRing F] [Fintype F] {n : ℕ}
    {e : AddChar F ℂ} (he : e.IsPrimitive) (g : (Fin n → F) → ℂ) :
    ∑ x : Fin n → F, ‖ffDFT e g x‖ ^ 2 =
      (Fintype.card F : ℝ) ^ n * ∑ m : Fin n → F, ‖g m‖ ^ 2 := by
  simp only [ffDFT_apply]
  exact sum_norm_varietyFourier_sq he g

/-- **Plancherel's theorem** on $(F^n, dx)$ vs $(F^n, dm)$:
$\|\widehat{g}\|_{L^2(F^n, dx)} = \|g\|_{L^2(F^n, dm)}$. -/
theorem plancherel_ffDFT {F : Type*} [CommRing F] [Fintype F] {n : ℕ}
    {e : AddChar F ℂ} (he : e.IsPrimitive) (g : (Fin n → F) → ℂ) :
    varietyLpNorm (Finset.univ : Finset (Fin n → F)) 2 (ffDFT e g) = ambientLpNorm 2 g := by
  have hsq : varietyLpNorm (Finset.univ : Finset (Fin n → F)) 2 (ffDFT e g) ^ 2 =
      ambientLpNorm 2 g ^ 2 := by
    rw [varietyLpNorm_two_sq, ambientLpNorm_two_sq, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Nat.cast_pow, sum_norm_ffDFT_sq he g]
    have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) ^ n :=
      pow_pos (Nat.cast_pos.mpr Fintype.card_pos) n
    rw [inv_mul_cancel_left₀ hq_pos.ne']
  have hL : 0 ≤ varietyLpNorm (Finset.univ : Finset (Fin n → F)) 2 (ffDFT e g) :=
    varietyLpNorm_nonneg _ _ _
  have hR : 0 ≤ ambientLpNorm 2 g := ambientLpNorm_nonneg _ _
  nlinarith

/-- Convolution-multiplication formula: $\widehat{g_1 * g_2} = \widehat{g_1}\,\widehat{g_2}$. -/
theorem ffDFT_ffConv {F : Type*} [CommRing F] [Fintype F] {n : ℕ}
    (e : AddChar F ℂ) (g₁ g₂ : (Fin n → F) → ℂ) (x : Fin n → F) :
    ffDFT e (ffConv g₁ g₂) x = ffDFT e g₁ x * ffDFT e g₂ x := by
  simp only [ffDFT_apply, ffConv_def]
  exact varietyFourier_varietyConv e g₁ g₂ x

/-- Normalized counting-measure convolution on $(F^n, dx)$:
$(f_1 * f_2)(x) = |F|^{-n} \sum_{y \in F^n} f_1(x - y)\,f_2(y)$. -/
noncomputable def ffNormConv {F : Type*} [AddGroup F] [Fintype F] {n : ℕ}
    (f₁ f₂ : (Fin n → F) → ℂ) (x : Fin n → F) : ℂ :=
  (Fintype.card F : ℂ) ^ (-(n : ℤ)) * ∑ y : Fin n → F, f₁ (x - y) * f₂ y

/-- Definitional identity for `ffNormConv`. -/
theorem ffNormConv_def {F : Type*} [AddGroup F] [Fintype F] {n : ℕ}
    (f₁ f₂ : (Fin n → F) → ℂ) :
    ffNormConv f₁ f₂ = fun x ↦
      (Fintype.card F : ℂ) ^ (-(n : ℤ)) * ∑ y : Fin n → F, f₁ (x - y) * f₂ y := by rfl

/-- Evaluation of `ffNormConv`. -/
@[simp] theorem ffNormConv_apply {F : Type*} [AddGroup F] [Fintype F] {n : ℕ}
    (f₁ f₂ : (Fin n → F) → ℂ) (x : Fin n → F) :
    ffNormConv f₁ f₂ x =
      (Fintype.card F : ℂ) ^ (-(n : ℤ)) * ∑ y : Fin n → F, f₁ (x - y) * f₂ y := by rfl

/-- Normalized convolution expressed as a rescaling of `ffConv`. -/
theorem ffNormConv_eq_scale_ffConv {F : Type*} [AddCommGroup F] [Fintype F] {n : ℕ}
    (f₁ f₂ : (Fin n → F) → ℂ) (x : Fin n → F) :
    ffNormConv f₁ f₂ x = (Fintype.card F : ℂ) ^ (-(n : ℤ)) * ffConv f₁ f₂ x := by
  rw [ffNormConv_apply, ffConv_apply, varietyConv_def]
  congr 1
  exact Fintype.sum_equiv (Equiv.subLeft x) (fun y ↦ f₁ (x - y) * f₂ y)
    (fun k ↦ f₁ k * f₂ (x - k)) fun y ↦ by simp

/-- **Riesz--Thorin interpolation theorem** on finite measure spaces. -/
theorem riesz_thorin_finite {α β : Type*} [Finite α] [Finite β]
    [mα : MeasurableSpace α] [mβ : MeasurableSpace β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    {μ : MeasureTheory.Measure α} {ν : MeasureTheory.Measure β}
    [MeasureTheory.IsFiniteMeasure μ] [MeasureTheory.IsFiniteMeasure ν]
    (T : (α → ℂ) →ₗ[ℂ] (β → ℂ))
    {p₀ p₁ p r₀ r₁ r : ℝ≥0∞} (hr₀ : 1 ≤ r₀) (hr₁ : 1 ≤ r₁)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hr : r⁻¹ = ENNReal.ofReal (1 - θ) * r₀⁻¹ + ENNReal.ofReal θ * r₁⁻¹)
    {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (h₀ : ∀ g : α → ℂ, (MeasureTheory.eLpNorm (T g) r₀ ν).toReal ≤
      M₀ * (MeasureTheory.eLpNorm g p₀ μ).toReal)
    (h₁ : ∀ g : α → ℂ, (MeasureTheory.eLpNorm (T g) r₁ ν).toReal ≤
      M₁ * (MeasureTheory.eLpNorm g p₁ μ).toReal)
    (g : α → ℂ) :
    (MeasureTheory.eLpNorm (T g) r ν).toReal ≤
      M₀ ^ (1 - θ) * M₁ ^ θ * (MeasureTheory.eLpNorm g p μ).toReal :=
  finite_riesz_thorin T hr₀ hr₁ hθ hp hr hM₀ hM₁ h₀ h₁ g

/-- Riesz--Thorin interpolation for `ambientLpNorm` on finite types with counting measure. -/
theorem riesz_thorin_counting {α β : Type*} [Fintype α] [Fintype β]
    (T : (α → ℂ) →ₗ[ℂ] (β → ℂ))
    {p₀ p₁ p r₀ r₁ r : ℝ≥0∞} (hr₀ : 1 ≤ r₀) (hr₁ : 1 ≤ r₁)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hr : r⁻¹ = ENNReal.ofReal (1 - θ) * r₀⁻¹ + ENNReal.ofReal θ * r₁⁻¹)
    {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (h₀ : ∀ g : α → ℂ, ambientLpNorm r₀ (T g) ≤ M₀ * ambientLpNorm p₀ g)
    (h₁ : ∀ g : α → ℂ, ambientLpNorm r₁ (T g) ≤ M₁ * ambientLpNorm p₁ g)
    (g : α → ℂ) :
    ambientLpNorm r (T g) ≤ M₀ ^ (1 - θ) * M₁ ^ θ * ambientLpNorm p g := by
  let _ : MeasurableSpace α := ⊤
  let _ : MeasurableSpace β := ⊤
  have : MeasureTheory.IsFiniteMeasure (MeasureTheory.Measure.count :
      MeasureTheory.Measure α) := ⟨by simp⟩
  have : MeasureTheory.IsFiniteMeasure (MeasureTheory.Measure.count :
      MeasureTheory.Measure β) := ⟨by simp⟩
  simp_rw [ambientLpNorm_eq_toReal_eLpNorm] at h₀ h₁ ⊢
  exact finite_riesz_thorin T hr₀ hr₁ hθ hp hr hM₀ hM₁ h₀ h₁ g

private lemma ambientLpNorm_sum_le {ι α : Type*} [Fintype α] {r : ℝ≥0∞} (hr : 1 ≤ r)
    (s : Finset ι) (f : ι → α → ℂ) :
    ambientLpNorm r (∑ i ∈ s, f i) ≤ ∑ i ∈ s, ambientLpNorm r (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih =>
      rw [Finset.sum_insert hat, Finset.sum_insert hat]
      exact (ambientLpNorm_add_le hr _ _).trans (add_le_add le_rfl ih)

private lemma ambientLpNorm_comp_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (r : ℝ≥0∞) (f : β → ℂ) :
    ambientLpNorm r (fun x ↦ f (e x)) = ambientLpNorm r f := by
  by_cases hr0 : r = 0
  · subst hr0; simp
  · by_cases hrtop : r = ⊤
    · subst hrtop; simp only [ambientLpNorm_top, NNReal.coe_inj]
      refine le_antisymm
        (Finset.sup_le fun x _ ↦ Finset.le_sup (f := fun y ↦ ‖f y‖₊) (Finset.mem_univ (e x)))
        (Finset.sup_le fun y _ ↦ ?_)
      simpa only [Equiv.apply_symm_apply] using
        Finset.le_sup (f := fun x ↦ ‖f (e x)‖₊) (Finset.mem_univ (e.symm y))
    · rw [ambientLpNorm_eq_ffLpNorm hr0 hrtop, ambientLpNorm_eq_ffLpNorm hr0 hrtop,
        ffLpNorm_def, ffLpNorm_def]
      congr 1; exact Fintype.sum_equiv e _ _ fun _ ↦ rfl

private lemma inv_eq_of_toReal_inv_eq {s s₀ s₁ : ℝ≥0∞} (hs : 1 ≤ s) (hs₀ : 1 ≤ s₀) (hs₁ : 1 ≤ s₁)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (h : (s⁻¹).toReal = (1 - θ) * (s₀⁻¹).toReal + θ * (s₁⁻¹).toReal) :
    s⁻¹ = ENNReal.ofReal (1 - θ) * s₀⁻¹ + ENNReal.ofReal θ * s₁⁻¹ := by
  have hne : ∀ {x : ℝ≥0∞}, 1 ≤ x → x⁻¹ ≠ ⊤ := fun hx ↦
    ENNReal.inv_ne_top.mpr (zero_lt_one.trans_le hx).ne'
  rw [← ENNReal.ofReal_toReal (hne hs), ← ENNReal.ofReal_toReal (hne hs₀),
    ← ENNReal.ofReal_toReal (hne hs₁), ← ENNReal.ofReal_mul (sub_nonneg.mpr hθ.2),
    ← ENNReal.ofReal_mul hθ.1,
    ← ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr hθ.2) ENNReal.toReal_nonneg)
      (mul_nonneg hθ.1 ENNReal.toReal_nonneg), h]

private lemma ambientLpNorm_ffConv_one_left {F : Type*} [AddCommGroup F] [Fintype F] {n : ℕ}
    {r : ℝ≥0∞} (hr : 1 ≤ r) (f₁ f₂ : (Fin n → F) → ℂ) :
    ambientLpNorm r (ffConv f₁ f₂) ≤ ambientLpNorm 1 f₁ * ambientLpNorm r f₂ := by
  have hsum : ffConv f₁ f₂ = ∑ k : Fin n → F, (f₁ k) • (fun m ↦ f₂ (m - k)) := by
    ext m
    simp only [ffConv_apply, varietyConv_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hsum]
  calc
    ambientLpNorm r (∑ k : Fin n → F, (f₁ k) • (fun m ↦ f₂ (m - k)))
      ≤ ∑ k : Fin n → F, ambientLpNorm r ((f₁ k) • (fun m ↦ f₂ (m - k))) :=
          ambientLpNorm_sum_le hr Finset.univ _
    _ = ∑ k : Fin n → F, ‖f₁ k‖ * ambientLpNorm r f₂ :=
          Finset.sum_congr rfl fun k _ ↦ by
            rw [ambientLpNorm_smul]
            exact congrArg (‖f₁ k‖ * ·) (ambientLpNorm_comp_equiv (Equiv.subRight k) r f₂)
    _ = ambientLpNorm 1 f₁ * ambientLpNorm r f₂ := by
          rw [← Finset.sum_mul, ambientLpNorm_one]

/-- Endpoint $(1, \infty) \to \infty$ case of Young's convolution inequality on $F^n$. -/
theorem young_conv_one_top {F : Type*} [AddCommGroup F] [Fintype F] {n : ℕ}
    (f₁ f₂ : (Fin n → F) → ℂ) :
    ambientLpNorm ⊤ (ffConv f₁ f₂) ≤ ambientLpNorm 1 f₁ * ambientLpNorm ⊤ f₂ :=
  ambientLpNorm_ffConv_one_left le_top f₁ f₂

/-- **Discrete Young's inequality for convolutions** on $(F^n, dm)$:
for $1 \le p_1, p_2, r \le \infty$ with $1/r + 1 = 1/p_1 + 1/p_2$,
$\|f_1 * f_2\|_{L^r(F^n, dm)} \le \|f_1\|_{L^{p_1}(F^n, dm)}\,\|f_2\|_{L^{p_2}(F^n, dm)}$. -/
theorem young_conv_le {F : Type*} [AddCommGroup F] [Fintype F] {n : ℕ}
    {p₁ p₂ r : ℝ≥0∞} (hp₁ : 1 ≤ p₁) (hp₂ : 1 ≤ p₂) (hr : 1 ≤ r)
    (hexp : (r⁻¹).toReal + 1 = (p₁⁻¹).toReal + (p₂⁻¹).toReal)
    (f₁ f₂ : (Fin n → F) → ℂ) :
    ambientLpNorm r (ffConv f₁ f₂) ≤ ambientLpNorm p₁ f₁ * ambientLpNorm p₂ f₂ := by
  by_cases hp₂top : p₂ = ⊤
  · subst hp₂top
    simp only [ENNReal.inv_top, ENNReal.toReal_zero, add_zero] at hexp
    have hp₁_le1 : (p₁⁻¹).toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top (ENNReal.inv_le_one.mpr hp₁)
    have hr_inv0 : (r⁻¹).toReal = 0 := by linarith [ENNReal.toReal_nonneg (a := r⁻¹)]
    have hp₁_inv1 : (p₁⁻¹).toReal = 1 := by linarith
    have hr_top : r = ⊤ := ENNReal.inv_eq_zero.mp (by
      rw [← ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr (zero_lt_one.trans_le hr).ne'),
        hr_inv0, ENNReal.ofReal_zero])
    have hp₁_one : p₁ = 1 := inv_injective (by
      rw [← ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr (zero_lt_one.trans_le hp₁).ne'),
        hp₁_inv1, ENNReal.ofReal_one, inv_one])
    subst hr_top hp₁_one
    exact young_conv_one_top f₁ f₂
  · have hp₂_inv_pos : 0 < (p₂⁻¹).toReal :=
      ENNReal.toReal_pos (ENNReal.inv_ne_zero.mpr hp₂top)
        (ENNReal.inv_ne_top.mpr (zero_lt_one.trans_le hp₂).ne')
    set p₂' : ℝ≥0∞ := p₂.conjExponent
    have hp₂_conj : p₂.HolderConjugate p₂' := ENNReal.HolderConjugate.conjExponent hp₂
    have hp₂'_ge1 : 1 ≤ p₂' := hp₂_conj.symm.one_le
    have hp₂'_inv : (p₂'⁻¹).toReal = 1 - (p₂⁻¹).toReal := by
      have h := congrArg ENNReal.toReal hp₂_conj.inv_add_inv_eq_one
      rw [ENNReal.toReal_add (ENNReal.inv_ne_top.mpr (zero_lt_one.trans_le hp₂).ne')
        (ENNReal.inv_ne_top.mpr (zero_lt_one.trans_le hp₂'_ge1).ne'), ENNReal.toReal_one] at h
      linarith
    have hp₁_le1 : (p₁⁻¹).toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top (ENNReal.inv_le_one.mpr hp₁)
    let θ : ℝ := 1 - (r⁻¹).toReal / (p₂⁻¹).toReal
    have hθ0 : 0 ≤ θ := sub_nonneg.mpr ((div_le_one hp₂_inv_pos).mpr (by linarith))
    have hθ1 : θ ≤ 1 := by
      dsimp [θ]; linarith [div_nonneg (ENNReal.toReal_nonneg (a := r⁻¹)) hp₂_inv_pos.le]
    have hp_inv_real : (p₁⁻¹).toReal = (1 - θ) * ((1 : ℝ≥0∞)⁻¹).toReal + θ * (p₂'⁻¹).toReal := by
      have hdiv := div_mul_cancel₀ (r⁻¹).toReal hp₂_inv_pos.ne'
      dsimp [θ]; rw [inv_one, ENNReal.toReal_one, hp₂'_inv]; nlinarith
    have hr_inv_real : (r⁻¹).toReal =
        (1 - θ) * (p₂⁻¹).toReal + θ * ((⊤ : ℝ≥0∞)⁻¹).toReal := by
      dsimp [θ]; rw [ENNReal.inv_top, ENNReal.toReal_zero, mul_zero, add_zero, sub_sub_cancel,
        div_mul_cancel₀ _ hp₂_inv_pos.ne']
    have hp_inv := inv_eq_of_toReal_inv_eq hp₁ le_rfl hp₂'_ge1 ⟨hθ0, hθ1⟩ hp_inv_real
    have hr_inv := inv_eq_of_toReal_inv_eq hr hp₂ le_top ⟨hθ0, hθ1⟩ hr_inv_real
    let T : ((Fin n → F) → ℂ) →ₗ[ℂ] ((Fin n → F) → ℂ) := varietyConvRightLinearMap f₂
    have h0 : ∀ g : (Fin n → F) → ℂ,
        ambientLpNorm p₂ (T g) ≤ ambientLpNorm p₂ f₂ * ambientLpNorm 1 g := fun g ↦ by
      dsimp only [T]; rw [varietyConvRightLinearMap_apply, ← ffConv_def, mul_comm]
      exact ambientLpNorm_ffConv_one_left hp₂ g f₂
    have h1 : ∀ g : (Fin n → F) → ℂ,
        ambientLpNorm ⊤ (T g) ≤ ambientLpNorm p₂ f₂ * ambientLpNorm p₂' g := fun g ↦ by
      rw [ambientLpNorm_top_le_iff _ (mul_nonneg (ambientLpNorm_nonneg _ _)
        (ambientLpNorm_nonneg _ _))]
      intro m
      have hrew : T g m = ∑ k : Fin n → F, g k * star (star (f₂ (m - k))) := by
        simp only [T, varietyConvRightLinearMap_apply, varietyConv_def, star_star]
      have hstar : ambientLpNorm p₂ (fun k ↦ star (f₂ (m - k))) ≤ ambientLpNorm p₂ f₂ :=
        (ambientLpNorm_mono_norm p₂ fun k ↦ by rw [Equiv.subLeft_apply, norm_star]).trans_eq
          (ambientLpNorm_comp_equiv (Equiv.subLeft m) p₂ f₂)
      have hle : ‖T g m‖ ≤ ambientLpNorm p₂' g * ambientLpNorm p₂ f₂ := by
        rw [hrew]
        exact (norm_sum_mul_star_le_ambientLpNorm hp₂_conj.symm g _).trans
          (mul_le_mul_of_nonneg_left hstar (ambientLpNorm_nonneg _ _))
      linarith
    have hrt := riesz_thorin_counting T hp₂ le_top ⟨hθ0, hθ1⟩ hp_inv hr_inv
      (ambientLpNorm_nonneg p₂ f₂) (ambientLpNorm_nonneg p₂ f₂) h0 h1 f₁
    have hM : ambientLpNorm p₂ f₂ ^ (1 - θ) * ambientLpNorm p₂ f₂ ^ θ = ambientLpNorm p₂ f₂ := by
      rcases eq_or_lt_of_le (ambientLpNorm_nonneg p₂ f₂) with hz | hp
      · rw [← hz]; by_cases hθz : θ = 0 <;> simp [hθz]
      · rw [← Real.rpow_add hp, sub_add_cancel, Real.rpow_one]
    dsimp only [T] at hrt
    rw [varietyConvRightLinearMap_apply, ← ffConv_def, hM, mul_comm (ambientLpNorm p₂ f₂)] at hrt
    exact hrt

/-- **$RR^*$ identity for a general variety**:
$\|R g\|_{L^2(V, d\sigma_V)}^2 = \sum_{m \in F^n} g(m)\,\overline{R^* R g(m)}$. -/
theorem variety_RR_star_eq {F : Type*} [CommRing F] [Fintype F] {n : ℕ}
    (e : AddChar F ℂ) (V : Finset (Fin n → F)) (g : (Fin n → F) → ℂ) :
    ((varietyLpNorm V 2 (ffDFT e g) ^ 2 : ℝ) : ℂ) =
      ∑ m : Fin n → F, g m * star (varietyExt e V (ffDFT e g) m) := by
  rw [ffDFT_def, varietyLpNorm_two_sq_varietyFourier_eq]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [varietyExt_varietyFourier_eq_varietyConv]

/-- **$RR^*$ convolution identity on the flat disk**:
$\|\widehat{g}\|_{L^2(\mathcal{F}, d\sigma)}^2 = \langle g, g * (d\sigma)^\vee \rangle$. -/
theorem flatDisk_RR_star_conv {F : Type*} [CommRing F] [Fintype F] [DecidableEq F]
    (e : AddChar F ℂ) (d : ℕ) (g : (Fin (2 * d) → F) → ℂ) :
    ((varietyLpNorm (flatDisk F d) 2 (ffDFT e g) ^ 2 : ℝ) : ℂ) =
      ∑ m : Fin (2 * d) → F, g m * star (ffConv g (flatDiskExt e d 1) m) := by
  simpa only [ffDFT_def, ffConv_def, flatDiskExt_def] using
    varietyLpNorm_two_sq_varietyFourier_eq e (flatDisk F d) g

/-- Fourier transform of the surface measure $d\sigma$ on $\mathcal{F} \subset F^{2d}$:
$\widehat{(d\sigma)^\vee}(x) = q^2\,1_{\mathcal{F}}(x)$. -/
theorem ffDFT_flatDisk_surfaceMeasure {F : Type*} [CommRing F] [Fintype F] [DecidableEq F]
    {e : AddChar F ℂ} (he : e.IsPrimitive) {d : ℕ} (hd : 1 ≤ d) (x : Fin (2 * d) → F) :
    ffDFT e (flatDiskExt e d 1) x = (Fintype.card F : ℂ) ^ 2 * indicatorC (flatDisk F d) x := by
  rw [ffDFT_apply, flatDiskExt_def, varietyFourier_varietyExt_one he (flatDisk F d) x,
    card_flatDisk F hd, indicatorC_apply, mul_ite, mul_one, mul_zero]
  split_ifs with hx
  · have hq : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hpow : (Fintype.card F : ℂ) ^ (2 * d) =
        (Fintype.card F : ℂ) ^ 2 * (Fintype.card F : ℂ) ^ (2 * d - 2) := by
      rw [← pow_add]; congr 1; omega
    rw [Nat.cast_pow, hpow, mul_div_cancel_right₀ _ (pow_ne_zero _ hq)]
  · rfl

end HarmonicAnalysisTools

/-! ### 2. Kernel Decomposition and $RR^*$ Reduction -/

section ReductionMainII

/-- Partition piece kernel $K_j = (d\sigma)^\vee \cdot 1_{\Omega_j}$ on $F^{2d}$ for
$j \in \{0, \dots, 5\}$. -/
noncomputable def kernelPiece {F : Type*} [CommRing F] [Fintype F] [DecidableEq F]
    (e : AddChar F ℂ) {d : ℕ} (hd : 1 ≤ d) (j : Fin 6) (m : Fin (2 * d) → F) : ℂ :=
  flatDiskExt e d 1 m * indicatorC (omegaPiece F d hd j) m

/-- Definitional identity for `kernelPiece`. -/
theorem kernelPiece_def {F : Type*} [CommRing F] [Fintype F] [DecidableEq F]
    (e : AddChar F ℂ) {d : ℕ} (hd : 1 ≤ d) (j : Fin 6) :
    kernelPiece e hd j = fun m ↦
      flatDiskExt e d 1 m * indicatorC (omegaPiece F d hd j) m := by rfl

/-- Evaluation of `kernelPiece`. -/
@[simp] theorem kernelPiece_apply {F : Type*} [CommRing F] [Fintype F] [DecidableEq F]
    (e : AddChar F ℂ) {d : ℕ} (hd : 1 ≤ d) (j : Fin 6) (m : Fin (2 * d) → F) :
    kernelPiece e hd j m = flatDiskExt e d 1 m * indicatorC (omegaPiece F d hd j) m := by rfl

/-- $K_0 = \delta_{\mathbf{0}}$ on $F^{2d}$. -/
theorem kernelPiece_zero_eq_deltaZero {F : Type*} [CommRing F] [Fintype F] [DecidableEq F]
    (e : AddChar F ℂ) {d : ℕ} (hd : 1 ≤ d) (m : Fin (2 * d) → F) :
    kernelPiece e hd 0 m = deltaZero m := by
  rw [kernelPiece_apply, omegaPiece_zero]
  by_cases hm : m = 0
  · subst hm
    have h0 : (0 : Fin (2 * d) → F) ∈ omega0 F d hd := (mem_omega0_iff hd 0).mpr rfl
    rw [flatDisk_surfaceFourier_omega0 e hd h0, indicatorC_of_mem h0, mul_one, deltaZero_zero]
  · rw [indicatorC_of_notMem fun h ↦ hm ((mem_omega0_iff hd m).mp h), mul_zero,
      deltaZero_of_ne_zero hm]

/-- $K_1 \equiv 0$ on $F^{2d}$ for any primitive additive character $e$. -/
theorem kernelPiece_one_eq_zero {F : Type*} [CommRing F] [Fintype F] [DecidableEq F]
    {e : AddChar F ℂ} (he : e.IsPrimitive) {d : ℕ} (hd : 1 ≤ d) (m : Fin (2 * d) → F) :
    kernelPiece e hd 1 m = 0 := by
  rw [kernelPiece_apply, omegaPiece_one]
  by_cases hm : m ∈ omega1 F d hd
  · rw [flatDisk_surfaceFourier_omega1 he hd hm, zero_mul]
  · rw [indicatorC_of_notMem hm, mul_zero]

/-- $K_3 \equiv 0$ on $F^{2d}$ for any primitive additive character $e$. -/
theorem kernelPiece_three_eq_zero {F : Type*} [CommRing F] [Fintype F] [DecidableEq F]
    {e : AddChar F ℂ} (he : e.IsPrimitive) {d : ℕ} (hd : 1 ≤ d) (m : Fin (2 * d) → F) :
    kernelPiece e hd 3 m = 0 := by
  rw [kernelPiece_apply, omegaPiece_three]
  by_cases hm : m ∈ omega3 F d hd
  · rw [flatDisk_surfaceFourier_omega3 he hd hm, zero_mul]
  · rw [indicatorC_of_notMem hm, mul_zero]

/-- Pointwise identity $(g * \delta_{\mathbf{0}})(m) = g(m)$. -/
theorem ffConv_deltaZero_apply {F : Type*} [AddGroup F] [Fintype F] [DecidableEq F]
    {n : ℕ} (g : (Fin n → F) → ℂ) (m : Fin n → F) :
    ffConv g deltaZero m = g m := by
  rw [ffConv_apply, varietyConv_def, Finset.sum_eq_single m]
  · simp
  · intro k _ hkm; simp [sub_ne_zero.mpr hkm.symm]
  · intro h; exact absurd (Finset.mem_univ m) h

/-- Function-level identity $g * \delta_{\mathbf{0}} = g$. -/
theorem ffConv_deltaZero {F : Type*} [AddGroup F] [Fintype F] [DecidableEq F]
    {n : ℕ} (g : (Fin n → F) → ℂ) : ffConv g deltaZero = g :=
  funext (ffConv_deltaZero_apply g)

/-- Partition of $(d\sigma)^\vee$ across the six pieces $K_0, \dots, K_5$. -/
theorem flatDiskExt_one_eq_sum_kernelPiece {F : Type*} [CommRing F] [Fintype F] [DecidableEq F]
    (e : AddChar F ℂ) {d : ℕ} (hd : 1 ≤ d) (m : Fin (2 * d) → F) :
    flatDiskExt e d 1 m = ∑ j : Fin 6, kernelPiece e hd j m := by
  simp only [kernelPiece_apply, ← Finset.mul_sum, sum_indicatorC_omegaPiece_eq_one hd m, mul_one]

/-- Reduction $(d\sigma)^\vee = \delta_{\mathbf{0}} + K_2 + K_4 + K_5$. -/
theorem flatDiskExt_one_eq_deltaZero_add {F : Type*} [CommRing F] [Fintype F] [DecidableEq F]
    {e : AddChar F ℂ} (he : e.IsPrimitive) {d : ℕ} (hd : 1 ≤ d) (m : Fin (2 * d) → F) :
    flatDiskExt e d 1 m =
      deltaZero m + kernelPiece e hd 2 m + kernelPiece e hd 4 m + kernelPiece e hd 5 m := by
  rw [flatDiskExt_one_eq_sum_kernelPiece e hd m, Fin.sum_univ_six,
    kernelPiece_zero_eq_deltaZero, kernelPiece_one_eq_zero he, kernelPiece_three_eq_zero he]
  ring

/-- **$RR^*$ decomposition of $\|\widehat{g}\|_{L^2(\mathcal{F}, d\sigma)}^2$**:
$\|\widehat{g}\|_{L^2(\mathcal{F}, d\sigma)}^2 = \|g\|_2^2 +
\sum_{j \in \{2, 4, 5\}} \mathrm{Re}\,\langle g, g * K_j \rangle$. -/
theorem flatDisk_RR_star_decomp {F : Type*} [CommRing F] [Fintype F] [DecidableEq F]
    {e : AddChar F ℂ} (he : e.IsPrimitive) {d : ℕ} (hd : 1 ≤ d)
    (g : (Fin (2 * d) → F) → ℂ) :
    varietyLpNorm (flatDisk F d) 2 (ffDFT e g) ^ 2 =
      ambientLpNorm 2 g ^ 2 +
        (∑ m : Fin (2 * d) → F, g m * star (ffConv g (kernelPiece e hd 2) m)).re +
        (∑ m : Fin (2 * d) → F, g m * star (ffConv g (kernelPiece e hd 4) m)).re +
        (∑ m : Fin (2 * d) → F, g m * star (ffConv g (kernelPiece e hd 5) m)).re := by
  have hconv : ffConv g (flatDiskExt e d 1) =
      g + ffConv g (kernelPiece e hd 2) + ffConv g (kernelPiece e hd 4) +
        ffConv g (kernelPiece e hd 5) := by
    rw [show flatDiskExt e d 1 =
        deltaZero + kernelPiece e hd 2 + kernelPiece e hd 4 + kernelPiece e hd 5 from
      funext fun m ↦ flatDiskExt_one_eq_deltaZero_add he hd m]
    ext m; simp only [ffConv_apply, varietyConv_add_right, Pi.add_apply]
    rw [← ffConv_apply, ffConv_deltaZero_apply]
  have hnorm2 : (∑ m : Fin (2 * d) → F, g m * star (g m)).re = ambientLpNorm 2 g ^ 2 := by
    have hC : ∑ m : Fin (2 * d) → F, g m * star (g m) = ((ambientLpNorm 2 g ^ 2 : ℝ) : ℂ) := by
      rw [ambientLpNorm_two_sq, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    rw [hC, Complex.ofReal_re]
  have hre := congrArg Complex.re (flatDisk_RR_star_conv e d g)
  rw [Complex.ofReal_re, hconv] at hre
  simp only [Pi.add_apply, star_add, mul_add, Finset.sum_add_distrib, Complex.add_re] at hre
  rwa [hnorm2] at hre

/-- General $L^1 \to L^\infty$ convolution bound:
$\|g * K\|_{L^\infty} \le \|K\|_{L^\infty}\,\|g\|_{L^1}$. -/
theorem norm_ffConv_kernel_top_le {F : Type*} [AddCommGroup F] [Fintype F] {n : ℕ}
    (K g : (Fin n → F) → ℂ) :
    ambientLpNorm ⊤ (ffConv g K) ≤ ambientLpNorm ⊤ K * ambientLpNorm 1 g := by
  rw [mul_comm]; exact young_conv_one_top g K

/-- General $L^2 \to L^2$ Fourier multiplier bound:
$\|g * K\|_{L^2} \le \|\widehat{K}\|_{L^\infty}\,\|g\|_{L^2}$. -/
theorem norm_ffConv_kernel_two_le {F : Type*} [CommRing F] [Fintype F] {n : ℕ}
    {e : AddChar F ℂ} (he : e.IsPrimitive) (K g : (Fin n → F) → ℂ) :
    ambientLpNorm 2 (ffConv g K) ≤ ambientLpNorm ⊤ (ffDFT e K) * ambientLpNorm 2 g := by
  have h1 : varietyLpNorm (Finset.univ : Finset (Fin n → F)) 2 (ffDFT e (ffConv g K)) ^ 2 ≤
      (ambientLpNorm ⊤ (ffDFT e K) * ambientLpNorm 2 g) ^ 2 := by
    rw [← plancherel_ffDFT he g, mul_pow, varietyLpNorm_two_sq, varietyLpNorm_two_sq,
      mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    rw [ffDFT_ffConv, norm_mul, mul_pow, mul_comm (‖ffDFT e g x‖ ^ 2)]
    have hbd := norm_le_ambientLpNorm ENNReal.top_ne_zero (ffDFT e K) x
    exact mul_le_mul_of_nonneg_right
      (sq_le_sq' (by linarith [norm_nonneg (ffDFT e K x)]) hbd) (sq_nonneg _)
  rw [← plancherel_ffDFT he (ffConv g K)]
  nlinarith [varietyLpNorm_nonneg (Finset.univ : Finset (Fin n → F)) 2 (ffDFT e (ffConv g K)),
    mul_nonneg (ambientLpNorm_nonneg ⊤ (ffDFT e K)) (ambientLpNorm_nonneg 2 g)]

/-- $L^1 \to L^\infty$ convolution bound specialized to `kernelPiece e hd j`. -/
theorem norm_ffConv_kernelPiece_top_le {F : Type*} [CommRing F] [Fintype F] [DecidableEq F]
    (e : AddChar F ℂ) {d : ℕ} (hd : 1 ≤ d) (j : Fin 6) (g : (Fin (2 * d) → F) → ℂ) :
    ambientLpNorm ⊤ (ffConv g (kernelPiece e hd j)) ≤
      ambientLpNorm ⊤ (kernelPiece e hd j) * ambientLpNorm 1 g :=
  norm_ffConv_kernel_top_le (kernelPiece e hd j) g

/-- $L^2 \to L^2$ Fourier multiplier bound specialized to `kernelPiece e hd j`. -/
theorem norm_ffConv_kernelPiece_two_le {F : Type*} [CommRing F] [Fintype F] [DecidableEq F]
    {e : AddChar F ℂ} (he : e.IsPrimitive) {d : ℕ} (hd : 1 ≤ d) (j : Fin 6)
    (g : (Fin (2 * d) → F) → ℂ) :
    ambientLpNorm 2 (ffConv g (kernelPiece e hd j)) ≤
      ambientLpNorm ⊤ (ffDFT e (kernelPiece e hd j)) * ambientLpNorm 2 g :=
  norm_ffConv_kernel_two_le he (kernelPiece e hd j) g

end ReductionMainII

/-! ### 3. Piecewise Kernel Bounds for $j = 2, 5, 4$ -/

section KernelPieceBounds

/-- Convolution identity $\widehat{K_j}(x) =
q^{-(2d - 2)} \sum_{z \in F^{2d}} 1_{\mathcal{F}}(x - z)\,\widehat{1_{\Omega_j}}(z)$. -/
theorem ffDFT_kernelPiece_eq {F : Type*} [CommRing F] [Fintype F] [DecidableEq F]
    (e : AddChar F ℂ) {d : ℕ} (hd : 1 ≤ d) (j : Fin 6) (x : Fin (2 * d) → F) :
    ffDFT e (kernelPiece e hd j) x =
      (Fintype.card F : ℂ) ^ (-(2 * (d : ℤ) - 2)) *
        ∑ z : Fin (2 * d) → F,
          indicatorC (flatDisk F d) (x - z) * ffDFT e (indicatorC (omegaPiece F d hd j)) z := by
  have hcov :
      ∑ z : Fin (2 * d) → F,
          indicatorC (flatDisk F d) (x - z) * ffDFT e (indicatorC (omegaPiece F d hd j)) z =
        ∑ w : Fin (2 * d) → F,
          indicatorC (flatDisk F d) w * ffDFT e (indicatorC (omegaPiece F d hd j)) (x - w) :=
    Fintype.sum_equiv (Equiv.subLeft x) _ _ fun z ↦ by simp [sub_sub_cancel]
  have hinner :
      ∑ w : Fin (2 * d) → F,
          indicatorC (flatDisk F d) w * ffDFT e (indicatorC (omegaPiece F d hd j)) (x - w) =
        ∑ m : Fin (2 * d) → F,
          (∑ w ∈ flatDisk F d, e (dotProd m w)) *
            indicatorC (omegaPiece F d hd j) m * e (-dotProd m x) := by
    have hsplit : ∀ w : Fin (2 * d) → F,
        indicatorC (flatDisk F d) w * ffDFT e (indicatorC (omegaPiece F d hd j)) (x - w) =
          if w ∈ flatDisk F d then ∑ m : Fin (2 * d) → F,
            indicatorC (omegaPiece F d hd j) m * e (-dotProd m (x - w)) else 0 := fun w ↦ by
      rw [indicatorC_apply, ite_mul, one_mul, zero_mul, ffDFT_apply, varietyFourier_def]
    simp_rw [hsplit, Finset.sum_ite_mem, Finset.univ_inter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hdot : -dotProd m (x - w) = dotProd m w + -dotProd m x := by
      rw [dotProd_sub_right]; ring
    rw [hdot, e.map_add_eq_mul]; ring
  rw [hcov, hinner, Finset.mul_sum, ffDFT_apply, varietyFourier_def]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [kernelPiece_apply, flatDiskExt_apply, varietyExt_def, card_flatDisk F hd, Nat.cast_pow,
    ← zpow_natCast, ← zpow_neg, show -((2 * d - 2 : ℕ) : ℤ) = -(2 * (d : ℤ) - 2) by omega]
  simp_rw [Pi.one_apply, one_mul]
  ring

/-- Normalized convolution form:
$\widehat{K_j}(x) = q^2\,(1_{\mathcal{F}} *_{\mathrm{dx}} \widehat{1_{\Omega_j}})(x)$. -/
theorem ffDFT_kernelPiece_eq_ffNormConv {F : Type*} [CommRing F] [Fintype F] [DecidableEq F]
    (e : AddChar F ℂ) {d : ℕ} (hd : 1 ≤ d) (j : Fin 6) (x : Fin (2 * d) → F) :
    ffDFT e (kernelPiece e hd j) x =
      (Fintype.card F : ℂ) ^ 2 *
        ffNormConv (indicatorC (flatDisk F d))
          (ffDFT e (indicatorC (omegaPiece F d hd j))) x := by
  have hq : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [ffDFT_kernelPiece_eq e hd j x, ffNormConv_apply, ← mul_assoc,
    ← zpow_natCast (Fintype.card F : ℂ) 2, ← zpow_add₀ hq]
  congr 2; push_cast; ring

private lemma ffDFT_indicatorC_factor {F : Type*} [CommRing F] [Fintype F] [DecidableEq F]
    (e : AddChar F ℂ) {d : ℕ} (hd : 1 ≤ d) (E : Finset (Fin (2 * d) → F))
    (P₁ : (Fin (d - 1) → F) → Prop) (P₂ : F → Prop)
    (P₃ : (Fin (d - 1) → F) → Prop) (P₄ : F → Prop)
    [DecidablePred P₁] [DecidablePred P₂] [DecidablePred P₃] [DecidablePred P₄]
    (hE : ∀ m, m ∈ E ↔
      P₁ (flatDiskCoordEquiv F hd m).1.1 ∧ P₂ (flatDiskCoordEquiv F hd m).1.2 ∧
      P₃ (flatDiskCoordEquiv F hd m).2.1 ∧ P₄ (flatDiskCoordEquiv F hd m).2.2)
    (y : Fin (2 * d) → F) :
    ffDFT e (indicatorC E) y =
      (∑ u : Fin (d - 1) → F,
          if P₁ u then e (-dotProd u (flatDiskCoordEquiv F hd y).1.1) else 0) *
      (∑ t : F, if P₂ t then e (-(t * (flatDiskCoordEquiv F hd y).1.2)) else 0) *
      (∑ v : Fin (d - 1) → F,
          if P₃ v then e (-dotProd v (flatDiskCoordEquiv F hd y).2.1) else 0) *
      (∑ s : F, if P₄ s then e (-(s * (flatDiskCoordEquiv F hd y).2.2)) else 0) := by
  let φ := flatDiskCoordEquiv F hd
  rw [ffDFT_apply, varietyFourier_def]
  have heq : ∑ m : Fin (2 * d) → F, indicatorC E m * e (-dotProd m y) =
      ∑ p : ((Fin (d - 1) → F) × F) × ((Fin (d - 1) → F) × F),
        (if P₁ p.1.1 then e (-dotProd p.1.1 (φ y).1.1) else 0) *
        (if P₂ p.1.2 then e (-(p.1.2 * (φ y).1.2)) else 0) *
        (if P₃ p.2.1 then e (-dotProd p.2.1 (φ y).2.1) else 0) *
        (if P₄ p.2.2 then e (-(p.2.2 * (φ y).2.2)) else 0) := by
    refine Fintype.sum_equiv φ _ _ fun m ↦ ?_
    rw [dotProd_flatDiskCoordEquiv hd m y,
      show -(dotProd (φ m).1.1 (φ y).1.1 + (φ m).1.2 * (φ y).1.2 +
          dotProd (φ m).2.1 (φ y).2.1 + (φ m).2.2 * (φ y).2.2) =
        (-dotProd (φ m).1.1 (φ y).1.1) + (-((φ m).1.2 * (φ y).1.2)) +
          (-dotProd (φ m).2.1 (φ y).2.1) + (-((φ m).2.2 * (φ y).2.2)) by ring,
      e.map_add_eq_mul, e.map_add_eq_mul, e.map_add_eq_mul]
    by_cases hm : m ∈ E
    · obtain ⟨h1, h2, h3, h4⟩ := (hE m).mp hm
      rw [indicatorC_of_mem hm, one_mul,
        ite_eq_left h1, ite_eq_left h2, ite_eq_left h3, ite_eq_left h4]
    · rw [indicatorC_of_notMem hm, zero_mul]
      by_cases h1 : P₁ (φ m).1.1
      · rw [ite_eq_left h1]
        by_cases h2 : P₂ (φ m).1.2
        · rw [ite_eq_left h2]
          by_cases h3 : P₃ (φ m).2.1
          · rw [ite_eq_left h3, ite_eq_right fun h4 ↦ hm ((hE m).mpr ⟨h1, h2, h3, h4⟩), mul_zero]
          · rw [ite_eq_right h3, mul_zero, zero_mul]
        · rw [ite_eq_right h2, mul_zero, zero_mul, zero_mul]
      · rw [ite_eq_right h1, zero_mul, zero_mul, zero_mul]
  have hmul : ∀ a b c d : ℂ, a * b * c * d = (a * b) * (c * d) := fun _ _ _ _ ↦ mul_assoc _ _ _
  rw [heq]; simp_rw [hmul]; rw [Fintype.sum_prod_type]
  calc
    ∑ p1 : (Fin (d - 1) → F) × F, ∑ p2 : (Fin (d - 1) → F) × F,
        ((if P₁ p1.1 then e (-dotProd p1.1 (φ y).1.1) else 0) *
          (if P₂ p1.2 then e (-(p1.2 * (φ y).1.2)) else 0)) *
        ((if P₃ p2.1 then e (-dotProd p2.1 (φ y).2.1) else 0) *
          (if P₄ p2.2 then e (-(p2.2 * (φ y).2.2)) else 0))
      = (∑ p1 : (Fin (d - 1) → F) × F,
          (if P₁ p1.1 then e (-dotProd p1.1 (φ y).1.1) else 0) *
          (if P₂ p1.2 then e (-(p1.2 * (φ y).1.2)) else 0)) *
        (∑ p2 : (Fin (d - 1) → F) × F,
          (if P₃ p2.1 then e (-dotProd p2.1 (φ y).2.1) else 0) *
          (if P₄ p2.2 then e (-(p2.2 * (φ y).2.2)) else 0)) := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    _ = _ := by
          rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; rfl

private lemma sum_e_neg_dotProd {F : Type*} [CommRing F] [Fintype F] [DecidableEq F]
    {m : ℕ} {e : AddChar F ℂ} (he : e.IsPrimitive) (a : Fin m → F) :
    ∑ u : Fin m → F, e (-dotProd u a) = (Fintype.card F : ℂ) ^ m * deltaZero a := by
  have hcov : ∑ u : Fin m → F, e (-dotProd u a) = ∑ u : Fin m → F, e (dotProd u (-a)) :=
    Finset.sum_congr rfl fun u _ ↦ by rw [dotProd_neg_right]
  rw [hcov, sum_addChar_dotProd_eq_ite he (-a)]
  by_cases ha : a = 0 <;> simp [ha]

private lemma sum_e_ne_zero {F : Type*} [CommRing F] [Fintype F] [DecidableEq F]
    {e : AddChar F ℂ} (he : e.IsPrimitive) (a : F) :
    ∑ t : F, (if t ≠ 0 then e (-(t * a)) else 0) = (Fintype.card F : ℂ) * deltaZero a - 1 := by
  have hsplit : ∑ t : F, e (-(t * a)) =
      (∑ t : F, if t = 0 then e (-(t * a)) else 0) +
        ∑ t : F, if t ≠ 0 then e (-(t * a)) else 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ ↦ by by_cases ht : t = 0 <;> simp [ht]
  have h0 : (∑ t : F, if t = 0 then e (-(t * a)) else 0) = 1 := by
    rw [Finset.sum_eq_single (0 : F) (fun t _ ht ↦ ite_eq_right_iff.mpr fun h ↦ absurd h ht)
      (by simp)]
    simp
  have hfull : ∑ t : F, e (-(t * a)) = (Fintype.card F : ℂ) * deltaZero a := by
    have hcov : ∑ t : F, e (-(t * a)) = ∑ t : F, e ((-a) * t) :=
      Finset.sum_congr rfl fun t _ ↦ by rw [mul_comm, neg_mul]
    rw [hcov, addChar_orthog_sum he (-a)]; by_cases ha : a = 0 <;> simp [ha]
  rw [hfull, h0] at hsplit; exact eq_sub_of_add_eq' hsplit.symm

private lemma deltaZero_prod_eq {α β : Type*} [Zero α] [Zero β] [DecidableEq α] [DecidableEq β]
    (a : α) (b : β) : deltaZero a * deltaZero b = deltaZero (a, b) := by
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb, Prod.mk_eq_zero]

private lemma flatDiskCoordEquiv_sub {F : Type*} [CommRing F] {d : ℕ} (hd : 1 ≤ d)
    (x z : Fin (2 * d) → F) :
    flatDiskCoordEquiv F hd (x - z) =
      (((flatDiskCoordEquiv F hd x).1.1 - (flatDiskCoordEquiv F hd z).1.1,
        (flatDiskCoordEquiv F hd x).1.2 - (flatDiskCoordEquiv F hd z).1.2),
       ((flatDiskCoordEquiv F hd x).2.1 - (flatDiskCoordEquiv F hd z).2.1,
        (flatDiskCoordEquiv F hd x).2.2 - (flatDiskCoordEquiv F hd z).2.2)) := by
  refine Prod.ext (Prod.ext (funext fun i ↦ ?_) ?_) (Prod.ext (funext fun i ↦ ?_) ?_) <;>
    simp [Pi.sub_apply]

private lemma sum_prod_deltaZero_blocks {F : Type*} [CommRing F] [Fintype F] [DecidableEq F]
    {d : ℕ} (hd : 1 ≤ d) (x : Fin (2 * d) → F) (g : F → F → ℂ) :
    let φ := flatDiskCoordEquiv F hd
    (Fintype.card F : ℂ) ^ (-(2 * (d : ℤ) - 2)) *
        ∑ z : Fin (2 * d) → F,
          indicatorC (flatDisk F d) (x - z) *
            ((Fintype.card F : ℂ) ^ (2 * d - 2) *
              deltaZero ((φ z).1.1, (φ z).2.1) * g (φ z).1.2 (φ z).2.2) =
      ∑ z_d : F, ∑ z2d : F,
        indicatorC (flatDisk F d)
          (φ.symm (((φ x).1.1, (φ x).1.2 - z_d), ((φ x).2.1, (φ x).2.2 - z2d))) *
          g z_d z2d := by
  intro φ
  have hq : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hqpow : (Fintype.card F : ℂ) ^ (-(2 * (d : ℤ) - 2)) *
      (Fintype.card F : ℂ) ^ (2 * d - 2) = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ hq,
      show -(2 * (d : ℤ) - 2) + (2 * d - 2 : ℕ) = 0 by omega, zpow_zero]
  rw [Fintype.sum_equiv φ _ (fun p ↦ indicatorC (flatDisk F d) (x - φ.symm p) *
      ((Fintype.card F : ℂ) ^ (2 * d - 2) * deltaZero (p.1.1, p.2.1) * g p.1.2 p.2.2))
    fun z ↦ by simp only [Equiv.symm_apply_apply]]
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (0 : Fin (d - 1) → F)]
  · have hinner : ∀ z_d : F,
        (∑ v : Fin (d - 1) → F, ∑ z2d : F,
          indicatorC (flatDisk F d) (x - φ.symm ((0, z_d), (v, z2d))) *
            ((Fintype.card F : ℂ) ^ (2 * d - 2) *
              deltaZero ((0 : Fin (d - 1) → F), v) * g z_d z2d)) =
        (Fintype.card F : ℂ) ^ (2 * d - 2) * ∑ z2d : F,
          indicatorC (flatDisk F d)
            (φ.symm (((φ x).1.1, (φ x).1.2 - z_d), ((φ x).2.1, (φ x).2.2 - z2d))) *
            g z_d z2d := fun z_d ↦ by
      rw [Finset.sum_eq_single (0 : Fin (d - 1) → F)]
      · have h00 : ((0 : Fin (d - 1) → F), (0 : Fin (d - 1) → F)) = 0 := rfl
        simp_rw [h00, deltaZero_zero, mul_one,
          mul_left_comm _ ((Fintype.card F : ℂ) ^ (2 * d - 2)), ← Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun z2d _ ↦ ?_
        rw [show x - φ.symm ((0, z_d), (0, z2d)) =
            φ.symm (((φ x).1.1, (φ x).1.2 - z_d), ((φ x).2.1, (φ x).2.2 - z2d)) from
          φ.injective (by
            rw [flatDiskCoordEquiv_sub hd, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
            exact Prod.ext (Prod.ext (sub_zero _) rfl) (Prod.ext (sub_zero _) rfl))]
      · intro v _ hv
        have h0v : ((0 : Fin (d - 1) → F), v) ≠ 0 := fun h ↦ hv (Prod.ext_iff.mp h).2
        simp only [deltaZero_of_ne_zero h0v, mul_zero, zero_mul, Finset.sum_const_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hinner, ← Finset.mul_sum, ← mul_assoc, hqpow, one_mul]
  · intro u _ hu
    have huv : ∀ v : Fin (d - 1) → F, (u, v) ≠ 0 := fun v h ↦ hu (Prod.ext_iff.mp h).1
    simp only [deltaZero_of_ne_zero (huv _), mul_zero, zero_mul, Finset.sum_const_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma norm_sum_indicatorC_one_le {F : Type*} [CommRing F] [Fintype F] [DecidableEq F]
    {d : ℕ} (f : F → Fin (2 * d) → F) :
    ‖∑ z : F, indicatorC (flatDisk F d) (f z)‖ ≤ (Fintype.card F : ℝ) :=
  (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun z _ ↦ by
    rw [indicatorC_apply]; split_ifs <;> simp).trans (by simp))

private lemma norm_sum_indicatorC_two_le {F : Type*} [CommRing F] [Fintype F] [DecidableEq F]
    {d : ℕ} (f : F → F → Fin (2 * d) → F) :
    ‖∑ z₁ : F, ∑ z₂ : F, indicatorC (flatDisk F d) (f z₁ z₂)‖ ≤ (Fintype.card F : ℝ) ^ 2 :=
  (norm_sum_le _ _).trans ((Finset.sum_le_sum fun z₁ _ ↦
    norm_sum_indicatorC_one_le (f z₁)).trans (by simp [sq]))

private lemma interp_kernelPiece_cancel {F : Type*} [CommRing F] [Fintype F]
    {d : ℕ} (hd : 2 ≤ d) (K : (Fin (2 * d) → F) → ℂ) {C a : ℝ} (hC : 1 ≤ C)
    (h₂ : ∀ g : (Fin (2 * d) → F) → ℂ,
      ambientLpNorm 2 (ffConv g K) ≤ C * (Fintype.card F : ℝ) ^ (2 * a) * ambientLpNorm 2 g)
    (h_inf : ∀ g : (Fin (2 * d) → F) → ℂ,
      ambientLpNorm ⊤ (ffConv g K) ≤
        (Fintype.card F : ℝ) ^ (a * (1 - (d : ℝ))) * ambientLpNorm 1 g)
    (g : (Fin (2 * d) → F) → ℂ) :
    ambientLpNorm (ENNReal.ofReal ((2 * (2 * (d : ℝ)) + 4) / (2 * (d : ℝ) - 2)))
        (ffConv g K) ≤
      C * ambientLpNorm (ENNReal.ofReal ((2 * (2 * (d : ℝ)) + 4) / (2 * (d : ℝ) + 6))) g := by
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hq : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  let θ : ℝ := 4 / (2 * (d : ℝ) + 2)
  have hθ0 : 0 ≤ θ := by dsimp [θ]; positivity
  have hθ1 : θ ≤ 1 := by dsimp [θ]; rw [div_le_one (by linarith)]; linarith
  have hp_pos : 0 < (2 * (2 * (d : ℝ)) + 4) / (2 * (d : ℝ) + 6) := by positivity
  have hr_pos : 0 < (2 * (2 * (d : ℝ)) + 4) / (2 * (d : ℝ) - 2) :=
    div_pos (by linarith) (by linarith)
  have hp_ge1 : 1 ≤ ENNReal.ofReal ((2 * (2 * (d : ℝ)) + 4) / (2 * (d : ℝ) + 6)) :=
    ENNReal.one_le_ofReal.mpr (by rw [one_le_div (by linarith)]; linarith)
  have hr_ge1 : 1 ≤ ENNReal.ofReal ((2 * (2 * (d : ℝ)) + 4) / (2 * (d : ℝ) - 2)) :=
    ENNReal.one_le_ofReal.mpr (by rw [one_le_div (by linarith)]; linarith)
  have hp_inv := inv_eq_of_toReal_inv_eq (s₀ := 2) (s₁ := 1) hp_ge1 (by norm_num) le_rfl
    ⟨hθ0, hθ1⟩ (by
      rw [← ENNReal.ofReal_inv_of_pos hp_pos, ENNReal.toReal_ofReal (inv_nonneg.mpr hp_pos.le),
        ENNReal.toReal_inv, ENNReal.toReal_ofNat, inv_one, ENNReal.toReal_one]
      dsimp [θ]
      field_simp [show (2 * (d : ℝ) + 2) ≠ 0 by linarith,
        show (2 * (2 * (d : ℝ)) + 4) ≠ 0 by linarith]; ring)
  have hr_inv := inv_eq_of_toReal_inv_eq (s₀ := 2) (s₁ := ⊤) hr_ge1 (by norm_num) le_top
    ⟨hθ0, hθ1⟩ (by
      rw [← ENNReal.ofReal_inv_of_pos hr_pos, ENNReal.toReal_ofReal (inv_nonneg.mpr hr_pos.le),
        ENNReal.toReal_inv, ENNReal.toReal_ofNat, ENNReal.inv_top, ENNReal.toReal_zero, mul_zero,
        add_zero]
      dsimp [θ]
      field_simp [show (2 * (d : ℝ) + 2) ≠ 0 by linarith,
        show (2 * (2 * (d : ℝ)) + 4) ≠ 0 by linarith]; ring)
  have hrt := riesz_thorin_counting (varietyConvRightLinearMap K) (by norm_num) le_top
    ⟨hθ0, hθ1⟩ hp_inv hr_inv
    (M₀ := C * (Fintype.card F : ℝ) ^ (2 * a))
    (M₁ := (Fintype.card F : ℝ) ^ (a * (1 - (d : ℝ))))
    (by positivity) (by positivity)
    (fun h ↦ by rw [varietyConvRightLinearMap_apply, ← ffConv_def]; exact h₂ h)
    (fun h ↦ by rw [varietyConvRightLinearMap_apply, ← ffConv_def]; exact h_inf h) g
  rw [varietyConvRightLinearMap_apply, ← ffConv_def] at hrt
  have hc : (C * (Fintype.card F : ℝ) ^ (2 * a)) ^ (1 - θ) *
      ((Fintype.card F : ℝ) ^ (a * (1 - (d : ℝ)))) ^ θ ≤ C := by
    have hexp : 2 * a * (1 - θ) + a * (1 - (d : ℝ)) * θ = 0 := by
      dsimp [θ]; field_simp [show (2 * (d : ℝ) + 2) ≠ 0 by linarith]; ring
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hq.le _), ← Real.rpow_mul hq.le,
      ← Real.rpow_mul hq.le, mul_assoc, ← Real.rpow_add hq, hexp, Real.rpow_zero, mul_one]
    exact (Real.rpow_le_rpow_of_exponent_le hC (by linarith)).trans_eq (Real.rpow_one C)
  exact hrt.trans (mul_le_mul_of_nonneg_right hc (ambientLpNorm_nonneg _ _))

/-! #### Case $j = 2$ -/

/-- Pointwise bound on $K_2$: $|K_2(m)| \le q^{1-d}$. -/
theorem norm_kernelPiece_two_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {e : AddChar F ℂ} (he : e.IsPrimitive) {d : ℕ} (hd : 1 ≤ d) (m : Fin (2 * d) → F) :
    ‖kernelPiece e hd 2 m‖ ≤ (Fintype.card F : ℝ) ^ (1 - (d : ℝ)) := by
  rw [kernelPiece_apply, omegaPiece_two]
  by_cases hm : m ∈ omega2 F d hd
  · rw [indicatorC_of_mem hm, mul_one, norm_flatDisk_surfaceFourier_omega2 he hd hm]
  · rw [indicatorC_of_notMem hm, mul_zero, norm_zero]; positivity

/-- Explicit Fourier transform of $1_{\Omega_2}$:
$\widehat{1_{\Omega_2}}(y) = q^{2d-2}\,\delta_0(y_\alpha, y_\beta)\,(q\,\delta_0(y_{2d}) - 1)$. -/
theorem ffDFT_indicatorC_omega2 {F : Type*} [CommRing F] [Fintype F] [DecidableEq F]
    {e : AddChar F ℂ} (he : e.IsPrimitive) {d : ℕ} (hd : 1 ≤ d) (y : Fin (2 * d) → F) :
    ffDFT e (indicatorC (omegaPiece F d hd 2)) y =
      (Fintype.card F : ℂ) ^ (2 * d - 2) *
        deltaZero ((flatDiskCoordEquiv F hd y).1.1, (flatDiskCoordEquiv F hd y).2.1) *
        ((Fintype.card F : ℂ) * deltaZero (flatDiskCoordEquiv F hd y).2.2 - 1) := by
  have hmem : ∀ m, m ∈ omegaPiece F d hd 2 ↔
      True ∧ (flatDiskCoordEquiv F hd m).1.2 = 0 ∧
      True ∧ (flatDiskCoordEquiv F hd m).2.2 ≠ 0 := fun m ↦ by
    rw [omegaPiece_two, mem_omega2_iff]
    simp [flatDiskCoordEquiv_apply_fst_snd, flatDiskCoordEquiv_apply_snd_snd]
  rw [ffDFT_indicatorC_factor e hd (omegaPiece F d hd 2)
    (fun _ ↦ True) (· = 0) (fun _ ↦ True) (· ≠ 0) hmem y]
  simp only [ite_true, sum_e_neg_dotProd he, sum_e_ne_zero he,
    Finset.sum_ite_eq', Finset.mem_univ, neg_zero, zero_mul, e.map_zero_eq_one, mul_one]
  rw [← deltaZero_prod_eq,
    show (Fintype.card F : ℂ) ^ (2 * d - 2) =
      (Fintype.card F : ℂ) ^ (d - 1) * (Fintype.card F : ℂ) ^ (d - 1) by
      rw [← pow_add]; congr 1; omega]
  ring

/-- Explicit expansion of $\widehat{K_2}(x)$ on $F^{2d}$. -/
theorem ffDFT_kernelPiece_two_eq {F : Type*} [CommRing F] [Fintype F] [DecidableEq F]
    {e : AddChar F ℂ} (he : e.IsPrimitive) {d : ℕ} (hd : 1 ≤ d) (x : Fin (2 * d) → F) :
    let φ := flatDiskCoordEquiv F hd
    ffDFT e (kernelPiece e hd 2) x =
      (Fintype.card F : ℂ) *
          (∑ z_d : F, indicatorC (flatDisk F d)
            (φ.symm (((φ x).1.1, (φ x).1.2 - z_d), ((φ x).2.1, (φ x).2.2)))) -
        ∑ z_d : F, ∑ z2d : F, indicatorC (flatDisk F d)
          (φ.symm (((φ x).1.1, (φ x).1.2 - z_d), ((φ x).2.1, (φ x).2.2 - z2d))) := by
  intro φ
  rw [ffDFT_kernelPiece_eq e hd 2 x]
  simp_rw [ffDFT_indicatorC_omega2 he hd]
  rw [sum_prod_deltaZero_blocks hd x fun _ z2d ↦ (Fintype.card F : ℂ) * deltaZero z2d - 1]
  simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z_d _ ↦ ?_
  rw [Finset.sum_eq_single (0 : F)]
  · rw [deltaZero_zero, mul_one, sub_zero, mul_comm]
  · intro b _ hb; rw [deltaZero_of_ne_zero hb, mul_zero, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Uniform $L^\infty$ bound: $|\widehat{K_2}(x)| \le 2 q^2$. -/
theorem norm_ffDFT_kernelPiece_two_le {F : Type*} [CommRing F] [Fintype F] [DecidableEq F]
    {e : AddChar F ℂ} (he : e.IsPrimitive) {d : ℕ} (hd : 1 ≤ d) (x : Fin (2 * d) → F) :
    ‖ffDFT e (kernelPiece e hd 2) x‖ ≤ 2 * (Fintype.card F : ℝ) ^ 2 := by
  rw [ffDFT_kernelPiece_two_eq he hd x]
  have h1 : ‖(Fintype.card F : ℂ) * ∑ z_d : F, indicatorC (flatDisk F d)
      ((flatDiskCoordEquiv F hd).symm (((flatDiskCoordEquiv F hd x).1.1,
        (flatDiskCoordEquiv F hd x).1.2 - z_d), ((flatDiskCoordEquiv F hd x).2.1,
        (flatDiskCoordEquiv F hd x).2.2)))‖ ≤ (Fintype.card F : ℝ) ^ 2 := by
    rw [norm_mul, Complex.norm_natCast, sq]
    exact mul_le_mul_of_nonneg_left (norm_sum_indicatorC_one_le _) (Nat.cast_nonneg _)
  have h2 := norm_sum_indicatorC_two_le fun z_d z2d ↦ (flatDiskCoordEquiv F hd).symm
    (((flatDiskCoordEquiv F hd x).1.1, (flatDiskCoordEquiv F hd x).1.2 - z_d),
     ((flatDiskCoordEquiv F hd x).2.1, (flatDiskCoordEquiv F hd x).2.2 - z2d))
  exact (norm_sub_le _ _).trans (by linarith)

/-- $L^1 \to L^\infty$ estimate: $\|g * K_2\|_{L^\infty} \le q^{1-d}\,\|g\|_{L^1}$. -/
theorem ffConv_kernelPiece_two_L_top_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {e : AddChar F ℂ} (he : e.IsPrimitive) {d : ℕ} (hd : 1 ≤ d) (g : (Fin (2 * d) → F) → ℂ) :
    ambientLpNorm ⊤ (ffConv g (kernelPiece e hd 2)) ≤
      (Fintype.card F : ℝ) ^ (1 - (d : ℝ)) * ambientLpNorm 1 g :=
  (norm_ffConv_kernelPiece_top_le e hd 2 g).trans (mul_le_mul_of_nonneg_right
    ((ambientLpNorm_top_le_iff _ (by positivity)).mpr (norm_kernelPiece_two_le he hd))
    (ambientLpNorm_nonneg _ _))

/-- $L^2 \to L^2$ estimate: $\|g * K_2\|_{L^2} \le 2 q^2\,\|g\|_{L^2}$. -/
theorem ffConv_kernelPiece_two_L2_le {F : Type*} [CommRing F] [Fintype F] [DecidableEq F]
    {e : AddChar F ℂ} (he : e.IsPrimitive) {d : ℕ} (hd : 1 ≤ d) (g : (Fin (2 * d) → F) → ℂ) :
    ambientLpNorm 2 (ffConv g (kernelPiece e hd 2)) ≤
      2 * (Fintype.card F : ℝ) ^ 2 * ambientLpNorm 2 g :=
  (norm_ffConv_kernelPiece_two_le he hd 2 g).trans (mul_le_mul_of_nonneg_right
    ((ambientLpNorm_top_le_iff _ (by positivity)).mpr (norm_ffDFT_kernelPiece_two_le he hd))
    (ambientLpNorm_nonneg _ _))

/-- Bound for $j = 2$: $\|g * K_2\|_{L^{(2n+4)/(n-2)}} \le 2\,\|g\|_{L^{(2n+4)/(n+6)}}$. -/
theorem ffConv_kernelPiece_two_bound {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {e : AddChar F ℂ} (he : e.IsPrimitive) {d : ℕ} (hd : 2 ≤ d) (g : (Fin (2 * d) → F) → ℂ) :
    ambientLpNorm (ENNReal.ofReal ((2 * (2 * (d : ℝ)) + 4) / (2 * (d : ℝ) - 2)))
        (ffConv g (kernelPiece e (by omega : 1 ≤ d) 2)) ≤
      2 * ambientLpNorm (ENNReal.ofReal ((2 * (2 * (d : ℝ)) + 4) / (2 * (d : ℝ) + 6))) g := by
  have hd1 : 1 ≤ d := by omega
  exact interp_kernelPiece_cancel (a := 1) hd (kernelPiece e hd1 2) (by norm_num)
    (fun h ↦ by simpa [Real.rpow_two] using ffConv_kernelPiece_two_L2_le he hd1 h)
    (fun h ↦ by simpa [one_mul] using ffConv_kernelPiece_two_L_top_le he hd1 h) g

/-! #### Case $j = 5$ -/

/-- Pointwise bound on $K_5$: $|K_5(m)| \le q^{1-d}$. -/
theorem norm_kernelPiece_five_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {e : AddChar F ℂ} (he : e.IsPrimitive) {d : ℕ} (hd : 1 ≤ d)
    (m : Fin (2 * d) → F) :
    ‖kernelPiece e hd 5 m‖ ≤ (Fintype.card F : ℝ) ^ (1 - (d : ℝ)) := by
  rw [kernelPiece_apply, omegaPiece_five]
  by_cases hm : m ∈ omega5 F d hd
  · rw [indicatorC_of_mem hm, mul_one, norm_flatDisk_surfaceFourier_omega5 hF he hd hm]
  · rw [indicatorC_of_notMem hm, mul_zero, norm_zero]; positivity

/-- Explicit Fourier transform of $1_{\Omega_5}$: $\widehat{1_{\Omega_5}}(y) =
q^{2d-2}\,\delta_0(y_\alpha, y_\beta)\,(q\,\delta_0(y_d) - 1)\,(q\,\delta_0(y_{2d}) - 1)$. -/
theorem ffDFT_indicatorC_omega5 {F : Type*} [CommRing F] [Fintype F] [DecidableEq F]
    {e : AddChar F ℂ} (he : e.IsPrimitive) {d : ℕ} (hd : 1 ≤ d) (y : Fin (2 * d) → F) :
    ffDFT e (indicatorC (omegaPiece F d hd 5)) y =
      (Fintype.card F : ℂ) ^ (2 * d - 2) *
        deltaZero ((flatDiskCoordEquiv F hd y).1.1, (flatDiskCoordEquiv F hd y).2.1) *
        ((Fintype.card F : ℂ) * deltaZero (flatDiskCoordEquiv F hd y).1.2 - 1) *
        ((Fintype.card F : ℂ) * deltaZero (flatDiskCoordEquiv F hd y).2.2 - 1) := by
  have hmem : ∀ m, m ∈ omegaPiece F d hd 5 ↔
      True ∧ (flatDiskCoordEquiv F hd m).1.2 ≠ 0 ∧
      True ∧ (flatDiskCoordEquiv F hd m).2.2 ≠ 0 := fun m ↦ by
    rw [omegaPiece_five, mem_omega5_iff]
    simp [flatDiskCoordEquiv_apply_fst_snd, flatDiskCoordEquiv_apply_snd_snd]
  rw [ffDFT_indicatorC_factor e hd (omegaPiece F d hd 5)
    (fun _ ↦ True) (· ≠ 0) (fun _ ↦ True) (· ≠ 0) hmem y]
  simp only [ite_true, sum_e_neg_dotProd he, sum_e_ne_zero he]
  rw [← deltaZero_prod_eq,
    show (Fintype.card F : ℂ) ^ (2 * d - 2) =
      (Fintype.card F : ℂ) ^ (d - 1) * (Fintype.card F : ℂ) ^ (d - 1) by
      rw [← pow_add]; congr 1; omega]
  ring

/-- Explicit expansion of $\widehat{K_5}(x)$ on $F^{2d}$. -/
theorem ffDFT_kernelPiece_five_eq {F : Type*} [CommRing F] [Fintype F] [DecidableEq F]
    {e : AddChar F ℂ} (he : e.IsPrimitive) {d : ℕ} (hd : 1 ≤ d) (x : Fin (2 * d) → F) :
    let φ := flatDiskCoordEquiv F hd
    ffDFT e (kernelPiece e hd 5) x =
      (Fintype.card F : ℂ) ^ 2 * indicatorC (flatDisk F d) x -
        (Fintype.card F : ℂ) *
          (∑ z_d : F, indicatorC (flatDisk F d)
            (φ.symm (((φ x).1.1, (φ x).1.2 - z_d), ((φ x).2.1, (φ x).2.2)))) -
        (Fintype.card F : ℂ) *
          (∑ z2d : F, indicatorC (flatDisk F d)
            (φ.symm (((φ x).1.1, (φ x).1.2), ((φ x).2.1, (φ x).2.2 - z2d)))) +
        ∑ z_d : F, ∑ z2d : F, indicatorC (flatDisk F d)
          (φ.symm (((φ x).1.1, (φ x).1.2 - z_d), ((φ x).2.1, (φ x).2.2 - z2d))) := by
  intro φ
  rw [ffDFT_kernelPiece_eq e hd 5 x]
  simp_rw [ffDFT_indicatorC_omega5 he hd,
    mul_assoc ((Fintype.card F : ℂ) ^ (2 * d - 2) * deltaZero _)]
  rw [sum_prod_deltaZero_blocks hd x fun z_d z2d ↦
    ((Fintype.card F : ℂ) * deltaZero z_d - 1) * ((Fintype.card F : ℂ) * deltaZero z2d - 1)]
  simp_rw [show flatDiskCoordEquiv F hd = φ from rfl]
  let F1 : F → F → ℂ := fun z_d z2d ↦ indicatorC (flatDisk F d)
    (φ.symm (((φ x).1.1, (φ x).1.2 - z_d), ((φ x).2.1, (φ x).2.2 - z2d)))
  have hterm : ∀ z_d z2d : F,
      indicatorC (flatDisk F d)
          (φ.symm (((φ x).1.1, (φ x).1.2 - z_d), ((φ x).2.1, (φ x).2.2 - z2d))) *
          (((Fintype.card F : ℂ) * deltaZero z_d - 1) *
            ((Fintype.card F : ℂ) * deltaZero z2d - 1)) =
        (Fintype.card F : ℂ) ^ 2 * (deltaZero z_d * deltaZero z2d * F1 z_d z2d) -
          (Fintype.card F : ℂ) * (deltaZero z2d * F1 z_d z2d) -
          (Fintype.card F : ℂ) * (deltaZero z_d * F1 z_d z2d) + F1 z_d z2d := fun z_d z2d ↦ by
    dsimp only [F1]; ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hs1 : ∑ z_d : F, ∑ z2d : F, deltaZero z_d * deltaZero z2d * F1 z_d z2d =
      indicatorC (flatDisk F d) x := by
    rw [Finset.sum_eq_single (0 : F) (fun b _ hb ↦ by
        simp only [deltaZero_of_ne_zero hb, zero_mul, Finset.sum_const_zero])
        (fun h ↦ absurd (Finset.mem_univ _) h),
      Finset.sum_eq_single (0 : F) (fun b _ hb ↦ by
        simp only [deltaZero_of_ne_zero hb, mul_zero, zero_mul])
        (fun h ↦ absurd (Finset.mem_univ _) h),
      deltaZero_zero, one_mul, one_mul]
    simp only [F1, sub_zero, Prod.mk.eta, Equiv.symm_apply_apply]
  have hs2 : ∑ z_d : F, ∑ z2d : F, deltaZero z2d * F1 z_d z2d = ∑ z_d : F, F1 z_d 0 :=
    Finset.sum_congr rfl fun z_d _ ↦ by
      rw [Finset.sum_eq_single (0 : F) (fun b _ hb ↦ by
          simp only [deltaZero_of_ne_zero hb, zero_mul])
          (fun h ↦ absurd (Finset.mem_univ _) h),
        deltaZero_zero, one_mul]
  have hs3 : ∑ z_d : F, deltaZero z_d * ∑ z2d : F, F1 z_d z2d = ∑ z2d : F, F1 0 z2d := by
    rw [Finset.sum_eq_single (0 : F) (fun b _ hb ↦ by
        simp only [deltaZero_of_ne_zero hb, zero_mul])
        (fun h ↦ absurd (Finset.mem_univ _) h),
      deltaZero_zero, one_mul]
  rw [hs1, hs2, hs3]
  dsimp only [F1]; simp only [sub_zero]

/-- Uniform $L^\infty$ bound: $|\widehat{K_5}(x)| \le 4 q^2$. -/
theorem norm_ffDFT_kernelPiece_five_le {F : Type*} [CommRing F] [Fintype F] [DecidableEq F]
    {e : AddChar F ℂ} (he : e.IsPrimitive) {d : ℕ} (hd : 1 ≤ d) (x : Fin (2 * d) → F) :
    ‖ffDFT e (kernelPiece e hd 5) x‖ ≤ 4 * (Fintype.card F : ℝ) ^ 2 := by
  rw [ffDFT_kernelPiece_five_eq he hd x]
  let φ := flatDiskCoordEquiv F hd
  have h1 : ‖(Fintype.card F : ℂ) ^ 2 * indicatorC (flatDisk F d) x‖ ≤
      (Fintype.card F : ℝ) ^ 2 := by
    rw [norm_mul, norm_pow, Complex.norm_natCast]
    have hi : ‖indicatorC (flatDisk F d) x‖ ≤ 1 := by rw [indicatorC_apply]; split_ifs <;> simp
    simpa using mul_le_mul_of_nonneg_left hi (sq_nonneg _)
  have h2 : ‖(Fintype.card F : ℂ) * ∑ z_d : F, indicatorC (flatDisk F d)
      (φ.symm (((φ x).1.1, (φ x).1.2 - z_d), ((φ x).2.1, (φ x).2.2)))‖ ≤
      (Fintype.card F : ℝ) ^ 2 := by
    rw [norm_mul, Complex.norm_natCast, sq]
    exact mul_le_mul_of_nonneg_left (norm_sum_indicatorC_one_le _) (Nat.cast_nonneg _)
  have h3 : ‖(Fintype.card F : ℂ) * ∑ z2d : F, indicatorC (flatDisk F d)
      (φ.symm (((φ x).1.1, (φ x).1.2), ((φ x).2.1, (φ x).2.2 - z2d)))‖ ≤
      (Fintype.card F : ℝ) ^ 2 := by
    rw [norm_mul, Complex.norm_natCast, sq]
    exact mul_le_mul_of_nonneg_left (norm_sum_indicatorC_one_le _) (Nat.cast_nonneg _)
  have h4 := norm_sum_indicatorC_two_le fun z_d z2d ↦
    φ.symm (((φ x).1.1, (φ x).1.2 - z_d), ((φ x).2.1, (φ x).2.2 - z2d))
  linarith [(norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
    (add_le_add ((norm_sub_le _ _).trans (add_le_add h1 h2)) h3)) h4)]

/-- $L^1 \to L^\infty$ estimate: $\|g * K_5\|_{L^\infty} \le q^{1-d}\,\|g\|_{L^1}$. -/
theorem ffConv_kernelPiece_five_L_top_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {e : AddChar F ℂ} (he : e.IsPrimitive) {d : ℕ} (hd : 1 ≤ d)
    (g : (Fin (2 * d) → F) → ℂ) :
    ambientLpNorm ⊤ (ffConv g (kernelPiece e hd 5)) ≤
      (Fintype.card F : ℝ) ^ (1 - (d : ℝ)) * ambientLpNorm 1 g :=
  (norm_ffConv_kernelPiece_top_le e hd 5 g).trans (mul_le_mul_of_nonneg_right
    ((ambientLpNorm_top_le_iff _ (by positivity)).mpr (norm_kernelPiece_five_le hF he hd))
    (ambientLpNorm_nonneg _ _))

/-- $L^2 \to L^2$ estimate: $\|g * K_5\|_{L^2} \le 4 q^2\,\|g\|_{L^2}$. -/
theorem ffConv_kernelPiece_five_L2_le {F : Type*} [CommRing F] [Fintype F] [DecidableEq F]
    {e : AddChar F ℂ} (he : e.IsPrimitive) {d : ℕ} (hd : 1 ≤ d) (g : (Fin (2 * d) → F) → ℂ) :
    ambientLpNorm 2 (ffConv g (kernelPiece e hd 5)) ≤
      4 * (Fintype.card F : ℝ) ^ 2 * ambientLpNorm 2 g :=
  (norm_ffConv_kernelPiece_two_le he hd 5 g).trans (mul_le_mul_of_nonneg_right
    ((ambientLpNorm_top_le_iff _ (by positivity)).mpr (norm_ffDFT_kernelPiece_five_le he hd))
    (ambientLpNorm_nonneg _ _))

/-- Bound for $j = 5$: $\|g * K_5\|_{L^{(2n+4)/(n-2)}} \le 4\,\|g\|_{L^{(2n+4)/(n+6)}}$. -/
theorem ffConv_kernelPiece_five_bound {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {e : AddChar F ℂ} (he : e.IsPrimitive) {d : ℕ} (hd : 2 ≤ d)
    (g : (Fin (2 * d) → F) → ℂ) :
    ambientLpNorm (ENNReal.ofReal ((2 * (2 * (d : ℝ)) + 4) / (2 * (d : ℝ) - 2)))
        (ffConv g (kernelPiece e (by omega : 1 ≤ d) 5)) ≤
      4 * ambientLpNorm (ENNReal.ofReal ((2 * (2 * (d : ℝ)) + 4) / (2 * (d : ℝ) + 6))) g := by
  have hd1 : 1 ≤ d := by omega
  exact interp_kernelPiece_cancel (a := 1) hd (kernelPiece e hd1 5) (by norm_num)
    (fun h ↦ by simpa [Real.rpow_two] using ffConv_kernelPiece_five_L2_le he hd1 h)
    (fun h ↦ by simpa [one_mul] using ffConv_kernelPiece_five_L_top_le hF he hd1 h) g

/-! #### Case $j = 4$ -/

/-- Pointwise bound on $K_4$: $|K_4(m)| \le q^{(1-d)/2}$. -/
theorem norm_kernelPiece_four_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {e : AddChar F ℂ} (he : e.IsPrimitive) {d : ℕ} (hd : 1 ≤ d)
    (m : Fin (2 * d) → F) :
    ‖kernelPiece e hd 4 m‖ ≤ (Fintype.card F : ℝ) ^ ((1 - (d : ℝ)) / 2) := by
  rw [kernelPiece_apply, omegaPiece_four]
  by_cases hm : m ∈ omega4 F d hd
  · rw [indicatorC_of_mem hm, mul_one, norm_flatDisk_surfaceFourier_omega4 hF he hd hm]
  · rw [indicatorC_of_notMem hm, mul_zero, norm_zero]; positivity

/-- Explicit Fourier transform of $1_{\Omega_4}$:
$\widehat{1_{\Omega_4}}(y) = q^{d-1}\,\delta_0(y_1, \dots, y_{d-1})\,(q\,\delta_0(y_d) - 1)$. -/
theorem ffDFT_indicatorC_omega4 {F : Type*} [CommRing F] [Fintype F] [DecidableEq F]
    {e : AddChar F ℂ} (he : e.IsPrimitive) {d : ℕ} (hd : 1 ≤ d) (y : Fin (2 * d) → F) :
    ffDFT e (indicatorC (omegaPiece F d hd 4)) y =
      (Fintype.card F : ℂ) ^ (d - 1) *
        deltaZero (flatDiskCoordEquiv F hd y).1.1 *
        ((Fintype.card F : ℂ) * deltaZero (flatDiskCoordEquiv F hd y).1.2 - 1) := by
  have hmem : ∀ m, m ∈ omegaPiece F d hd 4 ↔
      True ∧ (flatDiskCoordEquiv F hd m).1.2 ≠ 0 ∧
      (flatDiskCoordEquiv F hd m).2.1 = 0 ∧ (flatDiskCoordEquiv F hd m).2.2 = 0 := fun m ↦ by
    rw [omegaPiece_four, mem_omega4_iff]
    simp only [flatDiskCoordEquiv_apply_fst_snd, flatDiskCoordEquiv_apply_snd_fst,
      flatDiskCoordEquiv_apply_snd_snd, funext_iff, Pi.zero_apply]
    tauto
  rw [ffDFT_indicatorC_factor e hd (omegaPiece F d hd 4)
    (fun _ ↦ True) (· ≠ 0) (· = 0) (· = 0) hmem y]
  simp only [ite_true, sum_e_neg_dotProd he, sum_e_ne_zero he,
    Finset.sum_ite_eq', Finset.mem_univ, dotProd_zero_left, neg_zero, zero_mul,
    e.map_zero_eq_one, mul_one]

/-- Fiber expansion of $\widehat{K_4}(x)$ on $F^{2d}$. -/
theorem ffDFT_kernelPiece_four_eq {F : Type*} [CommRing F] [Fintype F] [DecidableEq F]
    {e : AddChar F ℂ} (he : e.IsPrimitive) {d : ℕ} (hd : 1 ≤ d) (x : Fin (2 * d) → F) :
    let φ := flatDiskCoordEquiv F hd
    ffDFT e (kernelPiece e hd 4) x =
      (Fintype.card F : ℂ) ^ (-(d - 1 : ℤ)) *
        ((Fintype.card F : ℂ) *
            (∑ q2 : (Fin (d - 1) → F) × F, indicatorC (flatDisk F d)
              (φ.symm (((φ x).1.1, (φ x).1.2), q2))) -
          ∑ z_d : F, ∑ q2 : (Fin (d - 1) → F) × F, indicatorC (flatDisk F d)
            (φ.symm (((φ x).1.1, z_d), q2))) := by
  intro φ
  have hq : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hqpow : (Fintype.card F : ℂ) ^ (-(2 * (d : ℤ) - 2)) *
      (Fintype.card F : ℂ) ^ (d - 1) = (Fintype.card F : ℂ) ^ (-(d - 1 : ℤ)) := by
    rw [← zpow_natCast, ← zpow_add₀ hq]; congr 1; omega
  rw [ffDFT_kernelPiece_eq e hd 4 x]
  simp_rw [ffDFT_indicatorC_omega4 he hd, show flatDiskCoordEquiv F hd = φ from rfl]
  rw [Fintype.sum_equiv φ _ (fun p ↦ indicatorC (flatDisk F d) (x - φ.symm p) *
      ((Fintype.card F : ℂ) ^ (d - 1) * deltaZero p.1.1 *
        ((Fintype.card F : ℂ) * deltaZero p.1.2 - 1)))
    fun z ↦ by simp only [Equiv.symm_apply_apply]]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  dsimp only
  rw [Finset.sum_eq_single (0 : Fin (d - 1) → F)]
  · simp_rw [deltaZero_zero, mul_one, mul_left_comm _ ((Fintype.card F : ℂ) ^ (d - 1)),
      ← Finset.mul_sum, ← mul_assoc, hqpow]
    congr 1
    have hcov :
        (∑ y_d : F, ∑ y2 : (Fin (d - 1) → F) × F,
            indicatorC (flatDisk F d) (x - φ.symm ((0, y_d), y2)) *
              ((Fintype.card F : ℂ) * deltaZero y_d - 1)) =
          ∑ z_d : F, ∑ q2 : (Fin (d - 1) → F) × F,
            indicatorC (flatDisk F d) (φ.symm (((φ x).1.1, z_d), q2)) *
              ((Fintype.card F : ℂ) * deltaZero ((φ x).1.2 - z_d) - 1) := by
      refine Fintype.sum_equiv (Equiv.subLeft (φ x).1.2) _ _ fun y_d ↦
        Fintype.sum_equiv (Equiv.subLeft (φ x).2) _ _ fun y2 ↦ ?_
      have hsub : x - φ.symm ((0, y_d), y2) =
          φ.symm (((φ x).1.1, (φ x).1.2 - y_d), (φ x).2 - y2) :=
        φ.injective (by
          rw [flatDiskCoordEquiv_sub hd, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
          exact Prod.ext (Prod.ext (sub_zero _) rfl) (Prod.ext rfl rfl))
      rw [hsub]; simp only [Equiv.subLeft_apply, sub_sub_cancel]
    rw [hcov]
    simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_eq_single (φ x).1.2]
    · rw [sub_self, deltaZero_zero, mul_one, ← Finset.sum_mul, mul_comm]
    · intro z_d _ hz
      simp only [deltaZero_of_ne_zero (sub_ne_zero.mpr hz.symm), mul_zero,
        Finset.sum_const_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro u _ hu
    simp only [deltaZero_of_ne_zero hu, mul_zero, zero_mul, Finset.sum_const_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Uniform $L^\infty$ bound via fiber counting on $z_d$ and $z_{2d} = \alpha \cdot \beta$:
$|\widehat{K_4}(x)| \le 2 q$. -/
theorem norm_ffDFT_kernelPiece_four_le {F : Type*} [CommRing F] [Fintype F] [DecidableEq F]
    {e : AddChar F ℂ} (he : e.IsPrimitive) {d : ℕ} (hd : 1 ≤ d) (x : Fin (2 * d) → F) :
    ‖ffDFT e (kernelPiece e hd 4) x‖ ≤ 2 * (Fintype.card F : ℝ) := by
  let φ := flatDiskCoordEquiv F hd
  let α : Fin (d - 1) → F := (φ x).1.1
  have hmem : ∀ (z_d : F) (β : Fin (d - 1) → F) (z2d : F),
      φ.symm ((α, z_d), (β, z2d)) ∈ flatDisk F d ↔
        z_d = dotProd α α ∧ z2d = dotProd α β := fun z_d β z2d ↦ by
    dsimp only [φ]; rw [mem_flatDisk_iff hd]
    simp only [flatDiskCoordEquiv_symm_apply_fst_snd, flatDiskCoordEquiv_symm_apply_fst_fst,
      flatDiskCoordEquiv_symm_apply_snd_snd, flatDiskCoordEquiv_symm_apply_snd_fst,
      dotProd_def, sq]
  have hfiber1 : ∀ z_d : F,
      ‖∑ q2 : (Fin (d - 1) → F) × F, indicatorC (flatDisk F d) (φ.symm ((α, z_d), q2))‖ ≤
        (Fintype.card F : ℝ) ^ (d - 1) := fun z_d ↦ by
    rw [Fintype.sum_prod_type]
    calc
      ‖∑ β : Fin (d - 1) → F, ∑ z2d : F,
          indicatorC (flatDisk F d) (φ.symm ((α, z_d), (β, z2d)))‖
        ≤ ∑ β : Fin (d - 1) → F, ‖∑ z2d : F,
            indicatorC (flatDisk F d) (φ.symm ((α, z_d), (β, z2d)))‖ := norm_sum_le _ _
      _ ≤ ∑ _β : Fin (d - 1) → F, (1 : ℝ) := Finset.sum_le_sum fun β _ ↦ by
          rw [Finset.sum_eq_single (dotProd α β)]
          · rw [indicatorC_apply]; split_ifs <;> simp
          · intro z2d _ hz; rw [indicatorC_of_notMem fun h ↦ hz ((hmem z_d β z2d).mp h).2]
          · simp
      _ = (Fintype.card F : ℝ) ^ (d - 1) := by simp
  have hfiber2 :
      ‖∑ z_d : F, ∑ q2 : (Fin (d - 1) → F) × F,
          indicatorC (flatDisk F d) (φ.symm ((α, z_d), q2))‖ ≤
        (Fintype.card F : ℝ) ^ (d - 1) := by
    rw [Finset.sum_eq_single (dotProd α α)]
    · exact hfiber1 (dotProd α α)
    · intro z_d _ hz
      refine Finset.sum_eq_zero fun q2 _ ↦ ?_
      rw [indicatorC_of_notMem]; have h' := hmem z_d q2.1 q2.2
      simp only [Prod.mk.eta] at h'; rw [h']; exact fun h ↦ hz h.1
    · simp
  rw [ffDFT_kernelPiece_four_eq he hd x, norm_mul, norm_zpow, Complex.norm_natCast]
  have hq : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  have hq1 : (1 : ℝ) ≤ Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hmul : ‖(Fintype.card F : ℂ) * ∑ q2 : (Fin (d - 1) → F) × F,
        indicatorC (flatDisk F d) (φ.symm ((α, (φ x).1.2), q2))‖ ≤
      (Fintype.card F : ℝ) * (Fintype.card F : ℝ) ^ (d - 1) := by
    rw [norm_mul, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (hfiber1 (φ x).1.2) hq.le
  have hsub : ‖(Fintype.card F : ℂ) * ∑ q2 : (Fin (d - 1) → F) × F,
        indicatorC (flatDisk F d) (φ.symm ((α, (φ x).1.2), q2)) -
      ∑ z_d : F, ∑ q2 : (Fin (d - 1) → F) × F,
        indicatorC (flatDisk F d) (φ.symm ((α, z_d), q2))‖ ≤
      ((Fintype.card F : ℝ) + 1) * (Fintype.card F : ℝ) ^ (d - 1) :=
    (norm_sub_le _ _).trans (by linarith [add_le_add hmul hfiber2])
  calc
    (Fintype.card F : ℝ) ^ (-(d - 1 : ℤ)) * ‖_ - _‖
      ≤ (Fintype.card F : ℝ) ^ (-(d - 1 : ℤ)) *
          (((Fintype.card F : ℝ) + 1) * (Fintype.card F : ℝ) ^ (d - 1)) :=
          mul_le_mul_of_nonneg_left hsub (zpow_nonneg hq.le _)
    _ = (Fintype.card F : ℝ) + 1 := by
        rw [zpow_neg, show (d : ℤ) - 1 = ((d - 1 : ℕ) : ℤ) by omega, zpow_natCast, mul_left_comm,
          inv_mul_cancel₀ (pow_ne_zero _ hq.ne'), mul_one]
    _ ≤ 2 * (Fintype.card F : ℝ) := by linarith

/-- $L^1 \to L^\infty$ estimate: $\|g * K_4\|_{L^\infty} \le q^{(1-d)/2}\,\|g\|_{L^1}$. -/
theorem ffConv_kernelPiece_four_L_top_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {e : AddChar F ℂ} (he : e.IsPrimitive) {d : ℕ} (hd : 1 ≤ d)
    (g : (Fin (2 * d) → F) → ℂ) :
    ambientLpNorm ⊤ (ffConv g (kernelPiece e hd 4)) ≤
      (Fintype.card F : ℝ) ^ ((1 - (d : ℝ)) / 2) * ambientLpNorm 1 g :=
  (norm_ffConv_kernelPiece_top_le e hd 4 g).trans (mul_le_mul_of_nonneg_right
    ((ambientLpNorm_top_le_iff _ (by positivity)).mpr (norm_kernelPiece_four_le hF he hd))
    (ambientLpNorm_nonneg _ _))

/-- $L^2 \to L^2$ estimate: $\|g * K_4\|_{L^2} \le 2 q\,\|g\|_{L^2}$. -/
theorem ffConv_kernelPiece_four_L2_le {F : Type*} [CommRing F] [Fintype F] [DecidableEq F]
    {e : AddChar F ℂ} (he : e.IsPrimitive) {d : ℕ} (hd : 1 ≤ d) (g : (Fin (2 * d) → F) → ℂ) :
    ambientLpNorm 2 (ffConv g (kernelPiece e hd 4)) ≤
      2 * (Fintype.card F : ℝ) * ambientLpNorm 2 g :=
  (norm_ffConv_kernelPiece_two_le he hd 4 g).trans (mul_le_mul_of_nonneg_right
    ((ambientLpNorm_top_le_iff _ (by positivity)).mpr (norm_ffDFT_kernelPiece_four_le he hd))
    (ambientLpNorm_nonneg _ _))

/-- Bound for $j = 4$: $\|g * K_4\|_{L^{(2n+4)/(n-2)}} \le 2\,\|g\|_{L^{(2n+4)/(n+6)}}$. -/
theorem ffConv_kernelPiece_four_bound {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {e : AddChar F ℂ} (he : e.IsPrimitive) {d : ℕ} (hd : 2 ≤ d)
    (g : (Fin (2 * d) → F) → ℂ) :
    ambientLpNorm (ENNReal.ofReal ((2 * (2 * (d : ℝ)) + 4) / (2 * (d : ℝ) - 2)))
        (ffConv g (kernelPiece e (by omega : 1 ≤ d) 4)) ≤
      2 * ambientLpNorm (ENNReal.ofReal ((2 * (2 * (d : ℝ)) + 4) / (2 * (d : ℝ) + 6))) g := by
  have hd1 : 1 ≤ d := by omega
  exact interp_kernelPiece_cancel (a := (1 / 2 : ℝ)) hd (kernelPiece e hd1 4) (by norm_num)
    (fun h ↦ by simpa [Real.rpow_one] using ffConv_kernelPiece_four_L2_le he hd1 h)
    (fun h ↦ by
      rw [show (1 / 2 : ℝ) * (1 - (d : ℝ)) = (1 - (d : ℝ)) / 2 by ring]
      exact ffConv_kernelPiece_four_L_top_le hF he hd1 h) g

end KernelPieceBounds

/-! ### 4. Main Theorems, Sharpness, and Non-Vacuity Witnesses -/

section MainTheoremsAndSharpness

private lemma flatDisk_sharp_exponents_holder {d : ℕ} (hd : 2 ≤ d) :
    let p : ℝ≥0∞ := ENNReal.ofReal ((2 * (2 * (d : ℝ)) + 4) / (2 * (d : ℝ) + 6))
    let r : ℝ≥0∞ := ENNReal.ofReal ((2 * (2 * (d : ℝ)) + 4) / (2 * (d : ℝ) - 2))
    1 ≤ p ∧ p ≤ 2 ∧ 1 ≤ r ∧ p.HolderConjugate r := by
  intro p r
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hp_pos : 0 < (2 * (2 * (d : ℝ)) + 4) / (2 * (d : ℝ) + 6) := by positivity
  have hr_pos : 0 < (2 * (2 * (d : ℝ)) + 4) / (2 * (d : ℝ) - 2) :=
    div_pos (by linarith) (by linarith)
  have hp1 : 1 ≤ p := ENNReal.one_le_ofReal.mpr (by rw [one_le_div (by linarith)]; linarith)
  have hp2 : p ≤ 2 := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact ENNReal.ofReal_le_ofReal (by rw [div_le_iff₀ (by linarith)]; linarith)
  have hr1 : 1 ≤ r := ENNReal.one_le_ofReal.mpr (by rw [one_le_div (by linarith)]; linarith)
  have hconj : p.HolderConjugate r := by
    dsimp [p, r]
    rw [ENNReal.holderConjugate_iff, ← ENNReal.ofReal_inv_of_pos hp_pos,
      ← ENNReal.ofReal_inv_of_pos hr_pos,
      ← ENNReal.ofReal_add (inv_nonneg.mpr hp_pos.le) (inv_nonneg.mpr hr_pos.le),
      show ((2 * (2 * (d : ℝ)) + 4) / (2 * (d : ℝ) + 6))⁻¹ +
        ((2 * (2 * (d : ℝ)) + 4) / (2 * (d : ℝ) - 2))⁻¹ = 1 by
        field_simp [show (2 * (2 * (d : ℝ)) + 4) ≠ 0 by linarith]; ring,
      ENNReal.ofReal_one]
  exact ⟨hp1, hp2, hr1, hconj⟩

/-- **Dual sharp $L^2$ restriction theorem** ($d \ge 2$, $n = 2d$, $\mathrm{char}\,F \ne 2$):
$\|\widehat{g}\|_{L^2(\mathcal{F}, d\sigma)} \le 3\,\|g\|_{L^{(2n+4)/(n+6)}(F^n, dm)}$. -/
theorem flatDisk_restriction_L2 {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {e : AddChar F ℂ} (he : e.IsPrimitive) {d : ℕ} (hd : 2 ≤ d)
    (g : (Fin (2 * d) → F) → ℂ) :
    varietyLpNorm (flatDisk F d) 2 (ffDFT e g) ≤
      3 * ambientLpNorm (ENNReal.ofReal ((2 * (2 * (d : ℝ)) + 4) / (2 * (d : ℝ) + 6))) g := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨hp1, hp2, _, hconj⟩ := flatDisk_sharp_exponents_holder hd
  let p : ℝ≥0∞ := ENNReal.ofReal ((2 * (2 * (d : ℝ)) + 4) / (2 * (d : ℝ) + 6))
  let r : ℝ≥0∞ := ENNReal.ofReal ((2 * (2 * (d : ℝ)) + 4) / (2 * (d : ℝ) - 2))
  have h2_sq : ambientLpNorm 2 g ^ 2 ≤ ambientLpNorm p g ^ 2 :=
    sq_le_sq' (by linarith [ambientLpNorm_nonneg 2 g, ambientLpNorm_nonneg p g])
      (ambientLpNorm_anti_exp hp1 hp2 g)
  have hpiece : ∀ (j : Fin 6) (C : ℝ),
      (ambientLpNorm r (ffConv g (kernelPiece e hd1 j)) ≤ C * ambientLpNorm p g) →
      (∑ m : Fin (2 * d) → F, g m * star (ffConv g (kernelPiece e hd1 j) m)).re ≤
        C * ambientLpNorm p g ^ 2 := fun j C hC ↦ by
    calc
      (∑ m : Fin (2 * d) → F, g m * star (ffConv g (kernelPiece e hd1 j) m)).re
        ≤ ‖∑ m : Fin (2 * d) → F, g m * star (ffConv g (kernelPiece e hd1 j) m)‖ :=
          Complex.re_le_norm _
      _ ≤ ambientLpNorm p g * ambientLpNorm r (ffConv g (kernelPiece e hd1 j)) :=
          norm_sum_mul_star_le_ambientLpNorm hconj g _
      _ ≤ ambientLpNorm p g * (C * ambientLpNorm p g) :=
          mul_le_mul_of_nonneg_left hC (ambientLpNorm_nonneg _ _)
      _ = C * ambientLpNorm p g ^ 2 := by ring
  have hsq : varietyLpNorm (flatDisk F d) 2 (ffDFT e g) ^ 2 ≤ (3 * ambientLpNorm p g) ^ 2 := by
    rw [flatDisk_RR_star_decomp he hd1 g]
    linarith [h2_sq, hpiece 2 2 (ffConv_kernelPiece_two_bound he hd g),
      hpiece 4 2 (ffConv_kernelPiece_four_bound hF he hd g),
      hpiece 5 4 (ffConv_kernelPiece_five_bound hF he hd g)]
  nlinarith [varietyLpNorm_nonneg (flatDisk F d) 2 (ffDFT e g),
    mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (ambientLpNorm_nonneg p g)]

/-- Best-constant dual $L^2$ restriction bound: $R_{\mathcal{F}}(\frac{2n+4}{n+6} \to 2) \le 3$. -/
theorem flatDisk_restriction_L2_r {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {e : AddChar F ℂ} (he : e.IsPrimitive) {d : ℕ} (hd : 2 ≤ d) :
    flatDiskR e d (ENNReal.ofReal ((2 * (2 * (d : ℝ)) + 4) / (2 * (d : ℝ) + 6))) 2 ≤ 3 := by
  obtain ⟨hp1, _, _, _⟩ := flatDisk_sharp_exponents_holder hd
  rw [flatDiskR_def, restrictionBestConst_le_iff e (flatDisk F d) hp1 (by norm_num) (by norm_num)]
  intro g; rw [← ffDFT_def]; exact flatDisk_restriction_L2 hF he hd g

/-- **Sharp $L^2 \to L^r$ extension theorem** ($d \ge 2$, $n = 2d$, $\mathrm{char}\,F \ne 2$):
$R^*_{\mathcal{F}}(2 \to \frac{2n + 4}{n - 2}) \le 3$. -/
theorem flatDisk_sharp_L2_extension {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {e : AddChar F ℂ} (he : e.IsPrimitive) {d : ℕ} (hd : 2 ≤ d) :
    flatDiskRStar e d 2 (ENNReal.ofReal ((2 * (2 * (d : ℝ)) + 4) / (2 * (d : ℝ) - 2))) ≤ 3 := by
  obtain ⟨_, _, _, hconj⟩ := flatDisk_sharp_exponents_holder hd
  rw [flatDiskRStar_eq_flatDiskR e d ENNReal.HolderConjugate.instTwoTwo hconj.symm]
  exact flatDisk_restriction_L2_r hF he hd

/-- Dimension form: $R^*_{\mathcal{F}}(2 \to \frac{2d + 2}{d - 1}) \le 3$ for $d \ge 2$. -/
theorem flatDisk_sharp_L2_extension_dim {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {e : AddChar F ℂ} (he : e.IsPrimitive) {d : ℕ} (hd : 2 ≤ d) :
    flatDiskRStar e d 2 (ENNReal.ofReal ((2 * (d : ℝ) + 2) / ((d : ℝ) - 1))) ≤ 3 := by
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  rw [show (2 * (d : ℝ) + 2) / ((d : ℝ) - 1) =
      (2 * (2 * (d : ℝ)) + 4) / (2 * (d : ℝ) - 2) by
    field_simp [show (d : ℝ) - 1 ≠ 0 by linarith]; ring]
  exact flatDisk_sharp_L2_extension hF he hd

/-- Extension-norm bound ($d \ge 2$, $n = 2d$):
$\|(f\,d\sigma)^\vee\|_{L^{(2n+4)/(n-2)}(F^n, dm)} \le 3\|f\|_{L^2(\mathcal{F}, d\sigma)}$. -/
theorem flatDisk_sharp_L2_extension_norm {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {e : AddChar F ℂ} (he : e.IsPrimitive) {d : ℕ} (hd : 2 ≤ d)
    (f : (Fin (2 * d) → F) → ℂ) :
    ambientLpNorm (ENNReal.ofReal ((2 * (2 * (d : ℝ)) + 4) / (2 * (d : ℝ) - 2)))
        (flatDiskExt e d f) ≤
      3 * varietyLpNorm (flatDisk F d) 2 f := by
  obtain ⟨_, _, hr1, _⟩ := flatDisk_sharp_exponents_holder hd
  have hR := flatDisk_sharp_L2_extension hF he hd
  rw [flatDiskRStar_def, extensionBestConst_le_iff e (flatDisk_nonempty F d) (by norm_num) hr1
    (by norm_num)] at hR
  simpa [flatDiskExt_def] using hR f

/-- Full $L^2 \to L^r$ range: $R^*_{\mathcal{F}}(2 \to r) \le 3$ for $r \ge \frac{2n+4}{n-2}$. -/
theorem flatDisk_sharp_L2_extension_range {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {e : AddChar F ℂ} (he : e.IsPrimitive) {d : ℕ} (hd : 2 ≤ d)
    {r : ℝ≥0∞}
    (hr : ENNReal.ofReal ((2 * (2 * (d : ℝ)) + 4) / (2 * (d : ℝ) - 2)) ≤ r) :
    flatDiskRStar e d 2 r ≤ 3 := by
  obtain ⟨_, _, hr0, _⟩ := flatDisk_sharp_exponents_holder hd
  exact (flatDiskRStar_anti_right e d (by norm_num) hr0 hr).trans
    (flatDisk_sharp_L2_extension hF he hd)

universe u in
/-- Uniform-in-$q$ extension bound for $d \ge 2$: $R^*_{\mathcal{F}}(2 \to r) \le 3$ across all
odd-characteristic finite fields and $r \ge \frac{2n + 4}{n - 2}$. -/
theorem flatDisk_sharp_L2_extension_uniform {d : ℕ} (hd : 2 ≤ d) :
    ∃ C > (0 : ℝ), ∀ (F : Type u) [Field F] [Fintype F] [DecidableEq F],
      ringChar F ≠ 2 → ∀ (e : AddChar F ℂ), e.IsPrimitive → ∀ {r : ℝ≥0∞},
        ENNReal.ofReal ((2 * (2 * (d : ℝ)) + 4) / (2 * (d : ℝ) - 2)) ≤ r →
        flatDiskRStar e d 2 r ≤ C :=
  ⟨3, by norm_num, fun _ _ _ _ hF e he {_} hr ↦ flatDisk_sharp_L2_extension_range hF he hd hr⟩

/-- Boundary segment point $\bigl(\frac{1}{2}, \frac{n-2}{2n+4}\bigr)$ on the segment from
$(1, 0)$ to $\bigl(\frac{n-2}{2n}, \frac{n-2}{2n}\bigr)$ inside the four-vertex hull. -/
theorem flatDisk_sharp_segment_point {d : ℕ} (hd : 2 ≤ d) :
    let n : ℝ := 2 * (d : ℝ)
    let x₀ : ℝ := (n - 2) / (2 * n)
    let y₂ : ℝ := (n - 2) / (2 * n + 4)
    (∀ x : ℝ, (1 - ((1 - x) / (1 - x₀))) * 0 + ((1 - x) / (1 - x₀)) * x₀ =
        (-(n - 2) * x) / (n + 2) + (n - 2) / (n + 2)) ∧
      (-(n - 2) * (1 / 2 : ℝ)) / (n + 2) + (n - 2) / (n + 2) = y₂ ∧
      ((1 / 2 : ℝ), y₂) ∈
        convexHull ℝ ({(0, 0), (0, x₀), (x₀, x₀), (1, 0)} : Set (ℝ × ℝ)) := by
  intro n x₀ y₂
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hn : 4 ≤ n := by dsimp [n]; linarith
  have h1mx0 : 1 - x₀ = (n + 2) / (2 * n) := by
    dsimp [x₀]; field_simp [show n ≠ 0 by linarith]; ring
  refine ⟨fun x ↦ ?_, ?_, ?_⟩
  · rw [h1mx0]; dsimp [x₀]
    field_simp [show n ≠ 0 by linarith, show n + 2 ≠ 0 by linarith]; ring
  · dsimp [y₂]; field_simp [show n + 2 ≠ 0 by linarith, show 2 * n + 4 ≠ 0 by linarith]; ring
  · let t : ℝ := (1 / 2 : ℝ) / (1 - x₀)
    have ht0 : 0 ≤ t := by dsimp [t]; rw [h1mx0]; positivity
    have ht1 : t ≤ 1 := by
      dsimp [t]; rw [h1mx0, div_le_one (by positivity),
        div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith
    have hcombo : (1 - t) • ((1 : ℝ), (0 : ℝ)) + t • (x₀, x₀) = ((1 / 2 : ℝ), y₂) := by
      ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_one]
        dsimp [t, x₀]; rw [h1mx0]
        field_simp [show n ≠ 0 by linarith, show n + 2 ≠ 0 by linarith]; ring
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_zero, zero_add]
        dsimp [t, y₂, x₀]; rw [h1mx0]
        field_simp [show n ≠ 0 by linarith, show n + 2 ≠ 0 by linarith,
          show 2 * n + 4 ≠ 0 by linarith]; ring
    rw [← hcombo]
    exact segment_subset_convexHull
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)))
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
      ⟨1 - t, t, sub_nonneg.mpr ht1, ht0, sub_add_cancel 1 t, rfl⟩

universe u in
/-- **Endpoint sharpness**: uniform boundedness of $R^*_{\mathcal{F}}(2 \to r)$ over
odd-characteristic finite fields forces $r \ge \frac{2n + 4}{n - 2}$. -/
theorem flatDisk_L2_endpoint_sharp {d : ℕ} (hd : 2 ≤ d) {r : ℝ≥0∞} (hr : 1 ≤ r)
    (hunif : ∃ C > (0 : ℝ), ∀ (F : Type u) [Field F] [Fintype F] [DecidableEq F],
      ringChar F ≠ 2 → ∀ (e : AddChar F ℂ), e.IsPrimitive →
        flatDiskRStar e d 2 r ≤ C) :
    (r⁻¹).toReal ≤ (2 * (d : ℝ) - 2) / (2 * (2 * (d : ℝ)) + 4) ∧
      (r ≠ ⊤ → (2 * (2 * (d : ℝ)) + 4) / (2 * (d : ℝ) - 2) ≤ r.toReal) ∧
      (-(2 * (d : ℝ) - 2) * (1 / 2 : ℝ)) / (2 * (d : ℝ) + 2) +
          (2 * (d : ℝ) - 2) / (2 * (d : ℝ) + 2) =
        (2 * (d : ℝ) - 2) / (2 * (2 * (d : ℝ)) + 4) := by
  have hnec := flatDisk_necessary_conditions hd (by norm_num : (1 : ℝ≥0∞) ≤ 2) hr hunif
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hknapp := hnec.1.2
  rw [ENNReal.toReal_inv, ENNReal.toReal_ofNat] at hknapp
  refine ⟨by rw [le_div_iff₀ (by linarith)]; linarith, fun hrtop ↦ ?_,
    (flatDisk_sharp_segment_point hd).2.1⟩
  have h1 := hnec.2.2.1 (by norm_num) (by norm_num) hrtop
  rw [ENNReal.toReal_ofNat] at h1
  rwa [show (2 : ℝ) * (2 * (d : ℝ) + 2) / ((2 - 1) * (2 * (d : ℝ) - 2)) =
      (2 * (2 * (d : ℝ)) + 4) / (2 * (d : ℝ) - 2) by
    field_simp [show 2 * (d : ℝ) - 2 ≠ 0 by linarith]; ring] at h1

end MainTheoremsAndSharpness

/-! ### 5. Concrete Non-Vacuity Witnesses over `ZMod 3` -/

section ZMod3Witnesses

private lemma ringChar_zmod3_ne_two : ringChar (ZMod 3) ≠ 2 := by
  rw [ZMod.ringChar_zmod_n]; norm_num

/-- Lower bound $1 \le R^*_{\mathcal{F}}(p \to r)$ tested with the constant function $1$. -/
theorem one_le_flatDiskRStar {F : Type*} [CommRing F] [Fintype F] [DecidableEq F]
    (e : AddChar F ℂ) (d : ℕ) {p r : ℝ≥0∞} (hp : 1 ≤ p) (hr : 1 ≤ r) :
    1 ≤ flatDiskRStar e d p r := by
  have hV := flatDisk_nonempty F d
  have h0 : (1 : ℝ) = ‖varietyExt e (flatDisk F d) 1 0‖ := by
    rw [varietyExt_one_zero e hV, norm_one]
  have hnorm :=
    norm_le_ambientLpNorm (zero_lt_one.trans_le hr).ne' (varietyExt e (flatDisk F d) 1) 0
  have hext := ambientLpNorm_varietyExt_le_extensionBestConst e hV hp hr 1
  rw [varietyLpNorm_const_one hV (zero_lt_one.trans_le hp).ne', mul_one,
    ← flatDiskRStar_def] at hext
  linarith

/-- Witness at $d = 2$, $r = 6$ over $\mathbb{F}_3$: $1 \le R^*_{\mathcal{F}}(2 \to 6) \le 3$. -/
theorem flatDisk_sharp_L2_zmod3_dim2 :
    1 ≤ flatDiskRStar (canonicalAddChar (ZMod 3)) 2 2 6 ∧
      flatDiskRStar (canonicalAddChar (ZMod 3)) 2 2 6 ≤ 3 := by
  refine ⟨one_le_flatDiskRStar _ 2 (by norm_num) (by norm_num), ?_⟩
  have h := flatDisk_sharp_L2_extension (F := ZMod 3) ringChar_zmod3_ne_two
    (isPrimitive_canonicalAddChar (ZMod 3)) (d := 2) (by norm_num)
  rwa [show ENNReal.ofReal ((2 * (2 * ((2 : ℕ) : ℝ)) + 4) / (2 * ((2 : ℕ) : ℝ) - 2)) = 6 by
    norm_num] at h

/-- Witness at $d = 3$, $r = 4$ over $\mathbb{F}_3$: $1 \le R^*_{\mathcal{F}}(2 \to 4) \le 3$. -/
theorem flatDisk_sharp_L2_zmod3_dim3 :
    1 ≤ flatDiskRStar (canonicalAddChar (ZMod 3)) 3 2 4 ∧
      flatDiskRStar (canonicalAddChar (ZMod 3)) 3 2 4 ≤ 3 := by
  refine ⟨one_le_flatDiskRStar _ 3 (by norm_num) (by norm_num), ?_⟩
  have h := flatDisk_sharp_L2_extension (F := ZMod 3) ringChar_zmod3_ne_two
    (isPrimitive_canonicalAddChar (ZMod 3)) (d := 3) (by norm_num)
  rwa [show ENNReal.ofReal ((2 * (2 * ((3 : ℕ) : ℝ)) + 4) / (2 * ((3 : ℕ) : ℝ) - 2)) = 4 by
    norm_num] at h

/-- Active check of `flatDisk_restriction_L2` ($d = 2$, $p = 6/5$) and
`ffDFT_flatDisk_surfaceMeasure` over $\mathbb{F}_3$. -/
theorem flatDisk_restriction_L2_zmod3_witness (g : (Fin (2 * 2) → ZMod 3) → ℂ) :
    varietyLpNorm (flatDisk (ZMod 3) 2) 2 (ffDFT (canonicalAddChar (ZMod 3)) g) ≤
        3 * ambientLpNorm (ENNReal.ofReal (6 / 5)) g ∧
      ffDFT (canonicalAddChar (ZMod 3)) (flatDiskExt (canonicalAddChar (ZMod 3)) 2 1) 0 = 9 := by
  refine ⟨?_, ?_⟩
  · have h := flatDisk_restriction_L2 ringChar_zmod3_ne_two
      (isPrimitive_canonicalAddChar (ZMod 3)) (d := 2) (by norm_num) g
    rwa [show (2 * (2 * ((2 : ℕ) : ℝ)) + 4) / (2 * ((2 : ℕ) : ℝ) + 6) = 6 / 5 by norm_num] at h
  · have h0 : (0 : Fin (2 * 2) → ZMod 3) ∈ flatDisk (ZMod 3) 2 := by
      rw [mem_flatDisk_iff (by norm_num)]; decide
    rw [ffDFT_flatDisk_surfaceMeasure (isPrimitive_canonicalAddChar (ZMod 3)) (d := 2)
      (by norm_num) 0, indicatorC_of_mem h0, mul_one, ZMod.card]
    norm_num

end ZMod3Witnesses

end Papers.arxiv_2208_07784
