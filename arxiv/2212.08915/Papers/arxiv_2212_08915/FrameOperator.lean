module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yurii Belov, Aleksei Kulikov, Yurii
   Lyubarskii, "Gabor frame operator for the Cauchy kernel", arXiv:2212.08915 (v1),
   https://arxiv.org/abs/2212.08915v1, DOI: https://doi.org/10.1090/spmj/1825. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2212_08915.CauchyKernel
public import TauCeti.MeasureTheory.Function.Lp.Multiplication

import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Periodic Comb Multiplier Symbol and Shifted Sine Operators for the Cauchy Kernel

Formalization of the $\beta$-periodic Fourier multiplier symbol $\hat{h}_{\alpha,\beta,w}$, its
essential extrema on the continuity locus, and the invertible shifted sine multiplication operators
for Yurii Belov, Aleksei Kulikov, and Yurii Lyubarskii, *Gabor frame operator for the Cauchy
kernel* (`arXiv:2212.08915v1`, `main.tex`), under standard Lean
axioms.

## Main declarations

- Periodic comb multiplier symbol (`Papers.arxiv_2212_08915`): `cauchyCombSpectrum`,
  `cauchyCombSymbol`, `cauchyCombSymbolLp`, `cauchyCombInvSymbolLp`, `cauchyCombContSet`,
  `cauchyCombEssInf`, `cauchyCombEssSup`, `norm_cauchyCombSymbolLp_eq_essSup`,
  `norm_cauchyCombInvSymbolLp_eq_inv_essInf`, `cauchyCombSpectrum_critical_on_Ioo`,
  `cauchyCombEssInf_critical`, `cauchyCombEssSup_critical`.
- Shifted sine multiplication operators (`Papers.arxiv_2212_08915`): `sinShiftPos`,
  `sinShiftNeg`, `sinShiftPosCLM`, `sinShiftNegCLM`, `invSinShiftPosCLM`, `invSinShiftNegCLM`,
  `sinShiftPosCLE`, `sinShiftNegCLE`, `adjoint_invSinShiftNegCLM`, `norm_sinShiftPosCLM_sq_bounds`,
  `sinShiftNegCLM_cauchyKernelLp`.

## Source correspondence

From `main.tex` (`arXiv:2212.08915v1`):
- Section 1 & Section 3, Fourier multiplier symbol $\hat{h}_{\alpha,\beta,w}$ and reciprocal
  $\hat{\tilde{h}}_{\alpha,\beta,w}$: `cauchyCombSpectrum`, `cauchyCombSymbolLp`,
  `cauchyCombInvSymbolLp`, `cauchyCombEssInf`, `cauchyCombEssSup`.
- Section 3, shifted sine factors $\sin(\frac{\pi}{\alpha}(t \pm i w))^{\pm 1}$ and their action on
  the Cauchy kernel: `sinShiftPosCLM`, `sinShiftNegCLM`, `invSinShiftPosCLM`, `invSinShiftNegCLM`,
  `sinShiftNegCLM_cauchyKernelLp`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2212_08915

open MeasureTheory Set Filter Topology Gabor
open scoped ENNReal FourierTransform InnerProductSpace ComplexConjugate SchwartzMap

/-! ### 1. The $\beta$-periodic Fourier multiplier symbol $\hat{h}_{\alpha,\beta,w}$ -/

private def combTerm (α β w : ℝ) (m : ℤ) (ξ : ℝ) : ℝ :=
  Set.indicator (Set.Icc (-(2 * α)⁻¹ + β * m) ((2 * α)⁻¹ + β * m))
    (fun x : ℝ ↦ Real.exp (4 * Real.pi * w * (x - β * m))) ξ

/-- Real-valued $\beta$-periodic Fourier multiplier symbol
$\hat{h}_{\alpha,\beta,w}(\xi) = \pi \sum_{m \in \mathbb{Z}}
\mathbf{1}_{[-(2\alpha)^{-1}, (2\alpha)^{-1}] + \beta m}(\xi) e^{4\pi w (\xi - \beta m)}$. -/
def cauchyCombSpectrum (α β w : ℝ) (ξ : ℝ) : ℝ :=
  Real.pi * ∑' m : ℤ,
    Set.indicator (Set.Icc (-(2 * α)⁻¹ + β * m) ((2 * α)⁻¹ + β * m))
      (fun x : ℝ ↦ Real.exp (4 * Real.pi * w * (x - β * m))) ξ

theorem cauchyCombSpectrum_def (α β w : ℝ) :
    cauchyCombSpectrum α β w = fun ξ : ℝ ↦
      Real.pi * ∑' m : ℤ,
        Set.indicator (Set.Icc (-(2 * α)⁻¹ + β * m) ((2 * α)⁻¹ + β * m))
          (fun x : ℝ ↦ Real.exp (4 * Real.pi * w * (x - β * m))) ξ := by rfl

@[simp, grind =] theorem cauchyCombSpectrum_apply (α β w : ℝ) (ξ : ℝ) :
    cauchyCombSpectrum α β w ξ =
      Real.pi * ∑' m : ℤ,
        Set.indicator (Set.Icc (-(2 * α)⁻¹ + β * m) ((2 * α)⁻¹ + β * m))
          (fun x : ℝ ↦ Real.exp (4 * Real.pi * w * (x - β * m))) ξ := by rfl

/-- Complex-valued $\beta$-periodic Fourier multiplier symbol `cauchyCombSymbol α β w ξ`. -/
def cauchyCombSymbol (α β w : ℝ) (ξ : ℝ) : ℂ := (cauchyCombSpectrum α β w ξ : ℂ)
theorem cauchyCombSymbol_def (α β w : ℝ) :
    cauchyCombSymbol α β w = fun ξ : ℝ ↦ (cauchyCombSpectrum α β w ξ : ℂ) := by rfl
@[simp, grind =] theorem cauchyCombSymbol_apply (α β w : ℝ) (ξ : ℝ) :
    cauchyCombSymbol α β w ξ = (cauchyCombSpectrum α β w ξ : ℂ) := by rfl

private lemma combTerm_nonneg (α β w : ℝ) (m : ℤ) (ξ : ℝ) : 0 ≤ combTerm α β w m ξ := by
  dsimp only [combTerm]; by_cases h : ξ ∈ Set.Icc (-(2 * α)⁻¹ + β * m) ((2 * α)⁻¹ + β * m)
  · rw [Set.indicator_of_mem h]; exact (Real.exp_pos _).le
  · rw [Set.indicator_of_notMem h]

private lemma mem_combIcc_iff {α β : ℝ} (hβ : 0 < β) (m : ℤ) (ξ : ℝ) :
    ξ ∈ Set.Icc (-(2 * α)⁻¹ + β * m) ((2 * α)⁻¹ + β * m) ↔
      (ξ - (2 * α)⁻¹) / β ≤ m ∧ (m : ℝ) ≤ (ξ + (2 * α)⁻¹) / β := by
  simp only [Set.mem_Icc, div_le_iff₀ hβ, le_div_iff₀ hβ]
  constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

private lemma combTerm_eq_zero_of_notMem_Icc {α β w : ℝ} (hβ : 0 < β) {a b : ℤ} {ξ : ℝ}
    (ha : (a : ℝ) ≤ (ξ - (2 * α)⁻¹) / β) (hb : (ξ + (2 * α)⁻¹) / β ≤ b)
    {m : ℤ} (hm : m ∉ Finset.Icc a b) : combTerm α β w m ξ = 0 := by
  dsimp only [combTerm]; refine Set.indicator_of_notMem (fun hmem ↦ hm ?_) _
  obtain ⟨h1, h2⟩ := (mem_combIcc_iff hβ m ξ).mp hmem
  exact Finset.mem_Icc.mpr ⟨Int.cast_le.mp (ha.trans h1), Int.cast_le.mp (h2.trans hb)⟩

/-- Finite-sum reduction of `cauchyCombSpectrum α β w ξ` over any integer interval `[a, b]`
covering `[(ξ - (2α)⁻¹)/β, (ξ + (2α)⁻¹)/β]`. -/
theorem cauchyCombSpectrum_eq_sum_Icc {α β w : ℝ} (hβ : 0 < β) {a b : ℤ} {ξ : ℝ}
    (ha : (a : ℝ) ≤ (ξ - (2 * α)⁻¹) / β) (hb : (ξ + (2 * α)⁻¹) / β ≤ b) :
    cauchyCombSpectrum α β w ξ =
      Real.pi * ∑ m ∈ Finset.Icc a b,
        Set.indicator (Set.Icc (-(2 * α)⁻¹ + β * m) ((2 * α)⁻¹ + β * m))
          (fun x : ℝ ↦ Real.exp (4 * Real.pi * w * (x - β * m))) ξ := by
  rw [cauchyCombSpectrum_apply]; congr 1
  exact tsum_eq_sum fun m hm ↦ combTerm_eq_zero_of_notMem_Icc hβ ha hb hm

private lemma summable_combTerm {α β w : ℝ} (hβ : 0 < β) (ξ : ℝ) :
    Summable (fun m : ℤ ↦ combTerm α β w m ξ) :=
  summable_of_ne_finset_zero (s := Finset.Icc ⌊(ξ - (2 * α)⁻¹) / β⌋ ⌈(ξ + (2 * α)⁻¹) / β⌉)
    fun _ hm ↦ combTerm_eq_zero_of_notMem_Icc hβ (Int.floor_le _) (Int.le_ceil _) hm

/-- Nonnegativity of `cauchyCombSpectrum α β w ξ`. -/
theorem cauchyCombSpectrum_nonneg (α β w ξ : ℝ) : 0 ≤ cauchyCombSpectrum α β w ξ :=
  mul_nonneg Real.pi_pos.le (tsum_nonneg fun m ↦ combTerm_nonneg α β w m ξ)

/-- Modulus of `cauchyCombSymbol α β w ξ` equals `cauchyCombSpectrum α β w ξ`. -/
theorem norm_cauchyCombSymbol (α β w ξ : ℝ) :
    ‖cauchyCombSymbol α β w ξ‖ = cauchyCombSpectrum α β w ξ := by
  rw [cauchyCombSymbol_apply, Complex.norm_real,
    Real.norm_of_nonneg (cauchyCombSpectrum_nonneg α β w ξ)]

/-- Complex-series representation of `cauchyCombSymbol α β w ξ`. -/
theorem cauchyCombSymbol_eq_tsum (α β w ξ : ℝ) :
    cauchyCombSymbol α β w ξ =
      (Real.pi : ℂ) * ∑' m : ℤ,
        Set.indicator (Set.Icc (-(2 * α)⁻¹ + β * m) ((2 * α)⁻¹ + β * m))
          (fun x : ℝ ↦ Complex.exp (4 * Real.pi * w * (x - β * m))) ξ := by
  rw [cauchyCombSymbol_apply, cauchyCombSpectrum_apply, Complex.ofReal_mul, Complex.ofReal_tsum]
  congr 1; refine tsum_congr fun m ↦ ?_
  by_cases hmem : ξ ∈ Set.Icc (-(2 * α)⁻¹ + β * m) ((2 * α)⁻¹ + β * m)
  · simp only [Set.indicator_of_mem hmem, Complex.ofReal_exp]; push_cast; rfl
  · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem, Complex.ofReal_zero]

/-- $\beta$-periodicity of `cauchyCombSpectrum α β w`. -/
theorem cauchyCombSpectrum_periodic (α β w : ℝ) :
    Function.Periodic (cauchyCombSpectrum α β w) β := fun ξ ↦ by
  rw [cauchyCombSpectrum_apply, cauchyCombSpectrum_apply]; congr 1
  rw [← (Equiv.addRight (1 : ℤ)).tsum_eq]; refine tsum_congr fun m ↦ ?_
  have hsub : ξ + β - β * ((m + 1 : ℤ) : ℝ) = ξ - β * (m : ℝ) := by push_cast; ring
  have hmem : ξ + β ∈ Set.Icc (-(2 * α)⁻¹ + β * ((m + 1 : ℤ) : ℝ))
        ((2 * α)⁻¹ + β * ((m + 1 : ℤ) : ℝ)) ↔
      ξ ∈ Set.Icc (-(2 * α)⁻¹ + β * (m : ℝ)) ((2 * α)⁻¹ + β * (m : ℝ)) := by
    simp only [Set.mem_Icc]; push_cast
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  by_cases h : ξ ∈ Set.Icc (-(2 * α)⁻¹ + β * (m : ℝ)) ((2 * α)⁻¹ + β * (m : ℝ))
  · simp only [Equiv.coe_addRight, Set.indicator_of_mem (hmem.mpr h),
      Set.indicator_of_mem h, hsub]
  · simp only [Equiv.coe_addRight, Set.indicator_of_notMem (mt hmem.mp h),
      Set.indicator_of_notMem h]

/-- Integer-multiple $\beta$-periodicity of `cauchyCombSpectrum α β w`. -/
theorem cauchyCombSpectrum_add_mul_int (α β w : ℝ) (k : ℤ) (ξ : ℝ) :
    cauchyCombSpectrum α β w (ξ + β * k) = cauchyCombSpectrum α β w ξ := by
  simpa only [mul_comm β (k : ℝ)] using (cauchyCombSpectrum_periodic α β w).int_mul k ξ

/-- Measurability of `cauchyCombSpectrum α β w` for `0 < β`. -/
theorem measurable_cauchyCombSpectrum {α β w : ℝ} (hβ : 0 < β) :
    Measurable (cauchyCombSpectrum α β w) := by
  refine measurable_of_tendsto_metrizable
    (f := fun N : ℕ ↦ fun ξ : ℝ ↦ Real.pi * ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      combTerm α β w m ξ)
    (fun N ↦ measurable_const.mul (Finset.measurable_sum _ fun m _ ↦
      (by fun_prop : Measurable fun x : ℝ ↦ Real.exp (4 * Real.pi * w * (x - β * m))).indicator
        measurableSet_Icc)) (tendsto_pi_nhds.mpr fun ξ ↦ ?_)
  let a : ℤ := ⌊(ξ - (2 * α)⁻¹) / β⌋; let b : ℤ := ⌈(ξ + (2 * α)⁻¹) / β⌉
  let M : ℕ := max a.natAbs b.natAbs
  refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨M, fun N hN ↦ Eq.symm ?_⟩)
  have h1 : -(N : ℤ) ≤ a := by have := (le_max_left a.natAbs b.natAbs).trans hN; omega
  have h2 : b ≤ (N : ℤ) := by have := (le_max_right a.natAbs b.natAbs).trans hN; omega
  exact (cauchyCombSpectrum_eq_sum_Icc (w := w) hβ
    ((Int.cast_le.mpr h1).trans (Int.floor_le _))
    ((Int.le_ceil _).trans (Int.cast_le.mpr h2))).symm

/-- Uniform explicit upper bound on `cauchyCombSpectrum α β w` for `0 < α` and `0 < β`. -/
theorem cauchyCombSpectrum_le {α β w : ℝ} (hα : 0 < α) (hβ : 0 < β) (ξ : ℝ) :
    cauchyCombSpectrum α β w ξ ≤
      Real.pi * ((⌊(α * β)⁻¹⌋₊ : ℝ) + 2) * Real.exp (2 * Real.pi * |w| / α) := by
  let a : ℤ := ⌈(ξ - (2 * α)⁻¹) / β⌉; let b : ℤ := ⌊(ξ + (2 * α)⁻¹) / β⌋
  have hsum : cauchyCombSpectrum α β w ξ =
      Real.pi * ∑ m ∈ Finset.Icc a b, combTerm α β w m ξ := by
    rw [cauchyCombSpectrum_apply]; congr 1
    exact tsum_eq_sum fun m hm ↦ Set.indicator_of_notMem (fun hmem ↦ hm (by
      obtain ⟨h1, h2⟩ := (mem_combIcc_iff hβ m ξ).mp hmem
      exact Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr h1, Int.le_floor.mpr h2⟩)) _
  rw [hsum, mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le
  have hterm : ∀ m ∈ Finset.Icc a b, combTerm α β w m ξ ≤ Real.exp (2 * Real.pi * |w| / α) := by
    intro m _; dsimp only [combTerm]
    by_cases hmem : ξ ∈ Set.Icc (-(2 * α)⁻¹ + β * m) ((2 * α)⁻¹ + β * m)
    · rw [Set.indicator_of_mem hmem]; refine Real.exp_le_exp.mpr ?_
      have habs : |ξ - β * m| ≤ (2 * α)⁻¹ :=
        abs_le.mpr ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
      calc 4 * Real.pi * w * (ξ - β * m) ≤ |4 * Real.pi * w * (ξ - β * m)| := le_abs_self _
        _ = 4 * Real.pi * |w| * |ξ - β * m| := by
            rw [abs_mul, abs_mul, abs_of_pos (mul_pos (by norm_num) Real.pi_pos)]
        _ ≤ 4 * Real.pi * |w| * (2 * α)⁻¹ := by gcongr
        _ = 2 * Real.pi * |w| / α := by field_simp [hα.ne']; ring
    · rw [Set.indicator_of_notMem hmem]; exact (Real.exp_pos _).le
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]; refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  by_cases hab : a ≤ b
  · have hdiff : (b : ℝ) - a ≤ (α * β)⁻¹ := calc
      (b : ℝ) - a ≤ (ξ + (2 * α)⁻¹) / β - (ξ - (2 * α)⁻¹) / β := by
        linarith [Int.le_ceil ((ξ - (2 * α)⁻¹) / β), Int.floor_le ((ξ + (2 * α)⁻¹) / β)]
      _ = (α * β)⁻¹ := by field_simp [hα.ne', hβ.ne']; ring
    have hcard : ((Finset.Icc a b).card : ℝ) = (b : ℝ) - a + 1 := by
      rw [Int.card_Icc]; have hcast : ((b + 1 - a).toNat : ℤ) = b + 1 - a :=
        Int.toNat_of_nonneg (by omega)
      have := congrArg (Int.cast (R := ℝ)) hcast; push_cast at this; linarith
    rw [hcard]; linarith [Nat.lt_floor_add_one (α * β)⁻¹]
  · rw [Finset.Icc_eq_empty hab, Finset.card_empty, Nat.cast_zero]; positivity

/-- Uniform strict positive lower bound on `cauchyCombSpectrum α β w` when `0 < α`, `0 < β`,
and `α * β ≤ 1`. -/
theorem cauchyCombSpectrum_ge_of_mul_le_one {α β w : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α * β ≤ 1) (ξ : ℝ) :
    Real.pi * Real.exp (-2 * Real.pi * |w| / α) ≤ cauchyCombSpectrum α β w ξ := by
  let m : ℤ := ⌊ξ / β + 1 / 2⌋
  have hβ_le : β / 2 ≤ (2 * α)⁻¹ := by
    have h1 : β ≤ 1 / α := (le_div_iff₀ hα).mpr (by linarith)
    calc β / 2 ≤ (1 / α) / 2 := by linarith
      _ = (2 * α)⁻¹ := by field_simp [hα.ne']
  have hdiff_le : ξ - β * m ≤ (2 * α)⁻¹ := by
    have hmul := mul_le_mul_of_nonneg_left (show ξ / β - m ≤ 1 / 2 by
      linarith [Int.lt_floor_add_one (ξ / β + 1 / 2)]) hβ.le
    rw [mul_sub, mul_div_cancel₀ _ hβ.ne'] at hmul; linarith
  have hdiff_ge : -(2 * α)⁻¹ ≤ ξ - β * m := by
    have hmul := mul_le_mul_of_nonneg_left (show -(1 / 2 : ℝ) ≤ ξ / β - m by
      linarith [Int.floor_le (ξ / β + 1 / 2)]) hβ.le
    rw [mul_sub, mul_div_cancel₀ _ hβ.ne'] at hmul; linarith
  have hmem : ξ ∈ Set.Icc (-(2 * α)⁻¹ + β * m) ((2 * α)⁻¹ + β * m) := ⟨by linarith, by linarith⟩
  rw [cauchyCombSpectrum_apply]; refine mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le
  refine le_trans ?_
    (Summable.le_tsum (summable_combTerm hβ ξ) m fun k _ ↦ combTerm_nonneg α β w k ξ)
  dsimp only [combTerm]; rw [Set.indicator_of_mem hmem]; refine Real.exp_le_exp.mpr ?_
  have habs : |ξ - β * m| ≤ (2 * α)⁻¹ := abs_le.mpr ⟨hdiff_ge, hdiff_le⟩
  have h1 : |4 * Real.pi * w * (ξ - β * m)| ≤ 2 * Real.pi * |w| / α := calc
    |4 * Real.pi * w * (ξ - β * m)| = 4 * Real.pi * |w| * |ξ - β * m| := by
      rw [abs_mul, abs_mul, abs_of_pos (mul_pos (by norm_num) Real.pi_pos)]
    _ ≤ 4 * Real.pi * |w| * (2 * α)⁻¹ := by gcongr
    _ = 2 * Real.pi * |w| / α := by field_simp [hα.ne']; ring
  linarith [neg_abs_le (4 * Real.pi * w * (ξ - β * m)),
    show -2 * Real.pi * |w| / α = -(2 * Real.pi * |w| / α) by ring]

/-- Strict positivity of `cauchyCombSpectrum α β w ξ` when `0 < α`, `0 < β`, `α * β ≤ 1`. -/
theorem cauchyCombSpectrum_pos {α β w : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β ≤ 1) (ξ : ℝ) :
    0 < cauchyCombSpectrum α β w ξ :=
  lt_of_lt_of_le (mul_pos Real.pi_pos (Real.exp_pos _))
    (cauchyCombSpectrum_ge_of_mul_le_one hα hβ hαβ ξ)

/-- Non-vanishing of `cauchyCombSymbol α β w ξ` when `0 < α`, `0 < β`, `α * β ≤ 1`. -/
theorem cauchyCombSymbol_ne_zero {α β w : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β ≤ 1)
    (ξ : ℝ) : cauchyCombSymbol α β w ξ ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (cauchyCombSpectrum_pos hα hβ hαβ ξ).ne'

/-- `cauchyCombSymbol α β w` lies in `L^∞(ℝ, ℂ)` for `0 < α` and `0 < β`. -/
theorem memLp_top_cauchyCombSymbol {α β w : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    MemLp (cauchyCombSymbol α β w) ∞ (volume : Measure ℝ) :=
  memLp_top_of_bound
    (Complex.continuous_ofReal.measurable.comp
      (measurable_cauchyCombSpectrum hβ)).aestronglyMeasurable
    _ (.of_forall fun ξ ↦ by rw [norm_cauchyCombSymbol]; exact cauchyCombSpectrum_le hα hβ ξ)

/-- `(cauchyCombSymbol α β w)⁻¹` lies in `L^∞(ℝ, ℂ)` when `0 < α`, `0 < β`, `α * β ≤ 1`. -/
theorem memLp_top_inv_cauchyCombSymbol {α β w : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β ≤ 1) :
    MemLp (fun ξ : ℝ ↦ (cauchyCombSymbol α β w ξ)⁻¹) ∞ (volume : Measure ℝ) :=
  memLp_top_of_bound
    ((Complex.continuous_ofReal.measurable.comp
      (measurable_cauchyCombSpectrum hβ)).inv).aestronglyMeasurable _
    (.of_forall fun ξ ↦ by
      rw [norm_inv, norm_cauchyCombSymbol]
      exact inv_anti₀ (mul_pos Real.pi_pos (Real.exp_pos _))
        (cauchyCombSpectrum_ge_of_mul_le_one hα hβ hαβ ξ))

/-- Bundled `L^∞(ℝ, ℂ)` Fourier multiplier symbol $\hat{h}_{\alpha,\beta,w}$. -/
def cauchyCombSymbolLp (α β w : ℝ) (hα : 0 < α) (hβ : 0 < β) : Lp ℂ ∞ (volume : Measure ℝ) :=
  (memLp_top_cauchyCombSymbol hα hβ).toLp (cauchyCombSymbol α β w)
theorem cauchyCombSymbolLp_def (α β w : ℝ) (hα : 0 < α) (hβ : 0 < β) :
    cauchyCombSymbolLp α β w hα hβ =
      (memLp_top_cauchyCombSymbol hα hβ).toLp (cauchyCombSymbol α β w) := by rfl
/-- Almost-everywhere evaluation of `cauchyCombSymbolLp`. -/
theorem coeFn_cauchyCombSymbolLp (α β w : ℝ) (hα : 0 < α) (hβ : 0 < β) :
    (⇑(cauchyCombSymbolLp α β w hα hβ) : ℝ → ℂ) =ᵐ[volume] cauchyCombSymbol α β w :=
  (memLp_top_cauchyCombSymbol hα hβ).coeFn_toLp

/-- Bundled `L^∞(ℝ, ℂ)` reciprocal multiplier symbol $\hat{\tilde{h}}_{\alpha,\beta,w}$. -/
def cauchyCombInvSymbolLp (α β w : ℝ) (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β ≤ 1) :
    Lp ℂ ∞ (volume : Measure ℝ) :=
  (memLp_top_inv_cauchyCombSymbol hα hβ hαβ).toLp (fun ξ ↦ (cauchyCombSymbol α β w ξ)⁻¹)
theorem cauchyCombInvSymbolLp_def (α β w : ℝ) (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β ≤ 1) :
    cauchyCombInvSymbolLp α β w hα hβ hαβ =
      (memLp_top_inv_cauchyCombSymbol hα hβ hαβ).toLp
        (fun ξ ↦ (cauchyCombSymbol α β w ξ)⁻¹) := by rfl
/-- Almost-everywhere evaluation of `cauchyCombInvSymbolLp`. -/
theorem coeFn_cauchyCombInvSymbolLp (α β w : ℝ) (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β ≤ 1) :
    (⇑(cauchyCombInvSymbolLp α β w hα hβ hαβ) : ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ (cauchyCombSymbol α β w ξ)⁻¹ :=
  (memLp_top_inv_cauchyCombSymbol hα hβ hαβ).coeFn_toLp

/-- `cauchyCombSymbolLp` is self-adjoint (real-valued a.e.). -/
theorem star_cauchyCombSymbolLp (α β w : ℝ) (hα : 0 < α) (hβ : 0 < β) :
    star (cauchyCombSymbolLp α β w hα hβ) = cauchyCombSymbolLp α β w hα hβ := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_star (cauchyCombSymbolLp α β w hα hβ),
    coeFn_cauchyCombSymbolLp α β w hα hβ] with ξ h1 h2
  rw [h1, Pi.star_apply, h2, cauchyCombSymbol_apply, Complex.star_def, Complex.conj_ofReal]

/-- Reciprocal product identity `cauchyCombInvSymbolLp • cauchyCombSymbolLp =ᵐ 1`. -/
theorem cauchyCombInvSymbolLp_smul_cauchyCombSymbolLp_ae (α β w : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α * β ≤ 1) :
    (⇑(cauchyCombInvSymbolLp α β w hα hβ hαβ • cauchyCombSymbolLp α β w hα hβ :
      Lp ℂ ∞ (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume] fun _ ↦ (1 : ℂ) := by
  filter_upwards [Lp.coeFn_lpSMul (r := ∞) (cauchyCombInvSymbolLp α β w hα hβ hαβ)
      (cauchyCombSymbolLp α β w hα hβ),
    coeFn_cauchyCombInvSymbolLp α β w hα hβ hαβ, coeFn_cauchyCombSymbolLp α β w hα hβ]
    with ξ h1 h2 h3
  rw [h1, Pi.smul_apply', smul_eq_mul, h2, h3,
    inv_mul_cancel₀ (cauchyCombSymbol_ne_zero hα hβ hαβ ξ)]

/-- Reciprocal product identity `cauchyCombSymbolLp • cauchyCombInvSymbolLp =ᵐ 1`. -/
theorem cauchyCombSymbolLp_smul_cauchyCombInvSymbolLp_ae (α β w : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α * β ≤ 1) :
    (⇑(cauchyCombSymbolLp α β w hα hβ • cauchyCombInvSymbolLp α β w hα hβ hαβ :
      Lp ℂ ∞ (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume] fun _ ↦ (1 : ℂ) := by
  filter_upwards [Lp.coeFn_lpSMul (r := ∞) (cauchyCombSymbolLp α β w hα hβ)
      (cauchyCombInvSymbolLp α β w hα hβ hαβ),
    coeFn_cauchyCombSymbolLp α β w hα hβ, coeFn_cauchyCombInvSymbolLp α β w hα hβ hαβ]
    with ξ h1 h2 h3
  rw [h1, Pi.smul_apply', smul_eq_mul, h2, h3,
    mul_inv_cancel₀ (cauchyCombSymbol_ne_zero hα hβ hαβ ξ)]

/-! ### 2. Continuity locus and essential extrema of $\hat{h}_{\alpha,\beta,w}$ -/

/-- Open full-measure continuity locus of `cauchyCombSpectrum α β w`, avoiding all jump endpoints
`±(2α)⁻¹ + β m` (`m : ℤ`). -/
def cauchyCombContSet (α β : ℝ) : Set ℝ :=
  {ξ : ℝ | ∀ m : ℤ, ξ ≠ -(2 * α)⁻¹ + β * m ∧ ξ ≠ (2 * α)⁻¹ + β * m}
theorem cauchyCombContSet_def (α β : ℝ) : cauchyCombContSet α β =
    {ξ : ℝ | ∀ m : ℤ, ξ ≠ -(2 * α)⁻¹ + β * m ∧ ξ ≠ (2 * α)⁻¹ + β * m} := by rfl

/-- The jump set `(cauchyCombContSet α β)ᶜ` is countable, hence Lebesgue-null. -/
theorem ae_mem_cauchyCombContSet (α β : ℝ) :
    ∀ᵐ ξ ∂(volume : Measure ℝ), ξ ∈ cauchyCombContSet α β := by
  have hcomp : (cauchyCombContSet α β)ᶜ =
      ⋃ m : ℤ, ({-(2 * α)⁻¹ + β * m} ∪ {(2 * α)⁻¹ + β * m}) := by
    ext ξ; simp only [cauchyCombContSet_def, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall,
      not_and_or, not_not, Set.mem_iUnion, Set.mem_union, Set.mem_singleton_iff]
  rw [ae_iff, show {ξ | ξ ∉ cauchyCombContSet α β} = (cauchyCombContSet α β)ᶜ from rfl, hcomp]
  exact (Set.countable_iUnion fun m ↦ (Set.countable_singleton _).union
    (Set.countable_singleton _)).measure_zero volume

private lemma exists_ball_combTerm_const {α β : ℝ} (hβ : 0 < β) {ξ₀ : ℝ}
    (hξ₀ : ξ₀ ∈ cauchyCombContSet α β) :
    ∃ δ : ℝ, 0 < δ ∧
      (∀ ξ ∈ Metric.ball ξ₀ δ, ∀ m : ℤ,
        (ξ ∈ Set.Icc (-(2 * α)⁻¹ + β * m) ((2 * α)⁻¹ + β * m)) ↔
        (ξ₀ ∈ Set.Icc (-(2 * α)⁻¹ + β * m) ((2 * α)⁻¹ + β * m))) ∧
      Metric.ball ξ₀ δ ⊆ cauchyCombContSet α β := by
  let S : Finset ℤ := Finset.Icc ⌊(ξ₀ - 1 - |(2 * α)⁻¹|) / β⌋ ⌈(ξ₀ + 1 + |(2 * α)⁻¹|) / β⌉
  let d : ℤ → ℝ := fun m ↦ min |ξ₀ - (-(2 * α)⁻¹ + β * m)| |ξ₀ - ((2 * α)⁻¹ + β * m)|
  have hd_pos : ∀ m : ℤ, 0 < d m := fun m ↦
    lt_min (abs_pos.mpr (sub_ne_zero.mpr (hξ₀ m).1)) (abs_pos.mpr (sub_ne_zero.mpr (hξ₀ m).2))
  let δ : ℝ := if hS : S.Nonempty then min 1 (S.inf' hS d) else 1
  have hδ_pos : 0 < δ := by
    dsimp only [δ]; split_ifs with hS
    · exact lt_min zero_lt_one ((Finset.lt_inf'_iff hS).mpr fun m _ ↦ hd_pos m)
    · exact zero_lt_one
  have hδ_le_one : δ ≤ 1 := by dsimp only [δ]; split_ifs <;> simp
  have hδ_le_d : ∀ m ∈ S, δ ≤ d m := fun m hm ↦ by
    dsimp only [δ]; split_ifs with hS
    · exact (min_le_right _ _).trans (Finset.inf'_le d hm)
    · exact absurd ⟨m, hm⟩ hS
  have hmemS : ∀ m : ℤ, ξ₀ - 1 - |(2 * α)⁻¹| ≤ β * m → β * m ≤ ξ₀ + 1 + |(2 * α)⁻¹| → m ∈ S :=
    fun m h1 h2 ↦ Finset.mem_Icc.mpr ⟨Int.cast_le.mp ((Int.floor_le _).trans
      ((div_le_iff₀ hβ).mpr (by linarith))),
      Int.cast_le.mp (((le_div_iff₀ hβ).mpr (by linarith)).trans (Int.le_ceil _))⟩
  have hfar_mem : ∀ m ∉ S, ∀ ξ ∈ Metric.ball ξ₀ δ,
      -(2 * α)⁻¹ + β * m ≤ ξ → ξ ≤ (2 * α)⁻¹ + β * m → False := fun m hm ξ hξ h1 h2 ↦ by
    have hdist : -1 < ξ - ξ₀ ∧ ξ - ξ₀ < 1 :=
      abs_lt.mp ((Metric.mem_ball.mp hξ).trans_le hδ_le_one)
    exact hm (hmemS m (by linarith [le_abs_self (2 * α)⁻¹]) (by linarith [le_abs_self (2 * α)⁻¹]))
  refine ⟨δ, hδ_pos, fun ξ hξ m ↦ ?_, fun ξ hξ m ↦ ?_⟩
  · by_cases hm : m ∈ S
    · have hdist : |ξ - ξ₀| < d m := (Metric.mem_ball.mp hξ).trans_le (hδ_le_d m hm)
      have h1 := abs_lt.mp (hdist.trans_le (min_le_left _ _))
      have h2 := abs_lt.mp (hdist.trans_le (min_le_right _ _))
      have hl : -(2 * α)⁻¹ + β * m ≤ ξ ↔ -(2 * α)⁻¹ + β * m ≤ ξ₀ := by
        rcases lt_or_gt_of_ne (hξ₀ m).1 with h | h
        · rw [abs_of_neg (sub_neg.mpr h)] at h1; exact ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩
        · rw [abs_of_pos (sub_pos.mpr h)] at h1; exact ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩
      have hr : ξ ≤ (2 * α)⁻¹ + β * m ↔ ξ₀ ≤ (2 * α)⁻¹ + β * m := by
        rcases lt_or_gt_of_ne (hξ₀ m).2 with h | h
        · rw [abs_of_neg (sub_neg.mpr h)] at h2; exact ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩
        · rw [abs_of_pos (sub_pos.mpr h)] at h2; exact ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩
      exact ⟨fun ⟨a1, a2⟩ ↦ ⟨hl.mp a1, hr.mp a2⟩, fun ⟨a1, a2⟩ ↦ ⟨hl.mpr a1, hr.mpr a2⟩⟩
    · exact iff_of_false (fun h ↦ hfar_mem m hm ξ hξ h.1 h.2)
        (fun h ↦ hfar_mem m hm ξ₀ (Metric.mem_ball_self hδ_pos) h.1 h.2)
  · by_cases hm : m ∈ S
    · have hdist : |ξ - ξ₀| < d m := (Metric.mem_ball.mp hξ).trans_le (hδ_le_d m hm)
      exact ⟨fun heq ↦ lt_irrefl _ (by
          rw [heq, abs_sub_comm] at hdist; exact hdist.trans_le (min_le_left _ _)),
        fun heq ↦ lt_irrefl _ (by
          rw [heq, abs_sub_comm] at hdist; exact hdist.trans_le (min_le_right _ _))⟩
    · have hdist : -1 < ξ - ξ₀ ∧ ξ - ξ₀ < 1 :=
        abs_lt.mp ((Metric.mem_ball.mp hξ).trans_le hδ_le_one)
      have habs1 := le_abs_self (2 * α)⁻¹
      have habs2 := neg_le_abs (2 * α)⁻¹
      exact ⟨fun heq ↦ hm (hmemS m (by linarith) (by linarith)),
        fun heq ↦ hm (hmemS m (by linarith) (by linarith))⟩

/-- `cauchyCombContSet α β` is open for `0 < β`. -/
theorem isOpen_cauchyCombContSet {α β : ℝ} (hβ : 0 < β) : IsOpen (cauchyCombContSet α β) :=
  Metric.isOpen_iff.mpr fun _ hξ₀ ↦ let ⟨δ, hδ, _, hsub⟩ := exists_ball_combTerm_const hβ hξ₀
    ⟨δ, hδ, hsub⟩

/-- `cauchyCombSpectrum α β w` is continuous on `cauchyCombContSet α β` (`0 < β`). -/
theorem continuousAt_cauchyCombSpectrum {α β w : ℝ} (hβ : 0 < β) {ξ₀ : ℝ}
    (hξ₀ : ξ₀ ∈ cauchyCombContSet α β) : ContinuousAt (cauchyCombSpectrum α β w) ξ₀ := by
  obtain ⟨δ, hδ, hconst, _⟩ := exists_ball_combTerm_const hβ hξ₀
  let a : ℤ := ⌊(ξ₀ - δ - (2 * α)⁻¹) / β⌋; let b : ℤ := ⌈(ξ₀ + δ + (2 * α)⁻¹) / β⌉
  let F : ℝ → ℝ := fun ξ ↦ Real.pi * ∑ m ∈ Finset.Icc a b,
    if ξ₀ ∈ Set.Icc (-(2 * α)⁻¹ + β * m) ((2 * α)⁻¹ + β * m) then
      Real.exp (4 * Real.pi * w * (ξ - β * m)) else 0
  have hF_cont : Continuous F := by
    dsimp only [F]
    refine continuous_const.mul ?_
    induction (Finset.Icc a b) using Finset.cons_induction with
    | empty => simpa using continuous_const
    | cons m s hm ih =>
      simp only [Finset.sum_cons]
      refine Continuous.add ?_ ih
      split_ifs <;> fun_prop
  refine hF_cont.continuousAt.congr (Filter.eventually_of_mem (Metric.ball_mem_nhds ξ₀ hδ)
    fun ξ hξ ↦ Eq.symm ?_)
  have hdist : -δ < ξ - ξ₀ ∧ ξ - ξ₀ < δ := abs_lt.mp (Metric.mem_ball.mp hξ)
  have ha : (a : ℝ) ≤ (ξ - (2 * α)⁻¹) / β :=
    (Int.floor_le ((ξ₀ - δ - (2 * α)⁻¹) / β)).trans
      (div_le_div_of_nonneg_right (by linarith) hβ.le)
  have hb : (ξ + (2 * α)⁻¹) / β ≤ (b : ℝ) :=
    (div_le_div_of_nonneg_right (by linarith) hβ.le).trans
      (Int.le_ceil ((ξ₀ + δ + (2 * α)⁻¹) / β))
  rw [cauchyCombSpectrum_eq_sum_Icc hβ ha hb]
  dsimp only [F]; congr 1
  exact Finset.sum_congr rfl fun m _ ↦ by simp only [Set.indicator_apply, hconst ξ hξ m]

/-- Essential infimum of `cauchyCombSpectrum α β w` over its full-measure continuity locus. -/
def cauchyCombEssInf (α β w : ℝ) : ℝ := sInf (cauchyCombSpectrum α β w '' cauchyCombContSet α β)
theorem cauchyCombEssInf_def (α β w : ℝ) :
    cauchyCombEssInf α β w = sInf (cauchyCombSpectrum α β w '' cauchyCombContSet α β) := by rfl

/-- Essential supremum of `cauchyCombSpectrum α β w` over its full-measure continuity locus. -/
def cauchyCombEssSup (α β w : ℝ) : ℝ := sSup (cauchyCombSpectrum α β w '' cauchyCombContSet α β)
theorem cauchyCombEssSup_def (α β w : ℝ) :
    cauchyCombEssSup α β w = sSup (cauchyCombSpectrum α β w '' cauchyCombContSet α β) := by rfl

private lemma nonempty_cauchyCombContSet (α β : ℝ) : (cauchyCombContSet α β).Nonempty := by
  by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h
  have hae := ae_mem_cauchyCombContSet α β; rw [h, ae_iff] at hae
  simp at hae

private lemma bddBelow_cauchyCombSpectrum_image (α β w : ℝ) :
    BddBelow (cauchyCombSpectrum α β w '' cauchyCombContSet α β) :=
  ⟨0, fun _ ⟨ξ, _, hξ⟩ ↦ hξ ▸ cauchyCombSpectrum_nonneg α β w ξ⟩

private lemma bddAbove_cauchyCombSpectrum_image {α β w : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    BddAbove (cauchyCombSpectrum α β w '' cauchyCombContSet α β) :=
  ⟨_, fun _ ⟨ξ, _, hξ⟩ ↦ hξ ▸ cauchyCombSpectrum_le hα hβ ξ⟩

/-- Almost-everywhere lower bound by `cauchyCombEssInf`. -/
theorem cauchyCombEssInf_le_ae (α β w : ℝ) :
    ∀ᵐ ξ ∂(volume : Measure ℝ), cauchyCombEssInf α β w ≤ cauchyCombSpectrum α β w ξ :=
  (ae_mem_cauchyCombContSet α β).mono fun ξ hξ ↦
    csInf_le (bddBelow_cauchyCombSpectrum_image α β w) ⟨ξ, hξ, rfl⟩

/-- Almost-everywhere upper bound by `cauchyCombEssSup` (`0 < α`, `0 < β`). -/
theorem cauchyCombSpectrum_le_cauchyCombEssSup_ae {α β w : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∀ᵐ ξ ∂(volume : Measure ℝ), cauchyCombSpectrum α β w ξ ≤ cauchyCombEssSup α β w :=
  (ae_mem_cauchyCombContSet α β).mono fun ξ hξ ↦
    le_csSup (bddAbove_cauchyCombSpectrum_image hα hβ) ⟨ξ, hξ, rfl⟩

/-- Strict positivity of `cauchyCombEssInf` when `0 < α`, `0 < β`, `α * β ≤ 1`. -/
theorem cauchyCombEssInf_pos {α β w : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β ≤ 1) :
    0 < cauchyCombEssInf α β w :=
  lt_of_lt_of_le (mul_pos Real.pi_pos (Real.exp_pos _))
    (le_csInf ((nonempty_cauchyCombContSet α β).image _) fun _ ⟨ξ, _, hξ⟩ ↦
      hξ ▸ cauchyCombSpectrum_ge_of_mul_le_one hα hβ hαβ ξ)

/-- Ordering `cauchyCombEssInf α β w ≤ cauchyCombEssSup α β w`. -/
theorem cauchyCombEssInf_le_cauchyCombEssSup {α β w : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    cauchyCombEssInf α β w ≤ cauchyCombEssSup α β w :=
  let ⟨ξ, hξ⟩ := nonempty_cauchyCombContSet α β
  (csInf_le (bddBelow_cauchyCombSpectrum_image α β w) ⟨ξ, hξ, rfl⟩).trans
    (le_csSup (bddAbove_cauchyCombSpectrum_image hα hβ) ⟨ξ, hξ, rfl⟩)

/-- For every `ε > 0`, some positive-radius open ball satisfies
`cauchyCombSpectrum α β w ξ < cauchyCombEssInf α β w + ε`. -/
theorem exists_ball_cauchyCombSpectrum_lt {α β w : ℝ} (hβ : 0 < β) {ε : ℝ} (hε : 0 < ε) :
    ∃ (ξ₀ : ℝ) (r : ℝ), 0 < r ∧
      ∀ ξ ∈ Metric.ball ξ₀ r, cauchyCombSpectrum α β w ξ < cauchyCombEssInf α β w + ε := by
  obtain ⟨_, ⟨ξ₀, hξ₀, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt
    ((nonempty_cauchyCombContSet α β).image _) (lt_add_of_pos_right _ hε)
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp
    ((continuousAt_cauchyCombSpectrum hβ hξ₀).eventually (gt_mem_nhds hlt))
  exact ⟨ξ₀, r, hr, fun ξ hξ ↦ hsub hξ⟩

/-- For every `ε > 0`, some positive-radius open ball satisfies
`cauchyCombEssSup α β w - ε < cauchyCombSpectrum α β w ξ`. -/
theorem exists_ball_cauchyCombSpectrum_gt {α β w : ℝ} (hβ : 0 < β) {ε : ℝ} (hε : 0 < ε) :
    ∃ (ξ₀ : ℝ) (r : ℝ), 0 < r ∧
      ∀ ξ ∈ Metric.ball ξ₀ r, cauchyCombEssSup α β w - ε < cauchyCombSpectrum α β w ξ := by
  obtain ⟨_, ⟨ξ₀, hξ₀, rfl⟩, hgt⟩ := exists_lt_of_lt_csSup
    ((nonempty_cauchyCombContSet α β).image _) (sub_lt_self _ hε)
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp
    ((continuousAt_cauchyCombSpectrum hβ hξ₀).eventually (lt_mem_nhds hgt))
  exact ⟨ξ₀, r, hr, fun ξ hξ ↦ hsub hξ⟩

/-- The `L^∞` norm of `cauchyCombSymbolLp` equals `cauchyCombEssSup`. -/
theorem norm_cauchyCombSymbolLp_eq_essSup {α β w : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ‖cauchyCombSymbolLp α β w hα hβ‖ = cauchyCombEssSup α β w := by
  have hsup_nn : 0 ≤ cauchyCombEssSup α β w :=
    let ⟨ξ, hξ⟩ := nonempty_cauchyCombContSet α β
    (cauchyCombSpectrum_nonneg α β w ξ).trans
      (le_csSup (bddAbove_cauchyCombSpectrum_image hα hβ) ⟨ξ, hξ, rfl⟩)
  refine le_antisymm (Lp.norm_top_le_of_ae_bound hsup_nn ?_)
    (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  · filter_upwards [coeFn_cauchyCombSymbolLp α β w hα hβ,
      cauchyCombSpectrum_le_cauchyCombEssSup_ae hα hβ] with ξ h1 h2
    rwa [h1, norm_cauchyCombSymbol]
  · obtain ⟨ξ₀, r, hr, hball⟩ := exists_ball_cauchyCombSpectrum_gt hβ hε
    by_contra hlt; push Not at hlt
    have hvol : (volume : Measure ℝ) (Metric.ball ξ₀ r) ≠ 0 := by
      rw [Real.volume_ball]; exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
    have hae : ∀ᵐ ξ ∂(volume : Measure ℝ), ξ ∉ Metric.ball ξ₀ r := by
      filter_upwards [coeFn_cauchyCombSymbolLp α β w hα hβ,
        Lp.ae_norm_le_norm_top (cauchyCombSymbolLp α β w hα hβ)] with ξ h1 h2 hξ
      rw [h1, norm_cauchyCombSymbol] at h2; linarith [hball ξ hξ]
    exact hvol (by
      rwa [ae_iff, show {ξ : ℝ | ¬ξ ∉ Metric.ball ξ₀ r} = Metric.ball ξ₀ r by ext; simp] at hae)

/-- The `L^∞` norm of `cauchyCombInvSymbolLp` equals `(cauchyCombEssInf)⁻¹`. -/
theorem norm_cauchyCombInvSymbolLp_eq_inv_essInf {α β w : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α * β ≤ 1) :
    ‖cauchyCombInvSymbolLp α β w hα hβ hαβ‖ = (cauchyCombEssInf α β w)⁻¹ := by
  have hinf_pos : 0 < cauchyCombEssInf α β w := cauchyCombEssInf_pos hα hβ hαβ
  refine le_antisymm (Lp.norm_top_le_of_ae_bound (inv_pos.mpr hinf_pos).le ?_)
      (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  · filter_upwards [coeFn_cauchyCombInvSymbolLp α β w hα hβ hαβ,
      cauchyCombEssInf_le_ae α β w] with ξ h1 h2
    rw [h1, norm_inv, norm_cauchyCombSymbol]; exact inv_anti₀ hinf_pos h2
  · by_contra hlt; push Not at hlt
    have hnorm_pos : 0 < ‖cauchyCombInvSymbolLp α β w hα hβ hαβ‖ + ε :=
      add_pos_of_nonneg_of_pos (norm_nonneg _) hε
    let δ : ℝ := (‖cauchyCombInvSymbolLp α β w hα hβ hαβ‖ + ε)⁻¹ - cauchyCombEssInf α β w
    have hδ : 0 < δ := sub_pos.mpr (by
      rw [inv_eq_one_div, lt_div_iff₀ hnorm_pos, mul_comm,
        ← lt_div_iff₀ hinf_pos, ← inv_eq_one_div]
      exact hlt)
    obtain ⟨ξ₀, r, hr, hball⟩ := exists_ball_cauchyCombSpectrum_lt hβ hδ
    have hvol : (volume : Measure ℝ) (Metric.ball ξ₀ r) ≠ 0 := by
      rw [Real.volume_ball]; exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
    have hval : (cauchyCombEssInf α β w + δ)⁻¹ = ‖cauchyCombInvSymbolLp α β w hα hβ hαβ‖ + ε := by
      dsimp only [δ]; rw [add_sub_cancel, inv_inv]
    have hae : ∀ᵐ ξ ∂(volume : Measure ℝ), ξ ∉ Metric.ball ξ₀ r := by
      filter_upwards [coeFn_cauchyCombInvSymbolLp α β w hα hβ hαβ,
        Lp.ae_norm_le_norm_top (cauchyCombInvSymbolLp α β w hα hβ hαβ)] with ξ h1 h2 hξ
      rw [h1, norm_inv, norm_cauchyCombSymbol] at h2
      have hge := (inv_anti₀ (cauchyCombSpectrum_pos hα hβ hαβ ξ) (hball ξ hξ).le).trans h2
      linarith [hval ▸ hge]
    exact hvol (by
      rwa [ae_iff, show {ξ : ℝ | ¬ξ ∉ Metric.ball ξ₀ r} = Metric.ball ξ₀ r by ext; simp] at hae)

/-- Exact value of `cauchyCombSpectrum α α⁻¹ w` on `(-(2α)⁻¹, (2α)⁻¹)` when $\alpha\beta = 1$. -/
theorem cauchyCombSpectrum_critical_on_Ioo {α w : ℝ} (hα : 0 < α) {ξ : ℝ}
    (hξ : ξ ∈ Set.Ioo (-(2 * α)⁻¹) (2 * α)⁻¹) :
    cauchyCombSpectrum α α⁻¹ w ξ = Real.pi * Real.exp (4 * Real.pi * w * ξ) := by
  rw [cauchyCombSpectrum_apply]; congr 1
  change ∑' m : ℤ, combTerm α α⁻¹ w m ξ = Real.exp (4 * Real.pi * w * ξ)
  have htwo : (2 * α)⁻¹ + (2 * α)⁻¹ = α⁻¹ := by field_simp [hα.ne']; ring
  have hsingle : ∀ m : ℤ, m ≠ 0 → combTerm α α⁻¹ w m ξ = 0 := fun m hm ↦
    Set.indicator_of_notMem (fun hmem ↦ hm (by
      have hm1 : (m : ℝ) < (1 : ℤ) := by
        have := mul_lt_mul_of_pos_left (show α⁻¹ * (m : ℝ) < α⁻¹ by linarith [hmem.1, hξ.2]) hα
        rw [← mul_assoc, mul_inv_cancel₀ hα.ne', one_mul] at this; simpa using this
      have hm2 : ((-1 : ℤ) : ℝ) < m := by
        have := mul_lt_mul_of_pos_left (show -α⁻¹ < α⁻¹ * (m : ℝ) by linarith [hmem.2, hξ.1]) hα
        rw [mul_neg, ← mul_assoc, mul_inv_cancel₀ hα.ne', one_mul] at this; simpa using this
      have := Int.cast_lt.mp hm1; have := Int.cast_lt.mp hm2; omega)) _
  rw [tsum_eq_single (0 : ℤ) hsingle]; dsimp only [combTerm]
  rw [Set.indicator_of_mem (by
    simp only [Int.cast_zero, mul_zero, add_zero]; exact Ioo_subset_Icc_self hξ)]
  simp

private lemma image_cauchyCombSpectrum_critical {α w : ℝ} (hα : 0 < α) (hw : 0 < w) :
    cauchyCombSpectrum α α⁻¹ w '' cauchyCombContSet α α⁻¹ =
      Set.Ioo (Real.pi * Real.exp (-2 * Real.pi * w / α))
        (Real.pi * Real.exp (2 * Real.pi * w / α)) := by
  let φ : ℝ → ℝ := fun ξ ↦ Real.pi * Real.exp (4 * Real.pi * w * ξ)
  have hφ_mono : StrictMono φ := fun x y hxy ↦
    mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hxy (by positivity)))
      Real.pi_pos
  have hφ_lo : φ (-(2 * α)⁻¹) = Real.pi * Real.exp (-2 * Real.pi * w / α) := by
    dsimp only [φ]; congr 2; field_simp [hα.ne']; ring
  have hφ_hi : φ (2 * α)⁻¹ = Real.pi * Real.exp (2 * Real.pi * w / α) := by
    dsimp only [φ]; congr 2; field_simp [hα.ne']; ring
  have htwo : (2 * α)⁻¹ + (2 * α)⁻¹ = α⁻¹ := by field_simp [hα.ne']; ring
  ext y; constructor
  · rintro ⟨ξ, hξ, rfl⟩
    let k : ℤ := ⌊α * ξ + 1 / 2⌋; let η : ℝ := ξ - α⁻¹ * k
    have hη_ge : -(2 * α)⁻¹ ≤ η := by
      have h := mul_le_mul_of_nonneg_left (show -(1 / 2 : ℝ) ≤ α * ξ - k by
        linarith [Int.floor_le (α * ξ + 1 / 2)]) (inv_pos.mpr hα).le
      rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hα.ne', one_mul] at h
      have : α⁻¹ * -(1 / 2) = -(2 * α)⁻¹ := by field_simp [hα.ne']
      linarith
    have hη_lt : η < (2 * α)⁻¹ := by
      have h := mul_lt_mul_of_pos_left (show α * ξ - k < 1 / 2 by
        linarith [Int.lt_floor_add_one (α * ξ + 1 / 2)]) (inv_pos.mpr hα)
      rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hα.ne', one_mul] at h
      have : α⁻¹ * (1 / 2) = (2 * α)⁻¹ := by field_simp [hα.ne']
      linarith
    have hη_mem : η ∈ Set.Ioo (-(2 * α)⁻¹) (2 * α)⁻¹ :=
      ⟨lt_of_le_of_ne hη_ge fun heq ↦ (hξ k).1 (by dsimp only [η] at heq; linarith), hη_lt⟩
    rw [show ξ = η + α⁻¹ * k by dsimp only [η]; ring, cauchyCombSpectrum_add_mul_int,
      cauchyCombSpectrum_critical_on_Ioo hα hη_mem, ← hφ_lo, ← hφ_hi]
    exact ⟨hφ_mono hη_mem.1, hφ_mono hη_mem.2⟩
  · intro hy
    rw [← hφ_lo, ← hφ_hi] at hy
    have hle : -(2 * α)⁻¹ ≤ (2 * α)⁻¹ := by linarith [inv_pos.mpr (mul_pos two_pos hα)]
    obtain ⟨η, hη, rfl⟩ := intermediate_value_Ioo hle
      (by fun_prop : Continuous φ).continuousOn hy
    refine ⟨η, fun m ↦ ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩, cauchyCombSpectrum_critical_on_Ioo hα hη⟩
    · have hm1 : (m : ℝ) < (1 : ℤ) := by
        have := mul_lt_mul_of_pos_left (show α⁻¹ * (m : ℝ) < α⁻¹ by linarith [hη.2]) hα
        rw [← mul_assoc, mul_inv_cancel₀ hα.ne', one_mul] at this; simpa using this
      have hm2 : ((0 : ℤ) : ℝ) < m := by
        have := mul_lt_mul_of_pos_left (show (0 : ℝ) < α⁻¹ * (m : ℝ) by linarith [hη.1]) hα
        rw [mul_zero, ← mul_assoc, mul_inv_cancel₀ hα.ne', one_mul] at this; simpa using this
      have := Int.cast_lt.mp hm1; have := Int.cast_lt.mp hm2; omega
    · have hm1 : ((-1 : ℤ) : ℝ) < m := by
        have := mul_lt_mul_of_pos_left (show -α⁻¹ < α⁻¹ * (m : ℝ) by linarith [hη.1]) hα
        rw [mul_neg, ← mul_assoc, mul_inv_cancel₀ hα.ne', one_mul] at this; simpa using this
      have hm2 : (m : ℝ) < (0 : ℤ) := by
        have := mul_lt_mul_of_pos_left (show α⁻¹ * (m : ℝ) < 0 by linarith [hη.2]) hα
        rw [mul_zero, ← mul_assoc, mul_inv_cancel₀ hα.ne', one_mul] at this; simpa using this
      have := Int.cast_lt.mp hm1; have := Int.cast_lt.mp hm2; omega

/-- Exact essential infimum on the critical hyperbola $\alpha\beta = 1$ (`0 < α`, `0 < w`). -/
theorem cauchyCombEssInf_critical {α w : ℝ} (hα : 0 < α) (hw : 0 < w) :
    cauchyCombEssInf α α⁻¹ w = Real.pi * Real.exp (-2 * Real.pi * w / α) := by
  rw [cauchyCombEssInf_def, image_cauchyCombSpectrum_critical hα hw]
  exact csInf_Ioo (mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by
    have : 0 < 2 * Real.pi * w / α := by positivity
    linarith [show -2 * Real.pi * w / α = -(2 * Real.pi * w / α) by ring])) Real.pi_pos)

/-- Exact essential supremum on the critical hyperbola $\alpha\beta = 1$ (`0 < α`, `0 < w`). -/
theorem cauchyCombEssSup_critical {α w : ℝ} (hα : 0 < α) (hw : 0 < w) :
    cauchyCombEssSup α α⁻¹ w = Real.pi * Real.exp (2 * Real.pi * w / α) := by
  rw [cauchyCombEssSup_def, image_cauchyCombSpectrum_critical hα hw]
  exact csSup_Ioo (mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by
    have : 0 < 2 * Real.pi * w / α := by positivity
    linarith [show -2 * Real.pi * w / α = -(2 * Real.pi * w / α) by ring])) Real.pi_pos)

/-! ### 3. Bounded invertible multiplication operators $\sin(\frac{\pi}{\alpha}(x \pm i w))$ -/

/-- Shifted complex sine factor `t ↦ sin ((π / α) * (t + i w))`. -/
def sinShiftPos (α w : ℝ) (t : ℝ) : ℂ :=
  Complex.sin (((Real.pi / α : ℝ) : ℂ) * ((t : ℂ) + Complex.I * (w : ℂ)))
theorem sinShiftPos_def (α w : ℝ) : sinShiftPos α w = fun t : ℝ ↦
    Complex.sin (((Real.pi / α : ℝ) : ℂ) * ((t : ℂ) + Complex.I * (w : ℂ))) := by rfl
@[simp, grind =] theorem sinShiftPos_apply (α w : ℝ) (t : ℝ) : sinShiftPos α w t =
    Complex.sin (((Real.pi / α : ℝ) : ℂ) * ((t : ℂ) + Complex.I * (w : ℂ))) := by rfl

/-- Shifted complex sine factor `x ↦ sin ((π / α) * (x - i w))`. -/
def sinShiftNeg (α w : ℝ) (x : ℝ) : ℂ :=
  Complex.sin (((Real.pi / α : ℝ) : ℂ) * ((x : ℂ) - Complex.I * (w : ℂ)))
theorem sinShiftNeg_def (α w : ℝ) : sinShiftNeg α w = fun x : ℝ ↦
    Complex.sin (((Real.pi / α : ℝ) : ℂ) * ((x : ℂ) - Complex.I * (w : ℂ))) := by rfl
@[simp, grind =] theorem sinShiftNeg_apply (α w : ℝ) (x : ℝ) : sinShiftNeg α w x =
    Complex.sin (((Real.pi / α : ℝ) : ℂ) * ((x : ℂ) - Complex.I * (w : ℂ))) := by rfl

/-- Complex conjugation swaps `sinShiftNeg` and `sinShiftPos`. -/
theorem star_sinShiftNeg (α w t : ℝ) : star (sinShiftNeg α w t) = sinShiftPos α w t := by
  rw [sinShiftNeg_apply, sinShiftPos_apply, Complex.star_def, ← Complex.sin_conj]
  congr 1; simp [sub_eq_add_neg]

/-- Complex conjugation swaps `sinShiftPos` and `sinShiftNeg`. -/
theorem star_sinShiftPos (α w t : ℝ) : star (sinShiftPos α w t) = sinShiftNeg α w t := by
  rw [← star_sinShiftNeg, star_star]

/-- Exact squared modulus of `sinShiftPos α w t`. -/
theorem norm_sinShiftPos_sq (α w t : ℝ) :
    ‖sinShiftPos α w t‖ ^ 2 =
      Real.sin (Real.pi * t / α) ^ 2 + Real.sinh (Real.pi * w / α) ^ 2 := by
  rw [sinShiftPos_apply, ← Complex.normSq_eq_norm_sq,
    show (((Real.pi / α : ℝ) : ℂ) * ((t : ℂ) + Complex.I * (w : ℂ))) =
      ((Real.pi * t / α : ℝ) : ℂ) + ((Real.pi * w / α : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.sin_add, Complex.sin_mul_I, Complex.cos_mul_I, ← Complex.ofReal_sin,
    ← Complex.ofReal_cos, ← Complex.ofReal_sinh, ← Complex.ofReal_cosh, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero, Complex.add_im, Complex.mul_im, mul_one]
  nlinarith [Real.sin_sq_add_cos_sq (Real.pi * t / α), Real.cosh_sq_sub_sinh_sq (Real.pi * w / α)]

/-- Exact squared modulus of `sinShiftNeg α w t`. -/
theorem norm_sinShiftNeg_sq (α w t : ℝ) :
    ‖sinShiftNeg α w t‖ ^ 2 =
      Real.sin (Real.pi * t / α) ^ 2 + Real.sinh (Real.pi * w / α) ^ 2 := by
  rw [← star_sinShiftPos, norm_star, norm_sinShiftPos_sq]

/-- Uniform lower bound on `‖sinShiftPos α w t‖ ^ 2`. -/
theorem norm_sinShiftPos_sq_ge (α w t : ℝ) :
    (Real.exp (Real.pi * w / α) - Real.exp (-Real.pi * w / α)) ^ 2 / 4 ≤
      ‖sinShiftPos α w t‖ ^ 2 := by
  rw [norm_sinShiftPos_sq, Real.sinh_eq, show -Real.pi * w / α = -(Real.pi * w / α) by ring]
  nlinarith [sq_nonneg (Real.sin (Real.pi * t / α))]

/-- Uniform upper bound on `‖sinShiftPos α w t‖ ^ 2`. -/
theorem norm_sinShiftPos_sq_le (α w t : ℝ) :
    ‖sinShiftPos α w t‖ ^ 2 ≤
      (Real.exp (Real.pi * w / α) + Real.exp (-Real.pi * w / α)) ^ 2 / 4 := by
  rw [norm_sinShiftPos_sq, show -Real.pi * w / α = -(Real.pi * w / α) by ring]
  have h1 : Real.sin (Real.pi * t / α) ^ 2 ≤ 1 := by
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi * t / α), sq_nonneg (Real.cos (Real.pi * t / α))]
  have h2 : Real.sinh (Real.pi * w / α) ^ 2 + 1 = Real.cosh (Real.pi * w / α) ^ 2 := by
    linarith [Real.cosh_sq_sub_sinh_sq (Real.pi * w / α)]
  rw [Real.cosh_eq] at h2; nlinarith

private lemma exp_sub_exp_neg_pos {α w : ℝ} (hα : 0 < α) (hw : 0 < w) :
    0 < Real.exp (Real.pi * w / α) - Real.exp (-Real.pi * w / α) :=
  sub_pos.mpr (Real.exp_lt_exp.mpr (by
    have : 0 < Real.pi * w / α := by positivity
    linarith [show -Real.pi * w / α = -(Real.pi * w / α) by ring]))

/-- Uniform lower bound on `‖sinShiftPos α w t‖`. -/
theorem norm_sinShiftPos_ge (α w t : ℝ) :
    (Real.exp (Real.pi * w / α) - Real.exp (-Real.pi * w / α)) / 2 ≤ ‖sinShiftPos α w t‖ := by
  nlinarith [norm_sinShiftPos_sq_ge α w t, norm_nonneg (sinShiftPos α w t)]

/-- Uniform upper bound on `‖sinShiftPos α w t‖`. -/
theorem norm_sinShiftPos_le (α w t : ℝ) :
    ‖sinShiftPos α w t‖ ≤ (Real.exp (Real.pi * w / α) + Real.exp (-Real.pi * w / α)) / 2 := by
  have : 0 < Real.exp (Real.pi * w / α) + Real.exp (-Real.pi * w / α) := by positivity
  nlinarith [norm_sinShiftPos_sq_le α w t, norm_nonneg (sinShiftPos α w t)]

/-- Uniform lower bound on `‖sinShiftNeg α w t‖`. -/
theorem norm_sinShiftNeg_ge (α w t : ℝ) :
    (Real.exp (Real.pi * w / α) - Real.exp (-Real.pi * w / α)) / 2 ≤ ‖sinShiftNeg α w t‖ := by
  rw [← star_sinShiftPos, norm_star]; exact norm_sinShiftPos_ge α w t

/-- Uniform upper bound on `‖sinShiftNeg α w t‖`. -/
theorem norm_sinShiftNeg_le (α w t : ℝ) :
    ‖sinShiftNeg α w t‖ ≤ (Real.exp (Real.pi * w / α) + Real.exp (-Real.pi * w / α)) / 2 := by
  rw [← star_sinShiftPos, norm_star]; exact norm_sinShiftPos_le α w t

/-- Non-vanishing of `sinShiftPos α w t` (`0 < α`, `0 < w`). -/
theorem sinShiftPos_ne_zero {α w : ℝ} (hα : 0 < α) (hw : 0 < w) (t : ℝ) :
    sinShiftPos α w t ≠ 0 :=
  norm_pos_iff.mp ((half_pos (exp_sub_exp_neg_pos hα hw)).trans_le (norm_sinShiftPos_ge α w t))

/-- Non-vanishing of `sinShiftNeg α w t` (`0 < α`, `0 < w`). -/
theorem sinShiftNeg_ne_zero {α w : ℝ} (hα : 0 < α) (hw : 0 < w) (t : ℝ) :
    sinShiftNeg α w t ≠ 0 := by
  rw [← star_sinShiftPos]; exact star_ne_zero.mpr (sinShiftPos_ne_zero hα hw t)

/-- `sinShiftPos α w` is continuous on `ℝ`. -/
theorem continuous_sinShiftPos (α w : ℝ) : Continuous (sinShiftPos α w) := by
  rw [sinShiftPos_def]; fun_prop

/-- `sinShiftNeg α w` is continuous on `ℝ`. -/
theorem continuous_sinShiftNeg (α w : ℝ) : Continuous (sinShiftNeg α w) := by
  rw [sinShiftNeg_def]; fun_prop

/-- `sinShiftPos α w` belongs to `L^∞(ℝ, ℂ)`. -/
theorem memLp_top_sinShiftPos (α w : ℝ) : MemLp (sinShiftPos α w) ∞ (volume : Measure ℝ) :=
  memLp_top_of_bound (continuous_sinShiftPos α w).aestronglyMeasurable _
    (.of_forall (norm_sinShiftPos_le α w))

/-- `sinShiftNeg α w` belongs to `L^∞(ℝ, ℂ)`. -/
theorem memLp_top_sinShiftNeg (α w : ℝ) : MemLp (sinShiftNeg α w) ∞ (volume : Measure ℝ) :=
  memLp_top_of_bound (continuous_sinShiftNeg α w).aestronglyMeasurable _
    (.of_forall (norm_sinShiftNeg_le α w))

/-- `(sinShiftPos α w)⁻¹` belongs to `L^∞(ℝ, ℂ)` (`0 < α`, `0 < w`). -/
theorem memLp_top_inv_sinShiftPos {α w : ℝ} (hα : 0 < α) (hw : 0 < w) :
    MemLp (fun t : ℝ ↦ (sinShiftPos α w t)⁻¹) ∞ (volume : Measure ℝ) :=
  memLp_top_of_bound ((continuous_sinShiftPos α w).inv₀
    (sinShiftPos_ne_zero hα hw)).aestronglyMeasurable _ (.of_forall fun t ↦ by
      rw [norm_inv]; exact inv_anti₀ (half_pos (exp_sub_exp_neg_pos hα hw))
        (norm_sinShiftPos_ge α w t))

/-- `(sinShiftNeg α w)⁻¹` belongs to `L^∞(ℝ, ℂ)` (`0 < α`, `0 < w`). -/
theorem memLp_top_inv_sinShiftNeg {α w : ℝ} (hα : 0 < α) (hw : 0 < w) :
    MemLp (fun t : ℝ ↦ (sinShiftNeg α w t)⁻¹) ∞ (volume : Measure ℝ) :=
  memLp_top_of_bound ((continuous_sinShiftNeg α w).inv₀
    (sinShiftNeg_ne_zero hα hw)).aestronglyMeasurable _ (.of_forall fun t ↦ by
      rw [norm_inv]; exact inv_anti₀ (half_pos (exp_sub_exp_neg_pos hα hw))
        (norm_sinShiftNeg_ge α w t))

/-- Bundled `L^∞` symbol for `sinShiftPos α w`. -/
def sinShiftPosLp (α w : ℝ) : Lp ℂ ∞ (volume : Measure ℝ) :=
  (memLp_top_sinShiftPos α w).toLp (sinShiftPos α w)

/-- Bundled `L^∞` symbol for `sinShiftNeg α w`. -/
def sinShiftNegLp (α w : ℝ) : Lp ℂ ∞ (volume : Measure ℝ) :=
  (memLp_top_sinShiftNeg α w).toLp (sinShiftNeg α w)

/-- Bundled `L^∞` symbol for `(sinShiftPos α w)⁻¹`. -/
def invSinShiftPosLp (α w : ℝ) (hα : 0 < α) (hw : 0 < w) : Lp ℂ ∞ (volume : Measure ℝ) :=
  (memLp_top_inv_sinShiftPos hα hw).toLp (fun t ↦ (sinShiftPos α w t)⁻¹)

/-- Bundled `L^∞` symbol for `(sinShiftNeg α w)⁻¹`. -/
def invSinShiftNegLp (α w : ℝ) (hα : 0 < α) (hw : 0 < w) : Lp ℂ ∞ (volume : Measure ℝ) :=
  (memLp_top_inv_sinShiftNeg hα hw).toLp (fun t ↦ (sinShiftNeg α w t)⁻¹)

/-- Bounded multiplication operator `f ↦ sin ((π / α) * (· + i w)) * f` on `L²(ℝ, ℂ)`. -/
def sinShiftPosCLM (α w : ℝ) : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  Lp.multiplicationOperator (sinShiftPosLp α w)
theorem sinShiftPosCLM_def (α w : ℝ) :
    sinShiftPosCLM α w = Lp.multiplicationOperator (sinShiftPosLp α w) := by rfl

/-- Bounded multiplication operator `f ↦ sin ((π / α) * (· - i w)) * f` on `L²(ℝ, ℂ)`. -/
def sinShiftNegCLM (α w : ℝ) : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  Lp.multiplicationOperator (sinShiftNegLp α w)
theorem sinShiftNegCLM_def (α w : ℝ) :
    sinShiftNegCLM α w = Lp.multiplicationOperator (sinShiftNegLp α w) := by rfl

/-- Bounded multiplication operator `f ↦ sin ((π / α) * (· + i w))⁻¹ * f` on `L²(ℝ, ℂ)`. -/
def invSinShiftPosCLM (α w : ℝ) (hα : 0 < α) (hw : 0 < w) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  Lp.multiplicationOperator (invSinShiftPosLp α w hα hw)
theorem invSinShiftPosCLM_def (α w : ℝ) (hα : 0 < α) (hw : 0 < w) :
    invSinShiftPosCLM α w hα hw = Lp.multiplicationOperator (invSinShiftPosLp α w hα hw) := by rfl

/-- Bounded multiplication operator `f ↦ sin ((π / α) * (· - i w))⁻¹ * f` on `L²(ℝ, ℂ)`. -/
def invSinShiftNegCLM (α w : ℝ) (hα : 0 < α) (hw : 0 < w) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  Lp.multiplicationOperator (invSinShiftNegLp α w hα hw)
theorem invSinShiftNegCLM_def (α w : ℝ) (hα : 0 < α) (hw : 0 < w) :
    invSinShiftNegCLM α w hα hw = Lp.multiplicationOperator (invSinShiftNegLp α w hα hw) := by rfl

/-- Almost-everywhere evaluation of `sinShiftPosCLM`. -/
theorem coeFn_sinShiftPosCLM (α w : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (⇑(sinShiftPosCLM α w f) : ℝ → ℂ) =ᵐ[volume] fun t ↦ sinShiftPos α w t * f t := by
  filter_upwards [Lp.multiplicationOperator_ae (sinShiftPosLp α w) f,
    (memLp_top_sinShiftPos α w).coeFn_toLp] with t h1 h2
  rw [sinShiftPosCLM_def, h1, smul_eq_mul, sinShiftPosLp, h2]

/-- Almost-everywhere evaluation of `sinShiftNegCLM`. -/
theorem coeFn_sinShiftNegCLM (α w : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (⇑(sinShiftNegCLM α w f) : ℝ → ℂ) =ᵐ[volume] fun t ↦ sinShiftNeg α w t * f t := by
  filter_upwards [Lp.multiplicationOperator_ae (sinShiftNegLp α w) f,
    (memLp_top_sinShiftNeg α w).coeFn_toLp] with t h1 h2
  rw [sinShiftNegCLM_def, h1, smul_eq_mul, sinShiftNegLp, h2]

/-- Almost-everywhere evaluation of `invSinShiftPosCLM`. -/
theorem coeFn_invSinShiftPosCLM {α w : ℝ} (hα : 0 < α) (hw : 0 < w)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (⇑(invSinShiftPosCLM α w hα hw f) : ℝ → ℂ) =ᵐ[volume]
      fun t ↦ (sinShiftPos α w t)⁻¹ * f t := by
  filter_upwards [Lp.multiplicationOperator_ae (invSinShiftPosLp α w hα hw) f,
    (memLp_top_inv_sinShiftPos hα hw).coeFn_toLp] with t h1 h2
  rw [invSinShiftPosCLM_def, h1, smul_eq_mul, invSinShiftPosLp, h2]

/-- Almost-everywhere evaluation of `invSinShiftNegCLM`. -/
theorem coeFn_invSinShiftNegCLM {α w : ℝ} (hα : 0 < α) (hw : 0 < w)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (⇑(invSinShiftNegCLM α w hα hw f) : ℝ → ℂ) =ᵐ[volume]
      fun t ↦ (sinShiftNeg α w t)⁻¹ * f t := by
  filter_upwards [Lp.multiplicationOperator_ae (invSinShiftNegLp α w hα hw) f,
    (memLp_top_inv_sinShiftNeg hα hw).coeFn_toLp] with t h1 h2
  rw [invSinShiftNegCLM_def, h1, smul_eq_mul, invSinShiftNegLp, h2]

/-- Inverse composition identities for `sinShiftPosCLM` and `invSinShiftPosCLM`. -/
theorem sinShiftPosCLM_comp_invSinShiftPosCLM {α w : ℝ} (hα : 0 < α) (hw : 0 < w) :
    sinShiftPosCLM α w ∘L invSinShiftPosCLM α w hα hw = ContinuousLinearMap.id ℂ _ := by
  ext1 f; apply Lp.ext
  filter_upwards [coeFn_sinShiftPosCLM α w (invSinShiftPosCLM α w hα hw f),
    coeFn_invSinShiftPosCLM hα hw f] with t h1 h2
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
  rw [h1, h2, ← mul_assoc, mul_inv_cancel₀ (sinShiftPos_ne_zero hα hw t), one_mul]

theorem invSinShiftPosCLM_comp_sinShiftPosCLM {α w : ℝ} (hα : 0 < α) (hw : 0 < w) :
    invSinShiftPosCLM α w hα hw ∘L sinShiftPosCLM α w = ContinuousLinearMap.id ℂ _ := by
  ext1 f; apply Lp.ext
  filter_upwards [coeFn_invSinShiftPosCLM hα hw (sinShiftPosCLM α w f),
    coeFn_sinShiftPosCLM α w f] with t h1 h2
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
  rw [h1, h2, ← mul_assoc, inv_mul_cancel₀ (sinShiftPos_ne_zero hα hw t), one_mul]

/-- Inverse composition identities for `sinShiftNegCLM` and `invSinShiftNegCLM`. -/
theorem sinShiftNegCLM_comp_invSinShiftNegCLM {α w : ℝ} (hα : 0 < α) (hw : 0 < w) :
    sinShiftNegCLM α w ∘L invSinShiftNegCLM α w hα hw = ContinuousLinearMap.id ℂ _ := by
  ext1 f; apply Lp.ext
  filter_upwards [coeFn_sinShiftNegCLM α w (invSinShiftNegCLM α w hα hw f),
    coeFn_invSinShiftNegCLM hα hw f] with t h1 h2
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
  rw [h1, h2, ← mul_assoc, mul_inv_cancel₀ (sinShiftNeg_ne_zero hα hw t), one_mul]

theorem invSinShiftNegCLM_comp_sinShiftNegCLM {α w : ℝ} (hα : 0 < α) (hw : 0 < w) :
    invSinShiftNegCLM α w hα hw ∘L sinShiftNegCLM α w = ContinuousLinearMap.id ℂ _ := by
  ext1 f; apply Lp.ext
  filter_upwards [coeFn_invSinShiftNegCLM hα hw (sinShiftNegCLM α w f),
    coeFn_sinShiftNegCLM α w f] with t h1 h2
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
  rw [h1, h2, ← mul_assoc, inv_mul_cancel₀ (sinShiftNeg_ne_zero hα hw t), one_mul]

/-- Topological linear automorphism `L²(ℝ, ℂ) ≃L[ℂ] L²(ℝ, ℂ)` by `sin ((π / α) * (t + i w))`. -/
def sinShiftPosCLE (α w : ℝ) (hα : 0 < α) (hw : 0 < w) :
    Lp ℂ 2 (volume : Measure ℝ) ≃L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  { (sinShiftPosCLM α w).toLinearMap with
    invFun := invSinShiftPosCLM α w hα hw
    left_inv := fun f ↦ DFunLike.congr_fun
      (invSinShiftPosCLM_comp_sinShiftPosCLM hα hw) f
    right_inv := fun f ↦ DFunLike.congr_fun
      (sinShiftPosCLM_comp_invSinShiftPosCLM hα hw) f
    continuous_toFun := (sinShiftPosCLM α w).continuous
    continuous_invFun := (invSinShiftPosCLM α w hα hw).continuous }

/-- Topological linear automorphism `L²(ℝ, ℂ) ≃L[ℂ] L²(ℝ, ℂ)` by `sin ((π / α) * (x - i w))`. -/
def sinShiftNegCLE (α w : ℝ) (hα : 0 < α) (hw : 0 < w) :
    Lp ℂ 2 (volume : Measure ℝ) ≃L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  { (sinShiftNegCLM α w).toLinearMap with
    invFun := invSinShiftNegCLM α w hα hw
    left_inv := fun f ↦ DFunLike.congr_fun
      (invSinShiftNegCLM_comp_sinShiftNegCLM hα hw) f
    right_inv := fun f ↦ DFunLike.congr_fun
      (sinShiftNegCLM_comp_invSinShiftNegCLM hα hw) f
    continuous_toFun := (sinShiftNegCLM α w).continuous
    continuous_invFun := (invSinShiftNegCLM α w hα hw).continuous }

/-- Adjoint relation `(invSinShiftNegCLM α w hα hw)† = invSinShiftPosCLM α w hα hw`. -/
theorem adjoint_invSinShiftNegCLM {α w : ℝ} (hα : 0 < α) (hw : 0 < w) :
    ContinuousLinearMap.adjoint (invSinShiftNegCLM α w hα hw) =
      invSinShiftPosCLM α w hα hw := by
  rw [invSinShiftNegCLM_def, Lp.adjoint_multiplicationOperator, invSinShiftPosCLM_def]
  congr 1; apply Lp.ext
  filter_upwards [Lp.coeFn_star (invSinShiftNegLp α w hα hw),
    (memLp_top_inv_sinShiftNeg hα hw).coeFn_toLp,
    (memLp_top_inv_sinShiftPos hα hw).coeFn_toLp] with t h1 h2 h3
  rw [h1, Pi.star_apply, invSinShiftNegLp, h2, invSinShiftPosLp, h3, star_inv₀, star_sinShiftNeg]

/-- `L²` norm lower and upper bounds for `sinShiftPosCLM α w u`. -/
theorem norm_sinShiftPosCLM_sq_bounds (α w : ℝ) (u : Lp ℂ 2 (volume : Measure ℝ)) :
    (Real.exp (Real.pi * w / α) - Real.exp (-Real.pi * w / α)) ^ 2 / 4 * ‖u‖ ^ 2 ≤
      ‖sinShiftPosCLM α w u‖ ^ 2 ∧
    ‖sinShiftPosCLM α w u‖ ^ 2 ≤
      (Real.exp (Real.pi * w / α) + Real.exp (-Real.pi * w / α)) ^ 2 / 4 * ‖u‖ ^ 2 := by
  have hae : (fun t ↦ ‖(sinShiftPosCLM α w u : ℝ → ℂ) t‖ ^ 2) =ᵐ[volume]
      fun t ↦ ‖sinShiftPos α w t‖ ^ 2 * ‖u t‖ ^ 2 :=
    (coeFn_sinShiftPosCLM α w u).mono fun t ht ↦ by dsimp only; rw [ht, norm_mul, mul_pow]
  have h1 : ‖sinShiftPosCLM α w u‖ ^ 2 = ∫ t, ‖sinShiftPos α w t‖ ^ 2 * ‖u t‖ ^ 2 ∂volume := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]; exact integral_congr_ae hae
  have hint_mu : Integrable (fun t ↦ ‖sinShiftPos α w t‖ ^ 2 * ‖u t‖ ^ 2) volume :=
    ((Lp.memLp (sinShiftPosCLM α w u)).norm.integrable_sq).congr hae
  have hint_u : Integrable (fun t ↦ ‖u t‖ ^ 2) volume := (Lp.memLp u).norm.integrable_sq
  rw [h1, ← Lp.integral_norm_sq_eq_norm_sq u, ← integral_const_mul, ← integral_const_mul]
  exact ⟨integral_mono (hint_u.const_mul _) hint_mu fun t ↦
      mul_le_mul_of_nonneg_right (norm_sinShiftPos_sq_ge α w t) (sq_nonneg _),
    integral_mono hint_mu (hint_u.const_mul _) fun t ↦
      mul_le_mul_of_nonneg_right (norm_sinShiftPos_sq_le α w t) (sq_nonneg _)⟩

/-- Multiplication of `cauchyKernelLp (w : ℂ)` by `sin ((π / α) * (x - i w))` equals
`sinDivKernelLp α w`. -/
theorem sinShiftNegCLM_cauchyKernelLp {α w : ℝ} (hw : 0 < w) :
    sinShiftNegCLM α w (cauchyKernelLp (w : ℂ) hw.ne') = sinDivKernelLp α w hw.ne' := by
  apply Lp.ext
  filter_upwards [coeFn_sinShiftNegCLM α w (cauchyKernelLp (w : ℂ) hw.ne'),
    coeFn_cauchyKernelLp (w : ℂ) hw.ne', coeFn_sinDivKernelLp α w hw.ne'] with x h1 h2 h3
  rw [h1, h2, h3, sinShiftNeg_apply, cauchyKernel_apply, sinDivKernel_apply,
    div_eq_mul_inv (Complex.sin _)]

end Papers.arxiv_2212_08915
