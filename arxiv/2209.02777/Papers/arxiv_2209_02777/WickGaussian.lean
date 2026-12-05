module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhinav Anand, Chandra R. Murthy, Ribhu
   Chopra, "Impact of Mobility on Downlink Cell-Free Massive MIMO Systems", arXiv:2209.02777
   (v1), https://arxiv.org/abs/2209.02777. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_02777.SystemModel

/-!
# Complex Gaussian Wick Calculus on `cellFreeMeasure`

This module develops the circularly symmetric complex Gaussian moment calculus up to fourth order
for the independent `CN(0, 1)` modes `stdMode idx` on `cellFreeMeasure` and provides a
sesquilinear `L²` inner product `cfInner` on degree-`≤ 2` mode polynomials.

## Main declarations

- **Fundamental complex Gaussian Wick identities**: `integrable_prod_stdMode_mul_prod_conj`,
  `integral_stdMode`, `integral_stdMode_mul_stdMode`, `integral_stdMode_mul_conj`,
  `integral_stdMode_mul_conj_mul_conj`, `integral_stdMode_quad_mul`.
- **Linear and quadratic mode predicates**: `IsLinearMode`, `IsPoly2Mode`, `isPoly2Mode_sum`,
  `isPoly2Mode_const_mul`, `isPoly2Mode_sub`.
- **Sesquilinear expectation inner product**: `cfInner`, `cfInner_def`,
  `cfInner_self_eq_integral_normSq`, `cfInner_conj_symm`, `cfInner_add_left`,
  `cfInner_add_right`, `cfInner_sub_left`, `cfInner_sub_right`, `cfInner_sum_left`,
  `cfInner_sum_right`, `IsLinearMode.cfInner_quad_quad`, `IsLinearMode.integral_quad_mul_quad`,
  `IsLinearMode.cfInner_quad_linear`.

## Source correspondence

- `main.tex`:
  - Appendix A: fourth-order circularly symmetric complex
    Gaussian moment evaluations for quadratic forms in channel and noise vectors.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory Matrix ProbabilityTheory
open scoped BigOperators Nat Real

namespace Papers.arxiv_2209_02777

/-! ### 1. Complex Gaussian Wick Identities on `cellFreeMeasure` -/

private noncomputable def modeRealCoeff {M L K τUp τDp τDd : ℕ}
    (idx : CellFreeNoiseIdx M L K τUp τDp τDd)
    (r : Fin (2 * Fintype.card (CellFreeNoiseIdx M L K τUp τDp τDd))) : ℂ :=
  let i := (Fintype.equivFin (CellFreeNoiseIdx M L K τUp τDp τDd) idx).1
  if r.1 = 2 * i then ((Real.sqrt 2)⁻¹ : ℝ)
  else if r.1 = 2 * i + 1 then ((Real.sqrt 2)⁻¹ : ℝ) * Complex.I
  else 0

private noncomputable def conjModeRealCoeff {M L K τUp τDp τDd : ℕ}
    (idx : CellFreeNoiseIdx M L K τUp τDp τDd)
    (r : Fin (2 * Fintype.card (CellFreeNoiseIdx M L K τUp τDp τDd))) : ℂ :=
  let i := (Fintype.equivFin (CellFreeNoiseIdx M L K τUp τDp τDd) idx).1
  if r.1 = 2 * i then ((Real.sqrt 2)⁻¹ : ℝ)
  else if r.1 = 2 * i + 1 then -(((Real.sqrt 2)⁻¹ : ℝ) * Complex.I)
  else 0

private lemma sum_fin_two_mul_eq {n : ℕ} (f : Fin (2 * n) → ℂ) (i : ℕ) (hi : i < n)
    (h0 : ∀ r : Fin (2 * n), r.1 ≠ 2 * i → r.1 ≠ 2 * i + 1 → f r = 0) :
    (∑ r : Fin (2 * n), f r) = f ⟨2 * i, by omega⟩ + f ⟨2 * i + 1, by omega⟩ := by
  let r0 : Fin (2 * n) := ⟨2 * i, by omega⟩
  let r1 : Fin (2 * n) := ⟨2 * i + 1, by omega⟩
  have hr01 : r0 ≠ r1 := by simp [Fin.ext_iff, r0, r1]
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ r0)]
  rw [← Finset.add_sum_erase (Finset.univ.erase r0) f
      (Finset.mem_erase.mpr ⟨hr01.symm, Finset.mem_univ r1⟩)]
  rw [← add_assoc]
  have hrest : ∑ r ∈ (Finset.univ.erase r0).erase r1, f r = 0 :=
    Finset.sum_eq_zero fun r hr ↦ h0 r
      (fun eq ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1 (Fin.ext eq))
      (fun eq ↦ (Finset.mem_erase.mp hr).1 (Fin.ext eq))
  rw [hrest, add_zero]

private lemma modeRealCoeff_eq_zero {M L K τUp τDp τDd : ℕ}
    (idx : CellFreeNoiseIdx M L K τUp τDp τDd)
    {r : Fin (2 * Fintype.card (CellFreeNoiseIdx M L K τUp τDp τDd))}
    (h0 : r.1 ≠ 2 * (Fintype.equivFin (CellFreeNoiseIdx M L K τUp τDp τDd) idx).1)
    (h1 : r.1 ≠ 2 * (Fintype.equivFin (CellFreeNoiseIdx M L K τUp τDp τDd) idx).1 + 1) :
    modeRealCoeff idx r = 0 := by
  simp [modeRealCoeff, h0, h1]

private lemma conjModeRealCoeff_eq_zero {M L K τUp τDp τDd : ℕ}
    (idx : CellFreeNoiseIdx M L K τUp τDp τDd)
    {r : Fin (2 * Fintype.card (CellFreeNoiseIdx M L K τUp τDp τDd))}
    (h0 : r.1 ≠ 2 * (Fintype.equivFin (CellFreeNoiseIdx M L K τUp τDp τDd) idx).1)
    (h1 : r.1 ≠ 2 * (Fintype.equivFin (CellFreeNoiseIdx M L K τUp τDp τDd) idx).1 + 1) :
    conjModeRealCoeff idx r = 0 := by
  simp [conjModeRealCoeff, h0, h1]

private lemma stdMode_eq_sum {M L K τUp τDp τDd : ℕ}
    (idx : CellFreeNoiseIdx M L K τUp τDp τDd)
    (ω : CellFreeSampleSpace M L K τUp τDp τDd) :
    stdMode idx ω = ∑ r, modeRealCoeff idx r * (ω r : ℂ) := by
  let e := Fintype.equivFin (CellFreeNoiseIdx M L K τUp τDp τDd)
  let i := (e idx).1
  have hsum := sum_fin_two_mul_eq (fun r ↦ modeRealCoeff idx r * (ω r : ℂ)) i (e idx).2
    fun r h0 h1 ↦ by rw [modeRealCoeff_eq_zero idx h0 h1, zero_mul]
  rw [hsum, stdMode_def]
  have hne : (2 * i + 1 : ℕ) ≠ 2 * i := by omega
  have hr0 : modeRealCoeff idx ⟨2 * i, by omega⟩ = ((Real.sqrt 2)⁻¹ : ℝ) := by
    simp [modeRealCoeff, i, e]
  have hr1 : modeRealCoeff idx ⟨2 * i + 1, by omega⟩ = ((Real.sqrt 2)⁻¹ : ℝ) * Complex.I := by
    simp only [modeRealCoeff, i, e, hne, ite_false, ite_true]
  rw [hr0, hr1]
  ring

private lemma conj_stdMode_eq_sum {M L K τUp τDp τDd : ℕ}
    (idx : CellFreeNoiseIdx M L K τUp τDp τDd)
    (ω : CellFreeSampleSpace M L K τUp τDp τDd) :
    starRingEnd ℂ (stdMode idx ω) = ∑ r, conjModeRealCoeff idx r * (ω r : ℂ) := by
  let e := Fintype.equivFin (CellFreeNoiseIdx M L K τUp τDp τDd)
  let i := (e idx).1
  have hsum := sum_fin_two_mul_eq (fun r ↦ conjModeRealCoeff idx r * (ω r : ℂ)) i (e idx).2
    fun r h0 h1 ↦ by rw [conjModeRealCoeff_eq_zero idx h0 h1, zero_mul]
  rw [hsum, stdMode_def]
  simp only [map_mul, map_add, Complex.conj_ofReal, Complex.conj_I]
  have hne : (2 * i + 1 : ℕ) ≠ 2 * i := by omega
  have hr0 : conjModeRealCoeff idx ⟨2 * i, by omega⟩ = ((Real.sqrt 2)⁻¹ : ℝ) := by
    simp [conjModeRealCoeff, i, e]
  have hr1 : conjModeRealCoeff idx ⟨2 * i + 1, by omega⟩ =
      -(((Real.sqrt 2)⁻¹ : ℝ) * Complex.I) := by
    simp only [conjModeRealCoeff, i, e, hne, ite_false, ite_true]
  rw [hr0, hr1]
  ring

private lemma inv_sqrt2_complex_sq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 = (1 / 2 : ℂ) := by
  rw [← Complex.ofReal_pow, inv_pow, Real.sq_sqrt (by norm_num)]
  norm_num

private lemma sum_modeRealCoeff_mul {M L K τUp τDp τDd : ℕ}
    (idx₁ idx₂ : CellFreeNoiseIdx M L K τUp τDp τDd) :
    ∑ r, modeRealCoeff idx₁ r * modeRealCoeff idx₂ r = 0 := by
  by_cases h : (Fintype.equivFin (CellFreeNoiseIdx M L K τUp τDp τDd) idx₁).1 =
      (Fintype.equivFin (CellFreeNoiseIdx M L K τUp τDp τDd) idx₂).1
  · have hidx : ∀ r, modeRealCoeff idx₂ r = modeRealCoeff idx₁ r := fun r ↦ by
      simp [modeRealCoeff, h]
    simp_rw [hidx]
    let e := Fintype.equivFin (CellFreeNoiseIdx M L K τUp τDp τDd)
    let i₁ := (e idx₁).1
    rw [sum_fin_two_mul_eq (fun r ↦ modeRealCoeff idx₁ r * modeRealCoeff idx₁ r) i₁ (e idx₁).2
      fun r h0 h1 ↦ by rw [modeRealCoeff_eq_zero idx₁ h0 h1, mul_zero]]
    have hne : (2 * i₁ + 1 : ℕ) ≠ 2 * i₁ := by omega
    have hr0 : modeRealCoeff idx₁ ⟨2 * i₁, by omega⟩ = ((Real.sqrt 2)⁻¹ : ℝ) := by
      simp [modeRealCoeff, i₁, e]
    have hr1 : modeRealCoeff idx₁ ⟨2 * i₁ + 1, by omega⟩ = ((Real.sqrt 2)⁻¹ : ℝ) * Complex.I := by
      simp only [modeRealCoeff, i₁, e, hne, ite_false, ite_true]
    rw [hr0, hr1]
    calc (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) +
          (((Real.sqrt 2)⁻¹ : ℝ) * Complex.I) * (((Real.sqrt 2)⁻¹ : ℝ) * Complex.I)
        = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 * (1 + Complex.I ^ 2) := by ring
      _ = 0 := by rw [Complex.I_sq]; ring
  · refine Finset.sum_eq_zero fun r _ ↦ ?_
    dsimp only [modeRealCoeff]
    split_ifs <;> simp_all <;> omega

private lemma sum_conjModeRealCoeff_mul {M L K τUp τDp τDd : ℕ}
    (idx₁ idx₂ : CellFreeNoiseIdx M L K τUp τDp τDd) :
    ∑ r, conjModeRealCoeff idx₁ r * conjModeRealCoeff idx₂ r = 0 := by
  by_cases h : (Fintype.equivFin (CellFreeNoiseIdx M L K τUp τDp τDd) idx₁).1 =
      (Fintype.equivFin (CellFreeNoiseIdx M L K τUp τDp τDd) idx₂).1
  · have hidx : ∀ r, conjModeRealCoeff idx₂ r = conjModeRealCoeff idx₁ r := fun r ↦ by
      simp [conjModeRealCoeff, h]
    simp_rw [hidx]
    let e := Fintype.equivFin (CellFreeNoiseIdx M L K τUp τDp τDd)
    let i₁ := (e idx₁).1
    rw [sum_fin_two_mul_eq (fun r ↦ conjModeRealCoeff idx₁ r * conjModeRealCoeff idx₁ r)
      i₁ (e idx₁).2 fun r h0 h1 ↦ by rw [conjModeRealCoeff_eq_zero idx₁ h0 h1, mul_zero]]
    have hne : (2 * i₁ + 1 : ℕ) ≠ 2 * i₁ := by omega
    have hr0 : conjModeRealCoeff idx₁ ⟨2 * i₁, by omega⟩ = ((Real.sqrt 2)⁻¹ : ℝ) := by
      simp [conjModeRealCoeff, i₁, e]
    have hr1 : conjModeRealCoeff idx₁ ⟨2 * i₁ + 1, by omega⟩ =
        -(((Real.sqrt 2)⁻¹ : ℝ) * Complex.I) := by
      simp only [conjModeRealCoeff, i₁, e, hne, ite_false, ite_true]
    rw [hr0, hr1]
    calc (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) +
          (-(((Real.sqrt 2)⁻¹ : ℝ) * Complex.I)) * (-(((Real.sqrt 2)⁻¹ : ℝ) * Complex.I))
        = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 * (1 + Complex.I ^ 2) := by ring
      _ = 0 := by rw [Complex.I_sq]; ring
  · refine Finset.sum_eq_zero fun r _ ↦ ?_
    dsimp only [conjModeRealCoeff]
    split_ifs <;> simp_all <;> omega

private lemma sum_modeRealCoeff_mul_conj {M L K τUp τDp τDd : ℕ}
    (idx₁ idx₂ : CellFreeNoiseIdx M L K τUp τDp τDd) :
    ∑ r, modeRealCoeff idx₁ r * conjModeRealCoeff idx₂ r = if idx₁ = idx₂ then 1 else 0 := by
  by_cases h : idx₁ = idx₂
  · subst h
    rw [ite_eq_left rfl]
    let e := Fintype.equivFin (CellFreeNoiseIdx M L K τUp τDp τDd)
    let i₁ := (e idx₁).1
    rw [sum_fin_two_mul_eq (fun r ↦ modeRealCoeff idx₁ r * conjModeRealCoeff idx₁ r)
      i₁ (e idx₁).2 fun r h0 h1 ↦ by rw [modeRealCoeff_eq_zero idx₁ h0 h1, zero_mul]]
    have hne : (2 * i₁ + 1 : ℕ) ≠ 2 * i₁ := by omega
    have ha0 : modeRealCoeff idx₁ ⟨2 * i₁, by omega⟩ = ((Real.sqrt 2)⁻¹ : ℝ) := by
      simp [modeRealCoeff, i₁, e]
    have hb0 : conjModeRealCoeff idx₁ ⟨2 * i₁, by omega⟩ = ((Real.sqrt 2)⁻¹ : ℝ) := by
      simp [conjModeRealCoeff, i₁, e]
    have ha1 : modeRealCoeff idx₁ ⟨2 * i₁ + 1, by omega⟩ = ((Real.sqrt 2)⁻¹ : ℝ) * Complex.I := by
      simp only [modeRealCoeff, i₁, e, hne, ite_false, ite_true]
    have hb1 : conjModeRealCoeff idx₁ ⟨2 * i₁ + 1, by omega⟩ =
        -(((Real.sqrt 2)⁻¹ : ℝ) * Complex.I) := by
      simp only [conjModeRealCoeff, i₁, e, hne, ite_false, ite_true]
    rw [ha0, hb0, ha1, hb1]
    calc (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) +
          (((Real.sqrt 2)⁻¹ : ℝ) * Complex.I) * (-(((Real.sqrt 2)⁻¹ : ℝ) * Complex.I))
        = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 * (1 - Complex.I ^ 2) := by ring
      _ = 1 := by rw [inv_sqrt2_complex_sq, Complex.I_sq]; norm_num
  · rw [ite_eq_right h]
    have hi_ne : (Fintype.equivFin (CellFreeNoiseIdx M L K τUp τDp τDd) idx₁).1 ≠
        (Fintype.equivFin (CellFreeNoiseIdx M L K τUp τDp τDd) idx₂).1 :=
      fun hi_eq ↦ h ((Fintype.equivFin _).injective (Fin.ext hi_eq))
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    dsimp only [modeRealCoeff, conjModeRealCoeff]
    split_ifs <;> simp_all <;> omega

/-- Any finite product of `stdMode`s and conjugated `stdMode`s is integrable under
`cellFreeMeasure`. -/
theorem integrable_prod_stdMode_mul_prod_conj {M L K τUp τDp τDd p q : ℕ}
    (u : Fin p → CellFreeNoiseIdx M L K τUp τDp τDd)
    (v : Fin q → CellFreeNoiseIdx M L K τUp τDp τDd) :
    Integrable
      (fun ω : CellFreeSampleSpace M L K τUp τDp τDd ↦
        (∏ i : Fin p, stdMode (u i) ω) * (∏ j : Fin q, starRingEnd ℂ (stdMode (v j) ω)))
      (cellFreeMeasure M L K τUp τDp τDd) := by
  let c : Fin (p + q) → Fin (2 * Fintype.card (CellFreeNoiseIdx M L K τUp τDp τDd)) → ℂ :=
    Fin.addCases (fun i ↦ modeRealCoeff (u i)) (fun j ↦ conjModeRealCoeff (v j))
  rw [cellFreeMeasure_def]
  refine (integrable_prod_linForm_stdRealGaussianPi c).congr (ae_of_all _ fun ω ↦ ?_)
  simp only [linForm_apply, Fin.prod_univ_add, c, Fin.addCases_left, Fin.addCases_right]
  simp_rw [← stdMode_eq_sum, ← conj_stdMode_eq_sum]

private lemma integrable_stdMode_1 {M L K τUp τDp τDd : ℕ}
    (i : CellFreeNoiseIdx M L K τUp τDp τDd) :
    Integrable (fun ω ↦ stdMode i ω) (cellFreeMeasure M L K τUp τDp τDd) := by
  simpa only [Fin.prod_univ_one, Finset.univ_eq_empty, Finset.prod_empty, mul_one] using
    integrable_prod_stdMode_mul_prod_conj (p := 1) (q := 0) (fun _ ↦ i) Fin.elim0

private lemma integrable_stdMode_2_0 {M L K τUp τDp τDd : ℕ}
    (i j : CellFreeNoiseIdx M L K τUp τDp τDd) :
    Integrable (fun ω ↦ stdMode i ω * stdMode j ω) (cellFreeMeasure M L K τUp τDp τDd) := by
  simpa only [Fin.prod_univ_two, Finset.univ_eq_empty, Finset.prod_empty, mul_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] using
    integrable_prod_stdMode_mul_prod_conj (p := 2) (q := 0) ![i, j] Fin.elim0

private lemma integrable_stdMode_1_1 {M L K τUp τDp τDd : ℕ}
    (i j : CellFreeNoiseIdx M L K τUp τDp τDd) :
    Integrable (fun ω ↦ stdMode i ω * starRingEnd ℂ (stdMode j ω))
      (cellFreeMeasure M L K τUp τDp τDd) := by
  simpa only [Fin.prod_univ_one] using
    integrable_prod_stdMode_mul_prod_conj (p := 1) (q := 1) (fun _ ↦ i) (fun _ ↦ j)

private lemma integrable_stdMode_2_1 {M L K τUp τDp τDd : ℕ}
    (i j l : CellFreeNoiseIdx M L K τUp τDp τDd) :
    Integrable (fun ω ↦ stdMode i ω * stdMode j ω * starRingEnd ℂ (stdMode l ω))
      (cellFreeMeasure M L K τUp τDp τDd) := by
  simpa only [Fin.prod_univ_two, Fin.prod_univ_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] using
    integrable_prod_stdMode_mul_prod_conj (p := 2) (q := 1) ![i, j] (fun _ ↦ l)

private lemma integrable_stdMode_1_2 {M L K τUp τDp τDd : ℕ}
    (i j l : CellFreeNoiseIdx M L K τUp τDp τDd) :
    Integrable (fun ω ↦ stdMode i ω * (starRingEnd ℂ (stdMode j ω) * starRingEnd ℂ (stdMode l ω)))
      (cellFreeMeasure M L K τUp τDp τDd) := by
  simpa only [Fin.prod_univ_one, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] using
    integrable_prod_stdMode_mul_prod_conj (p := 1) (q := 2) (fun _ ↦ i) ![j, l]

private lemma integrable_stdMode_2_2 {M L K τUp τDp τDd : ℕ}
    (i₁ i₂ j₁ j₂ : CellFreeNoiseIdx M L K τUp τDp τDd) :
    Integrable (fun ω ↦ stdMode i₁ ω * stdMode i₂ ω *
        starRingEnd ℂ (stdMode j₁ ω) * starRingEnd ℂ (stdMode j₂ ω))
      (cellFreeMeasure M L K τUp τDp τDd) := by
  simpa only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, mul_assoc] using
    integrable_prod_stdMode_mul_prod_conj (p := 2) (q := 2) ![i₁, i₂] ![j₁, j₂]

private lemma integrable_conj_fun {M L K τUp τDp τDd : ℕ}
    {f : CellFreeSampleSpace M L K τUp τDp τDd → ℂ}
    (hf : Integrable f (cellFreeMeasure M L K τUp τDp τDd)) :
    Integrable (fun ω ↦ starRingEnd ℂ (f ω)) (cellFreeMeasure M L K τUp τDp τDd) :=
  (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp hf

/-- First moment of a standard complex normal mode: `𝔼[Z_idx] = 0`. -/
@[simp]
theorem integral_stdMode {M L K τUp τDp τDd : ℕ}
    (idx : CellFreeNoiseIdx M L K τUp τDp τDd) :
    ∫ ω, stdMode idx ω ∂(cellFreeMeasure M L K τUp τDp τDd) = 0 := by
  rw [cellFreeMeasure_def]
  have h := integral_prod_linForm_stdRealGaussianPi_of_odd (E := 0)
    (r := 2 * Fintype.card (CellFreeNoiseIdx M L K τUp τDp τDd)) (fun _ ↦ modeRealCoeff idx)
  have h1 : (fun g : Fin (2 * Fintype.card (CellFreeNoiseIdx M L K τUp τDp τDd)) → ℝ ↦
      ∏ j : Fin 1, linForm (fun _ : Fin 1 ↦ modeRealCoeff idx) j g) = stdMode idx := by
    ext g; simp [linForm_apply, stdMode_eq_sum]
  rw [h1] at h
  exact h

/-- Pseudo-covariance of two standard complex normal modes vanishes: `𝔼[Z_i Z_j] = 0`. -/
@[simp]
theorem integral_stdMode_mul_stdMode {M L K τUp τDp τDd : ℕ}
    (idx₁ idx₂ : CellFreeNoiseIdx M L K τUp τDp τDd) :
    ∫ ω, stdMode idx₁ ω * stdMode idx₂ ω ∂(cellFreeMeasure M L K τUp τDp τDd) = 0 := by
  rw [cellFreeMeasure_def]
  have h := integral_mul_prod_linForm_eq_zero_of_card_ne
    (r := 2 * Fintype.card (CellFreeNoiseIdx M L K τUp τDp τDd))
    (fun i : Fin 2 ↦ modeRealCoeff (![idx₁, idx₂] i))
    (fun j : Fin 0 ↦ Fin.elim0 j)
    (fun i i' ↦ sum_modeRealCoeff_mul _ _)
    (fun j _ ↦ Fin.elim0 j)
    Finset.univ Finset.univ (by decide)
  simpa only [linForm_apply, Fin.prod_univ_two, Finset.univ_eq_empty, Finset.prod_empty, mul_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, ← stdMode_eq_sum] using h

/-- Second-order covariance of two standard complex normal modes:
`𝔼[Z_i Z_j^*] = 1` if `i = j` and `0` otherwise. -/
theorem integral_stdMode_mul_conj {M L K τUp τDp τDd : ℕ}
    (idx₁ idx₂ : CellFreeNoiseIdx M L K τUp τDp τDd) :
    ∫ ω, stdMode idx₁ ω * starRingEnd ℂ (stdMode idx₂ ω)
      ∂(cellFreeMeasure M L K τUp τDp τDd) = if idx₁ = idx₂ then 1 else 0 := by
  rw [cellFreeMeasure_def]
  let B : Matrix (Fin 1) (Fin 1) ℂ :=
    Matrix.of fun _ _ ↦ if idx₁ = idx₂ then (1 : ℂ) else 0
  have h := integral_mul_prod_linForm_eq_permanent
    (r := 2 * Fintype.card (CellFreeNoiseIdx M L K τUp τDp τDd))
    (fun _ : Fin 1 ↦ modeRealCoeff idx₁)
    (fun _ : Fin 1 ↦ conjModeRealCoeff idx₂)
    (fun _ _ ↦ sum_modeRealCoeff_mul idx₁ idx₁)
    (fun _ _ ↦ sum_conjModeRealCoeff_mul idx₂ idx₂)
    B (fun _ _ ↦ (sum_modeRealCoeff_mul_conj idx₁ idx₂).symm)
    Finset.univ Finset.univ (Equiv.refl _)
  have h1 : (fun g : Fin (2 * Fintype.card (CellFreeNoiseIdx M L K τUp τDp τDd)) → ℝ ↦
      (∏ _i : Fin 1, ∑ a, modeRealCoeff idx₁ a * (g a : ℂ)) *
        ∏ _j : Fin 1, ∑ a, conjModeRealCoeff idx₂ a * (g a : ℂ)) =
      fun ω ↦ stdMode idx₁ ω * starRingEnd ℂ (stdMode idx₂ ω) :=
    funext fun g ↦ by
      simp only [Fintype.prod_unique]
      rw [← stdMode_eq_sum, ← conj_stdMode_eq_sum]
  rw [h1] at h
  simpa [Matrix.permanent, B] using h

/-- Third-order circular complex moment vanishes: `𝔼[Z_i Z_j^* Z_l^*] = 0`. -/
@[simp]
theorem integral_stdMode_mul_conj_mul_conj {M L K τUp τDp τDd : ℕ}
    (i j l : CellFreeNoiseIdx M L K τUp τDp τDd) :
    ∫ ω, stdMode i ω * (starRingEnd ℂ (stdMode j ω) * starRingEnd ℂ (stdMode l ω))
      ∂(cellFreeMeasure M L K τUp τDp τDd) = 0 := by
  rw [cellFreeMeasure_def]
  have h := integral_mul_prod_linForm_eq_zero_of_card_ne
    (r := 2 * Fintype.card (CellFreeNoiseIdx M L K τUp τDp τDd))
    (fun _ : Fin 1 ↦ modeRealCoeff i)
    (fun a : Fin 2 ↦ conjModeRealCoeff (![j, l] a))
    (fun _ _ ↦ sum_modeRealCoeff_mul i i)
    (fun a a' ↦ sum_conjModeRealCoeff_mul _ _)
    Finset.univ Finset.univ (by decide)
  simpa only [linForm_apply, Fin.prod_univ_one, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, ← stdMode_eq_sum, ← conj_stdMode_eq_sum] using h

/-- Fourth-order complex Wick/Isserlis formula:
`𝔼[Z_{i₁} Z_{i₂} Z_{j₁}^* Z_{j₂}^*] = δ_{i₁, j₁} δ_{i₂, j₂} + δ_{i₁, j₂} δ_{i₂, j₁}`. -/
theorem integral_stdMode_quad_mul {M L K τUp τDp τDd : ℕ}
    (i₁ i₂ j₁ j₂ : CellFreeNoiseIdx M L K τUp τDp τDd) :
    ∫ ω, stdMode i₁ ω * stdMode i₂ ω *
        starRingEnd ℂ (stdMode j₁ ω) * starRingEnd ℂ (stdMode j₂ ω)
      ∂(cellFreeMeasure M L K τUp τDp τDd) =
      (if i₁ = j₁ then (1 : ℂ) else 0) * (if i₂ = j₂ then 1 else 0) +
        (if i₁ = j₂ then (1 : ℂ) else 0) * (if i₂ = j₁ then 1 else 0) := by
  rw [cellFreeMeasure_def]
  let A : Fin 2 → CellFreeNoiseIdx M L K τUp τDp τDd := ![i₁, i₂]
  let C : Fin 2 → CellFreeNoiseIdx M L K τUp τDp τDd := ![j₁, j₂]
  let B : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun u v ↦ if A u = C v then (1 : ℂ) else 0
  have h := integral_mul_prod_linForm_eq_permanent
    (r := 2 * Fintype.card (CellFreeNoiseIdx M L K τUp τDp τDd))
    (fun u : Fin 2 ↦ modeRealCoeff (A u))
    (fun v : Fin 2 ↦ conjModeRealCoeff (C v))
    (fun u u' ↦ sum_modeRealCoeff_mul (A u) (A u'))
    (fun v v' ↦ sum_conjModeRealCoeff_mul (C v) (C v'))
    B (fun u v ↦ (sum_modeRealCoeff_mul_conj (A u) (C v)).symm)
    Finset.univ Finset.univ (Equiv.refl _)
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  have hperm2 : B.permanent =
      (if i₁ = j₁ then (1 : ℂ) else 0) * (if i₂ = j₂ then 1 else 0) +
        (if i₁ = j₂ then (1 : ℂ) else 0) * (if i₂ = j₁ then 1 else 0) := by
    rw [Matrix.permanent, huniv, Finset.sum_pair (by decide)]
    simp only [Fin.isValue, Equiv.Perm.coe_one, id_eq, Fin.prod_univ_two, Matrix.of_apply,
      Equiv.swap_apply_left, Equiv.swap_apply_right, B, A, C,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    congr 1
    rw [mul_comm (if i₂ = j₁ then (1 : ℂ) else 0)]
  let e : (Finset.univ : Finset (Fin 2)) ≃ Fin 2 :=
    ⟨fun i ↦ i.1, fun i ↦ ⟨i, Finset.mem_univ i⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hsub : (Matrix.of fun u : (Finset.univ : Finset (Fin 2)) ↦
      fun v : (Finset.univ : Finset (Fin 2)) ↦ B u.1 v.1).permanent = B.permanent := by
    refine Fintype.sum_bijective (Equiv.permCongr e) (Equiv.permCongr e).bijective _ _ fun σ ↦ ?_
    refine (Fintype.prod_equiv e (fun u : (Finset.univ : Finset (Fin 2)) ↦
      B ((e.permCongr σ) u.1) u.1) (fun i : Fin 2 ↦ B ((e.permCongr σ) i) i)
      (fun u ↦ by simp [e])).symm
  simpa only [Equiv.refl_apply, linForm_apply, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, A, C, ← stdMode_eq_sum, ← conj_stdMode_eq_sum, hsub, hperm2,
    mul_assoc] using h

/-! ### 2. Linear and Quadratic Mode Polynomials and Sesquilinear Inner Product -/

/-- Predicate characterizing circularly symmetric zero-mean complex linear combinations of
`stdMode`s on `CellFreeSampleSpace`. -/
def IsLinearMode {M L K τUp τDp τDd : ℕ}
    (U : CellFreeSampleSpace M L K τUp τDp τDd → ℂ)
    (c : CellFreeNoiseIdx M L K τUp τDp τDd → ℂ) : Prop :=
  ∀ ω, U ω = ∑ idx : CellFreeNoiseIdx M L K τUp τDp τDd, c idx * stdMode idx ω

lemma isLinearMode_stdMode {M L K τUp τDp τDd : ℕ}
    (idx : CellFreeNoiseIdx M L K τUp τDp τDd) :
    IsLinearMode (stdMode idx) (fun i ↦ if i = idx then 1 else 0) := fun ω ↦ by
  simp [Finset.sum_ite_eq']

lemma isLinearMode_const_mul {M L K τUp τDp τDd : ℕ} {U c} (a : ℂ)
    (hU : IsLinearMode (M := M) (L := L) (K := K) (τUp := τUp) (τDp := τDp) (τDd := τDd) U c) :
    IsLinearMode (fun ω ↦ a * U ω) (fun idx ↦ a * c idx) := fun ω ↦ by
  dsimp only
  rw [hU ω, Finset.mul_sum]
  refine Finset.sum_congr rfl fun idx _ ↦ (mul_assoc _ _ _).symm

lemma isLinearMode_add {M L K τUp τDp τDd : ℕ} {U V cU cV}
    (hU : IsLinearMode (M := M) (L := L) (K := K) (τUp := τUp) (τDp := τDp) (τDd := τDd) U cU)
    (hV : IsLinearMode V cV) :
    IsLinearMode (fun ω ↦ U ω + V ω) (fun idx ↦ cU idx + cV idx) := fun ω ↦ by
  dsimp only
  rw [hU ω, hV ω, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun idx _ ↦ (add_mul _ _ _).symm

lemma isLinearMode_sub {M L K τUp τDp τDd : ℕ} {U V cU cV}
    (hU : IsLinearMode (M := M) (L := L) (K := K) (τUp := τUp) (τDp := τDp) (τDd := τDd) U cU)
    (hV : IsLinearMode V cV) :
    IsLinearMode (fun ω ↦ U ω - V ω) (fun idx ↦ cU idx - cV idx) := fun ω ↦ by
  dsimp only
  rw [hU ω, hV ω, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun idx _ ↦ (sub_mul _ _ _).symm

lemma isLinearMode_sum {M L K τUp τDp τDd : ℕ} {ι : Type*} (s : Finset ι)
    {F : ι → CellFreeSampleSpace M L K τUp τDp τDd → ℂ}
    {c : ι → CellFreeNoiseIdx M L K τUp τDp τDd → ℂ}
    (hF : ∀ i ∈ s, IsLinearMode (F i) (c i)) :
    IsLinearMode (fun ω ↦ ∑ i ∈ s, F i ω) (fun idx ↦ ∑ i ∈ s, c i idx) := fun ω ↦ by
  dsimp only
  rw [Finset.sum_congr rfl fun i hi ↦ hF i hi ω, Finset.sum_comm]
  refine Finset.sum_congr rfl fun idx _ ↦ (Finset.sum_mul s (fun i ↦ c i idx) _).symm

/-- Predicate characterizing degree-`≤ 2` polynomials in circular complex Gaussian modes
(constants, linear forms, anti-linear conjugate forms, and Hermitian quadratic forms `U * conj V`).
-/
inductive IsPoly2Mode {M L K τUp τDp τDd : ℕ} :
    (CellFreeSampleSpace M L K τUp τDp τDd → ℂ) → Prop
  | const (a : ℂ) : IsPoly2Mode (fun _ ↦ a)
  | linear {U c} (hU : IsLinearMode U c) : IsPoly2Mode U
  | conjLinear {V cV} (hV : IsLinearMode V cV) : IsPoly2Mode (fun ω ↦ starRingEnd ℂ (V ω))
  | quad {U V cU cV} (hU : IsLinearMode U cU) (hV : IsLinearMode V cV) :
      IsPoly2Mode (fun ω ↦ U ω * starRingEnd ℂ (V ω))
  | add {F G} (hF : IsPoly2Mode F) (hG : IsPoly2Mode G) :
      IsPoly2Mode (fun ω ↦ F ω + G ω)
  | smul (a : ℂ) {F} (hF : IsPoly2Mode F) : IsPoly2Mode (fun ω ↦ a * F ω)

lemma isPoly2Mode_const_mul {M L K τUp τDp τDd : ℕ} (a : ℂ)
    {F : CellFreeSampleSpace M L K τUp τDp τDd → ℂ} (hF : IsPoly2Mode F) :
    IsPoly2Mode (fun ω ↦ a * F ω) :=
  IsPoly2Mode.smul a hF

lemma isPoly2Mode_sub {M L K τUp τDp τDd : ℕ}
    {F G : CellFreeSampleSpace M L K τUp τDp τDd → ℂ}
    (hF : IsPoly2Mode F) (hG : IsPoly2Mode G) :
    IsPoly2Mode (fun ω ↦ F ω - G ω) := by
  have h : (fun ω ↦ F ω - G ω) = fun ω ↦ F ω + (-1 : ℂ) * G ω := by
    ext ω; ring
  rw [h]
  exact IsPoly2Mode.add hF (IsPoly2Mode.smul (-1) hG)

lemma isPoly2Mode_sum {M L K τUp τDp τDd : ℕ} {ι : Type*} (s : Finset ι)
    {F : ι → CellFreeSampleSpace M L K τUp τDp τDd → ℂ}
    (hF : ∀ i ∈ s, IsPoly2Mode (F i)) :
    IsPoly2Mode (fun ω ↦ ∑ i ∈ s, F i ω) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using IsPoly2Mode.const 0
  | insert i s hi ih =>
    have h1 : (fun ω ↦ ∑ j ∈ insert i s, F j ω) =
        fun ω ↦ F i ω + ∑ j ∈ s, F j ω := by
      ext ω; exact Finset.sum_insert hi
    rw [h1]
    exact IsPoly2Mode.add (hF i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj))

lemma IsLinearMode.integrable {M L K τUp τDp τDd : ℕ} {U c}
    (hU : IsLinearMode (M := M) (L := L) (K := K) (τUp := τUp) (τDp := τDp) (τDd := τDd) U c) :
    Integrable U (cellFreeMeasure M L K τUp τDp τDd) := by
  have h1 : U = fun ω ↦ ∑ idx, c idx * stdMode idx ω := funext hU
  rw [h1]
  exact integrable_finsetSum Finset.univ fun idx _ ↦ (integrable_stdMode_1 idx).const_mul (c idx)

lemma IsLinearMode.integral_eq_zero {M L K τUp τDp τDd : ℕ} {U c}
    (hU : IsLinearMode (M := M) (L := L) (K := K) (τUp := τUp) (τDp := τDp) (τDd := τDd) U c) :
    ∫ ω, U ω ∂(cellFreeMeasure M L K τUp τDp τDd) = 0 := by
  have h1 : U = fun ω ↦ ∑ idx, c idx * stdMode idx ω := funext hU
  rw [h1, integral_finsetSum Finset.univ fun idx _ ↦ (integrable_stdMode_1 idx).const_mul _]
  simp [integral_const_mul, integral_stdMode]

private lemma sum_mul_sum_mul_sum {ι : Type*} [Fintype ι] (f g h : ι → ℂ) :
    (∑ i, f i) * (∑ j, g j) * (∑ l, h l) = ∑ i, ∑ j, ∑ l, f i * g j * h l := by
  rw [Finset.sum_mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul_sum]

private lemma sum_mul_sum_mul_sum_mul_sum {ι : Type*} [Fintype ι] (f g h k : ι → ℂ) :
    (∑ i₁, f i₁) * (∑ i₂, g i₂) * (∑ j₁, h j₁) * (∑ j₂, k j₂) =
      ∑ i₁, ∑ i₂, ∑ j₁, ∑ j₂, f i₁ * g i₂ * h j₁ * k j₂ := by
  rw [sum_mul_sum_mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
  rw [Finset.sum_mul_sum]

lemma IsLinearMode.integrable_mul_conj {M L K τUp τDp τDd : ℕ} {U V cU cV}
    (hU : IsLinearMode (M := M) (L := L) (K := K) (τUp := τUp) (τDp := τDp) (τDd := τDd) U cU)
    (hV : IsLinearMode V cV) :
    Integrable (fun ω ↦ U ω * starRingEnd ℂ (V ω)) (cellFreeMeasure M L K τUp τDp τDd) := by
  have h1 : (fun ω ↦ U ω * starRingEnd ℂ (V ω)) =
      fun ω ↦ ∑ idx₁, ∑ idx₂, (cU idx₁ * starRingEnd ℂ (cV idx₂)) *
        (stdMode idx₁ ω * starRingEnd ℂ (stdMode idx₂ ω)) := by
    ext ω
    rw [hU ω, hV ω, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun idx₁ _ ↦ Finset.sum_congr rfl fun idx₂ _ ↦ ?_
    rw [map_mul]
    simp only [mul_assoc, mul_left_comm]
  rw [h1]
  exact integrable_finsetSum Finset.univ fun idx₁ _ ↦
    integrable_finsetSum Finset.univ fun idx₂ _ ↦ (integrable_stdMode_1_1 idx₁ idx₂).const_mul _

lemma IsLinearMode.integral_mul_conj_eq_sum {M L K τUp τDp τDd : ℕ} {U V cU cV}
    (hU : IsLinearMode (M := M) (L := L) (K := K) (τUp := τUp) (τDp := τDp) (τDd := τDd) U cU)
    (hV : IsLinearMode V cV) :
    ∫ ω, U ω * starRingEnd ℂ (V ω) ∂(cellFreeMeasure M L K τUp τDp τDd) =
      ∑ idx, cU idx * starRingEnd ℂ (cV idx) := by
  have h1 : (fun ω ↦ U ω * starRingEnd ℂ (V ω)) =
      fun ω ↦ ∑ idx₁, ∑ idx₂, (cU idx₁ * starRingEnd ℂ (cV idx₂)) *
        (stdMode idx₁ ω * starRingEnd ℂ (stdMode idx₂ ω)) := by
    ext ω
    rw [hU ω, hV ω, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun idx₁ _ ↦ Finset.sum_congr rfl fun idx₂ _ ↦ ?_
    rw [map_mul]
    simp only [mul_assoc, mul_left_comm]
  rw [h1, integral_finsetSum Finset.univ fun idx₁ _ ↦
    integrable_finsetSum Finset.univ fun idx₂ _ ↦ (integrable_stdMode_1_1 idx₁ idx₂).const_mul _]
  refine Finset.sum_congr rfl fun idx₁ _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun idx₂ _ ↦ (integrable_stdMode_1_1 idx₁ idx₂).const_mul _]
  have hinner : ∀ idx₂ : CellFreeNoiseIdx M L K τUp τDp τDd,
      ∫ ω, (cU idx₁ * starRingEnd ℂ (cV idx₂)) *
        (stdMode idx₁ ω * starRingEnd ℂ (stdMode idx₂ ω))
        ∂(cellFreeMeasure M L K τUp τDp τDd) =
        if idx₁ = idx₂ then cU idx₁ * starRingEnd ℂ (cV idx₂) else 0 := fun idx₂ ↦ by
    rw [integral_const_mul, integral_stdMode_mul_conj, mul_ite, mul_one, mul_zero]
  simp_rw [hinner]
  rw [Finset.sum_ite_eq Finset.univ idx₁ (fun idx₂ ↦ cU idx₁ * starRingEnd ℂ (cV idx₂)),
    ite_eq_left (Finset.mem_univ idx₁)]

lemma IsPoly2Mode.integrable {M L K τUp τDp τDd : ℕ}
    {F : CellFreeSampleSpace M L K τUp τDp τDd → ℂ} (hF : IsPoly2Mode F) :
    Integrable F (cellFreeMeasure M L K τUp τDp τDd) := by
  induction hF with
  | const a => exact integrable_const a
  | linear hU => exact hU.integrable
  | conjLinear hV => exact integrable_conj_fun hV.integrable
  | quad hU hV => exact hU.integrable_mul_conj hV
  | add _ _ ihF ihG => exact ihF.add ihG
  | smul a _ ihF => exact ihF.const_mul a

private lemma integrable_linear_mul_linear {M L K τUp τDp τDd : ℕ} {U V cU cV}
    (hU : IsLinearMode (M := M) (L := L) (K := K) (τUp := τUp) (τDp := τDp) (τDd := τDd) U cU)
    (hV : IsLinearMode V cV) :
    Integrable (fun ω ↦ U ω * V ω) (cellFreeMeasure M L K τUp τDp τDd) := by
  have h1 : (fun ω ↦ U ω * V ω) =
      fun ω ↦ ∑ i, ∑ j, (cU i * cV j) * (stdMode i ω * stdMode j ω) := by
    ext ω; rw [hU ω, hV ω, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [mul_assoc, mul_left_comm]
  rw [h1]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ (integrable_stdMode_2_0 i j).const_mul _

private lemma integrable_linear_mul_quad {M L K τUp τDp τDd : ℕ} {U V W cU cV cW}
    (hU : IsLinearMode (M := M) (L := L) (K := K) (τUp := τUp) (τDp := τDp) (τDd := τDd) U cU)
    (hV : IsLinearMode V cV) (hW : IsLinearMode W cW) :
    Integrable (fun ω ↦ U ω * (V ω * starRingEnd ℂ (W ω)))
      (cellFreeMeasure M L K τUp τDp τDd) := by
  have h1 : (fun ω ↦ U ω * (V ω * starRingEnd ℂ (W ω))) =
      fun ω ↦ ∑ i, ∑ j, ∑ l, (cU i * cV j * starRingEnd ℂ (cW l)) *
        (stdMode i ω * stdMode j ω * starRingEnd ℂ (stdMode l ω)) := by
    ext ω
    have hL : U ω * (V ω * starRingEnd ℂ (W ω)) = (U ω * V ω) * starRingEnd ℂ (W ω) := by ring
    rw [hL, hU ω, hV ω, hW ω, map_sum, sum_mul_sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun l _ ↦ ?_
    rw [map_mul]
    simp only [mul_assoc, mul_left_comm, mul_comm]
  rw [h1]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦
    integrable_finsetSum Finset.univ fun l _ ↦ (integrable_stdMode_2_1 i j l).const_mul _

private lemma integrable_quad_mul_quad {M L K τUp τDp τDd : ℕ} {U V W Z cU cV cW cZ}
    (hU : IsLinearMode (M := M) (L := L) (K := K) (τUp := τUp) (τDp := τDp) (τDd := τDd) U cU)
    (hV : IsLinearMode V cV) (hW : IsLinearMode W cW) (hZ : IsLinearMode Z cZ) :
    Integrable (fun ω ↦ (U ω * starRingEnd ℂ (V ω)) * (W ω * starRingEnd ℂ (Z ω)))
      (cellFreeMeasure M L K τUp τDp τDd) := by
  have h1 : (fun ω ↦ (U ω * starRingEnd ℂ (V ω)) * (W ω * starRingEnd ℂ (Z ω))) =
      fun ω ↦ ∑ i₁, ∑ i₂, ∑ j₁, ∑ j₂,
        (cU i₁ * cW i₂ * starRingEnd ℂ (cV j₁) * starRingEnd ℂ (cZ j₂)) *
        (stdMode i₁ ω * stdMode i₂ ω *
          starRingEnd ℂ (stdMode j₁ ω) * starRingEnd ℂ (stdMode j₂ ω)) := by
    ext ω
    have hL : (U ω * starRingEnd ℂ (V ω)) * (W ω * starRingEnd ℂ (Z ω)) =
        ((U ω * W ω) * starRingEnd ℂ (V ω)) * starRingEnd ℂ (Z ω) := by ring
    rw [hL, hU ω, hW ω, hV ω, hZ ω, map_sum, map_sum, sum_mul_sum_mul_sum_mul_sum]
    refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦
      Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ ?_
    rw [map_mul, map_mul]
    simp only [mul_assoc, mul_left_comm, mul_comm]
  rw [h1]
  exact integrable_finsetSum Finset.univ fun i₁ _ ↦
    integrable_finsetSum Finset.univ fun i₂ _ ↦
    integrable_finsetSum Finset.univ fun j₁ _ ↦
    integrable_finsetSum Finset.univ fun j₂ _ ↦ (integrable_stdMode_2_2 i₁ i₂ j₁ j₂).const_mul _

private lemma integrable_linear_mul_poly2 {M L K τUp τDp τDd : ℕ}
    {U : CellFreeSampleSpace M L K τUp τDp τDd → ℂ} {cU}
    (hU : IsLinearMode U cU) {G : CellFreeSampleSpace M L K τUp τDp τDd → ℂ}
    (hG : IsPoly2Mode G) :
    Integrable (fun ω ↦ U ω * G ω) (cellFreeMeasure M L K τUp τDp τDd) := by
  induction hG with
  | const b =>
    have h1 : (fun ω ↦ U ω * b) = fun ω ↦ b * U ω := by ext ω; ring
    rw [h1]; exact hU.integrable.const_mul b
  | @linear V cV hV => exact integrable_linear_mul_linear hU hV
  | @conjLinear V cV hV => exact hU.integrable_mul_conj hV
  | @quad V W cV cW hV hW => exact integrable_linear_mul_quad hU hV hW
  | @add F₁ F₂ _ _ ih1 ih2 =>
    have h1 : (fun ω ↦ U ω * (F₁ ω + F₂ ω)) = fun ω ↦ U ω * F₁ ω + U ω * F₂ ω := by
      ext ω; ring
    rw [h1]; exact ih1.add ih2
  | @smul b F₁ _ ih1 =>
    have h1 : (fun ω ↦ U ω * (b * F₁ ω)) = fun ω ↦ b * (U ω * F₁ ω) := by ext ω; ring
    rw [h1]; exact ih1.const_mul b

lemma IsPoly2Mode.integrable_mul {M L K τUp τDp τDd : ℕ}
    {F G : CellFreeSampleSpace M L K τUp τDp τDd → ℂ}
    (hF : IsPoly2Mode F) (hG : IsPoly2Mode G) :
    Integrable (fun ω ↦ F ω * G ω) (cellFreeMeasure M L K τUp τDp τDd) := by
  induction hF generalizing G with
  | const a => exact hG.integrable.const_mul a
  | linear hU => exact integrable_linear_mul_poly2 hU hG
  | @conjLinear U cU hU =>
    induction hG with
    | const b =>
      have h1 : (fun ω ↦ starRingEnd ℂ (U ω) * b) =
          fun ω ↦ b * starRingEnd ℂ (U ω) := by ext ω; ring
      rw [h1]; exact (integrable_conj_fun hU.integrable).const_mul b
    | @linear V cV hV =>
      have h1 : (fun ω ↦ starRingEnd ℂ (U ω) * V ω) =
          fun ω ↦ V ω * starRingEnd ℂ (U ω) := by ext ω; ring
      rw [h1]; exact hV.integrable_mul_conj hU
    | @conjLinear V cV hV =>
      have h1 : (fun ω ↦ starRingEnd ℂ (U ω) * starRingEnd ℂ (V ω)) =
          fun ω ↦ starRingEnd ℂ (U ω * V ω) := by
        ext ω; exact (map_mul _ _ _).symm
      rw [h1]; exact integrable_conj_fun (integrable_linear_mul_linear hU hV)
    | @quad V W cV cW hV hW =>
      have h1 : (fun ω ↦ starRingEnd ℂ (U ω) * (V ω * starRingEnd ℂ (W ω))) =
          fun ω ↦ starRingEnd ℂ (U ω * (W ω * starRingEnd ℂ (V ω))) := by
        ext ω; rw [map_mul, map_mul, starRingEnd_self_apply]; ring
      rw [h1]; exact integrable_conj_fun (integrable_linear_mul_quad hU hW hV)
    | @add F₁ F₂ _ _ ih1 ih2 =>
      have h1 : (fun ω ↦ starRingEnd ℂ (U ω) * (F₁ ω + F₂ ω)) =
          fun ω ↦ starRingEnd ℂ (U ω) * F₁ ω + starRingEnd ℂ (U ω) * F₂ ω := by
        ext ω; ring
      rw [h1]; exact ih1.add ih2
    | @smul b F₁ _ ih1 =>
      have h1 : (fun ω ↦ starRingEnd ℂ (U ω) * (b * F₁ ω)) =
          fun ω ↦ b * (starRingEnd ℂ (U ω) * F₁ ω) := by ext ω; ring
      rw [h1]; exact ih1.const_mul b
  | @quad U V cU cV hU hV =>
    induction hG with
    | const b =>
      have h1 : (fun ω ↦ U ω * starRingEnd ℂ (V ω) * b) =
          fun ω ↦ b * (U ω * starRingEnd ℂ (V ω)) := by ext ω; ring
      rw [h1]; exact (hU.integrable_mul_conj hV).const_mul b
    | @linear W cW hW =>
      have h1 : (fun ω ↦ (U ω * starRingEnd ℂ (V ω)) * W ω) =
          fun ω ↦ W ω * (U ω * starRingEnd ℂ (V ω)) := by ext ω; ring
      rw [h1]; exact integrable_linear_mul_quad hW hU hV
    | @conjLinear W cW hW =>
      have h1 : (fun ω ↦ (U ω * starRingEnd ℂ (V ω)) * starRingEnd ℂ (W ω)) =
          fun ω ↦ starRingEnd ℂ (V ω * (W ω * starRingEnd ℂ (U ω))) := by
        ext ω; rw [map_mul, map_mul, starRingEnd_self_apply]; ring
      rw [h1]; exact integrable_conj_fun (integrable_linear_mul_quad hV hW hU)
    | @quad W Z cW cZ hW hZ => exact integrable_quad_mul_quad hU hV hW hZ
    | @add F₁ F₂ _ _ ih1 ih2 =>
      have h1 : (fun ω ↦ U ω * starRingEnd ℂ (V ω) * (F₁ ω + F₂ ω)) =
          fun ω ↦ U ω * starRingEnd ℂ (V ω) * F₁ ω + U ω * starRingEnd ℂ (V ω) * F₂ ω := by
        ext ω; ring
      rw [h1]; exact ih1.add ih2
    | @smul b F₁ _ ih1 =>
      have h1 : (fun ω ↦ (U ω * starRingEnd ℂ (V ω)) * (b * F₁ ω)) =
          fun ω ↦ b * ((U ω * starRingEnd ℂ (V ω)) * F₁ ω) := by ext ω; ring
      rw [h1]; exact ih1.const_mul b
  | @add F₁ F₂ _ _ ihF1 ihF2 =>
    have h1 : (fun ω ↦ (F₁ ω + F₂ ω) * G ω) = fun ω ↦ F₁ ω * G ω + F₂ ω * G ω := by
      ext ω; ring
    rw [h1]; exact (ihF1 hG).add (ihF2 hG)
  | @smul a F₁ _ ihF =>
    have h1 : (fun ω ↦ (a * F₁ ω) * G ω) = fun ω ↦ a * (F₁ ω * G ω) := by ext ω; ring
    rw [h1]; exact (ihF hG).const_mul a

lemma IsPoly2Mode.conj {M L K τUp τDp τDd : ℕ}
    {F : CellFreeSampleSpace M L K τUp τDp τDd → ℂ} (hF : IsPoly2Mode F) :
    IsPoly2Mode (fun ω ↦ starRingEnd ℂ (F ω)) := by
  induction hF with
  | const a => simpa only [map_const] using IsPoly2Mode.const (starRingEnd ℂ a)
  | @linear U cU hU => exact IsPoly2Mode.conjLinear hU
  | @conjLinear V cV hV =>
    simpa only [starRingEnd_self_apply] using IsPoly2Mode.linear hV
  | @quad U V cU cV hU hV =>
    have h1 : (fun ω ↦ starRingEnd ℂ (U ω * starRingEnd ℂ (V ω))) =
        fun ω ↦ V ω * starRingEnd ℂ (U ω) := by
      ext ω; rw [map_mul, starRingEnd_self_apply, mul_comm]
    rw [h1]
    exact IsPoly2Mode.quad hV hU
  | @add F₁ F₂ _ _ ihF ihG =>
    have h1 : (fun ω ↦ starRingEnd ℂ (F₁ ω + F₂ ω)) =
        fun ω ↦ starRingEnd ℂ (F₁ ω) + starRingEnd ℂ (F₂ ω) := by
      ext ω; exact map_add _ _ _
    rw [h1]; exact IsPoly2Mode.add ihF ihG
  | @smul a F₁ _ ihF =>
    have h1 : (fun ω ↦ starRingEnd ℂ (a * F₁ ω)) =
        fun ω ↦ starRingEnd ℂ a * starRingEnd ℂ (F₁ ω) := by
      ext ω; exact map_mul _ _ _
    rw [h1]; exact IsPoly2Mode.smul (starRingEnd ℂ a) ihF

/-- Sesquilinear expectation inner product `⟨F, G⟩ = 𝔼[F G^*]` on `CellFreeSampleSpace`. -/
def cfInner {M L K τUp τDp τDd : ℕ}
    (F G : CellFreeSampleSpace M L K τUp τDp τDd → ℂ) : ℂ :=
  ∫ ω, F ω * starRingEnd ℂ (G ω) ∂(cellFreeMeasure M L K τUp τDp τDd)

lemma cfInner_def {M L K τUp τDp τDd : ℕ}
    (F G : CellFreeSampleSpace M L K τUp τDp τDd → ℂ) :
    cfInner F G = ∫ ω, F ω * starRingEnd ℂ (G ω) ∂(cellFreeMeasure M L K τUp τDp τDd) := rfl

lemma cfInner_self_eq_integral_normSq {M L K τUp τDp τDd : ℕ}
    (F : CellFreeSampleSpace M L K τUp τDp τDd → ℂ) :
    cfInner F F =
      ((∫ ω, Complex.normSq (F ω) ∂(cellFreeMeasure M L K τUp τDp τDd) : ℝ) : ℂ) := by
  have h1 : (fun ω ↦ F ω * starRingEnd ℂ (F ω)) = fun ω ↦ (Complex.normSq (F ω) : ℂ) :=
    funext fun ω ↦ Complex.mul_conj (F ω)
  rw [cfInner_def, h1]
  exact integral_ofReal

lemma cfInner_conj_symm {M L K τUp τDp τDd : ℕ}
    (F G : CellFreeSampleSpace M L K τUp τDp τDd → ℂ) :
    cfInner G F = starRingEnd ℂ (cfInner F G) := by
  have h1 : (fun ω ↦ G ω * starRingEnd ℂ (F ω)) =
      fun ω ↦ starRingEnd ℂ (F ω * starRingEnd ℂ (G ω)) := by
    ext ω; rw [map_mul, starRingEnd_self_apply, mul_comm]
  rw [cfInner_def, cfInner_def, h1, integral_conj]

lemma cfInner_const_mul_left {M L K τUp τDp τDd : ℕ} (a : ℂ)
    (F G : CellFreeSampleSpace M L K τUp τDp τDd → ℂ) :
    cfInner (fun ω ↦ a * F ω) G = a * cfInner F G := by
  simp only [cfInner_def, mul_assoc, integral_const_mul]

lemma cfInner_const_mul_right {M L K τUp τDp τDd : ℕ} (b : ℂ)
    (F G : CellFreeSampleSpace M L K τUp τDp τDd → ℂ) :
    cfInner F (fun ω ↦ b * G ω) = starRingEnd ℂ b * cfInner F G := by
  have h1 : (fun ω ↦ F ω * starRingEnd ℂ (b * G ω)) =
      fun ω ↦ starRingEnd ℂ b * (F ω * starRingEnd ℂ (G ω)) := by
    ext ω; rw [map_mul]; ring
  rw [cfInner_def, cfInner_def, h1, integral_const_mul]

lemma cfInner_add_left {M L K τUp τDp τDd : ℕ}
    {F₁ F₂ G : CellFreeSampleSpace M L K τUp τDp τDd → ℂ}
    (h1 : IsPoly2Mode F₁) (h2 : IsPoly2Mode F₂) (hG : IsPoly2Mode G) :
    cfInner (fun ω ↦ F₁ ω + F₂ ω) G = cfInner F₁ G + cfInner F₂ G := by
  simp only [cfInner_def, add_mul]
  exact integral_add (h1.integrable_mul hG.conj) (h2.integrable_mul hG.conj)

lemma cfInner_sub_left {M L K τUp τDp τDd : ℕ}
    {F₁ F₂ G : CellFreeSampleSpace M L K τUp τDp τDd → ℂ}
    (h1 : IsPoly2Mode F₁) (h2 : IsPoly2Mode F₂) (hG : IsPoly2Mode G) :
    cfInner (fun ω ↦ F₁ ω - F₂ ω) G = cfInner F₁ G - cfInner F₂ G := by
  simp only [cfInner_def, sub_mul]
  exact integral_sub (h1.integrable_mul hG.conj) (h2.integrable_mul hG.conj)

lemma cfInner_add_right {M L K τUp τDp τDd : ℕ}
    {F G₁ G₂ : CellFreeSampleSpace M L K τUp τDp τDd → ℂ}
    (hF : IsPoly2Mode F) (h1 : IsPoly2Mode G₁) (h2 : IsPoly2Mode G₂) :
    cfInner F (fun ω ↦ G₁ ω + G₂ ω) = cfInner F G₁ + cfInner F G₂ := by
  simp only [cfInner_def, map_add, mul_add]
  exact integral_add (hF.integrable_mul h1.conj) (hF.integrable_mul h2.conj)

lemma cfInner_sub_right {M L K τUp τDp τDd : ℕ}
    {F G₁ G₂ : CellFreeSampleSpace M L K τUp τDp τDd → ℂ}
    (hF : IsPoly2Mode F) (h1 : IsPoly2Mode G₁) (h2 : IsPoly2Mode G₂) :
    cfInner F (fun ω ↦ G₁ ω - G₂ ω) = cfInner F G₁ - cfInner F G₂ := by
  simp only [cfInner_def, map_sub, mul_sub]
  exact integral_sub (hF.integrable_mul h1.conj) (hF.integrable_mul h2.conj)

lemma cfInner_sum_left {M L K τUp τDp τDd : ℕ} {ι : Type*} (s : Finset ι)
    {F : ι → CellFreeSampleSpace M L K τUp τDp τDd → ℂ}
    {G : CellFreeSampleSpace M L K τUp τDp τDd → ℂ}
    (hF : ∀ i ∈ s, IsPoly2Mode (F i)) (hG : IsPoly2Mode G) :
    cfInner (fun ω ↦ ∑ i ∈ s, F i ω) G = ∑ i ∈ s, cfInner (F i) G := by
  simp only [cfInner_def, Finset.sum_mul]
  exact integral_finsetSum s fun i hi ↦ (hF i hi).integrable_mul hG.conj

lemma cfInner_sum_right {M L K τUp τDp τDd : ℕ} {ι : Type*} (s : Finset ι)
    {F : CellFreeSampleSpace M L K τUp τDp τDd → ℂ}
    {G : ι → CellFreeSampleSpace M L K τUp τDp τDd → ℂ}
    (hF : IsPoly2Mode F) (hG : ∀ i ∈ s, IsPoly2Mode (G i)) :
    cfInner F (fun ω ↦ ∑ i ∈ s, G i ω) = ∑ i ∈ s, cfInner F (G i) := by
  have h1 : (fun ω ↦ F ω * starRingEnd ℂ (∑ i ∈ s, G i ω)) =
      fun ω ↦ ∑ i ∈ s, F ω * starRingEnd ℂ (G i ω) := by
    ext ω; rw [map_sum, Finset.mul_sum]
  rw [cfInner_def, h1]
  exact integral_finsetSum s fun i hi ↦ hF.integrable_mul (hG i hi).conj

private lemma sum_quad_wick {ι : Type*} [Fintype ι] [DecidableEq ι] (a₁ a₂ b₁ b₂ : ι → ℂ) :
    (∑ i₁ : ι, ∑ i₂ : ι, ∑ j₁ : ι, ∑ j₂ : ι,
      (a₁ i₁ * b₂ i₂ * b₁ j₁ * a₂ j₂) *
        ((if i₁ = j₁ then (1 : ℂ) else 0) * (if i₂ = j₂ then 1 else 0) +
          (if i₁ = j₂ then (1 : ℂ) else 0) * (if i₂ = j₁ then 1 else 0))) =
      (∑ i : ι, a₁ i * b₁ i) * (∑ i : ι, a₂ i * b₂ i) +
        (∑ i : ι, a₁ i * a₂ i) * (∑ i : ι, b₁ i * b₂ i) := by
  have hterm : ∀ i₁ i₂ j₁ j₂ : ι,
      (a₁ i₁ * b₂ i₂ * b₁ j₁ * a₂ j₂) *
        ((if i₁ = j₁ then (1 : ℂ) else 0) * (if i₂ = j₂ then 1 else 0) +
          (if i₁ = j₂ then (1 : ℂ) else 0) * (if i₂ = j₁ then 1 else 0)) =
        (if j₁ = i₁ then a₁ i₁ * b₁ j₁ else 0) * (if j₂ = i₂ then a₂ j₂ * b₂ i₂ else 0) +
        (if j₂ = i₁ then a₁ i₁ * a₂ j₂ else 0) * (if j₁ = i₂ then b₁ j₁ * b₂ i₂ else 0) :=
    fun i₁ i₂ j₁ j₂ ↦ by
      have h1 : (a₁ i₁ * b₂ i₂ * b₁ j₁ * a₂ j₂) *
          ((if i₁ = j₁ then (1 : ℂ) else 0) * (if i₂ = j₂ then 1 else 0)) =
          (if j₁ = i₁ then a₁ i₁ * b₁ j₁ else 0) *
            (if j₂ = i₂ then a₂ j₂ * b₂ i₂ else 0) := by
        by_cases h11 : i₁ = j₁ <;> by_cases h22 : i₂ = j₂ <;>
          simp [h11, h22, eq_comm]; ring
      have h2 : (a₁ i₁ * b₂ i₂ * b₁ j₁ * a₂ j₂) *
          ((if i₁ = j₂ then (1 : ℂ) else 0) * (if i₂ = j₁ then 1 else 0)) =
          (if j₂ = i₁ then a₁ i₁ * a₂ j₂ else 0) *
            (if j₁ = i₂ then b₁ j₁ * b₂ i₂ else 0) := by
        by_cases h12 : i₁ = j₂ <;> by_cases h21 : i₂ = j₁ <;>
          simp [h12, h21, eq_comm]; ring
      rw [mul_add, h1, h2]
  have hsplit :
      (∑ i₁ : ι, ∑ i₂ : ι, ∑ j₁ : ι, ∑ j₂ : ι,
        (a₁ i₁ * b₂ i₂ * b₁ j₁ * a₂ j₂) *
          ((if i₁ = j₁ then (1 : ℂ) else 0) * (if i₂ = j₂ then 1 else 0) +
            (if i₁ = j₂ then (1 : ℂ) else 0) * (if i₂ = j₁ then 1 else 0))) =
      (∑ i₁ : ι, ∑ i₂ : ι, ∑ j₁ : ι, ∑ j₂ : ι,
        (if j₁ = i₁ then a₁ i₁ * b₁ j₁ else 0) * (if j₂ = i₂ then a₂ j₂ * b₂ i₂ else 0)) +
      (∑ i₁ : ι, ∑ i₂ : ι, ∑ j₁ : ι, ∑ j₂ : ι,
        (if j₂ = i₁ then a₁ i₁ * a₂ j₂ else 0) * (if j₁ = i₂ then b₁ j₁ * b₂ i₂ else 0)) := by
    simp only [hterm, Finset.sum_add_distrib]
  rw [hsplit]
  congr 1
  · have hA : ∀ i₁ i₂ j₁ : ι,
        (∑ j₂ : ι, (if j₁ = i₁ then a₁ i₁ * b₁ j₁ else 0) *
          (if j₂ = i₂ then a₂ j₂ * b₂ i₂ else 0)) =
        (if j₁ = i₁ then a₁ i₁ * b₁ j₁ else 0) * (a₂ i₂ * b₂ i₂) := fun i₁ i₂ j₁ ↦ by
      rw [← Finset.mul_sum, Finset.sum_ite_eq' Finset.univ i₂ (fun j₂ ↦ a₂ j₂ * b₂ i₂),
        ite_eq_left (Finset.mem_univ i₂)]
    have hB : ∀ i₁ i₂ : ι,
        (∑ j₁ : ι, (if j₁ = i₁ then a₁ i₁ * b₁ j₁ else 0) * (a₂ i₂ * b₂ i₂)) =
        (a₁ i₁ * b₁ i₁) * (a₂ i₂ * b₂ i₂) := fun i₁ i₂ ↦ by
      rw [← Finset.sum_mul, Finset.sum_ite_eq' Finset.univ i₁ (fun j₁ ↦ a₁ i₁ * b₁ j₁),
        ite_eq_left (Finset.mem_univ i₁)]
    have hAB : ∀ i₁ : ι,
        (∑ i₂ : ι, (a₁ i₁ * b₁ i₁) * (a₂ i₂ * b₂ i₂)) =
        (a₁ i₁ * b₁ i₁) * (∑ i₂ : ι, a₂ i₂ * b₂ i₂) := fun i₁ ↦
      (Finset.mul_sum Finset.univ (fun i₂ ↦ a₂ i₂ * b₂ i₂) _).symm
    have h12 : ∀ i₁ : ι,
        (∑ i₂ : ι, ∑ j₁ : ι, ∑ j₂ : ι,
          (if j₁ = i₁ then a₁ i₁ * b₁ j₁ else 0) * (if j₂ = i₂ then a₂ j₂ * b₂ i₂ else 0)) =
        (a₁ i₁ * b₁ i₁) * (∑ i₂ : ι, a₂ i₂ * b₂ i₂) := fun i₁ ↦ by
      rw [Finset.sum_congr rfl fun i₂ _ ↦
        (Finset.sum_congr rfl fun j₁ _ ↦ hA i₁ i₂ j₁).trans (hB i₁ i₂), hAB i₁]
    rw [Finset.sum_congr rfl fun i₁ _ ↦ h12 i₁, ← Finset.sum_mul]
  · have hC : ∀ i₁ i₂ j₁ : ι,
        (∑ j₂ : ι, (if j₂ = i₁ then a₁ i₁ * a₂ j₂ else 0) *
          (if j₁ = i₂ then b₁ j₁ * b₂ i₂ else 0)) =
        (a₁ i₁ * a₂ i₁) * (if j₁ = i₂ then b₁ j₁ * b₂ i₂ else 0) := fun i₁ i₂ j₁ ↦ by
      rw [← Finset.sum_mul, Finset.sum_ite_eq' Finset.univ i₁ (fun j₂ ↦ a₁ i₁ * a₂ j₂),
        ite_eq_left (Finset.mem_univ i₁)]
    have hD : ∀ i₁ i₂ : ι,
        (∑ j₁ : ι, (a₁ i₁ * a₂ i₁) * (if j₁ = i₂ then b₁ j₁ * b₂ i₂ else 0)) =
        (a₁ i₁ * a₂ i₁) * (b₁ i₂ * b₂ i₂) := fun i₁ i₂ ↦ by
      rw [← Finset.mul_sum, Finset.sum_ite_eq' Finset.univ i₂ (fun j₁ ↦ b₁ j₁ * b₂ i₂),
        ite_eq_left (Finset.mem_univ i₂)]
    have hCD : ∀ i₁ : ι,
        (∑ i₂ : ι, (a₁ i₁ * a₂ i₁) * (b₁ i₂ * b₂ i₂)) =
        (a₁ i₁ * a₂ i₁) * (∑ i₂ : ι, b₁ i₂ * b₂ i₂) := fun i₁ ↦
      (Finset.mul_sum Finset.univ (fun i₂ ↦ b₁ i₂ * b₂ i₂) _).symm
    have h34 : ∀ i₁ : ι,
        (∑ i₂ : ι, ∑ j₁ : ι, ∑ j₂ : ι,
          (if j₂ = i₁ then a₁ i₁ * a₂ j₂ else 0) * (if j₁ = i₂ then b₁ j₁ * b₂ i₂ else 0)) =
        (a₁ i₁ * a₂ i₁) * (∑ i₂ : ι, b₁ i₂ * b₂ i₂) := fun i₁ ↦ by
      rw [Finset.sum_congr rfl fun i₂ _ ↦
        (Finset.sum_congr rfl fun j₁ _ ↦ hC i₁ i₂ j₁).trans (hD i₁ i₂), hCD i₁]
    rw [Finset.sum_congr rfl fun i₁ _ ↦ h34 i₁, ← Finset.sum_mul]

lemma IsLinearMode.cfInner_quad_quad {M L K τUp τDp τDd : ℕ}
    {U₁ V₁ U₂ V₂ : CellFreeSampleSpace M L K τUp τDp τDd → ℂ} {cU₁ cV₁ cU₂ cV₂}
    (hU₁ : IsLinearMode (M := M) (L := L) (K := K) (τUp := τUp) (τDp := τDp) (τDd := τDd) U₁ cU₁)
    (hV₁ : IsLinearMode V₁ cV₁) (hU₂ : IsLinearMode U₂ cU₂) (hV₂ : IsLinearMode V₂ cV₂) :
    cfInner (fun ω ↦ U₁ ω * starRingEnd ℂ (V₁ ω)) (fun ω ↦ U₂ ω * starRingEnd ℂ (V₂ ω)) =
      cfInner U₁ V₁ * starRingEnd ℂ (cfInner U₂ V₂) +
        cfInner U₁ U₂ * starRingEnd ℂ (cfInner V₁ V₂) := by
  rw [cfInner_def]
  have h1 : (fun ω ↦ (U₁ ω * starRingEnd ℂ (V₁ ω)) *
        starRingEnd ℂ (U₂ ω * starRingEnd ℂ (V₂ ω))) =
      fun ω ↦ ∑ i₁, ∑ i₂, ∑ j₁, ∑ j₂,
        (cU₁ i₁ * cV₂ i₂ * starRingEnd ℂ (cV₁ j₁) * starRingEnd ℂ (cU₂ j₂)) *
          (stdMode i₁ ω * stdMode i₂ ω *
            starRingEnd ℂ (stdMode j₁ ω) * starRingEnd ℂ (stdMode j₂ ω)) := by
    ext ω
    have hL : (U₁ ω * starRingEnd ℂ (V₁ ω)) *
        starRingEnd ℂ (U₂ ω * starRingEnd ℂ (V₂ ω)) =
        ((U₁ ω * V₂ ω) * starRingEnd ℂ (V₁ ω)) * starRingEnd ℂ (U₂ ω) := by
      rw [map_mul, starRingEnd_self_apply]; ring
    rw [hL, hU₁ ω, hV₂ ω, hV₁ ω, hU₂ ω, map_sum, map_sum, sum_mul_sum_mul_sum_mul_sum]
    refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦
      Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ ?_
    rw [map_mul, map_mul]
    simp only [mul_assoc, mul_left_comm, mul_comm]
  rw [h1, integral_finsetSum Finset.univ fun i₁ _ ↦
    integrable_finsetSum Finset.univ fun i₂ _ ↦
    integrable_finsetSum Finset.univ fun j₁ _ ↦
    integrable_finsetSum Finset.univ fun j₂ _ ↦ (integrable_stdMode_2_2 i₁ i₂ j₁ j₂).const_mul _]
  simp_rw [integral_finsetSum Finset.univ fun i₂ _ ↦
    integrable_finsetSum Finset.univ fun j₁ _ ↦
    integrable_finsetSum Finset.univ fun j₂ _ ↦ (integrable_stdMode_2_2 _ i₂ j₁ j₂).const_mul _,
    integral_finsetSum Finset.univ fun j₁ _ ↦
    integrable_finsetSum Finset.univ fun j₂ _ ↦ (integrable_stdMode_2_2 _ _ j₁ j₂).const_mul _,
    integral_finsetSum Finset.univ fun j₂ _ ↦ (integrable_stdMode_2_2 _ _ _ j₂).const_mul _,
    integral_const_mul, integral_stdMode_quad_mul]
  rw [cfInner_def, cfInner_def, cfInner_def, cfInner_def,
    hU₁.integral_mul_conj_eq_sum hV₁, hU₂.integral_mul_conj_eq_sum hV₂,
    hU₁.integral_mul_conj_eq_sum hU₂, hV₁.integral_mul_conj_eq_sum hV₂]
  simp_rw [map_sum, map_mul, starRingEnd_self_apply]
  exact sum_quad_wick cU₁ (fun j ↦ starRingEnd ℂ (cU₂ j))
    (fun j ↦ starRingEnd ℂ (cV₁ j)) cV₂

lemma IsLinearMode.cfInner_quad_linear {M L K τUp τDp τDd : ℕ}
    {U V W : CellFreeSampleSpace M L K τUp τDp τDd → ℂ} {cU cV cW}
    (hU : IsLinearMode (M := M) (L := L) (K := K) (τUp := τUp) (τDp := τDp) (τDd := τDd) U cU)
    (hV : IsLinearMode V cV) (hW : IsLinearMode W cW) :
    cfInner (fun ω ↦ U ω * starRingEnd ℂ (V ω)) W = 0 := by
  rw [cfInner_def]
  have h1 : (fun ω ↦ (U ω * starRingEnd ℂ (V ω)) * starRingEnd ℂ (W ω)) =
      fun ω ↦ ∑ i, ∑ j, ∑ l, (cU i * starRingEnd ℂ (cV j) * starRingEnd ℂ (cW l)) *
        (stdMode i ω * (starRingEnd ℂ (stdMode j ω) * starRingEnd ℂ (stdMode l ω))) := by
    ext ω; rw [hU ω, hV ω, hW ω, map_sum, map_sum, sum_mul_sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun l _ ↦ ?_
    rw [map_mul, map_mul]
    simp only [mul_assoc, mul_left_comm, mul_comm]
  rw [h1, integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦
    integrable_finsetSum Finset.univ fun l _ ↦ (integrable_stdMode_1_2 i j l).const_mul _]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun j _ ↦
    integrable_finsetSum Finset.univ fun l _ ↦ (integrable_stdMode_1_2 i j l).const_mul _]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun l _ ↦ (integrable_stdMode_1_2 i j l).const_mul _]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  rw [integral_const_mul, integral_stdMode_mul_conj_mul_conj, mul_zero]

lemma IsLinearMode.integral_quad_mul_quad {M L K τUp τDp τDd : ℕ}
    {U₁ V₁ U₂ V₂ : CellFreeSampleSpace M L K τUp τDp τDd → ℂ} {cU₁ cV₁ cU₂ cV₂}
    (hU₁ : IsLinearMode (M := M) (L := L) (K := K) (τUp := τUp) (τDp := τDp) (τDd := τDd) U₁ cU₁)
    (hV₁ : IsLinearMode V₁ cV₁) (hU₂ : IsLinearMode U₂ cU₂) (hV₂ : IsLinearMode V₂ cV₂) :
    ∫ ω, (U₁ ω * starRingEnd ℂ (V₁ ω)) * (U₂ ω * starRingEnd ℂ (V₂ ω))
      ∂(cellFreeMeasure M L K τUp τDp τDd) =
      cfInner U₁ V₁ * cfInner U₂ V₂ + cfInner U₁ V₂ * cfInner U₂ V₁ := by
  have h1 : (fun ω ↦ (U₁ ω * starRingEnd ℂ (V₁ ω)) * (U₂ ω * starRingEnd ℂ (V₂ ω))) =
      fun ω ↦ (U₁ ω * starRingEnd ℂ (V₁ ω)) *
        starRingEnd ℂ (V₂ ω * starRingEnd ℂ (U₂ ω)) := by
    ext ω; rw [map_mul, starRingEnd_self_apply, mul_comm (starRingEnd ℂ (V₂ ω)) (U₂ ω)]
  rw [h1, ← cfInner_def, hU₁.cfInner_quad_quad hV₁ hV₂ hU₂,
    cfInner_conj_symm V₂ U₂, cfInner_conj_symm V₁ U₂]

end Papers.arxiv_2209_02777

end
