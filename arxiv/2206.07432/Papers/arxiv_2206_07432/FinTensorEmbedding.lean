module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcin Wnuk, "A Short Note on Compact
   Embeddings of Reproducing Kernel Hilbert Spaces in $L^2$ and Infinite-variate Function
   Approximation", arXiv:2206.07432, https://arxiv.org/abs/2206.07432. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PositiveDefinite.KernelTensorPower
public import Papers.arxiv_2206_07432.CompactOperator
public import Papers.arxiv_2206_07432.Defs

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Finite-Fold Tensor Product RKHS Embeddings into $L^2(\Omega^d, \mu^{\otimes d})$

Construction and spectral/compactness properties of the canonical embedding of a `d`-fold Hilbert
tensor product RKHS into $L^2(\Omega^d, \mu^{\otimes d})$:

1. **Hilbert tensor product of $L^2$ spaces**: `lpMul`, `coeFn_lpMul`, `inner_lpMul`, and the
   linear isometry `lpTensorProdToProd` from `Completion (Lp ℝ 2 μ₁ ⊗[ℝ] Lp ℝ 2 μ₂)` into
   `Lp ℝ 2 (μ₁.prod μ₂)`.
2. **Finite tensor-product RKHS embedding**: recursive construction of
   `finTensorToLpCLM hL2 d` from `FinTensorProdSpace` to `Lp ℝ 2 (Measure.pi fun _ : Fin d ↦ μ)`,
   establishing its operator norm bound `‖finTensorToLpCLM hL2 d‖ ≤ ‖rkhsToL2CLM hL2‖ ^ d`,
   compactness preservation (`isCompactOperator_finTensorToLpCLM`), almost-everywhere pointwise
   evaluation (`coeFn_finTensorToLpCLM_finPureTensor`, `coeFn_finTensorToLpCLM`), and pure-tensor
   squared norm identity (`norm_sq_finTensorToLpCLM_finPureTensor`).

## Main declarations

* `lpMul`, `coeFn_lpMul`, `inner_lpMul`, `lpTensorProdToProd`, `lpTensorProdToProd_coe_tmul`
* `finTensorToLpCLM`, `norm_finTensorToLpCLM_le`, `isCompactOperator_finTensorToLpCLM`,
  `coeFn_finTensorToLpCLM_finPureTensor`, `coeFn_finTensorToLpCLM`,
  `norm_sq_finTensorToLpCLM_finPureTensor`

## Source correspondence

* `CompactEmbedding3.tex` (`arXiv:2206.07432v1`):
  - Section 2, `\label{InfDim}` and `\label{InfDimThm}` proof (lines 558–588, 601–619):
    `lpTensorProdToProd`, `finTensorToLpCLM`, `norm_finTensorToLpCLM_le`,
    `isCompactOperator_finTensorToLpCLM`, `norm_sq_finTensorToLpCLM_finPureTensor`.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_07432

open Bornology Filter MeasureTheory RKHS Set TopologicalSpace UniformSpace
open scoped ENNReal InnerProductSpace Topology TensorProduct

/-! ### 1. Hilbert Tensor Product Isometry into $L^2(\mu_1 \otimes \mu_2)$ -/

section LpTensorProd

variable {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
  {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [SigmaFinite μ₁] [SigmaFinite μ₂]

omit [SigmaFinite μ₁] [SigmaFinite μ₂] in
private lemma lpMulMemLp (g₁ : Lp ℝ 2 μ₁) (g₂ : Lp ℝ 2 μ₂) :
    MemLp (fun p : Ω₁ × Ω₂ ↦ g₁ p.1 * g₂ p.2) 2 (μ₁.prod μ₂) := by
  have h1 : AEStronglyMeasurable (fun p : Ω₁ × Ω₂ ↦ g₁ p.1) (μ₁.prod μ₂) :=
    (Lp.aestronglyMeasurable g₁).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have h2 : AEStronglyMeasurable (fun p : Ω₁ × Ω₂ ↦ g₂ p.2) (μ₁.prod μ₂) :=
    (Lp.aestronglyMeasurable g₂).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  have hmeas : AEStronglyMeasurable (fun p : Ω₁ × Ω₂ ↦ g₁ p.1 * g₂ p.2) (μ₁.prod μ₂) :=
    h1.mul h2
  refine (memLp_two_iff_integrable_sq hmeas).mpr ?_
  have hint : Integrable (fun p : Ω₁ × Ω₂ ↦ g₁ p.1 ^ 2 * g₂ p.2 ^ 2) (μ₁.prod μ₂) :=
    (Lp.memLp g₁).integrable_sq.mul_prod (Lp.memLp g₂).integrable_sq
  exact hint.congr (Eventually.of_forall fun p ↦ by dsimp only; ring)

omit [SigmaFinite μ₁] [SigmaFinite μ₂] in
/-- Pointwise product `(ω₁, ω₂) ↦ g₁ ω₁ * g₂ ω₂` as an element of `Lp ℝ 2 (μ₁.prod μ₂)`. -/
def lpMul (g₁ : Lp ℝ 2 μ₁) (g₂ : Lp ℝ 2 μ₂) : Lp ℝ 2 (μ₁.prod μ₂) :=
  (lpMulMemLp g₁ g₂).toLp (fun p : Ω₁ × Ω₂ ↦ g₁ p.1 * g₂ p.2)

omit [SigmaFinite μ₁] [SigmaFinite μ₂] in
/-- `lpMul g₁ g₂` agrees `μ₁.prod μ₂`-almost everywhere with `(ω₁, ω₂) ↦ g₁ ω₁ * g₂ ω₂`. -/
theorem coeFn_lpMul (g₁ : Lp ℝ 2 μ₁) (g₂ : Lp ℝ 2 μ₂) :
    (lpMul g₁ g₂ : Ω₁ × Ω₂ → ℝ) =ᵐ[μ₁.prod μ₂] fun p : Ω₁ × Ω₂ ↦ g₁ p.1 * g₂ p.2 :=
  (lpMulMemLp g₁ g₂).coeFn_toLp

/-- Inner product multiplicativity for `lpMul`:
`⟪lpMul g₁ g₂, lpMul h₁ h₂⟫_ℝ = ⟪g₁, h₁⟫_ℝ * ⟪g₂, h₂⟫_ℝ`. -/
theorem inner_lpMul (g₁ h₁ : Lp ℝ 2 μ₁) (g₂ h₂ : Lp ℝ 2 μ₂) :
    ⟪lpMul g₁ g₂, lpMul h₁ h₂⟫_ℝ = ⟪g₁, h₁⟫_ℝ * ⟪g₂, h₂⟫_ℝ := by
  rw [L2.inner_def]
  have hint_prod :
      Integrable (fun p : Ω₁ × Ω₂ ↦ (g₁ p.1 * h₁ p.1) * (g₂ p.2 * h₂ p.2)) (μ₁.prod μ₂) :=
    ((Lp.memLp g₁).integrable_mul (Lp.memLp h₁)).mul_prod
      ((Lp.memLp g₂).integrable_mul (Lp.memLp h₂))
  have hae :
      (fun p : Ω₁ × Ω₂ ↦ ⟪lpMul g₁ g₂ p, lpMul h₁ h₂ p⟫_ℝ) =ᵐ[μ₁.prod μ₂]
        fun p : Ω₁ × Ω₂ ↦ (g₁ p.1 * h₁ p.1) * (g₂ p.2 * h₂ p.2) := by
    filter_upwards [coeFn_lpMul g₁ g₂, coeFn_lpMul h₁ h₂] with p hg hh
    rw [hg, hh, RCLike.inner_apply, conj_trivial]
    ring
  rw [integral_congr_ae hae, integral_prod _ hint_prod]
  simp_rw [integral_const_mul]
  rw [integral_mul_const, L2.inner_def, L2.inner_def]
  simp only [RCLike.inner_apply, conj_trivial]
  congr 1 <;> refine integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _)

private noncomputable def lpMulBilinear :
    Lp ℝ 2 μ₁ →ₗ[ℝ] Lp ℝ 2 μ₂ →ₗ[ℝ] Lp ℝ 2 (μ₁.prod μ₂) where
  toFun g₁ :=
    { toFun := lpMul g₁
      map_add' := fun g₂ g₂' ↦ Lp.ext <| by
        filter_upwards [coeFn_lpMul g₁ (g₂ + g₂'),
          Lp.coeFn_add (lpMul g₁ g₂) (lpMul g₁ g₂'),
          coeFn_lpMul g₁ g₂, coeFn_lpMul g₁ g₂',
          (Measure.quasiMeasurePreserving_snd (μ := μ₁) (ν := μ₂)).ae
            (Lp.coeFn_add g₂ g₂')] with p h12 hadd h1 h2 hg2
        rw [h12, hadd, Pi.add_apply, h1, h2, hg2, Pi.add_apply, mul_add]
      map_smul' := fun c g₂ ↦ Lp.ext <| by
        filter_upwards [coeFn_lpMul g₁ (c • g₂),
          Lp.coeFn_smul c (lpMul g₁ g₂), coeFn_lpMul g₁ g₂,
          (Measure.quasiMeasurePreserving_snd (μ := μ₁) (ν := μ₂)).ae
            (Lp.coeFn_smul c g₂)] with p hcg hsmul hg hg2
        rw [hcg, RingHom.id_apply, hsmul, Pi.smul_apply, smul_eq_mul, hg, hg2,
          Pi.smul_apply, smul_eq_mul, mul_left_comm] }
  map_add' g₁ g₁' := LinearMap.ext fun g₂ ↦ Lp.ext <| by
    dsimp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk]
    filter_upwards [coeFn_lpMul (g₁ + g₁') g₂,
      Lp.coeFn_add (lpMul g₁ g₂) (lpMul g₁' g₂),
      coeFn_lpMul g₁ g₂, coeFn_lpMul g₁' g₂,
      (Measure.quasiMeasurePreserving_fst (μ := μ₁) (ν := μ₂)).ae
        (Lp.coeFn_add g₁ g₁')] with p h12 hadd h1 h2 hg1
    rw [h12, hadd, Pi.add_apply, h1, h2, hg1, Pi.add_apply, add_mul]
  map_smul' c g₁ := LinearMap.ext fun g₂ ↦ Lp.ext <| by
    dsimp only [LinearMap.smul_apply, RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk]
    filter_upwards [coeFn_lpMul (c • g₁) g₂,
      Lp.coeFn_smul c (lpMul g₁ g₂), coeFn_lpMul g₁ g₂,
      (Measure.quasiMeasurePreserving_fst (μ := μ₁) (ν := μ₂)).ae
        (Lp.coeFn_smul c g₁)] with p hcg hsmul hg hg1
    rw [hcg, hsmul, Pi.smul_apply, smul_eq_mul, hg, hg1,
      Pi.smul_apply, smul_eq_mul, mul_assoc]

private lemma inner_lpMulBilinear_lift (z w : Lp ℝ 2 μ₁ ⊗[ℝ] Lp ℝ 2 μ₂) :
    ⟪TensorProduct.lift lpMulBilinear z, TensorProduct.lift lpMulBilinear w⟫_ℝ = ⟪z, w⟫_ℝ := by
  induction z using TensorProduct.inductionOn with
  | tmul g₁ g₂ =>
    induction w using TensorProduct.inductionOn with
    | tmul h₁ h₂ =>
      simp only [TensorProduct.lift.tmul, lpMulBilinear, LinearMap.coe_mk, AddHom.coe_mk,
        TensorProduct.inner_tmul]
      exact inner_lpMul g₁ h₁ g₂ h₂
    | add w₁ w₂ ih₁ ih₂ =>
      simp only [map_add, inner_add_right, ih₁, ih₂]
  | add z₁ z₂ ih₁ ih₂ =>
    simp only [map_add, inner_add_left, ih₁, ih₂]

private lemma norm_lpMulBilinear_lift (z : Lp ℝ 2 μ₁ ⊗[ℝ] Lp ℝ 2 μ₂) :
    ‖TensorProduct.lift lpMulBilinear z‖ = ‖z‖ := by
  refine sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_lpMulBilinear_lift]

/-- Canonical linear isometry from the completed Hilbert tensor product
`Completion (Lp ℝ 2 μ₁ ⊗[ℝ] Lp ℝ 2 μ₂)` into `Lp ℝ 2 (μ₁.prod μ₂)` sending `g₁ ⊗ₜ g₂` to
`lpMul g₁ g₂`. -/
def lpTensorProdToProd :
    Completion (Lp ℝ 2 μ₁ ⊗[ℝ] Lp ℝ 2 μ₂) →ₗᵢ[ℝ] Lp ℝ 2 (μ₁.prod μ₂) := by
  let e : (Lp ℝ 2 μ₁ ⊗[ℝ] Lp ℝ 2 μ₂) →ₗ[ℝ] Completion (Lp ℝ 2 μ₁ ⊗[ℝ] Lp ℝ 2 μ₂) :=
    Completion.toComplL.toLinearMap
  let f : (Lp ℝ 2 μ₁ ⊗[ℝ] Lp ℝ 2 μ₂) →ₗ[ℝ] Lp ℝ 2 (μ₁.prod μ₂) :=
    TensorProduct.lift lpMulBilinear
  have hdense : DenseRange e := Completion.denseRange_coe
  have hbound : ∃ C, ∀ z, ‖f z‖ ≤ C * ‖e z‖ :=
    ⟨1, fun z ↦ by simp [e, f, norm_lpMulBilinear_lift]⟩
  exact LinearIsometry.mk (f.extendOfNorm e).toLinearMap fun x ↦ by
    refine hdense.induction_on x
      (isClosed_eq (f.extendOfNorm e).continuous.norm continuous_norm) fun z ↦ ?_
    calc
      ‖f.extendOfNorm e (e z)‖ = ‖f z‖ := congrArg norm (LinearMap.extendOfNorm_eq hdense hbound z)
      _ = ‖z‖ := norm_lpMulBilinear_lift z
      _ = ‖e z‖ := (Completion.norm_coe z).symm

@[simp]
theorem lpTensorProdToProd_coe_tmul (g₁ : Lp ℝ 2 μ₁) (g₂ : Lp ℝ 2 μ₂) :
    lpTensorProdToProd (((g₁ ⊗ₜ[ℝ] g₂ : Lp ℝ 2 μ₁ ⊗[ℝ] Lp ℝ 2 μ₂) :
      Completion (Lp ℝ 2 μ₁ ⊗[ℝ] Lp ℝ 2 μ₂))) = lpMul g₁ g₂ := by
  let e : (Lp ℝ 2 μ₁ ⊗[ℝ] Lp ℝ 2 μ₂) →ₗ[ℝ] Completion (Lp ℝ 2 μ₁ ⊗[ℝ] Lp ℝ 2 μ₂) :=
    Completion.toComplL.toLinearMap
  let f : (Lp ℝ 2 μ₁ ⊗[ℝ] Lp ℝ 2 μ₂) →ₗ[ℝ] Lp ℝ 2 (μ₁.prod μ₂) :=
    TensorProduct.lift lpMulBilinear
  have happ := LinearMap.extendOfNorm_eq (f := f) (e := e) Completion.denseRange_coe
    ⟨1, fun z ↦ by simp [e, f, norm_lpMulBilinear_lift]⟩ (g₁ ⊗ₜ[ℝ] g₂)
  simpa [lpTensorProdToProd, f, e, lpMulBilinear] using happ

end LpTensorProd

/-! ### 2. Finite Tensor-Product RKHS Embedding into $L^2(\Omega^d, \mu^{\otimes d})$ -/

section FinTensorEmbedding

variable {Ω H : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Ω ℝ]

private def finHeadTailEquiv {d : ℕ} (X : Fin (d + 1) → Type*) :
    (∀ i, X i) ≃ X 0 × (∀ i : Fin d, X i.succ) where
  toFun x := (x 0, fun i : Fin d ↦ x i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv x := funext fun i ↦
    Fin.cases (rfl : x 0 = x 0) (fun j ↦ (rfl : x j.succ = x j.succ)) i
  right_inv _ := Prod.ext rfl (funext fun _ ↦ rfl)

omit [MeasurableSpace Ω] in
private lemma abs_eval_zero_le_norm
    (Ψ : FinTensorProdSpace (𝕜 := ℝ) (fun _ : Fin 0 ↦ Ω) (fun _ : Fin 0 ↦ H)) :
    |Ψ default| ≤ ‖Ψ‖ := by
  have hker1 : ‖RKHS.kerFun
      (FinTensorProdSpace (𝕜 := ℝ) (fun _ : Fin 0 ↦ Ω) (fun _ : Fin 0 ↦ H)) default 1‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      RKHS.inner_kerFun, RCLike.inner_apply, conj_trivial, one_mul,
      kerFun_apply, kernel_finTensorProdSpace, Fin.prod_univ_zero, Real.sqrt_one]
  calc
    |Ψ default| = |⟪Ψ, RKHS.kerFun
        (FinTensorProdSpace (𝕜 := ℝ) (fun _ : Fin 0 ↦ Ω) (fun _ : Fin 0 ↦ H)) default 1⟫_ℝ| := by
      rw [inner_kerFun_one]
    _ ≤ ‖Ψ‖ * ‖RKHS.kerFun
        (FinTensorProdSpace (𝕜 := ℝ) (fun _ : Fin 0 ↦ Ω) (fun _ : Fin 0 ↦ H)) default 1‖ :=
      abs_real_inner_le_norm _ _
    _ = ‖Ψ‖ := by rw [hker1, mul_one]

private noncomputable def finTensorSuccEquivLocal (d : ℕ) :
    FinTensorProdSpace (𝕜 := ℝ) (fun _ : Fin (d + 1) ↦ Ω) (fun _ : Fin (d + 1) ↦ H) ≃ₗᵢ[ℝ]
      TensorProdSpace H (FinTensorProdSpace (𝕜 := ℝ) (fun _ : Fin d ↦ Ω) (fun _ : Fin d ↦ H)) :=
  pullbackSpaceEquivOfEquiv
    (H := TensorProdSpace H (FinTensorProdSpace (𝕜 := ℝ) (fun _ : Fin d ↦ Ω) (fun _ : Fin d ↦ H)))
    (finHeadTailEquiv (fun _ : Fin (d + 1) ↦ Ω))

private noncomputable def evalZeroCLM :
    FinTensorProdSpace (𝕜 := ℝ) (fun _ : Fin 0 ↦ Ω) (fun _ : Fin 0 ↦ H) →L[ℝ] ℝ where
  toLinearMap :=
    { toFun := fun Ψ ↦ Ψ default
      map_add' := fun Ψ₁ Ψ₂ ↦ by rw [RKHS.coe_add, Pi.add_apply]
      map_smul' := fun c Ψ ↦ by
        rw [RKHS.coe_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul] }
  cont := by
    refine AddMonoidHomClass.continuous_of_bound
      ({ toFun := fun Ψ : FinTensorProdSpace (𝕜 := ℝ) (fun _ : Fin 0 ↦ Ω) (fun _ : Fin 0 ↦ H) ↦
          Ψ default
         map_add' := fun Ψ₁ Ψ₂ ↦ by rw [RKHS.coe_add, Pi.add_apply]
         map_smul' := fun c Ψ ↦ by
           rw [RKHS.coe_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul] } :
        FinTensorProdSpace (𝕜 := ℝ) (fun _ : Fin 0 ↦ Ω) (fun _ : Fin 0 ↦ H) →ₗ[ℝ] ℝ)
      1 fun Ψ ↦ ?_
    rw [Real.norm_eq_abs, one_mul]
    exact abs_eval_zero_le_norm Ψ

/-- Canonical continuous linear embedding of the `d`-fold Hilbert tensor product RKHS
`FinTensorProdSpace (Fin d) H` into `Lp ℝ 2 (Measure.pi fun _ : Fin d ↦ μ)`. -/
def finTensorToLpCLM (hL2 : ∀ f : H, MemLp (⇑f) 2 μ) :
    ∀ d : ℕ,
      FinTensorProdSpace (𝕜 := ℝ) (fun _ : Fin d ↦ Ω) (fun _ : Fin d ↦ H) →L[ℝ]
        Lp ℝ 2 (Measure.pi fun _ : Fin d ↦ μ)
  | 0 =>
    (evalZeroCLM (Ω := Ω) (H := H)).smulRight
      ((memLp_const (1 : ℝ)).toLp (fun _ : Fin 0 → Ω ↦ 1))
  | d + 1 =>
    let step1 :
        FinTensorProdSpace (𝕜 := ℝ) (fun _ : Fin (d + 1) ↦ Ω)
          (fun _ : Fin (d + 1) ↦ H) →L[ℝ]
          Completion (H ⊗[ℝ]
            FinTensorProdSpace (𝕜 := ℝ) (fun _ : Fin d ↦ Ω) (fun _ : Fin d ↦ H)) :=
      (tensorProdSpaceEquivCompletion H _).toLinearIsometry.toContinuousLinearMap ∘L
        (finTensorSuccEquivLocal (Ω := Ω) (H := H) d).toLinearIsometry.toContinuousLinearMap
    let step2 :
        Completion (H ⊗[ℝ]
            FinTensorProdSpace (𝕜 := ℝ) (fun _ : Fin d ↦ Ω) (fun _ : Fin d ↦ H)) →L[ℝ]
          Completion (Lp ℝ 2 μ ⊗[ℝ] Lp ℝ 2 (Measure.pi fun _ : Fin d ↦ μ)) :=
      (TensorProduct.mapL (rkhsToL2CLM hL2) (finTensorToLpCLM hL2 d)).completion
    let step3 :
        Completion (Lp ℝ 2 μ ⊗[ℝ] Lp ℝ 2 (Measure.pi fun _ : Fin d ↦ μ)) →L[ℝ]
          Lp ℝ 2 (μ.prod (Measure.pi fun _ : Fin d ↦ μ)) :=
      lpTensorProdToProd.toContinuousLinearMap
    let mp := measurePreserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ μ) 0
    let step4 :
        Lp ℝ 2 (μ.prod (Measure.pi fun _ : Fin d ↦ μ)) →L[ℝ]
          Lp ℝ 2 (Measure.pi fun _ : Fin (d + 1) ↦ μ) :=
      (Lp.compMeasurePreservingₗᵢ ℝ
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ Ω) 0) mp).toContinuousLinearMap
    step4 ∘L step3 ∘L step2 ∘L step1

/-- Operator norm bound `‖finTensorToLpCLM hL2 d‖ ≤ ‖rkhsToL2CLM hL2‖ ^ d`. -/
theorem norm_finTensorToLpCLM_le (hL2 : ∀ f : H, MemLp (⇑f) 2 μ) :
    ∀ d : ℕ, ‖finTensorToLpCLM hL2 d‖ ≤ ‖rkhsToL2CLM hL2‖ ^ d
  | 0 => by
    rw [pow_zero]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun Ψ ↦ ?_
    let m0 : MemLp (fun _ : Fin 0 → Ω ↦ (1 : ℝ)) 2 (Measure.pi fun _ : Fin 0 ↦ μ) :=
      memLp_const (1 : ℝ)
    change ‖(Ψ default) • (m0.toLp (fun _ : Fin 0 → Ω ↦ 1))‖ ≤ 1 * ‖Ψ‖
    rw [one_mul, norm_smul, Real.norm_eq_abs]
    have h1 : ‖m0.toLp (fun _ : Fin 0 → Ω ↦ 1)‖ = 1 := by
      refine sq_eq_sq₀ (norm_nonneg _) zero_le_one |>.mp ?_
      rw [← real_inner_self_eq_norm_sq, L2.inner_def, one_pow]
      have hae : (fun x : Fin 0 → Ω ↦
          ⟪(m0.toLp (fun _ : Fin 0 → Ω ↦ 1)) x,
            (m0.toLp (fun _ : Fin 0 → Ω ↦ 1)) x⟫_ℝ) =ᵐ[
          Measure.pi fun _ : Fin 0 ↦ μ] fun _ ↦ (1 : ℝ) := by
        filter_upwards [m0.coeFn_toLp] with x hx
        rw [hx, RCLike.inner_apply, conj_trivial, mul_one]
      rw [integral_congr_ae hae, integral_const, measureReal_def, measure_univ,
        ENNReal.toReal_one, one_smul]
    rw [h1, mul_one]
    exact abs_eval_zero_le_norm Ψ
  | d + 1 => by
    rw [pow_succ', finTensorToLpCLM]
    let s1 :=
      (tensorProdSpaceEquivCompletion H _).toLinearIsometry.toContinuousLinearMap ∘L
        (finTensorSuccEquivLocal (Ω := Ω) (H := H) d).toLinearIsometry.toContinuousLinearMap
    let s2 := (TensorProduct.mapL (rkhsToL2CLM hL2) (finTensorToLpCLM hL2 d)).completion
    let s3 := lpTensorProdToProd (μ₁ := μ)
      (μ₂ := Measure.pi fun _ : Fin d ↦ μ).toContinuousLinearMap
    let mp := measurePreserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ μ) 0
    let s4 : Lp ℝ 2 (μ.prod (Measure.pi fun _ : Fin d ↦ μ)) →L[ℝ]
        Lp ℝ 2 (Measure.pi fun _ : Fin (d + 1) ↦ μ) :=
      (Lp.compMeasurePreservingₗᵢ ℝ
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ Ω) 0) mp).toContinuousLinearMap
    have hs1 : ‖s1‖ ≤ 1 := by
      calc
        ‖s1‖ ≤
            ‖(tensorProdSpaceEquivCompletion H
              (FinTensorProdSpace (𝕜 := ℝ) (fun _ : Fin d ↦ Ω)
                (fun _ : Fin d ↦ H))).toLinearIsometry.toContinuousLinearMap‖
              *
            ‖(finTensorSuccEquivLocal (Ω := Ω) (H := H) d).toLinearIsometry.toContinuousLinearMap‖
              := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ 1 * 1 := mul_le_mul (LinearIsometry.norm_toContinuousLinearMap_le _)
          (LinearIsometry.norm_toContinuousLinearMap_le _) (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hs2 : ‖s2‖ = ‖rkhsToL2CLM hL2‖ * ‖finTensorToLpCLM hL2 d‖ :=
      norm_completion_tensorProduct_mapL (rkhsToL2CLM hL2) (finTensorToLpCLM hL2 d)
    have hs3 : ‖s3‖ ≤ 1 := LinearIsometry.norm_toContinuousLinearMap_le _
    have hs4 : ‖s4‖ ≤ 1 := LinearIsometry.norm_toContinuousLinearMap_le _
    calc
      ‖s4 ∘L s3 ∘L s2 ∘L s1‖
        ≤ ‖s4‖ * ‖s3 ∘L s2 ∘L s1‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * (‖s3‖ * ‖s2 ∘L s1‖) :=
          mul_le_mul hs4 (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _) zero_le_one
      _ ≤ 1 * (1 * (‖s2‖ * ‖s1‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hs3 (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _) zero_le_one)
            zero_le_one
      _ ≤ 1 * (1 * ((‖rkhsToL2CLM hL2‖ * ‖finTensorToLpCLM hL2 d‖) * 1)) := by
          rw [hs2]
          gcongr
      _ = ‖rkhsToL2CLM hL2‖ * ‖finTensorToLpCLM hL2 d‖ := by ring
      _ ≤ ‖rkhsToL2CLM hL2‖ * ‖rkhsToL2CLM hL2‖ ^ d := by
          gcongr
          exact norm_finTensorToLpCLM_le hL2 d

/-- If `rkhsToL2CLM hL2` is compact, then `finTensorToLpCLM hL2 d` is compact for every `d : ℕ`. -/
theorem isCompactOperator_finTensorToLpCLM (hL2 : ∀ f : H, MemLp (⇑f) 2 μ)
    (hS : IsCompactOperator ⇑(rkhsToL2CLM hL2)) :
    ∀ d : ℕ, IsCompactOperator ⇑(finTensorToLpCLM hL2 d)
  | 0 => by
    let m0 : MemLp (fun _ : Fin 0 → Ω ↦ (1 : ℝ)) 2 (Measure.pi fun _ : Fin 0 ↦ μ) :=
      memLp_const (1 : ℝ)
    let oneLp : Lp ℝ 2 (Measure.pi fun _ : Fin 0 ↦ μ) :=
      m0.toLp (fun _ : Fin 0 → Ω ↦ 1)
    rw [isCompactOperator_iff_isCompact_closure_image_closedBall]
    have hsub : (⇑(finTensorToLpCLM hL2 0) '' Metric.closedBall 0 1) ⊆
        (fun c : ℝ ↦ c • oneLp) '' Metric.closedBall 0 1 := by
      rintro _ ⟨Ψ, hΨ, rfl⟩
      refine ⟨Ψ default, ?_, rfl⟩
      rw [mem_closedBall_zero_iff] at hΨ ⊢
      rw [Real.norm_eq_abs]
      exact (abs_eval_zero_le_norm Ψ).trans hΨ
    have hcomp : IsCompact ((fun c : ℝ ↦ c • oneLp) '' Metric.closedBall 0 1) :=
      (isCompact_closedBall (0 : ℝ) 1).image (continuous_id.smul continuous_const)
    exact IsCompact.of_isClosed_subset hcomp isClosed_closure
      (hcomp.isClosed.closure_subset_iff.mpr hsub)
  | d + 1 => by
    rw [finTensorToLpCLM]
    let s1 :=
      (tensorProdSpaceEquivCompletion H _).toLinearIsometry.toContinuousLinearMap ∘L
        (finTensorSuccEquivLocal (Ω := Ω) (H := H) d).toLinearIsometry.toContinuousLinearMap
    let s2 := (TensorProduct.mapL (rkhsToL2CLM hL2) (finTensorToLpCLM hL2 d)).completion
    let s3 := lpTensorProdToProd (μ₁ := μ)
      (μ₂ := Measure.pi fun _ : Fin d ↦ μ).toContinuousLinearMap
    let mp := measurePreserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ μ) 0
    let s4 : Lp ℝ 2 (μ.prod (Measure.pi fun _ : Fin d ↦ μ)) →L[ℝ]
        Lp ℝ 2 (Measure.pi fun _ : Fin (d + 1) ↦ μ) :=
      (Lp.compMeasurePreservingₗᵢ ℝ
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ Ω) 0) mp).toContinuousLinearMap
    have h2 : IsCompactOperator ⇑s2 :=
      isCompactOperator_completion_tensorProduct_mapL hS
        (isCompactOperator_finTensorToLpCLM hL2 hS d)
    have h12 : IsCompactOperator ⇑(s2 ∘L s1) := by
      rw [ContinuousLinearMap.coe_comp]
      exact h2.comp_clm s1
    have h123 : IsCompactOperator ⇑(s3 ∘L (s2 ∘L s1)) := by
      rw [ContinuousLinearMap.coe_comp]
      exact h12.clm_comp s3
    have h1234 : IsCompactOperator ⇑(s4 ∘L (s3 ∘L (s2 ∘L s1))) := by
      rw [ContinuousLinearMap.coe_comp]
      exact h123.clm_comp s4
    exact h1234

omit [MeasurableSpace Ω] in
private lemma finTensorSuccEquivLocal_finPureTensor (d : ℕ) (f : Fin (d + 1) → H) :
    finTensorSuccEquivLocal (Ω := Ω) (H := H) d (finPureTensor (𝕜 := ℝ) f) =
      pureTensor (f 0) (finPureTensor (𝕜 := ℝ) fun i : Fin d ↦ f i.succ) := by
  have hsymm :
      (finTensorSuccEquivLocal (Ω := Ω) (H := H) d).symm
        (pureTensor (f 0) (finPureTensor (𝕜 := ℝ) fun i : Fin d ↦ f i.succ)) =
        finPureTensor (𝕜 := ℝ) f := by
    refine RKHS.ext fun x ↦ ?_
    have hpb :
        ((pullbackSpaceEquivOfEquiv
          (H := TensorProdSpace H (FinTensorProdSpace (𝕜 := ℝ) (fun _ : Fin d ↦ Ω)
            (fun _ : Fin d ↦ H)))
          (finHeadTailEquiv (fun _ : Fin (d + 1) ↦ Ω))).symm
            (pureTensor (f 0) (finPureTensor (𝕜 := ℝ) fun i : Fin d ↦ f i.succ))) x =
          (pureTensor (f 0) (finPureTensor (𝕜 := ℝ) fun i : Fin d ↦ f i.succ))
            ((finHeadTailEquiv (fun _ : Fin (d + 1) ↦ Ω)) x) :=
      pullbackSpaceEquivOfEquiv_symm_apply _ _ x
    rw [finTensorSuccEquivLocal]
    refine hpb.trans ?_
    rw [pureTensor_apply, finPureTensor_apply, finPureTensor_apply, Fin.prod_univ_succ]
    rfl
  rw [← hsymm, LinearIsometryEquiv.apply_symm_apply]

/-- Almost-everywhere evaluation of `finTensorToLpCLM hL2 d` on a pure tensor `finPureTensor f`. -/
theorem coeFn_finTensorToLpCLM_finPureTensor (hL2 : ∀ f : H, MemLp (⇑f) 2 μ) :
    ∀ {d : ℕ} (f : Fin d → H),
      (finTensorToLpCLM hL2 d (finPureTensor (𝕜 := ℝ) f) : (Fin d → Ω) → ℝ) =ᵐ[
          Measure.pi fun _ : Fin d ↦ μ]
        fun x ↦ ∏ i : Fin d, f i (x i)
  | 0, f => by
    let m0 : MemLp (fun _ : Fin 0 → Ω ↦ (1 : ℝ)) 2 (Measure.pi fun _ : Fin 0 ↦ μ) :=
      memLp_const (1 : ℝ)
    filter_upwards [m0.coeFn_toLp,
      Lp.coeFn_smul ((finPureTensor (𝕜 := ℝ) f) default)
        (m0.toLp (fun _ : Fin 0 → Ω ↦ 1))] with x hx hsmul
    dsimp only [finTensorToLpCLM, ContinuousLinearMap.smulRight_apply, evalZeroCLM,
      ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
    change ((finPureTensor (𝕜 := ℝ) f default) •
      (m0.toLp (fun _ : Fin 0 → Ω ↦ 1))) x = _
    rw [hsmul, Pi.smul_apply, hx, smul_eq_mul, mul_one, finPureTensor_apply,
      Fin.prod_univ_zero, Fin.prod_univ_zero]
  | d + 1, f => by
    let mp := measurePreserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ μ) 0
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ Ω) 0
    have hstep1 :
        (tensorProdSpaceEquivCompletion H _)
          (finTensorSuccEquivLocal (Ω := Ω) (H := H) d (finPureTensor (𝕜 := ℝ) f)) =
          (((f 0 ⊗ₜ[ℝ] finPureTensor (𝕜 := ℝ) fun i : Fin d ↦ f i.succ :
            H ⊗[ℝ] FinTensorProdSpace (𝕜 := ℝ) (fun _ : Fin d ↦ Ω) (fun _ : Fin d ↦ H)) :
            Completion _)) := by
      rw [finTensorSuccEquivLocal_finPureTensor, pureTensor_def,
        tensorProdSpaceEquivCompletion_mk]
    have hstep2 :
        (TensorProduct.mapL (rkhsToL2CLM hL2) (finTensorToLpCLM hL2 d)).completion
          (((f 0 ⊗ₜ[ℝ] finPureTensor (𝕜 := ℝ) fun i : Fin d ↦ f i.succ :
            H ⊗[ℝ] FinTensorProdSpace (𝕜 := ℝ) (fun _ : Fin d ↦ Ω) (fun _ : Fin d ↦ H)) :
            Completion _)) =
          (((rkhsToL2CLM hL2 (f 0) ⊗ₜ[ℝ]
            finTensorToLpCLM hL2 d (finPureTensor (𝕜 := ℝ) fun i : Fin d ↦ f i.succ) :
            Lp ℝ 2 μ ⊗[ℝ] Lp ℝ 2 (Measure.pi fun _ : Fin d ↦ μ)) : Completion _)) := by
      rw [ContinuousLinearMap.completion_apply_coe, TensorProduct.mapL_tmul]
    have hcomp :
        finTensorToLpCLM hL2 (d + 1) (finPureTensor (𝕜 := ℝ) f) =
          Lp.compMeasurePreservingₗᵢ ℝ e mp
            (lpMul (rkhsToL2CLM hL2 (f 0))
              (finTensorToLpCLM hL2 d (finPureTensor (𝕜 := ℝ) fun i : Fin d ↦ f i.succ))) := by
      dsimp only [finTensorToLpCLM, ContinuousLinearMap.comp_apply,
        LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]
      rw [hstep1, hstep2, lpTensorProdToProd_coe_tmul]
    rw [hcomp]
    have hval :
        (Lp.compMeasurePreservingₗᵢ ℝ e mp
          (lpMul (rkhsToL2CLM hL2 (f 0))
            (finTensorToLpCLM hL2 d (finPureTensor (𝕜 := ℝ) fun i : Fin d ↦ f i.succ))) :
          (Fin (d + 1) → Ω) → ℝ) =ᵐ[Measure.pi fun _ : Fin (d + 1) ↦ μ]
          (fun p : Ω × (Fin d → Ω) ↦
            (lpMul (rkhsToL2CLM hL2 (f 0))
              (finTensorToLpCLM hL2 d (finPureTensor (𝕜 := ℝ) fun i : Fin d ↦ f i.succ)) :
              Ω × (Fin d → Ω) → ℝ) p) ∘ e :=
      Lp.coeFn_compMeasurePreserving _ mp
    have hae_prod :
        (lpMul (rkhsToL2CLM hL2 (f 0))
          (finTensorToLpCLM hL2 d (finPureTensor (𝕜 := ℝ) fun i : Fin d ↦ f i.succ)) :
          Ω × (Fin d → Ω) → ℝ) =ᵐ[μ.prod (Measure.pi fun _ : Fin d ↦ μ)]
          fun p : Ω × (Fin d → Ω) ↦ f 0 p.1 * ∏ i : Fin d, f i.succ (p.2 i) := by
      filter_upwards [coeFn_lpMul (rkhsToL2CLM hL2 (f 0))
          (finTensorToLpCLM hL2 d (finPureTensor (𝕜 := ℝ) fun i : Fin d ↦ f i.succ)),
        (Measure.quasiMeasurePreserving_fst (μ := μ)
          (ν := Measure.pi fun _ : Fin d ↦ μ)).ae (coeFn_rkhsToL2CLM hL2 (f 0)),
        (Measure.quasiMeasurePreserving_snd (μ := μ)
          (ν := Measure.pi fun _ : Fin d ↦ μ)).ae
          (coeFn_finTensorToLpCLM_finPureTensor hL2 (fun i : Fin d ↦ f i.succ))] with p hmul h0 hd
      rw [hmul, h0, hd]
    filter_upwards [hval, mp.quasiMeasurePreserving.ae hae_prod] with x hx1 hx2
    rw [hx1, Function.comp_apply, hx2, Fin.prod_univ_succ]
    rfl

/-- Almost-everywhere agreement
`(finTensorToLpCLM hL2 d Ψ : (Fin d → Ω) → ℝ) =ᵐ[Measure.pi fun _ : Fin d ↦ μ] ⇑Ψ`
for every `Ψ : FinTensorProdSpace (Fin d) H`. -/
theorem coeFn_finTensorToLpCLM (hL2 : ∀ f : H, MemLp (⇑f) 2 μ) (d : ℕ)
    (Ψ : FinTensorProdSpace (𝕜 := ℝ) (fun _ : Fin d ↦ Ω) (fun _ : Fin d ↦ H)) :
    (finTensorToLpCLM hL2 d Ψ : (Fin d → Ω) → ℝ) =ᵐ[Measure.pi fun _ : Fin d ↦ μ] ⇑Ψ := by
  have hker : ∀ x : Fin d → Ω,
      RKHS.kerFun (FinTensorProdSpace (𝕜 := ℝ) (fun _ : Fin d ↦ Ω) (fun _ : Fin d ↦ H)) x 1 =
        finPureTensor (𝕜 := ℝ) (fun i : Fin d ↦ RKHS.kerFun H (x i) 1) := by
    clear Ψ
    induction d with
    | zero =>
      intro x
      refine RKHS.ext fun y ↦ ?_
      rw [kerFun_apply, kernel_finTensorProdSpace, finPureTensor_apply, Fin.prod_univ_zero,
        Fin.prod_univ_zero]
    | succ d ih =>
      intro x
      refine RKHS.ext fun y ↦ ?_
      rw [kerFun_apply, kernel_finTensorProdSpace, finPureTensor_apply]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [kerFun_apply]
  let S₀ : Submodule ℝ
      (FinTensorProdSpace (𝕜 := ℝ) (fun _ : Fin d ↦ Ω) (fun _ : Fin d ↦ H)) :=
    { carrier := {Φ |
        (finTensorToLpCLM hL2 d Φ : (Fin d → Ω) → ℝ) =ᵐ[Measure.pi fun _ : Fin d ↦ μ] ⇑Φ}
      zero_mem' := by
        change (finTensorToLpCLM hL2 d 0 : (Fin d → Ω) → ℝ) =ᵐ[Measure.pi fun _ : Fin d ↦ μ]
          ⇑(0 : FinTensorProdSpace (𝕜 := ℝ) (fun _ : Fin d ↦ Ω) (fun _ : Fin d ↦ H))
        rw [map_zero]
        filter_upwards [Lp.coeFn_zero ℝ 2 (Measure.pi fun _ : Fin d ↦ μ)] with x hx
        rw [hx, Pi.zero_apply, RKHS.coe_zero, Pi.zero_apply]
      add_mem' := fun {Φ₁ Φ₂} h₁ h₂ ↦ by
        change (finTensorToLpCLM hL2 d (Φ₁ + Φ₂) : (Fin d → Ω) → ℝ) =ᵐ[
            Measure.pi fun _ : Fin d ↦ μ] ⇑(Φ₁ + Φ₂)
        rw [map_add]
        filter_upwards [Lp.coeFn_add (finTensorToLpCLM hL2 d Φ₁) (finTensorToLpCLM hL2 d Φ₂),
          h₁, h₂] with x hadd hx1 hx2
        rw [hadd, Pi.add_apply, hx1, hx2, RKHS.coe_add, Pi.add_apply]
      smul_mem' := fun c {Φ} hΦ ↦ by
        change (finTensorToLpCLM hL2 d (c • Φ) : (Fin d → Ω) → ℝ) =ᵐ[
            Measure.pi fun _ : Fin d ↦ μ] ⇑(c • Φ)
        rw [map_smul]
        filter_upwards [Lp.coeFn_smul c (finTensorToLpCLM hL2 d Φ), hΦ] with x hsmul hx
        rw [hsmul, Pi.smul_apply, smul_eq_mul, hx, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul] }
  have hS₀_closed : IsClosed
      (S₀ : Set (FinTensorProdSpace (𝕜 := ℝ) (fun _ : Fin d ↦ Ω) (fun _ : Fin d ↦ H))) := by
    refine IsSeqClosed.isClosed ?_
    intro u Φ hu hlim
    change (finTensorToLpCLM hL2 d Φ : (Fin d → Ω) → ℝ) =ᵐ[Measure.pi fun _ : Fin d ↦ μ] ⇑Φ
    have hlim_lp : Tendsto (fun n ↦ finTensorToLpCLM hL2 d (u n)) atTop
        (𝓝 (finTensorToLpCLM hL2 d Φ)) :=
      ((finTensorToLpCLM hL2 d).continuous.tendsto Φ).comp hlim
    obtain ⟨ns, hns_mono, hns_ae⟩ :=
      (tendstoInMeasure_of_tendsto_Lp hlim_lp).exists_seq_tendsto_ae
    have hu_ae : ∀ᵐ x ∂(Measure.pi fun _ : Fin d ↦ μ), ∀ k : ℕ,
        (finTensorToLpCLM hL2 d (u (ns k)) : (Fin d → Ω) → ℝ) x = u (ns k) x := by
      rw [ae_all_iff]
      exact fun k ↦ hu (ns k)
    have hsub : Tendsto (fun k ↦ u (ns k)) atTop (𝓝 Φ) := hlim.comp hns_mono.tendsto_atTop
    filter_upwards [hns_ae, hu_ae] with x hlim2 heq
    have hlim1 : Tendsto (fun k ↦ (finTensorToLpCLM hL2 d (u (ns k)) : (Fin d → Ω) → ℝ) x)
        atTop (𝓝 (Φ x)) :=
      (((RKHS.continuous_eval_const x).tendsto Φ).comp hsub).congr fun k ↦ (heq k).symm
    exact tendsto_nhds_unique hlim2 hlim1
  have hspan_le : Submodule.span ℝ {RKHS.kerFun
      (FinTensorProdSpace (𝕜 := ℝ) (fun _ : Fin d ↦ Ω) (fun _ : Fin d ↦ H)) x v |
        (x : Fin d → Ω) (v : ℝ)} ≤ S₀ := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, v, rfl⟩
    have hv : RKHS.kerFun
        (FinTensorProdSpace (𝕜 := ℝ) (fun _ : Fin d ↦ Ω) (fun _ : Fin d ↦ H)) x v =
        v • RKHS.kerFun
          (FinTensorProdSpace (𝕜 := ℝ) (fun _ : Fin d ↦ Ω) (fun _ : Fin d ↦ H)) x 1 := by
      simpa using (RKHS.kerFun
        (FinTensorProdSpace (𝕜 := ℝ) (fun _ : Fin d ↦ Ω) (fun _ : Fin d ↦ H)) x).map_smul v (1 : ℝ)
    rw [SetLike.mem_coe, hv]
    refine S₀.smul_mem v ?_
    let Kx := RKHS.kerFun
      (FinTensorProdSpace (𝕜 := ℝ) (fun _ : Fin d ↦ Ω) (fun _ : Fin d ↦ H)) x 1
    change (finTensorToLpCLM hL2 d Kx : (Fin d → Ω) → ℝ) =ᵐ[Measure.pi fun _ : Fin d ↦ μ] ⇑Kx
    dsimp only [Kx]
    rw [hker x]
    filter_upwards [coeFn_finTensorToLpCLM_finPureTensor hL2
      (fun i : Fin d ↦ RKHS.kerFun H (x i) 1)] with y hy
    rw [hy, finPureTensor_apply]
  have htop : (⊤ : Submodule ℝ _) ≤ S₀ := by
    rw [← RKHS.kerFun_dense
      (H := FinTensorProdSpace (𝕜 := ℝ) (fun _ : Fin d ↦ Ω) (fun _ : Fin d ↦ H)),
      ← hS₀_closed.submodule_topologicalClosure_eq]
    exact Submodule.topologicalClosure_mono hspan_le
  exact htop Submodule.mem_top

/-- Squared $L^2$-norm formula on pure tensors:
`‖finTensorToLpCLM hL2 d (finPureTensor f)‖ ^ 2 = ∏ i, ‖rkhsToL2CLM hL2 (f i)‖ ^ 2`. -/
theorem norm_sq_finTensorToLpCLM_finPureTensor (hL2 : ∀ f : H, MemLp (⇑f) 2 μ) :
    ∀ {d : ℕ} (f : Fin d → H),
      ‖finTensorToLpCLM hL2 d (finPureTensor (𝕜 := ℝ) f)‖ ^ 2 =
        ∏ i : Fin d, ‖rkhsToL2CLM hL2 (f i)‖ ^ 2
  | 0, f => by
    rw [Fin.prod_univ_zero, ← real_inner_self_eq_norm_sq, L2.inner_def]
    have hae : (fun x : Fin 0 → Ω ↦
        ⟪finTensorToLpCLM hL2 0 (finPureTensor (𝕜 := ℝ) f) x,
          finTensorToLpCLM hL2 0 (finPureTensor (𝕜 := ℝ) f) x⟫_ℝ) =ᵐ[
        Measure.pi fun _ : Fin 0 ↦ μ] fun _ ↦ (1 : ℝ) := by
      filter_upwards [coeFn_finTensorToLpCLM_finPureTensor hL2 f] with x hx
      rw [hx, Fin.prod_univ_zero, RCLike.inner_apply, conj_trivial, mul_one]
    rw [integral_congr_ae hae, integral_const, measureReal_def, measure_univ,
      ENNReal.toReal_one, one_smul]
  | d + 1, f => by
    rw [Fin.prod_univ_succ, ← norm_sq_finTensorToLpCLM_finPureTensor hL2 (fun i : Fin d ↦ f i.succ)]
    let mp := measurePreserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ μ) 0
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ Ω) 0
    have hstep1 :
        (tensorProdSpaceEquivCompletion H _)
          (finTensorSuccEquivLocal (Ω := Ω) (H := H) d (finPureTensor (𝕜 := ℝ) f)) =
          (((f 0 ⊗ₜ[ℝ] finPureTensor (𝕜 := ℝ) fun i : Fin d ↦ f i.succ :
            H ⊗[ℝ] FinTensorProdSpace (𝕜 := ℝ) (fun _ : Fin d ↦ Ω) (fun _ : Fin d ↦ H)) :
            Completion _)) := by
      rw [finTensorSuccEquivLocal_finPureTensor, pureTensor_def,
        tensorProdSpaceEquivCompletion_mk]
    have hstep2 :
        (TensorProduct.mapL (rkhsToL2CLM hL2) (finTensorToLpCLM hL2 d)).completion
          (((f 0 ⊗ₜ[ℝ] finPureTensor (𝕜 := ℝ) fun i : Fin d ↦ f i.succ :
            H ⊗[ℝ] FinTensorProdSpace (𝕜 := ℝ) (fun _ : Fin d ↦ Ω) (fun _ : Fin d ↦ H)) :
            Completion _)) =
          (((rkhsToL2CLM hL2 (f 0) ⊗ₜ[ℝ]
            finTensorToLpCLM hL2 d (finPureTensor (𝕜 := ℝ) fun i : Fin d ↦ f i.succ) :
            Lp ℝ 2 μ ⊗[ℝ] Lp ℝ 2 (Measure.pi fun _ : Fin d ↦ μ)) : Completion _)) := by
      rw [ContinuousLinearMap.completion_apply_coe, TensorProduct.mapL_tmul]
    have hcomp :
        finTensorToLpCLM hL2 (d + 1) (finPureTensor (𝕜 := ℝ) f) =
          Lp.compMeasurePreservingₗᵢ ℝ e mp
            (lpMul (rkhsToL2CLM hL2 (f 0))
              (finTensorToLpCLM hL2 d (finPureTensor (𝕜 := ℝ) fun i : Fin d ↦ f i.succ))) := by
      dsimp only [finTensorToLpCLM, ContinuousLinearMap.comp_apply,
        LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]
      rw [hstep1, hstep2, lpTensorProdToProd_coe_tmul]
    rw [hcomp, LinearIsometry.norm_map, ← real_inner_self_eq_norm_sq, inner_lpMul,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

end FinTensorEmbedding

end Papers.arxiv_2206_07432

end
