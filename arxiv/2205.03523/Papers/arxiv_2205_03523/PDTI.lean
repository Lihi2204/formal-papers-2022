module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shih Yu Chang, "Random Parametrization Double Tensors Integrals and Their Applications",
arXiv:2205.03523 (v2), https://arxiv.org/abs/2205.03523. Original paper copyright (c) 2022 Shih Yu
Chang, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2205_03523.Tensors
public import Papers.arxiv_2205_03523.SymbolSpace

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Parametrization Double Tensor Integrals, Spectral Kernel, and Algebra Homomorphism

Formalizes the parametrization double tensor integral (PDTI) operator $T_\psi(\mathcal{X})$, its
representation independence and spectral sum formula, the trace-pairing kernel criterion and
nonzero symbol-kernel counterexample, operator norm bounds in terms of $\|\psi\|_\Psi$, the unital
algebra homomorphism $\psi \mapsto T_\psi$, and separable/power symbol specializations for
`arXiv:2205.03523v2`.

## Main declarations

- `pdtiRep`, `pdti`, `pdtiCLM`, `integrable_pdtiRep_integrand`, `pdtiRep_eq_pdti`, `pdtiRep_congr`.
- `tensorTrace_pdti_einsteinProd_rankOne`, `lemma1_pdtiRep_eq_zero_of_psi_eq_zero`,
  `lemma1_pdti_eq_zero_iff`, `erratum_lemma1_nonzero_kernel_counterexample`.
- `norm_pdti_le_psiNorm_mul`, `opNorm_pdtiCLM_le`, `lemma2_norm_pdti_le`,
  `lemma2_opNorm_pdtiCLM_le`.
- `lemma4_pdti_one`, `lemma4_pdti_mul`, `pdtiCLM_one`, `pdtiCLM_mul`, `pdtiAlgHom`.
- `pdti_mul_sep`, `pdti_left`, `pdti_right`, `lemma5_pdti_left_natPow`, `lemma5_pdti_right_natPow`.

## Source correspondence

- `\label{eq1:def pDTI}` (Section 3, line 237): `pdtiRep`, `pdti`, `pdtiCLM`, `pdtiRep_eq_pdti`.
- `\label{lma:kernel zero}` (Section 3, Lemma 1, lines 244–303):
  `tensorTrace_pdti_einsteinProd_rankOne`, `lemma1_pdtiRep_eq_zero_of_psi_eq_zero`,
  `lemma1_pdti_eq_zero_iff`, `erratum_lemma1_nonzero_kernel_counterexample`.
- `\label{lma:T psi by psi}` (Section 3, Lemma 2, lines 307–347): `norm_pdti_le_psiNorm_mul`,
  `lemma2_norm_pdti_le`, `lemma2_opNorm_pdtiCLM_le`.
- `\label{lma:homomorphism}` (Section 4, Lemma 4, lines 548–592): `lemma4_pdti_one`,
  `lemma4_pdti_mul`, `pdtiCLM_mul`, `pdtiAlgHom`.
- `\label{lma:power of 3-iii}` (Section 4, Lemma 5, lines 594–622): `pdti_mul_sep`, `pdti_left`,
  `pdti_right`, `lemma5_pdti_left_natPow`, `lemma5_pdti_right_natPow`.

## Formalization Notes

- In `\label{lma:kernel zero}` (Section 3, lines 244–303 of `arXiv:2205.03523v2`), the proof shows
  that $\psi = 0$ implies $T_\psi = 0$ (`lemma1_pdtiRep_eq_zero_of_psi_eq_zero`), whereas the prose
  statement asserts that $\ker(\psi \mapsto T_\psi)$ on $\Psi$ is zero. Because $T_\psi$ depends
  only on $\psi|_{\mathrm{Sp}(\mathcal{A}) \times \mathrm{Sp}(\mathcal{B})}$
  (`lemma1_pdti_eq_zero_iff`), nonzero smooth symbols in $\Psi_U \subseteq \Psi$ vanishing on the
  eigenvalues satisfy $T_\psi = 0$ (`erratum_lemma1_nonzero_kernel_counterexample`).
-/

public section

open Matrix MeasureTheory Set Filter
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder BigOperators NNReal

namespace Papers.arxiv_2205_03523

/-! ### Parametrization Double Tensor Integral and Spectral Expansion -/

section DefinitionAndRep

variable {N : ℕ} {I : Fin N → ℕ} {A B : SquareTensor N I}

/-- Integral representation of the parametrization double tensor integral
$T_\psi(\mathcal{X}) = \int_\Sigma (\sum_i f_{A,\sigma}(\lambda_{A,i}) \mathcal{P}_{A,i}) \star_N
\mathcal{X} \star_N (\sum_j f_{B,\sigma}(\lambda_{B,j}) \mathcal{P}_{B,j})\,d\mu(\sigma)$
associated with factor families `fA, fB` over $(\alpha, \mu)$. -/
noncomputable def pdtiRep (hA : A.IsHermitian) (hB : B.IsHermitian)
    {α : Type} [MeasurableSpace α] (μ : Measure α) (fA fB : α → ℝ → ℂ)
    (X : SquareTensor N I) : SquareTensor N I :=
  ∫ σ, einsteinProd (einsteinProd (spectralFunSum hA (fA σ)) X) (spectralFunSum hB (fB σ)) ∂μ

lemma pdtiRep_def (hA : A.IsHermitian) (hB : B.IsHermitian)
    {α : Type} [MeasurableSpace α] (μ : Measure α) (fA fB : α → ℝ → ℂ)
    (X : SquareTensor N I) :
    pdtiRep hA hB μ fA fB X =
      ∫ σ, einsteinProd (einsteinProd (spectralFunSum hA (fA σ)) X)
        (spectralFunSum hB (fB σ)) ∂μ := by rfl

/-- Spectral double-sum form of the parametrization double tensor integral
$T_\psi(\mathcal{X}) = \sum_{i,j} \psi(\lambda_{A,i}, \lambda_{B,j})
(\mathcal{P}_{A,i} \star_N \mathcal{X} \star_N \mathcal{P}_{B,j})$. -/
noncomputable def pdti (hA : A.IsHermitian) (hB : B.IsHermitian)
    (ψ : ℝ × ℝ → ℂ) (X : SquareTensor N I) : SquareTensor N I :=
  ∑ i : TensorIdx N I, ∑ j : TensorIdx N I,
    ψ (eigenVal hA i, eigenVal hB j) •
      einsteinProd (einsteinProd (eigenProj hA i) X) (eigenProj hB j)

lemma pdti_def (hA : A.IsHermitian) (hB : B.IsHermitian)
    (ψ : ℝ × ℝ → ℂ) (X : SquareTensor N I) :
    pdti hA hB ψ X =
      ∑ i : TensorIdx N I, ∑ j : TensorIdx N I,
        ψ (eigenVal hA i, eigenVal hB j) •
          einsteinProd (einsteinProd (eigenProj hA i) X) (eigenProj hB j) := by rfl

private lemma einsteinProd_sum_left {ι : Type*} (s : Finset ι)
    (F : ι → SquareTensor N I) (Y : SquareTensor N I) :
    einsteinProd (∑ i ∈ s, F i) Y = ∑ i ∈ s, einsteinProd (F i) Y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, add_einsteinProd, ih, Finset.sum_insert ha]

private lemma einsteinProd_sum_right {ι : Type*} (X : SquareTensor N I) (s : Finset ι)
    (G : ι → SquareTensor N I) :
    einsteinProd X (∑ j ∈ s, G j) = ∑ j ∈ s, einsteinProd X (G j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, einsteinProd_add, ih, Finset.sum_insert ha]

private lemma einsteinProd_spectralFunSum_sandwich (hA : A.IsHermitian) (hB : B.IsHermitian)
    (gA gB : ℝ → ℂ) (X : SquareTensor N I) :
    einsteinProd (einsteinProd (spectralFunSum hA gA) X) (spectralFunSum hB gB) =
      ∑ i : TensorIdx N I, ∑ j : TensorIdx N I,
        (gA (eigenVal hA i) * gB (eigenVal hB j)) •
          einsteinProd (einsteinProd (eigenProj hA i) X) (eigenProj hB j) := by
  rw [spectralFunSum_def, spectralFunSum_def, einsteinProd_sum_left, einsteinProd_sum_left]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [einsteinProd_sum_right]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_einsteinProd, smul_einsteinProd, einsteinProd_smul, smul_smul]

/-- `pdti hA hB ψ X` depends only on the values of `ψ` on `spectrum ℝ A ×ˢ spectrum ℝ B`. -/
theorem pdti_congr (hA : A.IsHermitian) (hB : B.IsHermitian) {ψ₁ ψ₂ : ℝ × ℝ → ℂ}
    (h : ∀ x ∈ spectrum ℝ A, ∀ y ∈ spectrum ℝ B, ψ₁ (x, y) = ψ₂ (x, y))
    (X : SquareTensor N I) : pdti hA hB ψ₁ X = pdti hA hB ψ₂ X := by
  rw [pdti_def, pdti_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [h _ (eigenVal_mem_spectrum hA i) _ (eigenVal_mem_spectrum hB j)]

/-- If `TensorIdx N I` is empty (a mode dimension is zero), `pdti` vanishes identically. -/
theorem pdti_eq_zero_of_isEmpty (hA : A.IsHermitian) (hB : B.IsHermitian)
    [IsEmpty (TensorIdx N I)] (ψ : ℝ × ℝ → ℂ) (X : SquareTensor N I) :
    pdti hA hB ψ X = 0 := by simp [pdti_def]

@[simp, grind =]
lemma pdti_zero_right (hA : A.IsHermitian) (hB : B.IsHermitian) (ψ : ℝ × ℝ → ℂ) :
    pdti hA hB ψ 0 = 0 := by simp [pdti_def]

lemma pdti_add_right (hA : A.IsHermitian) (hB : B.IsHermitian) (ψ : ℝ × ℝ → ℂ)
    (X Y : SquareTensor N I) :
    pdti hA hB ψ (X + Y) = pdti hA hB ψ X + pdti hA hB ψ Y := by
  simp only [pdti_def, einsteinProd_add, add_einsteinProd, smul_add, Finset.sum_add_distrib]

lemma pdti_sub_right (hA : A.IsHermitian) (hB : B.IsHermitian) (ψ : ℝ × ℝ → ℂ)
    (X Y : SquareTensor N I) :
    pdti hA hB ψ (X - Y) = pdti hA hB ψ X - pdti hA hB ψ Y := by
  simp only [pdti_def, einsteinProd_sub, sub_einsteinProd, smul_sub, Finset.sum_sub_distrib]

lemma pdti_smul_right (hA : A.IsHermitian) (hB : B.IsHermitian) (ψ : ℝ × ℝ → ℂ)
    (c : ℂ) (X : SquareTensor N I) : pdti hA hB ψ (c • X) = c • pdti hA hB ψ X := by
  rw [pdti_def, pdti_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [einsteinProd_smul, smul_einsteinProd, smul_comm]

@[simp, grind =]
lemma pdti_zero_left (hA : A.IsHermitian) (hB : B.IsHermitian) (X : SquareTensor N I) :
    pdti hA hB 0 X = 0 := by simp [pdti_def]

lemma pdti_add_left (hA : A.IsHermitian) (hB : B.IsHermitian) (ψ₁ ψ₂ : ℝ × ℝ → ℂ)
    (X : SquareTensor N I) :
    pdti hA hB (ψ₁ + ψ₂) X = pdti hA hB ψ₁ X + pdti hA hB ψ₂ X := by
  simp only [pdti_def, Pi.add_apply, add_smul, Finset.sum_add_distrib]

lemma pdti_sub_left (hA : A.IsHermitian) (hB : B.IsHermitian) (ψ₁ ψ₂ : ℝ × ℝ → ℂ)
    (X : SquareTensor N I) :
    pdti hA hB (ψ₁ - ψ₂) X = pdti hA hB ψ₁ X - pdti hA hB ψ₂ X := by
  simp only [pdti_def, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]

lemma pdti_smul_left (hA : A.IsHermitian) (hB : B.IsHermitian) (c : ℂ) (ψ : ℝ × ℝ → ℂ)
    (X : SquareTensor N I) : pdti hA hB (c • ψ) X = c • pdti hA hB ψ X := by
  rw [pdti_def, pdti_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [Pi.smul_apply, smul_assoc]

/-- The PDTI linear operator `X ↦ pdti hA hB ψ X` bundled as a continuous `ℂ`-linear map on
`SquareTensor N I`. -/
noncomputable def pdtiCLM (hA : A.IsHermitian) (hB : B.IsHermitian) (ψ : ℝ × ℝ → ℂ) :
    SquareTensor N I →L[ℂ] SquareTensor N I :=
  LinearMap.mkContinuous
    { toFun := pdti hA hB ψ, map_add' := pdti_add_right hA hB ψ,
      map_smul' := pdti_smul_right hA hB ψ }
    (∑ i : TensorIdx N I, ∑ j : TensorIdx N I, ‖ψ (eigenVal hA i, eigenVal hB j)‖) fun X ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [pdti_def, Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [norm_smul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      calc ‖einsteinProd (einsteinProd (eigenProj hA i) X) (eigenProj hB j)‖
          ≤ (‖eigenProj hA i‖ * ‖X‖) * ‖eigenProj hB j‖ :=
            (norm_einsteinProd_le _ _).trans
              (mul_le_mul_of_nonneg_right (norm_einsteinProd_le _ _) (norm_nonneg _))
        _ = ‖X‖ := by rw [norm_eigenProj, norm_eigenProj, one_mul, mul_one]

lemma pdtiCLM_def (hA : A.IsHermitian) (hB : B.IsHermitian) (ψ : ℝ × ℝ → ℂ) :
    (pdtiCLM hA hB ψ : SquareTensor N I → SquareTensor N I) = pdti hA hB ψ := by rfl

@[simp, grind =]
lemma pdtiCLM_apply (hA : A.IsHermitian) (hB : B.IsHermitian) (ψ : ℝ × ℝ → ℂ)
    (X : SquareTensor N I) : pdtiCLM hA hB ψ X = pdti hA hB ψ X := by rfl

private lemma integrable_finset_sum_tensor {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {F : ι → α → SquareTensor N I} (hF : ∀ i ∈ s, Integrable (F i) μ) :
    Integrable (fun σ ↦ ∑ i ∈ s, F i σ) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_tensor {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {F : ι → α → SquareTensor N I} (hF : ∀ i ∈ s, Integrable (F i) μ) :
    (∫ σ, (∑ i ∈ s, F i σ) ∂μ) = ∑ i ∈ s, ∫ σ, F i σ ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hs_int := integrable_finset_sum_tensor s fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hF a (Finset.mem_insert_self a s)) hs_int,
      ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)]

/-- For any measurable integral representation `IsPsiRep μ fA fB ψ`, the tensor-valued integrand of
`pdtiRep hA hB μ fA fB X` is Bochner integrable with respect to `μ`. -/
theorem integrable_pdtiRep_integrand (hA : A.IsHermitian) (hB : B.IsHermitian)
    {α : Type} [MeasurableSpace α] {μ : Measure α} {fA fB : α → ℝ → ℂ} {ψ : ℝ × ℝ → ℂ}
    (hrep : IsPsiRep μ fA fB ψ) (X : SquareTensor N I) :
    Integrable (fun σ ↦
      einsteinProd (einsteinProd (spectralFunSum hA (fA σ)) X) (spectralFunSum hB (fB σ))) μ := by
  simp_rw [einsteinProd_spectralFunSum_sandwich]
  exact integrable_finset_sum_tensor _ fun i _ ↦ integrable_finset_sum_tensor _ fun j _ ↦
    (hrep.integrable_eval (eigenVal hA i) (eigenVal hB j)).smul_const _

/-- Every valid `IsPsiRep` integral factorization of `ψ` evaluates `pdtiRep` to the spectral sum
`pdti hA hB ψ X`. -/
theorem pdtiRep_eq_pdti (hA : A.IsHermitian) (hB : B.IsHermitian)
    {α : Type} [MeasurableSpace α] {μ : Measure α} {fA fB : α → ℝ → ℂ} {ψ : ℝ × ℝ → ℂ}
    (hrep : IsPsiRep μ fA fB ψ) (X : SquareTensor N I) :
    pdtiRep hA hB μ fA fB X = pdti hA hB ψ X := by
  rw [pdtiRep_def, pdti_def]; simp_rw [einsteinProd_spectralFunSum_sandwich]
  rw [integral_finset_sum_tensor _ fun i _ ↦ integrable_finset_sum_tensor _ fun j _ ↦
    (hrep.integrable_eval (eigenVal hA i) (eigenVal hB j)).smul_const _]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finset_sum_tensor _ fun j _ ↦
    (hrep.integrable_eval (eigenVal hA i) (eigenVal hB j)).smul_const _]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [integral_smul_const, ← (isPsiRep_iff.mp hrep).2.2.2.2.2.2]

/-- Representation independence of `pdtiRep`: any two `IsPsiRep` factorizations of the same symbol
`ψ` define the same operator `pdtiRep`. -/
theorem pdtiRep_congr (hA : A.IsHermitian) (hB : B.IsHermitian)
    {α₁ α₂ : Type} [MeasurableSpace α₁] [MeasurableSpace α₂]
    {μ₁ : Measure α₁} {μ₂ : Measure α₂}
    {fA₁ fB₁ : α₁ → ℝ → ℂ} {fA₂ fB₂ : α₂ → ℝ → ℂ} {ψ : ℝ × ℝ → ℂ}
    (h₁ : IsPsiRep μ₁ fA₁ fB₁ ψ) (h₂ : IsPsiRep μ₂ fA₂ fB₂ ψ) (X : SquareTensor N I) :
    pdtiRep hA hB μ₁ fA₁ fB₁ X = pdtiRep hA hB μ₂ fA₂ fB₂ X := by
  rw [pdtiRep_eq_pdti hA hB h₁ X, pdtiRep_eq_pdti hA hB h₂ X]

end DefinitionAndRep

/-! ### Rank-One Trace Pairing, Spectral Kernel Criterion, and Counterexample -/

section KernelAndCounterexample

variable {N : ℕ} {I : Fin N → ℕ} {A B : SquareTensor N I}

private lemma tensorTrace_sum {ι : Type*} (s : Finset ι) (F : ι → SquareTensor N I) :
    tensorTrace (∑ i ∈ s, F i) = ∑ i ∈ s, tensorTrace (F i) := by
  simp_rw [tensorTrace_def]; exact Matrix.trace_sum s F

private lemma einsteinProd_col_oneByOne (W : ColTensor N I) (S : SquareTensor 1 (fun _ ↦ 1)) :
    einsteinProd W S = tensorTrace S • W := by
  ext r c
  rw [einsteinProd_apply, tensorTrace_apply, Fintype.sum_unique, Fintype.sum_unique,
    Matrix.smul_apply, smul_eq_mul, Subsingleton.elim c default, mul_comm]

private lemma tensorTrace_sandwich_rankOne (P Q : SquareTensor N I)
    (uA vA uB vB : ColTensor N I) :
    tensorTrace (einsteinProd
      (einsteinProd (einsteinProd P (einsteinProd uA vBᴴ)) Q) (einsteinProd uB vAᴴ)) =
      tensorInner vA (einsteinProd P uA) * tensorInner vB (einsteinProd Q uB) := by
  have hassoc :
      einsteinProd (einsteinProd (einsteinProd P (einsteinProd uA vBᴴ)) Q) (einsteinProd uB vAᴴ) =
        einsteinProd (einsteinProd (einsteinProd P uA)
          (einsteinProd vBᴴ (einsteinProd Q uB))) vAᴴ := by simp only [einsteinProd_assoc]
  rw [hassoc, einsteinProd_col_oneByOne (einsteinProd P uA) (einsteinProd vBᴴ (einsteinProd Q uB)),
    smul_einsteinProd, tensorTrace_smul, smul_eq_mul, ← tensorInner_def,
    tensorTrace_einsteinProd_comm (einsteinProd P uA) vAᴴ, ← tensorInner_def, mul_comm]

/-- Rank-one Einstein trace formula for `pdti`: for column tensors `uA, vA, uB, vB`, setting
`X = uA ⋆₁ vBᴴ` and `Y = uB ⋆₁ vAᴴ` yields
`Tr(T_ψ(X) ⋆_N Y) = ∑_i ∑_j ψ(λ_{A,i}, λ_{B,j}) ⟨vA, P_{A,i} ⋆_N uA⟩ ⟨vB, P_{B,j} ⋆_N uB⟩`. -/
theorem tensorTrace_pdti_einsteinProd_rankOne (hA : A.IsHermitian) (hB : B.IsHermitian)
    (ψ : ℝ × ℝ → ℂ) (uA vA uB vB : ColTensor N I) :
    tensorTrace (einsteinProd (pdti hA hB ψ (einsteinProd uA vBᴴ)) (einsteinProd uB vAᴴ)) =
      ∑ i : TensorIdx N I, ∑ j : TensorIdx N I,
        ψ (eigenVal hA i, eigenVal hB j) *
          tensorInner vA (einsteinProd (eigenProj hA i) uA) *
          tensorInner vB (einsteinProd (eigenProj hB j) uB) := by
  rw [pdti_def, einsteinProd_sum_left, tensorTrace_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [einsteinProd_sum_left, tensorTrace_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [smul_einsteinProd, tensorTrace_smul, smul_eq_mul, tensorTrace_sandwich_rankOne, mul_assoc]

/-- Integral-representation form of the rank-one Einstein trace identity. -/
theorem tensorTrace_pdtiRep_einsteinProd_rankOne (hA : A.IsHermitian) (hB : B.IsHermitian)
    {α : Type} [MeasurableSpace α] {μ : Measure α} {fA fB : α → ℝ → ℂ} {ψ : ℝ × ℝ → ℂ}
    (hrep : IsPsiRep μ fA fB ψ) (uA vA uB vB : ColTensor N I) :
    tensorTrace (einsteinProd (pdtiRep hA hB μ fA fB (einsteinProd uA vBᴴ))
        (einsteinProd uB vAᴴ)) =
      ∑ i : TensorIdx N I, ∑ j : TensorIdx N I,
        ψ (eigenVal hA i, eigenVal hB j) *
          tensorInner vA (einsteinProd (eigenProj hA i) uA) *
          tensorInner vB (einsteinProd (eigenProj hB j) uB) := by
  rw [pdtiRep_eq_pdti hA hB hrep, tensorTrace_pdti_einsteinProd_rankOne]

/-- Well-definedness direction proved in the text of Lemma 1: if `(μ, fA, fB)` represents the zero
symbol `ψ = 0`, then `pdtiRep hA hB μ fA fB X = 0` for every square tensor `X`. -/
theorem lemma1_pdtiRep_eq_zero_of_psi_eq_zero (hA : A.IsHermitian) (hB : B.IsHermitian)
    {α : Type} [MeasurableSpace α] {μ : Measure α} {fA fB : α → ℝ → ℂ}
    (hrep : IsPsiRep μ fA fB 0) (X : SquareTensor N I) :
    pdtiRep hA hB μ fA fB X = 0 := by
  rw [pdtiRep_eq_pdti hA hB hrep X, pdti_zero_left]

private lemma tensorInner_eigenVecCol_eigenProj_self (hA : A.IsHermitian)
    (i₀ i : TensorIdx N I) :
    tensorInner (eigenVecCol hA i₀) (einsteinProd (eigenProj hA i) (eigenVecCol hA i₀)) =
      if i = i₀ then 1 else 0 := by
  rw [eigenProj_def, einsteinProd_assoc,
    einsteinProd_col_oneByOne (eigenVecCol hA i)
      (einsteinProd (eigenVecCol hA i)ᴴ (eigenVecCol hA i₀)),
    ← tensorInner_def, tensorInner_smul_right]
  by_cases h : i = i₀
  · subst h; simp
  · simp [h, tensorInner_eigenVecCol_eq_zero_of_ne hA h]

/-- Exact spectral vanishing criterion for `pdti`: the operator `X ↦ pdti hA hB ψ X` is identically
zero if and only if `ψ` vanishes on `spectrum ℝ A ×ˢ spectrum ℝ B`. -/
theorem lemma1_pdti_eq_zero_iff (hA : A.IsHermitian) (hB : B.IsHermitian) (ψ : ℝ × ℝ → ℂ) :
    (∀ X : SquareTensor N I, pdti hA hB ψ X = 0) ↔
      ∀ x ∈ spectrum ℝ A, ∀ y ∈ spectrum ℝ B, ψ (x, y) = 0 := by
  constructor
  · intro hzero x hx y hy
    rw [spectrum_eq_range_eigenVal hA] at hx; rw [spectrum_eq_range_eigenVal hB] at hy
    obtain ⟨i₀, rfl⟩ := hx; obtain ⟨j₀, rfl⟩ := hy
    have htr := tensorTrace_pdti_einsteinProd_rankOne hA hB ψ
      (eigenVecCol hA i₀) (eigenVecCol hA i₀) (eigenVecCol hB j₀) (eigenVecCol hB j₀)
    rw [hzero _, zero_einsteinProd, tensorTrace_zero] at htr; symm at htr
    rw [Finset.sum_eq_single i₀] at htr
    · rw [Finset.sum_eq_single j₀] at htr
      · simpa [tensorInner_eigenVecCol_eigenProj_self] using htr
      · intro j _ hj; simp [tensorInner_eigenVecCol_eigenProj_self, hj]
      · exact fun habs ↦ False.elim (habs (Finset.mem_univ j₀))
    · intro i _ hi; exact Finset.sum_eq_zero fun _ _ ↦
        by simp [tensorInner_eigenVecCol_eigenProj_self, hi]
    · exact fun habs ↦ False.elim (habs (Finset.mem_univ i₀))
  · intro hspec X
    rw [pdti_congr hA hB (ψ₂ := 0) (fun x hx y hy ↦ hspec x hx y hy) X, pdti_zero_left]

/-- Explicit counterexample to the literal zero-kernel claim in Lemma 1: for the non-diagonal
positive-definite `2 × 2` complex tensor `A = [[2, i], [-i, 2]]` (whose eigenvalues are `1` and
`3`) and the smooth symbol `ψ(x, y) = sin(π x)`, we have `ψ ∈ Ψ_U`, `ψ ∈ Ψ`, `ψ ≠ 0`, and yet
`pdti hA hA ψ X = 0` for every `X`. -/
theorem erratum_lemma1_nonzero_kernel_counterexample :
    ∃ (A : SquareTensor 1 ![2]) (hA : A.PosDef) (ψ : ℝ × ℝ → ℂ),
      (∃ i j : TensorIdx 1 ![2], i ≠ j ∧ A i j ≠ 0) ∧
      MemPsiU ψ ∧ MemPsi ψ ∧ ψ ≠ 0 ∧
      ∀ X : SquareTensor 1 ![2], pdti hA.isHermitian hA.isHermitian ψ X = 0 := by
  let i₀ : TensorIdx 1 ![2] := fun k ↦ ⟨0, by fin_cases k; decide⟩
  let i₁ : TensorIdx 1 ![2] := fun k ↦ ⟨1, by fin_cases k; decide⟩
  let A : SquareTensor 1 ![2] := Matrix.of fun r c ↦
    if (r 0).val = 0 then (if (c 0).val = 0 then (2 : ℂ) else Complex.I)
    else (if (c 0).val = 0 then -Complex.I else 2)
  let w : Matrix (Fin 1) (TensorIdx 1 ![2]) ℂ :=
    Matrix.of fun _ c ↦ if (c 0).val = 0 then (1 : ℂ) else Complex.I
  have hidx : ∀ r : TensorIdx 1 ![2], r = i₀ ∨ r = i₁ := fun r ↦ by
    have hlt : (r 0).val < 2 := by simpa using (r 0).isLt
    by_cases h0 : (r 0).val = 0
    · left; ext k; fin_cases k; simpa [i₀] using h0
    · right; ext k; fin_cases k; simp [i₁]; omega
  have huniv : (Finset.univ : Finset (TensorIdx 1 ![2])) = {i₀, i₁} := by ext r; simp [hidx r]
  have hne : i₀ ≠ i₁ := fun h ↦ by
    have := congr_arg (fun f ↦ (f 0).val) h; simp [i₀, i₁] at this
  have hA_eq : A = 1 + wᴴ * w := by
    ext r c; rcases hidx r with rfl | rfl <;> rcases hidx c with rfl | rfl <;>
      simp [A, w, i₀, i₁, hne, hne.symm, Matrix.mul_apply] <;> norm_num
  have hA_pos : A.PosDef := hA_eq ▸
    Matrix.PosDef.one.add_posSemidef (Matrix.posSemidef_conjTranspose_mul_self w)
  have hpoly : einsteinProd (A - 1) (A - (3 : ℂ) • 1) = 0 := by
    ext r c; rw [einsteinProd_apply, huniv, Finset.sum_pair hne]
    rcases hidx r with rfl | rfl <;> rcases hidx c with rfl | rfl <;>
      simp [A, i₀, i₁, hne, hne.symm] <;> ring
  let fA : ℝ → ℂ := fun x ↦ (Real.sin (Real.pi * x) : ℂ)
  let ψ : ℝ × ℝ → ℂ := fun p ↦ fA p.1
  have hfA_bdd : IsBoundedFunc fA := isBoundedFunc_of_bound (C := 1) fun x ↦ by
    dsimp [fA]; rw [Complex.norm_real, Real.norm_eq_abs]; exact Real.abs_sin_le_one _
  have hrep : IsPsiRep (Measure.dirac ()) (fun _ ↦ fA) (fun _ ↦ (fun _ ↦ 1)) ψ := by
    convert isPsiRep_mul_sep hfA_bdd (IsBoundedFunc.const 1) using 1; ext ⟨x, y⟩; simp [ψ]
  let K : ℝ≥0 := ⟨Real.pi, Real.pi_nonneg⟩
  have hLA : LipschitzWith K fA := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [dist_eq_norm, Real.dist_eq]; dsimp [fA, K]
    calc ‖(Real.sin (Real.pi * x) : ℂ) - (Real.sin (Real.pi * y) : ℂ)‖
        = |Real.sin (Real.pi * x) - Real.sin (Real.pi * y)| := by
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ (1 : ℝ) * |Real.pi * x - Real.pi * y| := by
          simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul (Real.pi * x) (Real.pi * y)
      _ = Real.pi * |x - y| := by rw [one_mul, ← mul_sub, abs_mul, abs_of_nonneg Real.pi_nonneg]
  have hMemU : MemPsiU ψ :=
    memPsiU_of_isPsiRep_lipschitz hrep (fun _ ↦ hLA) (fun _ ↦ LipschitzWith.const' 1)
  have hψ_ne : ψ ≠ 0 := fun h0 ↦ one_ne_zero <| by
    have hval : ψ (1 / 2, 0) = 0 := congr_fun h0 (1 / 2, 0)
    rw [show ψ (1 / 2, 0) = 1 by
      dsimp [ψ, fA]; rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two,
        Complex.ofReal_one]] at hval
    exact hval
  refine ⟨A, hA_pos, ψ, ⟨i₀, i₁, hne, by simp [A, i₀, i₁]⟩, hMemU, hMemU.memPsi, hψ_ne,
    (lemma1_pdti_eq_zero_iff hA_pos.isHermitian hA_pos.isHermitian ψ).mpr fun x hx _ _ ↦ ?_⟩
  rw [spectrum_eq_range_eigenVal hA_pos.isHermitian] at hx; obtain ⟨k, rfl⟩ := hx
  let hAh := hA_pos.isHermitian
  have hspec_zero : spectralFunSum hAh (fun t : ℝ ↦ ((t : ℂ) - 1) * ((t : ℂ) - 3)) = 0 := by
    have h1 : A - 1 = spectralFunSum hAh (fun t : ℝ ↦ (t : ℂ) - 1) := by
      rw [spectralFunSum_sub, spectralFunSum_id, ← Pi.one_def, spectralFunSum_one]
    have h3 : A - (3 : ℂ) • (1 : SquareTensor 1 ![2]) =
        spectralFunSum hAh (fun t : ℝ ↦ (t : ℂ) - 3) := by
      rw [spectralFunSum_sub, spectralFunSum_id, spectralFunSum_const]
    rw [← einsteinProd_spectralFunSum, ← h1, ← h3, hpoly]
  have hproj_zero :
      (((eigenVal hAh k : ℂ) - 1) * ((eigenVal hAh k : ℂ) - 3)) • eigenProj hAh k = 0 := by
    have hmul : einsteinProd
        (spectralFunSum hAh (fun t : ℝ ↦ ((t : ℂ) - 1) * ((t : ℂ) - 3))) (eigenProj hAh k) = 0 := by
      rw [hspec_zero, zero_einsteinProd]
    rw [spectralFunSum_def, einsteinProd_sum_left, Finset.sum_eq_single k] at hmul
    · rwa [smul_einsteinProd, einsteinProd_eigenProj_self] at hmul
    · intro j _ hjk; rw [smul_einsteinProd, einsteinProd_eigenProj_of_ne hAh hjk, smul_zero]
    · exact fun habs ↦ False.elim (habs (Finset.mem_univ k))
  have hnorm_zero : ‖((eigenVal hAh k : ℂ) - 1) * ((eigenVal hAh k : ℂ) - 3)‖ = 0 := by
    have hn := congr_arg norm hproj_zero; rwa [norm_smul, norm_eigenProj, mul_one, norm_zero] at hn
  rcases mul_eq_zero.mp (norm_eq_zero.mp hnorm_zero) with h1 | h3
  · simp [ψ, fA, show eigenVal hAh k = 1 from Complex.ofReal_injective (sub_eq_zero.mp h1)]
  · have hk3 : eigenVal hAh k = 3 := Complex.ofReal_injective (sub_eq_zero.mp (by simpa using h3))
    dsimp [ψ, fA]
    rw [hk3, mul_comm, show (3 : ℝ) * Real.pi = ((3 : ℕ) : ℝ) * Real.pi by norm_num,
      Real.sin_nat_mul_pi, Complex.ofReal_zero]

end KernelAndCounterexample

/-! ### Operator Norm Estimates in Terms of `psiNorm` -/

section NormBounds

variable {N : ℕ} {I : Fin N → ℕ} {A B : SquareTensor N I}

private lemma le_mul_norm_of_forall_pos_add {a b : ℝ} {X : SquareTensor N I}
    (h : ∀ ε : ℝ, 0 < ε → a ≤ (b + ε) * ‖X‖) : a ≤ b * ‖X‖ := by
  refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
  have hden : 0 < ‖X‖ + 1 := by positivity
  have hε : 0 < δ / (‖X‖ + 1) := div_pos hδ hden
  calc a ≤ (b + δ / (‖X‖ + 1)) * ‖X‖ := h _ hε
    _ < b * ‖X‖ + δ / (‖X‖ + 1) * (‖X‖ + 1) := by rw [add_mul]; nlinarith [norm_nonneg X]
    _ = b * ‖X‖ + δ := by rw [div_mul_cancel₀ δ hden.ne']

private lemma norm_pdti_le_of_factor_bound (hA : A.IsHermitian) (hB : B.IsHermitian)
    {c : ℝ} (hc : 0 ≤ c)
    (hbndA : ∀ f : ℝ → ℂ, IsBoundedFunc f → ‖spectralFunSum hA f‖ ≤ c * funcSupNorm f)
    (hbndB : ∀ f : ℝ → ℂ, IsBoundedFunc f → ‖spectralFunSum hB f‖ ≤ c * funcSupNorm f)
    {ψ : ℝ × ℝ → ℂ} (hψ : MemPsi ψ) (X : SquareTensor N I) :
    ‖pdti hA hB ψ X‖ ≤ c ^ 2 * psiNorm ψ * ‖X‖ := by
  refine le_mul_norm_of_forall_pos_add fun ε hε ↦ ?_
  obtain ⟨α, mα, μ, fA, fB, hrep, hcost⟩ :=
    exists_isPsiRep_lt_add_eps hψ (div_pos hε (by positivity : 0 < c ^ 2 + 1))
  have hint := integrable_pdtiRep_integrand hA hB hrep X
  obtain ⟨_, hbA, hbB, _, _, hintG, _⟩ := isPsiRep_iff.mp hrep
  rw [← pdtiRep_eq_pdti hA hB hrep X, pdtiRep_def]
  calc ‖∫ σ, einsteinProd (einsteinProd (spectralFunSum hA (fA σ)) X)
          (spectralFunSum hB (fB σ)) ∂μ‖
      ≤ ∫ σ, ‖einsteinProd (einsteinProd (spectralFunSum hA (fA σ)) X)
          (spectralFunSum hB (fB σ))‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ σ, (c ^ 2 * (funcSupNorm (fA σ) * funcSupNorm (fB σ))) * ‖X‖ ∂μ := by
        refine integral_mono hint.norm ((hintG.const_mul (c ^ 2)).mul_const ‖X‖) fun σ ↦ ?_
        have hnA := hbndA (fA σ) (hbA σ)
        have hnB := hbndB (fB σ) (hbB σ)
        calc ‖einsteinProd (einsteinProd (spectralFunSum hA (fA σ)) X)
                (spectralFunSum hB (fB σ))‖
            ≤ (‖spectralFunSum hA (fA σ)‖ * ‖X‖) * ‖spectralFunSum hB (fB σ)‖ :=
              (norm_einsteinProd_le _ _).trans
                (mul_le_mul_of_nonneg_right (norm_einsteinProd_le _ _) (norm_nonneg _))
          _ ≤ (c * funcSupNorm (fA σ) * ‖X‖) * (c * funcSupNorm (fB σ)) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hnA (norm_nonneg _)) hnB (norm_nonneg _)
                (mul_nonneg (mul_nonneg hc (funcSupNorm_nonneg _)) (norm_nonneg _))
          _ = (c ^ 2 * (funcSupNorm (fA σ) * funcSupNorm (fB σ))) * ‖X‖ := by ring
    _ = (c ^ 2 * ∫ σ, funcSupNorm (fA σ) * funcSupNorm (fB σ) ∂μ) * ‖X‖ := by
        rw [integral_mul_const, integral_const_mul]
    _ ≤ (c ^ 2 * psiNorm ψ + ε) * ‖X‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        have hlt : ε / (c ^ 2 + 1) * c ^ 2 ≤ ε := by
          rw [div_mul_eq_mul_div]
          exact (div_le_iff₀ (by positivity : 0 < c ^ 2 + 1)).mpr (by nlinarith)
        calc c ^ 2 * ∫ σ, funcSupNorm (fA σ) * funcSupNorm (fB σ) ∂μ
            ≤ c ^ 2 * (psiNorm ψ + ε / (c ^ 2 + 1)) :=
              mul_le_mul_of_nonneg_left hcost.le (sq_nonneg c)
          _ ≤ c ^ 2 * psiNorm ψ + ε := by linarith

/-- Sharp unitary operator-norm estimate `‖T_ψ(X)‖ ≤ ‖ψ‖_Ψ ‖X‖` for every `ψ ∈ Ψ`. -/
theorem norm_pdti_le_psiNorm_mul (hA : A.IsHermitian) (hB : B.IsHermitian)
    {ψ : ℝ × ℝ → ℂ} (hψ : MemPsi ψ) (X : SquareTensor N I) :
    ‖pdti hA hB ψ X‖ ≤ psiNorm ψ * ‖X‖ := by
  simpa using norm_pdti_le_of_factor_bound hA hB zero_le_one
    (fun f hf ↦ by
      simpa using norm_spectralFunSum_le hA (funcSupNorm_nonneg f)
        fun i ↦ norm_apply_le_funcSupNorm hf _)
    (fun f hf ↦ by
      simpa using norm_spectralFunSum_le hB (funcSupNorm_nonneg f)
        fun j ↦ norm_apply_le_funcSupNorm hf _) hψ X

/-- Sharp operator-norm bound `‖pdtiCLM hA hB ψ‖ ≤ ‖ψ‖_Ψ` for every `ψ ∈ Ψ`. -/
theorem opNorm_pdtiCLM_le (hA : A.IsHermitian) (hB : B.IsHermitian)
    {ψ : ℝ × ℝ → ℂ} (hψ : MemPsi ψ) :
    ‖pdtiCLM hA hB ψ‖ ≤ psiNorm ψ :=
  ContinuousLinearMap.opNorm_le_bound _ (psiNorm_nonneg ψ) (norm_pdti_le_psiNorm_mul hA hB hψ)

/-- Spectral norm estimate of Lemma 2:
`‖T_ψ(X)‖ ≤ (dimProd N I)^2 * ‖ψ‖_Ψ * ‖X‖` for every `ψ ∈ Ψ`, proved directly from the
triangle-inequality bound `norm_spectralFunSum_le_dimProd_mul`. -/
theorem lemma2_norm_pdti_le (hA : A.IsHermitian) (hB : B.IsHermitian)
    {ψ : ℝ × ℝ → ℂ} (hψ : MemPsi ψ) (X : SquareTensor N I) :
    ‖pdti hA hB ψ X‖ ≤ (dimProd N I : ℝ) ^ 2 * psiNorm ψ * ‖X‖ :=
  norm_pdti_le_of_factor_bound hA hB (Nat.cast_nonneg _)
    (fun _ hf ↦ norm_spectralFunSum_le_dimProd_mul hA fun _ ↦ norm_apply_le_funcSupNorm hf _)
    (fun _ hf ↦ norm_spectralFunSum_le_dimProd_mul hB fun _ ↦ norm_apply_le_funcSupNorm hf _)
    hψ X

/-- Continuous-linear-map operator-norm form of Lemma 2:
`‖pdtiCLM hA hB ψ‖ ≤ (dimProd N I)^2 * ‖ψ‖_Ψ` for every `ψ ∈ Ψ`. -/
theorem lemma2_opNorm_pdtiCLM_le (hA : A.IsHermitian) (hB : B.IsHermitian)
    {ψ : ℝ × ℝ → ℂ} (hψ : MemPsi ψ) :
    ‖pdtiCLM hA hB ψ‖ ≤ (dimProd N I : ℝ) ^ 2 * psiNorm ψ :=
  ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (sq_nonneg _) (psiNorm_nonneg ψ))
    (lemma2_norm_pdti_le hA hB hψ)

end NormBounds

/-! ### Algebra Homomorphism and Separable / Power Specializations -/

section HomomorphismAndPowers

variable {N : ℕ} {I : Fin N → ℕ} {A B : SquareTensor N I}

/-- Separable product symbols `(x, y) ↦ fA x * fB y` act by left-right Einstein multiplication by
`spectralFunSum hA fA` and `spectralFunSum hB fB`. -/
theorem pdti_mul_sep (hA : A.IsHermitian) (hB : B.IsHermitian) (fA fB : ℝ → ℂ)
    (X : SquareTensor N I) :
    pdti hA hB (fun p ↦ fA p.1 * fB p.2) X =
      einsteinProd (einsteinProd (spectralFunSum hA fA) X) (spectralFunSum hB fB) := by
  rw [pdti_def, einsteinProd_spectralFunSum_sandwich]

/-- Unitality of `pdti`: the constant-one symbol `1` acts as the identity on `SquareTensor N I`. -/
@[simp, grind =]
theorem lemma4_pdti_one (hA : A.IsHermitian) (hB : B.IsHermitian) (X : SquareTensor N I) :
    pdti hA hB 1 X = X := by
  have h1 : (1 : ℝ × ℝ → ℂ) = fun p ↦ (1 : ℝ → ℂ) p.1 * (1 : ℝ → ℂ) p.2 := by ext p; simp
  rw [h1, pdti_mul_sep, spectralFunSum_one, spectralFunSum_one, one_einsteinProd, einsteinProd_one]

private lemma einsteinProd_eigenProj_sandwich (hA : A.IsHermitian) (hB : B.IsHermitian)
    (i₁ i₂ j₁ j₂ : TensorIdx N I) (X : SquareTensor N I) :
    einsteinProd (einsteinProd (eigenProj hA i₁)
      (einsteinProd (einsteinProd (eigenProj hA i₂) X) (eigenProj hB j₂))) (eigenProj hB j₁) =
      if i₂ = i₁ ∧ j₂ = j₁ then
        einsteinProd (einsteinProd (eigenProj hA i₁) X) (eigenProj hB j₁)
      else 0 := by
  have hassoc :
      einsteinProd (einsteinProd (eigenProj hA i₁)
        (einsteinProd (einsteinProd (eigenProj hA i₂) X) (eigenProj hB j₂))) (eigenProj hB j₁) =
      einsteinProd (einsteinProd (einsteinProd (eigenProj hA i₁) (eigenProj hA i₂)) X)
        (einsteinProd (eigenProj hB j₂) (eigenProj hB j₁)) := by
    simp only [einsteinProd_assoc]
  rw [hassoc]
  by_cases hi : i₂ = i₁
  · subst hi; by_cases hj : j₂ = j₁
    · subst hj; simp
    · simp [hj, einsteinProd_eigenProj_of_ne hB hj]
  · simp [hi, einsteinProd_eigenProj_of_ne hA (Ne.symm hi)]

/-- Multiplicativity of `pdti` (Lemma 4): pointwise multiplication of symbols corresponds to
operator composition `T_{ψ₁ * ψ₂}(X) = T_{ψ₁}(T_{ψ₂}(X))`. -/
theorem lemma4_pdti_mul (hA : A.IsHermitian) (hB : B.IsHermitian)
    (ψ₁ ψ₂ : ℝ × ℝ → ℂ) (X : SquareTensor N I) :
    pdti hA hB (ψ₁ * ψ₂) X = pdti hA hB ψ₁ (pdti hA hB ψ₂ X) := by
  symm
  rw [pdti_def hA hB ψ₁, pdti_def hA hB (ψ₁ * ψ₂)]
  refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun j₁ _ ↦ ?_
  rw [pdti_def hA hB ψ₂, einsteinProd_sum_right, einsteinProd_sum_left]
  simp_rw [einsteinProd_sum_right, einsteinProd_sum_left, einsteinProd_smul, smul_einsteinProd,
    einsteinProd_eigenProj_sandwich]
  rw [Finset.sum_eq_single i₁]
  · rw [Finset.sum_eq_single j₁]
    · simp [smul_smul]
    · intro j₂ _ hj₂; simp [hj₂]
    · exact fun habs ↦ False.elim (habs (Finset.mem_univ j₁))
  · intro i₂ _ hi₂; exact Finset.sum_eq_zero fun j₂ _ ↦ by simp [hi₂]
  · exact fun habs ↦ False.elim (habs (Finset.mem_univ i₁))

@[simp, grind =] lemma pdtiCLM_zero (hA : A.IsHermitian) (hB : B.IsHermitian) :
    pdtiCLM hA hB 0 = 0 := ContinuousLinearMap.ext fun X ↦ pdti_zero_left hA hB X

@[simp, grind =] lemma pdtiCLM_one (hA : A.IsHermitian) (hB : B.IsHermitian) :
    pdtiCLM hA hB 1 = ContinuousLinearMap.id ℂ (SquareTensor N I) :=
  ContinuousLinearMap.ext fun X ↦ lemma4_pdti_one hA hB X

lemma pdtiCLM_add (hA : A.IsHermitian) (hB : B.IsHermitian) (ψ₁ ψ₂ : ℝ × ℝ → ℂ) :
    pdtiCLM hA hB (ψ₁ + ψ₂) = pdtiCLM hA hB ψ₁ + pdtiCLM hA hB ψ₂ :=
  ContinuousLinearMap.ext fun X ↦ pdti_add_left hA hB ψ₁ ψ₂ X

lemma pdtiCLM_sub (hA : A.IsHermitian) (hB : B.IsHermitian) (ψ₁ ψ₂ : ℝ × ℝ → ℂ) :
    pdtiCLM hA hB (ψ₁ - ψ₂) = pdtiCLM hA hB ψ₁ - pdtiCLM hA hB ψ₂ :=
  ContinuousLinearMap.ext fun X ↦ pdti_sub_left hA hB ψ₁ ψ₂ X

lemma pdtiCLM_smul (hA : A.IsHermitian) (hB : B.IsHermitian) (c : ℂ) (ψ : ℝ × ℝ → ℂ) :
    pdtiCLM hA hB (c • ψ) = c • pdtiCLM hA hB ψ :=
  ContinuousLinearMap.ext fun X ↦ pdti_smul_left hA hB c ψ X

lemma pdtiCLM_mul (hA : A.IsHermitian) (hB : B.IsHermitian) (ψ₁ ψ₂ : ℝ × ℝ → ℂ) :
    pdtiCLM hA hB (ψ₁ * ψ₂) = (pdtiCLM hA hB ψ₁).comp (pdtiCLM hA hB ψ₂) :=
  ContinuousLinearMap.ext fun X ↦ lemma4_pdti_mul hA hB ψ₁ ψ₂ X

/-- Bundled unital `ℂ`-algebra homomorphism `ψ ↦ T_ψ` from bivariate symbols `ℝ × ℝ → ℂ` into
`Module.End ℂ (SquareTensor N I)` (Lemma 4). -/
noncomputable def pdtiAlgHom (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (ℝ × ℝ → ℂ) →ₐ[ℂ] Module.End ℂ (SquareTensor N I) where
  toFun ψ := (pdtiCLM hA hB ψ).toLinearMap
  map_one' := LinearMap.ext fun X ↦ lemma4_pdti_one hA hB X
  map_mul' ψ₁ ψ₂ := LinearMap.ext fun X ↦ lemma4_pdti_mul hA hB ψ₁ ψ₂ X
  map_zero' := LinearMap.ext fun X ↦ pdti_zero_left hA hB X
  map_add' ψ₁ ψ₂ := LinearMap.ext fun X ↦ pdti_add_left hA hB ψ₁ ψ₂ X
  commutes' c := LinearMap.ext fun X ↦ by
    simp only [ContinuousLinearMap.coe_coe, pdtiCLM_apply, Module.algebraMap_end_apply]
    have hc : algebraMap ℂ (ℝ × ℝ → ℂ) c = c • (1 : ℝ × ℝ → ℂ) := by ext p; simp
    rw [hc, pdti_smul_left, lemma4_pdti_one]

lemma pdtiAlgHom_def (hA : A.IsHermitian) (hB : B.IsHermitian) (ψ : ℝ × ℝ → ℂ) :
    pdtiAlgHom hA hB ψ = (pdtiCLM hA hB ψ).toLinearMap := by rfl

@[simp, grind =] lemma pdtiAlgHom_apply (hA : A.IsHermitian) (hB : B.IsHermitian)
    (ψ : ℝ × ℝ → ℂ) (X : SquareTensor N I) : pdtiAlgHom hA hB ψ X = pdti hA hB ψ X := by rfl

/-- Univariate left symbols `(x, y) ↦ f x` act by left Einstein multiplication by
`spectralFunSum hA f`. -/
theorem pdti_left (hA : A.IsHermitian) (hB : B.IsHermitian) (f : ℝ → ℂ) (X : SquareTensor N I) :
    pdti hA hB (fun p ↦ f p.1) X = einsteinProd (spectralFunSum hA f) X := by
  have hfun : (fun p : ℝ × ℝ ↦ f p.1) = fun p ↦ f p.1 * (1 : ℝ → ℂ) p.2 := by ext p; simp
  rw [hfun, pdti_mul_sep, spectralFunSum_one, einsteinProd_one]

/-- Univariate right symbols `(x, y) ↦ f y` act by right Einstein multiplication by
`spectralFunSum hB f`. -/
theorem pdti_right (hA : A.IsHermitian) (hB : B.IsHermitian) (f : ℝ → ℂ) (X : SquareTensor N I) :
    pdti hA hB (fun p ↦ f p.2) X = einsteinProd X (spectralFunSum hB f) := by
  have hfun : (fun p : ℝ × ℝ ↦ f p.2) = fun p ↦ (1 : ℝ → ℂ) p.1 * f p.2 := by ext p; simp
  rw [hfun, pdti_mul_sep, spectralFunSum_one, one_einsteinProd]

/-- Left integer-power spectral formula of Lemma 5 (`spectralFunSum` form). -/
theorem lemma5_pdti_left_natPow_spectralFunSum (hA : A.IsHermitian) (hB : B.IsHermitian)
    (f : ℝ → ℝ) (m : ℕ) (X : SquareTensor N I) :
    pdti hA hB (fun p ↦ (f (p.1 ^ m) : ℂ)) X =
      einsteinProd (spectralFunSum hA (fun x ↦ (f (x ^ m) : ℂ))) X :=
  pdti_left hA hB (fun x ↦ (f (x ^ m) : ℂ)) X

/-- Left integer-power functional calculus formula of Lemma 5 (`cfc` form). -/
theorem lemma5_pdti_left_natPow (hA : A.IsHermitian) (hB : B.IsHermitian)
    (f : ℝ → ℝ) (m : ℕ) (X : SquareTensor N I) :
    pdti hA hB (fun p ↦ (f (p.1 ^ m) : ℂ)) X = einsteinProd (cfc f (A ^ m)) X := by
  rw [pdti_left hA hB (fun x ↦ (f (x ^ m) : ℂ)), spectralFunSum_comp_natPow_eq_cfc]

/-- Right integer-power spectral formula of Lemma 5 (`spectralFunSum` form). -/
theorem lemma5_pdti_right_natPow_spectralFunSum (hA : A.IsHermitian) (hB : B.IsHermitian)
    (f : ℝ → ℝ) (m : ℕ) (X : SquareTensor N I) :
    pdti hA hB (fun p ↦ (f (p.2 ^ m) : ℂ)) X =
      einsteinProd X (spectralFunSum hB (fun y ↦ (f (y ^ m) : ℂ))) :=
  pdti_right hA hB (fun y ↦ (f (y ^ m) : ℂ)) X

/-- Right integer-power functional calculus formula of Lemma 5 (`cfc` form). -/
theorem lemma5_pdti_right_natPow (hA : A.IsHermitian) (hB : B.IsHermitian)
    (f : ℝ → ℝ) (m : ℕ) (X : SquareTensor N I) :
    pdti hA hB (fun p ↦ (f (p.2 ^ m) : ℂ)) X = einsteinProd X (cfc f (B ^ m)) := by
  rw [pdti_right hA hB (fun y ↦ (f (y ^ m) : ℂ)), spectralFunSum_comp_natPow_eq_cfc]

end HomomorphismAndPowers

end Papers.arxiv_2205_03523
