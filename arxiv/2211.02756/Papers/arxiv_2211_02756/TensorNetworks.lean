module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: ChunJun Cao, Brad Lackey, "Quantum Weight
   Enumerators and Tensor Networks", arXiv:2211.02756, https://arxiv.org/abs/2211.02756, DOI:
   https://doi.org/10.1109/tit.2023.3340503. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_02756.EnumeratorTrace

import Mathlib.Tactic.Ring

/-!
# Tensor Network Contractions and Theorem 7.2

Formalizes Theorem 7.2 (`\label{theorem:enumerator-trace}`) from Section 7
(`\label{section:networks}`, lines 936–994) of ChunJun Cao and Brad Lackey, *Quantum weight
enumerators and tensor networks* (`arXiv:2211.02756`,
`enumerators_journal.tex`) under standard Lean axioms, building on
`BellContractions`, `ConjugationClosedBasis`, and `EnumeratorTrace`:

* **Theorem 7.2 (`A` and `B` homogeneous and univariate enumerators)**:
  `enumTrace_homTensorEnumA`, `enumTrace_homTensorEnumB`, `enumTrace_tensorEnumA`,
  `enumTrace_tensorEnumB`.
* **Normalized `q⁻⁴`-rescaled forms**: `inv_card_pow_four_smul_enumTrace_homTensorEnumA`,
  `inv_card_pow_four_smul_enumTrace_homTensorEnumB`,
  `inv_card_pow_four_smul_enumTrace_tensorEnumA`,
  `inv_card_pow_four_smul_enumTrace_tensorEnumB`.
* **Phase-free and Pauli instantiations**: `enumTracePure_homTensorEnumA`,
  `enumTracePure_homTensorEnumB`, `enumTracePure_homTensorEnumA_weylPauliMat`,
  `enumTracePure_homTensorEnumB_weylPauliMat`, `enumTracePure_homTensorEnumA_pauliFinTwoOp`,
  `enumTracePure_homTensorEnumB_pauliFinTwoOp`, `enumTrace_homTensorEnumA_qubitPauliMat`,
  `enumTrace_homTensorEnumB_qubitPauliMat`.

## Main declarations

* `Papers.«arxiv-2211.02756».enumTrace_homTensorEnumA`,
  `Papers.«arxiv-2211.02756».enumTrace_homTensorEnumB`,
  `Papers.«arxiv-2211.02756».enumTrace_tensorEnumA`,
  `Papers.«arxiv-2211.02756».enumTrace_tensorEnumB`.
* `Papers.«arxiv-2211.02756».inv_card_pow_four_smul_enumTrace_homTensorEnumA`,
  `Papers.«arxiv-2211.02756».inv_card_pow_four_smul_enumTrace_homTensorEnumB`.
* `Papers.«arxiv-2211.02756».enumTracePure_homTensorEnumA_weylPauliMat`,
  `Papers.«arxiv-2211.02756».enumTracePure_homTensorEnumB_weylPauliMat`,
  `Papers.«arxiv-2211.02756».enumTracePure_homTensorEnumA_pauliFinTwoOp`,
  `Papers.«arxiv-2211.02756».enumTracePure_homTensorEnumB_pauliFinTwoOp`,
  `Papers.«arxiv-2211.02756».enumTrace_homTensorEnumA_qubitPauliMat`,
  `Papers.«arxiv-2211.02756».enumTrace_homTensorEnumB_qubitPauliMat`.

## Source correspondence

* `enumerators_journal.tex`:
  Section 7 (`\label{section:networks}`), Theorem 7.2 (`\label{theorem:enumerator-trace}`,
  lines 936–994).

## Formalization notes

* In Theorem 7.2 (`\label{theorem:enumerator-trace}`, line 938), under the paper's normalized
  Bell projector `|β⟩⟨β|` (lines 898, 904), Lemma 7.1 gives `∑_E E ⊗ E* = q² |β⟩⟨β|`.
  Substituting this relation into both trace factors of `A^{(J)}` (and `B^{(J)}`) introduces an
  overall factor of `(Fintype.card α : ℂ) ^ 4` on the right-hand side relative to the unscaled
  enumerator trace of line 932; we prove both the exact identity with `(Fintype.card α : ℂ) ^ 4`
  and the `((Fintype.card α : ℂ) ^ 4)⁻¹`-rescaled version.
* Lines 925, 933, and 979 treat entrywise complex conjugation `E ↦ E*` as mapping `𝓔` to `𝓔`
  without scalar phase factors. This holds literally for `weylPauliMat q` and `pauliFinTwoOp`,
  whereas for the Hermitian qubit Pauli basis `qubitPauliMat`, `Y* = -Y` introduces a `-1` phase;
  we formalize both the phased `enumTrace` (`(op e).map star = barPhase e • op (barIdx e)`) and
  the phase-free specialization `enumTracePure`.
-/

public section

noncomputable section

open scoped Kronecker Matrix

namespace Papers.arxiv_2211_02756

open QuantumInformation

/-! ### Theorem 7.2: Enumerator trace under Bell contraction -/

section Theorem72

private lemma sum_poly_factor {ι : Type*} [Fintype ι] (a b c d : ι → ℂ)
    (P Q : MvPolynomial (Fin 2) ℂ) :
    (∑ g : ι, ∑ g' : ι, MvPolynomial.C (a g * b g') * (MvPolynomial.C (c g * d g') * P * Q)) =
      MvPolynomial.C ((∑ g : ι, a g * c g) * (∑ g' : ι, b g' * d g')) * (P * Q) := by
  have h1 : ∀ g g' : ι,
      MvPolynomial.C (a g * b g') * (MvPolynomial.C (c g * d g') * P * Q) =
        MvPolynomial.C ((a g * c g) * (b g' * d g')) * (P * Q) := by
    intro g g'; simp only [map_mul]; ring
  simp_rw [h1, ← Finset.sum_mul, ← map_sum, ← Finset.sum_mul_sum]

/-- **Theorem 7.2 (`\label{theorem:enumerator-trace}`, `A`-enumerator, `L936–954`)**:
tracing two legs `j ≠ k` in `J` of `homTensorEnumA` yields `(Fintype.card α : ℂ) ^ 4` times
the homogeneous tensor `A`-enumerator of `wedgeOp j k M₁` and `wedgeOp j k M₂`. -/
theorem enumTrace_homTensorEnumA {σ α ι : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    {op : ι → Matrix α α ℂ} {idIdx : ι} (hB : IsUnitaryBasis op idIdx)
    (barIdx : ι → ι) (barPhase : ι → ℂ)
    (hbar : ∀ e : ι, (op e).map star = barPhase e • op (barIdx e))
    (J : Finset σ) {j k : σ} (hj : j ∈ J) (hk : k ∈ J) (hjk : j ≠ k)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) :
    enumTrace barIdx barPhase ⟨j, hj⟩ ⟨k, hk⟩ (homTensorEnumA op idIdx J M₁ M₂) =
      ((Fintype.card α : ℂ) ^ 4) •
        (homTensorEnumA op idIdx (J.subtype fun s : σ ↦ s ≠ j ∧ s ≠ k)
          (wedgeOp j k M₁) (wedgeOp j k M₂)).reindex
          (traceLegsArrowEquiv ι J hj hk) (traceLegsArrowEquiv ι J hj hk) := by
  have hL : (∑ g : ι, star (barPhase g) • (op g ⊗ₖ op (barIdx g))ᴴ) =
      (Fintype.card α : ℂ) ^ 2 • bellProj α := by
    rw [bellProj_eq_inv_card_sq_smul_sum_bar_conjTranspose hB hbar, smul_smul,
      mul_inv_cancel₀ (pow_ne_zero 2 hB.card_carrier_ne_zero), one_smul]
  have hR : (∑ g' : ι, barPhase g' • (op g' ⊗ₖ op (barIdx g'))) =
      (Fintype.card α : ℂ) ^ 2 • bellProj α := by
    rw [bellProj_eq_inv_card_sq_smul_sum_bar hB hbar, smul_smul,
      mul_inv_cancel₀ (pow_ne_zero 2 hB.card_carrier_ne_zero), one_smul]
  refine Matrix.ext fun e0 e1 ↦ ?_
  simp only [enumTrace_apply, homTensorEnumA_apply, Matrix.smul_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply, Algebra.smul_def, MvPolynomial.algebraMap_eq, Finset.mul_sum]
  conv_lhs => arg 2; intro g; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  rw [← Fintype.sum_equiv (complTraceArrowEquiv ι J hj hk) _ _ fun _ ↦ rfl]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  have hcard : Fintype.card {s : σ // s ∉ J} =
      Fintype.card {s : {s : σ // s ≠ j ∧ s ≠ k} //
        s ∉ J.subtype fun s : σ ↦ s ≠ j ∧ s ≠ k} :=
    Fintype.card_congr (complTraceEquiv J hj hk)
  have hwt : opWeight idIdx (complTraceArrowEquiv ι J hj hk f) = opWeight idIdx f := by
    rw [show complTraceArrowEquiv ι J hj hk f = f ∘ (complTraceEquiv J hj hk).symm from
      funext (complTraceArrowEquiv_apply ι J hj hk f), opWeight_comp_equiv]
  rw [← hcard, hwt]
  set A₁ := multiOp op (legsInsert (J.subtype fun s : σ ↦ s ≠ j ∧ s ≠ k)
    ((traceLegsArrowEquiv ι J hj hk).symm e0) (complTraceArrowEquiv ι J hj hk f))
  set A₂ := multiOp op (legsInsert (J.subtype fun s : σ ↦ s ≠ j ∧ s ≠ k)
    ((traceLegsArrowEquiv ι J hj hk).symm e1) (complTraceArrowEquiv ι J hj hk f))
  have hfac₁ :
      (∑ g : ι, star (barPhase g) *
        ((multiOp op (legsInsert J (twoLegsInsert ⟨j, hj⟩ ⟨k, hk⟩ g (barIdx g) e0) f))ᴴ *
          M₁).trace) =
        (Fintype.card α : ℂ) ^ 2 * (A₁ᴴ * wedgeOp j k M₁).trace := by
    have hterm (g : ι) :
        star (barPhase g) *
            ((multiOp op
              (legsInsert J (twoLegsInsert ⟨j, hj⟩ ⟨k, hk⟩ g (barIdx g) e0) f))ᴴ * M₁).trace =
          (twoLegsLift j k hjk (star (barPhase g) • (op g ⊗ₖ op (barIdx g))ᴴ) A₁ᴴ * M₁).trace := by
      rw [legsInsert_twoLegsInsert_eq J hj hk hjk g (barIdx g) e0 f,
        multiOp_twoLegsInsert op hjk g (barIdx g), twoLegsLift_conjTranspose,
        twoLegsLift_smul_left, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    simp_rw [hterm, ← Matrix.trace_sum, ← Matrix.sum_mul, ← twoLegsLift_sum_left, hL,
      twoLegsLift_smul_left, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      trace_mul_wedgeOp j k hjk A₁ᴴ M₁]
  have hfac₂ :
      (∑ g' : ι, barPhase g' *
        (multiOp op (legsInsert J (twoLegsInsert ⟨j, hj⟩ ⟨k, hk⟩ g' (barIdx g') e1) f) *
          M₂).trace) =
        (Fintype.card α : ℂ) ^ 2 * (A₂ * wedgeOp j k M₂).trace := by
    have hterm (g' : ι) :
        barPhase g' *
            (multiOp op (legsInsert J (twoLegsInsert ⟨j, hj⟩ ⟨k, hk⟩ g' (barIdx g') e1) f) *
              M₂).trace =
          (twoLegsLift j k hjk (barPhase g' • (op g' ⊗ₖ op (barIdx g'))) A₂ * M₂).trace := by
      rw [legsInsert_twoLegsInsert_eq J hj hk hjk g' (barIdx g') e1 f,
        multiOp_twoLegsInsert op hjk g' (barIdx g'), twoLegsLift_smul_left, Matrix.smul_mul,
        Matrix.trace_smul, smul_eq_mul]
    simp_rw [hterm, ← Matrix.trace_sum, ← Matrix.sum_mul, ← twoLegsLift_sum_left, hR,
      twoLegsLift_smul_left, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      trace_mul_wedgeOp j k hjk A₂ M₂]
  rw [sum_poly_factor, hfac₁, hfac₂,
    show ((Fintype.card α : ℂ) ^ 2 * (A₁ᴴ * wedgeOp j k M₁).trace) *
        ((Fintype.card α : ℂ) ^ 2 * (A₂ * wedgeOp j k M₂).trace) =
      (Fintype.card α : ℂ) ^ 4 *
        ((A₁ᴴ * wedgeOp j k M₁).trace * (A₂ * wedgeOp j k M₂).trace) by ring,
    map_mul, map_mul]; ring

/-- **Theorem 7.2 (`\label{theorem:enumerator-trace}`, `B`-enumerator, `L987–993`)**:
deduced from `enumTrace_homTensorEnumA` via the tensor MacWilliams identity and
`enumTrace_comp_tensorWignerTransform`. -/
theorem enumTrace_homTensorEnumB {σ α ι : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    {op : ι → Matrix α α ℂ} {idIdx : ι} {commPhase : ι → ι → ℂ} {rootOrder : ℕ}
    (hE : IsErrorBasis op idIdx commPhase rootOrder)
    (barIdx : ι → ι) (barPhase : ι → ℂ)
    (hbar : ∀ e : ι, (op e).map star = barPhase e • op (barIdx e))
    (J : Finset σ) {j k : σ} (hj : j ∈ J) (hk : k ∈ J) (hjk : j ≠ k)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) :
    enumTrace barIdx barPhase ⟨j, hj⟩ ⟨k, hk⟩ (homTensorEnumB op idIdx J M₁ M₂) =
      ((Fintype.card α : ℂ) ^ 4) •
        (homTensorEnumB op idIdx (J.subtype fun s : σ ↦ s ≠ j ∧ s ≠ k)
          (wedgeOp j k M₁) (wedgeOp j k M₂)).reindex
          (traceLegsArrowEquiv ι J hj hk) (traceLegsArrowEquiv ι J hj hk) := by
  have hjkJ : (⟨j, hj⟩ : ↥J) ≠ ⟨k, hk⟩ := fun h ↦ hjk (congrArg Subtype.val h)
  let φ : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
    MvPolynomial.aeval
      ![(Fintype.card α : ℂ)⁻¹ •
          (MvPolynomial.X 0 + ((Fintype.card α : ℂ) ^ 2 - 1) • MvPolynomial.X 1),
        (Fintype.card α : ℂ)⁻¹ • (MvPolynomial.X 0 - MvPolynomial.X 1)]
  rw [homTensorEnumB_eq_tensorWignerTransform hE J M₁ M₂,
    enumTrace_comp_tensorWignerTransform hE.toIsUnitaryBasis barIdx barPhase hbar hjkJ,
    ← enumTrace_map_algHom barIdx barPhase ⟨j, hj⟩ ⟨k, hk⟩ φ (homTensorEnumA op idIdx J M₁ M₂),
    enumTrace_homTensorEnumA hE.toIsUnitaryBasis barIdx barPhase hbar J hj hk hjk M₁ M₂]
  have hmap :
      (((Fintype.card α : ℂ) ^ 4) •
          (homTensorEnumA op idIdx (J.subtype fun s : σ ↦ s ≠ j ∧ s ≠ k)
            (wedgeOp j k M₁) (wedgeOp j k M₂)).reindex
            (traceLegsArrowEquiv ι J hj hk) (traceLegsArrowEquiv ι J hj hk)).map φ =
        ((Fintype.card α : ℂ) ^ 4) •
          ((homTensorEnumA op idIdx (J.subtype fun s : σ ↦ s ≠ j ∧ s ≠ k)
            (wedgeOp j k M₁) (wedgeOp j k M₂)).map φ).reindex
            (traceLegsArrowEquiv ι J hj hk) (traceLegsArrowEquiv ι J hj hk) := by
    ext e0 e1
    simp [Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [hmap, (tensorWignerTransform op).map_smul_of_tower ((Fintype.card α : ℂ) ^ 4) _,
    traceLegsArrowEquiv_def, ← tensorWignerTransform_reindex op (traceSubLegEquiv J hj hk),
    ← traceLegsArrowEquiv_def]
  dsimp only [φ]
  rw [← homTensorEnumB_eq_tensorWignerTransform hE]

private lemma map_aeval_homTensorEnumA {σ α ι : Type*} [Fintype σ] [DecidableEq σ] [Fintype α]
    [Fintype ι] [DecidableEq ι] (op : ι → Matrix α α ℂ) (idIdx : ι) (J : Finset σ)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) :
    (homTensorEnumA op idIdx J M₁ M₂).map (MvPolynomial.aeval ![1, Polynomial.X]) =
      tensorEnumA op idIdx J M₁ M₂ := by
  ext e e'; simp [homTensorEnumA_apply, tensorEnumA_apply, Polynomial.algebraMap_eq]

private lemma map_aeval_homTensorEnumB {σ α ι : Type*} [Fintype σ] [DecidableEq σ] [Fintype α]
    [Fintype ι] [DecidableEq ι] (op : ι → Matrix α α ℂ) (idIdx : ι) (J : Finset σ)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) :
    (homTensorEnumB op idIdx J M₁ M₂).map (MvPolynomial.aeval ![1, Polynomial.X]) =
      tensorEnumB op idIdx J M₁ M₂ := by
  ext e e'; simp [homTensorEnumB_apply, tensorEnumB_apply, Polynomial.algebraMap_eq]

/-- **Theorem 7.2 (`\label{theorem:enumerator-trace}`, univariate `A`-enumerator)**. -/
theorem enumTrace_tensorEnumA {σ α ι : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    {op : ι → Matrix α α ℂ} {idIdx : ι} (hB : IsUnitaryBasis op idIdx)
    (barIdx : ι → ι) (barPhase : ι → ℂ)
    (hbar : ∀ e : ι, (op e).map star = barPhase e • op (barIdx e))
    (J : Finset σ) {j k : σ} (hj : j ∈ J) (hk : k ∈ J) (hjk : j ≠ k)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) :
    enumTrace barIdx barPhase ⟨j, hj⟩ ⟨k, hk⟩ (tensorEnumA op idIdx J M₁ M₂) =
      ((Fintype.card α : ℂ) ^ 4) •
        (tensorEnumA op idIdx (J.subtype fun s : σ ↦ s ≠ j ∧ s ≠ k)
          (wedgeOp j k M₁) (wedgeOp j k M₂)).reindex
          (traceLegsArrowEquiv ι J hj hk) (traceLegsArrowEquiv ι J hj hk) := by
  rw [← map_aeval_homTensorEnumA, ← enumTrace_map_algHom,
    enumTrace_homTensorEnumA hB barIdx barPhase hbar J hj hk hjk M₁ M₂]
  ext e0 e1
  simp [Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply]

/-- **Theorem 7.2 (`\label{theorem:enumerator-trace}`, univariate `B`-enumerator)**. -/
theorem enumTrace_tensorEnumB {σ α ι : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    {op : ι → Matrix α α ℂ} {idIdx : ι} {commPhase : ι → ι → ℂ} {rootOrder : ℕ}
    (hE : IsErrorBasis op idIdx commPhase rootOrder)
    (barIdx : ι → ι) (barPhase : ι → ℂ)
    (hbar : ∀ e : ι, (op e).map star = barPhase e • op (barIdx e))
    (J : Finset σ) {j k : σ} (hj : j ∈ J) (hk : k ∈ J) (hjk : j ≠ k)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) :
    enumTrace barIdx barPhase ⟨j, hj⟩ ⟨k, hk⟩ (tensorEnumB op idIdx J M₁ M₂) =
      ((Fintype.card α : ℂ) ^ 4) •
        (tensorEnumB op idIdx (J.subtype fun s : σ ↦ s ≠ j ∧ s ≠ k)
          (wedgeOp j k M₁) (wedgeOp j k M₂)).reindex
          (traceLegsArrowEquiv ι J hj hk) (traceLegsArrowEquiv ι J hj hk) := by
  rw [← map_aeval_homTensorEnumB, ← enumTrace_map_algHom,
    enumTrace_homTensorEnumB hE barIdx barPhase hbar J hj hk hjk M₁ M₂]
  ext e0 e1
  simp [Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply]

/-- Normalized `((Fintype.card α : ℂ) ^ 4)⁻¹`-rescaled Theorem 7.2 for `homTensorEnumA`. -/
theorem inv_card_pow_four_smul_enumTrace_homTensorEnumA {σ α ι : Type*} [Fintype σ]
    [DecidableEq σ] [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    {op : ι → Matrix α α ℂ} {idIdx : ι} (hB : IsUnitaryBasis op idIdx)
    (barIdx : ι → ι) (barPhase : ι → ℂ)
    (hbar : ∀ e : ι, (op e).map star = barPhase e • op (barIdx e))
    (J : Finset σ) {j k : σ} (hj : j ∈ J) (hk : k ∈ J) (hjk : j ≠ k)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) :
    (((Fintype.card α : ℂ) ^ 4)⁻¹) •
        enumTrace barIdx barPhase ⟨j, hj⟩ ⟨k, hk⟩ (homTensorEnumA op idIdx J M₁ M₂) =
      (homTensorEnumA op idIdx (J.subtype fun s : σ ↦ s ≠ j ∧ s ≠ k)
        (wedgeOp j k M₁) (wedgeOp j k M₂)).reindex
        (traceLegsArrowEquiv ι J hj hk) (traceLegsArrowEquiv ι J hj hk) := by
  rw [enumTrace_homTensorEnumA hB barIdx barPhase hbar J hj hk hjk M₁ M₂, smul_smul,
    inv_mul_cancel₀ (pow_ne_zero 4 hB.card_carrier_ne_zero), one_smul]

/-- Normalized `((Fintype.card α : ℂ) ^ 4)⁻¹`-rescaled Theorem 7.2 for `homTensorEnumB`. -/
theorem inv_card_pow_four_smul_enumTrace_homTensorEnumB {σ α ι : Type*} [Fintype σ]
    [DecidableEq σ] [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    {op : ι → Matrix α α ℂ} {idIdx : ι} {commPhase : ι → ι → ℂ} {rootOrder : ℕ}
    (hE : IsErrorBasis op idIdx commPhase rootOrder)
    (barIdx : ι → ι) (barPhase : ι → ℂ)
    (hbar : ∀ e : ι, (op e).map star = barPhase e • op (barIdx e))
    (J : Finset σ) {j k : σ} (hj : j ∈ J) (hk : k ∈ J) (hjk : j ≠ k)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) :
    (((Fintype.card α : ℂ) ^ 4)⁻¹) •
        enumTrace barIdx barPhase ⟨j, hj⟩ ⟨k, hk⟩ (homTensorEnumB op idIdx J M₁ M₂) =
      (homTensorEnumB op idIdx (J.subtype fun s : σ ↦ s ≠ j ∧ s ≠ k)
        (wedgeOp j k M₁) (wedgeOp j k M₂)).reindex
        (traceLegsArrowEquiv ι J hj hk) (traceLegsArrowEquiv ι J hj hk) := by
  rw [enumTrace_homTensorEnumB hE barIdx barPhase hbar J hj hk hjk M₁ M₂, smul_smul,
    inv_mul_cancel₀ (pow_ne_zero 4 hE.card_carrier_ne_zero), one_smul]

/-- Normalized `((Fintype.card α : ℂ) ^ 4)⁻¹`-rescaled Theorem 7.2 for `tensorEnumA`. -/
theorem inv_card_pow_four_smul_enumTrace_tensorEnumA {σ α ι : Type*} [Fintype σ]
    [DecidableEq σ] [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    {op : ι → Matrix α α ℂ} {idIdx : ι} (hB : IsUnitaryBasis op idIdx)
    (barIdx : ι → ι) (barPhase : ι → ℂ)
    (hbar : ∀ e : ι, (op e).map star = barPhase e • op (barIdx e))
    (J : Finset σ) {j k : σ} (hj : j ∈ J) (hk : k ∈ J) (hjk : j ≠ k)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) :
    (((Fintype.card α : ℂ) ^ 4)⁻¹) •
        enumTrace barIdx barPhase ⟨j, hj⟩ ⟨k, hk⟩ (tensorEnumA op idIdx J M₁ M₂) =
      (tensorEnumA op idIdx (J.subtype fun s : σ ↦ s ≠ j ∧ s ≠ k)
        (wedgeOp j k M₁) (wedgeOp j k M₂)).reindex
        (traceLegsArrowEquiv ι J hj hk) (traceLegsArrowEquiv ι J hj hk) := by
  rw [enumTrace_tensorEnumA hB barIdx barPhase hbar J hj hk hjk M₁ M₂, smul_smul,
    inv_mul_cancel₀ (pow_ne_zero 4 hB.card_carrier_ne_zero), one_smul]

/-- Normalized `((Fintype.card α : ℂ) ^ 4)⁻¹`-rescaled Theorem 7.2 for `tensorEnumB`. -/
theorem inv_card_pow_four_smul_enumTrace_tensorEnumB {σ α ι : Type*} [Fintype σ]
    [DecidableEq σ] [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    {op : ι → Matrix α α ℂ} {idIdx : ι} {commPhase : ι → ι → ℂ} {rootOrder : ℕ}
    (hE : IsErrorBasis op idIdx commPhase rootOrder)
    (barIdx : ι → ι) (barPhase : ι → ℂ)
    (hbar : ∀ e : ι, (op e).map star = barPhase e • op (barIdx e))
    (J : Finset σ) {j k : σ} (hj : j ∈ J) (hk : k ∈ J) (hjk : j ≠ k)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) :
    (((Fintype.card α : ℂ) ^ 4)⁻¹) •
        enumTrace barIdx barPhase ⟨j, hj⟩ ⟨k, hk⟩ (tensorEnumB op idIdx J M₁ M₂) =
      (tensorEnumB op idIdx (J.subtype fun s : σ ↦ s ≠ j ∧ s ≠ k)
        (wedgeOp j k M₁) (wedgeOp j k M₂)).reindex
        (traceLegsArrowEquiv ι J hj hk) (traceLegsArrowEquiv ι J hj hk) := by
  rw [enumTrace_tensorEnumB hE barIdx barPhase hbar J hj hk hjk M₁ M₂, smul_smul,
    inv_mul_cancel₀ (pow_ne_zero 4 hE.card_carrier_ne_zero), one_smul]

/-- Phase-free Theorem 7.2 for `homTensorEnumA` under `(op e).map star = op (barIdx e)`. -/
theorem enumTracePure_homTensorEnumA {σ α ι : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    {op : ι → Matrix α α ℂ} {idIdx : ι} (hB : IsUnitaryBasis op idIdx)
    (barIdx : ι → ι) (hbar : ∀ e : ι, (op e).map star = op (barIdx e))
    (J : Finset σ) {j k : σ} (hj : j ∈ J) (hk : k ∈ J) (hjk : j ≠ k)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) :
    enumTracePure barIdx ⟨j, hj⟩ ⟨k, hk⟩ (homTensorEnumA op idIdx J M₁ M₂) =
      ((Fintype.card α : ℂ) ^ 4) •
        (homTensorEnumA op idIdx (J.subtype fun s : σ ↦ s ≠ j ∧ s ≠ k)
          (wedgeOp j k M₁) (wedgeOp j k M₂)).reindex
          (traceLegsArrowEquiv ι J hj hk) (traceLegsArrowEquiv ι J hj hk) := by
  rw [enumTracePure_def]
  exact enumTrace_homTensorEnumA hB barIdx (fun _ ↦ 1) (fun e ↦ by simpa using hbar e)
    J hj hk hjk M₁ M₂

/-- Phase-free Theorem 7.2 for `homTensorEnumB` under `(op e).map star = op (barIdx e)`. -/
theorem enumTracePure_homTensorEnumB {σ α ι : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    {op : ι → Matrix α α ℂ} {idIdx : ι} {commPhase : ι → ι → ℂ} {rootOrder : ℕ}
    (hE : IsErrorBasis op idIdx commPhase rootOrder)
    (barIdx : ι → ι) (hbar : ∀ e : ι, (op e).map star = op (barIdx e))
    (J : Finset σ) {j k : σ} (hj : j ∈ J) (hk : k ∈ J) (hjk : j ≠ k)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) :
    enumTracePure barIdx ⟨j, hj⟩ ⟨k, hk⟩ (homTensorEnumB op idIdx J M₁ M₂) =
      ((Fintype.card α : ℂ) ^ 4) •
        (homTensorEnumB op idIdx (J.subtype fun s : σ ↦ s ≠ j ∧ s ≠ k)
          (wedgeOp j k M₁) (wedgeOp j k M₂)).reindex
          (traceLegsArrowEquiv ι J hj hk) (traceLegsArrowEquiv ι J hj hk) := by
  rw [enumTracePure_def]
  exact enumTrace_homTensorEnumB hE barIdx (fun _ ↦ 1) (fun e ↦ by simpa using hbar e)
    J hj hk hjk M₁ M₂

/-- Theorem 7.2 for `homTensorEnumA` instantiated on `weylPauliMat q` (`(a, b) ↦ (a, -b)`). -/
theorem enumTracePure_homTensorEnumA_weylPauliMat {σ : Type*} [Fintype σ] [DecidableEq σ]
    (q : ℕ) [NeZero q] (J : Finset σ) {j k : σ} (hj : j ∈ J) (hk : k ∈ J) (hjk : j ≠ k)
    (M₁ M₂ : Matrix (σ → ZMod q) (σ → ZMod q) ℂ) :
    enumTracePure (fun p : ZMod q × ZMod q ↦ (p.1, -p.2)) ⟨j, hj⟩ ⟨k, hk⟩
        (homTensorEnumA (weylPauliMat q) ((0 : ZMod q), (0 : ZMod q)) J M₁ M₂) =
      ((q : ℂ) ^ 4) •
        (homTensorEnumA (weylPauliMat q) ((0 : ZMod q), (0 : ZMod q))
          (J.subtype fun s : σ ↦ s ≠ j ∧ s ≠ k) (wedgeOp j k M₁) (wedgeOp j k M₂)).reindex
          (traceLegsArrowEquiv (ZMod q × ZMod q) J hj hk)
          (traceLegsArrowEquiv (ZMod q × ZMod q) J hj hk) := by
  simpa [ZMod.card] using enumTracePure_homTensorEnumA (isUnitaryBasis_weylPauliMat q)
    (fun p : ZMod q × ZMod q ↦ (p.1, -p.2)) (weylPauliMat_map_star q) J hj hk hjk M₁ M₂

/-- Theorem 7.2 for `homTensorEnumB` instantiated on `weylPauliMat q` (`(a, b) ↦ (a, -b)`). -/
theorem enumTracePure_homTensorEnumB_weylPauliMat {σ : Type*} [Fintype σ] [DecidableEq σ]
    (q : ℕ) [NeZero q] (J : Finset σ) {j k : σ} (hj : j ∈ J) (hk : k ∈ J) (hjk : j ≠ k)
    (M₁ M₂ : Matrix (σ → ZMod q) (σ → ZMod q) ℂ) :
    enumTracePure (fun p : ZMod q × ZMod q ↦ (p.1, -p.2)) ⟨j, hj⟩ ⟨k, hk⟩
        (homTensorEnumB (weylPauliMat q) ((0 : ZMod q), (0 : ZMod q)) J M₁ M₂) =
      ((q : ℂ) ^ 4) •
        (homTensorEnumB (weylPauliMat q) ((0 : ZMod q), (0 : ZMod q))
          (J.subtype fun s : σ ↦ s ≠ j ∧ s ≠ k) (wedgeOp j k M₁) (wedgeOp j k M₂)).reindex
          (traceLegsArrowEquiv (ZMod q × ZMod q) J hj hk)
          (traceLegsArrowEquiv (ZMod q × ZMod q) J hj hk) := by
  simpa [ZMod.card] using enumTracePure_homTensorEnumB (isErrorBasis_weylPauliMat q)
    (fun p : ZMod q × ZMod q ↦ (p.1, -p.2)) (weylPauliMat_map_star q) J hj hk hjk M₁ M₂

/-- Theorem 7.2 for `homTensorEnumA` instantiated on `pauliFinTwoOp` (`barIdx = id`). -/
theorem enumTracePure_homTensorEnumA_pauliFinTwoOp {σ : Type*} [Fintype σ] [DecidableEq σ]
    (J : Finset σ) {j k : σ} (hj : j ∈ J) (hk : k ∈ J) (hjk : j ≠ k)
    (M₁ M₂ : Matrix (σ → Fin 2) (σ → Fin 2) ℂ) :
    enumTracePure (id : Fin 2 × Fin 2 → Fin 2 × Fin 2) ⟨j, hj⟩ ⟨k, hk⟩
        (homTensorEnumA pauliFinTwoOp ((0 : Fin 2), (0 : Fin 2)) J M₁ M₂) =
      ((2 : ℂ) ^ 4) •
        (homTensorEnumA pauliFinTwoOp ((0 : Fin 2), (0 : Fin 2))
          (J.subtype fun s : σ ↦ s ≠ j ∧ s ≠ k) (wedgeOp j k M₁) (wedgeOp j k M₂)).reindex
          (traceLegsArrowEquiv (Fin 2 × Fin 2) J hj hk)
          (traceLegsArrowEquiv (Fin 2 × Fin 2) J hj hk) := by
  simpa using enumTracePure_homTensorEnumA isUnitaryBasis_pauliFinTwo id pauliFinTwoOp_map_star
    J hj hk hjk M₁ M₂

/-- Theorem 7.2 for `homTensorEnumB` instantiated on `pauliFinTwoOp` (`barIdx = id`). -/
theorem enumTracePure_homTensorEnumB_pauliFinTwoOp {σ : Type*} [Fintype σ] [DecidableEq σ]
    (J : Finset σ) {j k : σ} (hj : j ∈ J) (hk : k ∈ J) (hjk : j ≠ k)
    (M₁ M₂ : Matrix (σ → Fin 2) (σ → Fin 2) ℂ) :
    enumTracePure (id : Fin 2 × Fin 2 → Fin 2 × Fin 2) ⟨j, hj⟩ ⟨k, hk⟩
        (homTensorEnumB pauliFinTwoOp ((0 : Fin 2), (0 : Fin 2)) J M₁ M₂) =
      ((2 : ℂ) ^ 4) •
        (homTensorEnumB pauliFinTwoOp ((0 : Fin 2), (0 : Fin 2))
          (J.subtype fun s : σ ↦ s ≠ j ∧ s ≠ k) (wedgeOp j k M₁) (wedgeOp j k M₂)).reindex
          (traceLegsArrowEquiv (Fin 2 × Fin 2) J hj hk)
          (traceLegsArrowEquiv (Fin 2 × Fin 2) J hj hk) := by
  simpa using enumTracePure_homTensorEnumB isErrorBasis_pauliFinTwo id pauliFinTwoOp_map_star
    J hj hk hjk M₁ M₂

/-- Theorem 7.2 for `homTensorEnumA` instantiated on `qubitPauliMat` (`Y* = -Y`). -/
theorem enumTrace_homTensorEnumA_qubitPauliMat {σ : Type*} [Fintype σ] [DecidableEq σ]
    (J : Finset σ) {j k : σ} (hj : j ∈ J) (hk : k ∈ J) (hjk : j ≠ k)
    (M₁ M₂ : Matrix (σ → Fin 2) (σ → Fin 2) ℂ) :
    enumTrace (id : Fin 2 × Fin 2 → Fin 2 × Fin 2)
        (fun p : Fin 2 × Fin 2 ↦ if p = (1, 1) then (-1 : ℂ) else 1) ⟨j, hj⟩ ⟨k, hk⟩
        (homTensorEnumA qubitPauliMat ((0 : Fin 2), (0 : Fin 2)) J M₁ M₂) =
      ((2 : ℂ) ^ 4) •
        (homTensorEnumA qubitPauliMat ((0 : Fin 2), (0 : Fin 2))
          (J.subtype fun s : σ ↦ s ≠ j ∧ s ≠ k) (wedgeOp j k M₁) (wedgeOp j k M₂)).reindex
          (traceLegsArrowEquiv (Fin 2 × Fin 2) J hj hk)
          (traceLegsArrowEquiv (Fin 2 × Fin 2) J hj hk) := by
  simpa using enumTrace_homTensorEnumA isUnitaryBasis_qubitPauliMat id
    (fun p : Fin 2 × Fin 2 ↦ if p = (1, 1) then (-1 : ℂ) else 1)
    qubitPauliMat_map_star_smul J hj hk hjk M₁ M₂

/-- Theorem 7.2 for `homTensorEnumB` instantiated on `qubitPauliMat` (`Y* = -Y`). -/
theorem enumTrace_homTensorEnumB_qubitPauliMat {σ : Type*} [Fintype σ] [DecidableEq σ]
    (J : Finset σ) {j k : σ} (hj : j ∈ J) (hk : k ∈ J) (hjk : j ≠ k)
    (M₁ M₂ : Matrix (σ → Fin 2) (σ → Fin 2) ℂ) :
    enumTrace (id : Fin 2 × Fin 2 → Fin 2 × Fin 2)
        (fun p : Fin 2 × Fin 2 ↦ if p = (1, 1) then (-1 : ℂ) else 1) ⟨j, hj⟩ ⟨k, hk⟩
        (homTensorEnumB qubitPauliMat ((0 : Fin 2), (0 : Fin 2)) J M₁ M₂) =
      ((2 : ℂ) ^ 4) •
        (homTensorEnumB qubitPauliMat ((0 : Fin 2), (0 : Fin 2))
          (J.subtype fun s : σ ↦ s ≠ j ∧ s ≠ k) (wedgeOp j k M₁) (wedgeOp j k M₂)).reindex
          (traceLegsArrowEquiv (Fin 2 × Fin 2) J hj hk)
          (traceLegsArrowEquiv (Fin 2 × Fin 2) J hj hk) := by
  simpa using enumTrace_homTensorEnumB isErrorBasis_qubitPauliMat id
    (fun p : Fin 2 × Fin 2 ↦ if p = (1, 1) then (-1 : ℂ) else 1)
    qubitPauliMat_map_star_smul J hj hk hjk M₁ M₂

end Theorem72

end Papers.arxiv_2211_02756
