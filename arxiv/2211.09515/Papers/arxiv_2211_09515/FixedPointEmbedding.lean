module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allen G Hart, "Generalised
   Synchronisations, Embeddings, and Approximations for Continuous Time Reservoir Computers",
   arXiv:2211.09515, https://arxiv.org/abs/2211.09515. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.Topology.VectorBundle.Riemannian
public import Papers.arxiv_2211_09515.FixedPointEmbeddingSemigroup
public import Papers.arxiv_2211_09515.FixedPointEmbeddingWhitney
public import Papers.arxiv_2211_09515.LinearGS

import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Papers.arxiv_2211_09515.AppendixLinearAlgebra
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Embedding Fixed Points of Continuous-Time Reservoir Systems

Formalization of Section 4.2 (`Embedding the fixed points`, `elsarticle-template-num.tex:597-795`)
of Allen G. Hart, *"Generalised Synchronisations, Embeddings, and Approximations for Continuous
Time Reservoir Computers"*, `arXiv:2211.09515` (`CC BY 4.0`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), building on
`Papers/arxiv_2211_09515/FixedPointEmbeddingWhitney.lean` and
`Papers/arxiv_2211_09515/FixedPointEmbeddingSemigroup.lean`.

## Main declarations

- `linearGSCLM`, `norm_linearGSCLM_apply_le`, `norm_linearGSCLM_le`: bounded continuous linear
  operator `ω ↦ linearGS A C φ ω` on `BoundedC1Map`.
- `open_lemma`, `open_lemma_manifoldWeakWhitney`: openness of `ω` making `linearGS A C φ ω` an
  embedding on a compact set `X` (`Lemma 4.5`, `L641-690`).
- `dense_embeddingOn_fixedPoints`, `embedding_thm`, `embedding_thm_manifoldWeakWhitney`: generic
  embedding of finitely many fixed points via conjugation-symmetric complex eigenvectors, real
  dual covectors, and `SmoothBumpFunction` perturbations (`Theorem 4.6`,
  `L694-792`).
- `embedding_thm_nonempty_witness`: concrete non-vacuity witness on `M = ℝ`, `q = 1`, `N = 2`.

## Source correspondence (`elsarticle-template-num.tex`)

- `L617-631`: `IsImmersionAt`, `IsEmbeddingOn`, `exists_open_isEmbedding_of_isCompact`,
  `IsGenericProperty`, `IsGenericOn` (in `FixedPointEmbeddingWhitney.lean`).
- `L641-690` (`\label{open_lemma}`, Lemma 4.5): `linearGSCLM`, `norm_linearGSCLM_apply_le`,
  `norm_linearGSCLM_le`, `open_lemma`, `open_lemma_manifoldWeakWhitney`.
- `L694-792` (`\label{embedding_thm}`, Theorem 4.6): `dense_embeddingOn_fixedPoints`,
  `embedding_thm`, `embedding_thm_manifoldWeakWhitney`.

## Formalization Notes

- `embedding_thm` (`L694-712`) omits `1 ≤ dim M` (`1 ≤ Module.finrank ℝ E`): when `dim M = 0`,
  condition (2) is vacuous even for `C = 0`, in which case `linearGS = 0` cannot separate two
  distinct fixed points (see `Errata.lean`, `erratum_embedding_thm_q_zero_C_zero`).
  `embedding_thm` includes `1 ≤ Module.finrank ℝ E` so `C ≠ 0` and `A⁻¹ C ≠ 0`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped Bundle Manifold Matrix Matrix.Norms.L2Operator TauCeti.ManifoldWeakWhitney

namespace Papers.arxiv_2211_09515

/-! ### 1. Bounded Linear Operator `linearGSCLM` and Lemma 4.5 (`open_lemma`) -/

section OpenLemma

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [BoundarylessManifold I M]
  [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

private def linearGSToBoundedC1 {N : ℕ} [NeZero N]
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.PosDef) (C : EuclideanSpace ℝ (Fin N))
    (φ : Flow ℝ M) (hφ : ∀ t : ℝ, ContMDiff I I 1 (φ t))
    {c K : ℝ} (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hK : 0 < K)
    (hφ_bound : ∀ t ≥ 0, ∀ m : M,
      ‖mfderiv I I (φ (-t)) m‖ ≤ K * Real.exp (t * (c * hA.isHermitian.minEigenvalue)))
    (ω : BoundedC1Map I M ℝ) :
    BoundedC1Map I M (EuclideanSpace ℝ (Fin N)) :=
  let hω_bdd : ∀ m : M, |ω m| ≤ ω.normC0 := fun m ↦ by
    simpa only [Real.norm_eq_abs] using ω.norm_apply_le_normC0 m
  { toFun := linearGS A C φ ω
    contMDiff' := contMDiff_linearGS hA C φ hφ ω.contMDiff hc hK hφ_bound
      ⟨ω.normC0, hω_bdd⟩ ⟨ω.normC1, ω.norm_mvfderiv_le_normC1⟩
    bdd_val' := ⟨ω.normC0 * ‖C‖ / hA.isHermitian.minEigenvalue, by
      rintro _ ⟨m, rfl⟩
      exact norm_linearGS_le hA C φ ω.continuous hω_bdd m⟩
    bdd_deriv' := ⟨ω.normC1 * K * ‖C‖ / ((1 - c) * hA.isHermitian.minEigenvalue), by
      rintro _ ⟨m, rfl⟩
      exact norm_mvfderiv_linearGS_le hA C φ hφ ω.contMDiff hc hK hφ_bound
        ⟨ω.normC0, hω_bdd⟩ ω.norm_mvfderiv_le_normC1 m⟩ }

private def linearGSLM {N : ℕ} [NeZero N]
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.PosDef) (C : EuclideanSpace ℝ (Fin N))
    (φ : Flow ℝ M) (hφ : ∀ t : ℝ, ContMDiff I I 1 (φ t))
    {c K : ℝ} (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hK : 0 < K)
    (hφ_bound : ∀ t ≥ 0, ∀ m : M,
      ‖mfderiv I I (φ (-t)) m‖ ≤ K * Real.exp (t * (c * hA.isHermitian.minEigenvalue))) :
    BoundedC1Map I M ℝ →ₗ[ℝ] BoundedC1Map I M (EuclideanSpace ℝ (Fin N)) where
  toFun := linearGSToBoundedC1 hA C φ hφ hc hK hφ_bound
  map_add' ω₁ ω₂ := by
    ext1 m
    change linearGS A C φ (ω₁ + ω₂) m = linearGS A C φ ω₁ m + linearGS A C φ ω₂ m
    have hint1 : IntegrableOn (fun τ : ℝ ↦
        (ω₁ (φ (-τ) m)) • (NormedSpace.exp ((-τ) • A)).toEuclideanLin C) (Set.Ici 0) :=
      integrableOn_linearGS hA C φ ω₁.continuous
        ⟨ω₁.normC0, fun x ↦ by simpa only [Real.norm_eq_abs] using ω₁.norm_apply_le_normC0 x⟩ m
    have hint2 : IntegrableOn (fun τ : ℝ ↦
        (ω₂ (φ (-τ) m)) • (NormedSpace.exp ((-τ) • A)).toEuclideanLin C) (Set.Ici 0) :=
      integrableOn_linearGS hA C φ ω₂.continuous
        ⟨ω₂.normC0, fun x ↦ by simpa only [Real.norm_eq_abs] using ω₂.norm_apply_le_normC0 x⟩ m
    rw [linearGS_def, linearGS_def, linearGS_def, ← integral_add hint1 hint2]
    refine setIntegral_congr_fun measurableSet_Ici fun τ _ ↦ ?_
    simp only [Pi.add_apply, add_smul]
  map_smul' a ω := by
    ext1 m
    change linearGS A C φ (a • ω) m = a • linearGS A C φ ω m
    rw [linearGS_def, linearGS_def, ← integral_smul]
    refine setIntegral_congr_fun measurableSet_Ici fun τ _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul]

private lemma normC0_linearGSLM_le {N : ℕ} [NeZero N]
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.PosDef) (C : EuclideanSpace ℝ (Fin N))
    (φ : Flow ℝ M) (hφ : ∀ t : ℝ, ContMDiff I I 1 (φ t))
    {c K : ℝ} (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hK : 0 < K)
    (hφ_bound : ∀ t ≥ 0, ∀ m : M,
      ‖mfderiv I I (φ (-t)) m‖ ≤ K * Real.exp (t * (c * hA.isHermitian.minEigenvalue)))
    (ω : BoundedC1Map I M ℝ) :
    (linearGSLM hA C φ hφ hc hK hφ_bound ω).normC0 ≤
      (‖C‖ / hA.isHermitian.minEigenvalue) * ω.normC0 := by
  have hσ := hA.minEigenvalue_pos
  rcases isEmpty_or_nonempty M with hM | hM
  · have : IsEmpty M := hM
    rw [BoundedC1Map.normC0_eq_zero_of_isEmpty (linearGSLM hA C φ hφ hc hK hφ_bound ω),
      BoundedC1Map.normC0_eq_zero_of_isEmpty ω, mul_zero]
  · have : Nonempty M := hM
    rw [BoundedC1Map.normC0_def]
    refine ciSup_le fun m ↦ ?_
    change ‖linearGS A C φ ω m‖ ≤ _
    have hle := norm_linearGS_le hA C φ ω.continuous
      (fun x ↦ by simpa only [Real.norm_eq_abs] using ω.norm_apply_le_normC0 x) m
    linarith [show ω.normC0 * ‖C‖ / hA.isHermitian.minEigenvalue =
      (‖C‖ / hA.isHermitian.minEigenvalue) * ω.normC0 by ring]

private lemma normC1_linearGSLM_le {N : ℕ} [NeZero N]
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.PosDef) (C : EuclideanSpace ℝ (Fin N))
    (φ : Flow ℝ M) (hφ : ∀ t : ℝ, ContMDiff I I 1 (φ t))
    {c K : ℝ} (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hK : 0 < K)
    (hφ_bound : ∀ t ≥ 0, ∀ m : M,
      ‖mfderiv I I (φ (-t)) m‖ ≤ K * Real.exp (t * (c * hA.isHermitian.minEigenvalue)))
    (ω : BoundedC1Map I M ℝ) :
    (linearGSLM hA C φ hφ hc hK hφ_bound ω).normC1 ≤
      (K * ‖C‖ / ((1 - c) * hA.isHermitian.minEigenvalue)) * ω.normC1 := by
  have hσ := hA.minEigenvalue_pos
  have hc1 : 0 < 1 - c := sub_pos.mpr hc.2
  rcases isEmpty_or_nonempty M with hM | hM
  · have : IsEmpty M := hM
    rw [BoundedC1Map.normC1_eq_zero_of_isEmpty (linearGSLM hA C φ hφ hc hK hφ_bound ω),
      BoundedC1Map.normC1_eq_zero_of_isEmpty ω, mul_zero]
  · have : Nonempty M := hM
    rw [BoundedC1Map.normC1_def]
    refine ciSup_le fun m ↦ ?_
    change ‖mvfderiv I (linearGS A C φ ω) m‖ ≤ _
    have hle := norm_mvfderiv_linearGS_le hA C φ hφ ω.contMDiff hc hK hφ_bound
      ⟨ω.normC0, fun x ↦ by simpa only [Real.norm_eq_abs] using ω.norm_apply_le_normC0 x⟩
      ω.norm_mvfderiv_le_normC1 m
    linarith [show ω.normC1 * K * ‖C‖ / ((1 - c) * hA.isHermitian.minEigenvalue) =
      (K * ‖C‖ / ((1 - c) * hA.isHermitian.minEigenvalue)) * ω.normC1 by ring]

/-- The bounded continuous linear operator `ω ↦ linearGS A C φ ω` on `BoundedC1Map`
(`L654-688`). -/
def linearGSCLM {N : ℕ} [NeZero N]
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.PosDef) (C : EuclideanSpace ℝ (Fin N))
    (φ : Flow ℝ M) (hφ : ∀ t : ℝ, ContMDiff I I 1 (φ t))
    {c K : ℝ} (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hK : 0 < K)
    (hφ_bound : ∀ t ≥ 0, ∀ m : M,
      ‖mfderiv I I (φ (-t)) m‖ ≤ K * Real.exp (t * (c * hA.isHermitian.minEigenvalue))) :
    BoundedC1Map I M ℝ →L[ℝ] BoundedC1Map I M (EuclideanSpace ℝ (Fin N)) :=
  (linearGSLM hA C φ hφ hc hK hφ_bound).mkContinuous
    (‖C‖ / hA.isHermitian.minEigenvalue +
      K * ‖C‖ / ((1 - c) * hA.isHermitian.minEigenvalue))
    fun ω ↦ by
      have hσ := hA.minEigenvalue_pos
      have hc1 : 0 < 1 - c := sub_pos.mpr hc.2
      have ha : 0 ≤ ‖C‖ / hA.isHermitian.minEigenvalue := div_nonneg (norm_nonneg C) hσ.le
      have hb : 0 ≤ K * ‖C‖ / ((1 - c) * hA.isHermitian.minEigenvalue) :=
        div_nonneg (mul_nonneg hK.le (norm_nonneg C)) (mul_pos hc1 hσ).le
      rw [BoundedC1Map.norm_def]
      calc (linearGSLM hA C φ hφ hc hK hφ_bound ω).normC0 +
            (linearGSLM hA C φ hφ hc hK hφ_bound ω).normC1
        _ ≤ (‖C‖ / hA.isHermitian.minEigenvalue) * ω.normC0 +
              (K * ‖C‖ / ((1 - c) * hA.isHermitian.minEigenvalue)) * ω.normC1 :=
            add_le_add (normC0_linearGSLM_le hA C φ hφ hc hK hφ_bound ω)
              (normC1_linearGSLM_le hA C φ hφ hc hK hφ_bound ω)
        _ ≤ (‖C‖ / hA.isHermitian.minEigenvalue) * ‖ω‖ +
              (K * ‖C‖ / ((1 - c) * hA.isHermitian.minEigenvalue)) * ‖ω‖ :=
            add_le_add (mul_le_mul_of_nonneg_left ω.normC0_le_norm ha)
              (mul_le_mul_of_nonneg_left ω.normC1_le_norm hb)
        _ = (‖C‖ / hA.isHermitian.minEigenvalue +
              K * ‖C‖ / ((1 - c) * hA.isHermitian.minEigenvalue)) * ‖ω‖ := by ring

/-- Pointwise evaluation of `linearGSCLM` (`L655`). -/
@[simp] theorem linearGSCLM_apply {N : ℕ} [NeZero N]
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.PosDef) (C : EuclideanSpace ℝ (Fin N))
    (φ : Flow ℝ M) (hφ : ∀ t : ℝ, ContMDiff I I 1 (φ t))
    {c K : ℝ} (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hK : 0 < K)
    (hφ_bound : ∀ t ≥ 0, ∀ m : M,
      ‖mfderiv I I (φ (-t)) m‖ ≤ K * Real.exp (t * (c * hA.isHermitian.minEigenvalue)))
    (ω : BoundedC1Map I M ℝ) (m : M) :
    linearGSCLM hA C φ hφ hc hK hφ_bound ω m = linearGS A C φ ω m := by rfl

/-- Function-coercion equality for `linearGSCLM`. -/
theorem coe_linearGSCLM {N : ℕ} [NeZero N]
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.PosDef) (C : EuclideanSpace ℝ (Fin N))
    (φ : Flow ℝ M) (hφ : ∀ t : ℝ, ContMDiff I I 1 (φ t))
    {c K : ℝ} (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hK : 0 < K)
    (hφ_bound : ∀ t ≥ 0, ∀ m : M,
      ‖mfderiv I I (φ (-t)) m‖ ≤ K * Real.exp (t * (c * hA.isHermitian.minEigenvalue)))
    (ω : BoundedC1Map I M ℝ) :
    ((linearGSCLM hA C φ hφ hc hK hφ_bound ω :
      BoundedC1Map I M (EuclideanSpace ℝ (Fin N))) : M → EuclideanSpace ℝ (Fin N)) =
      linearGS A C φ ω := by rfl

/-- Explicit `C^1_b` norm estimate separating `C⁰` and `C¹` seminorms (`L686-687`). -/
theorem norm_linearGSCLM_apply_le {N : ℕ} [NeZero N]
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.PosDef) (C : EuclideanSpace ℝ (Fin N))
    (φ : Flow ℝ M) (hφ : ∀ t : ℝ, ContMDiff I I 1 (φ t))
    {c K : ℝ} (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hK : 0 < K)
    (hφ_bound : ∀ t ≥ 0, ∀ m : M,
      ‖mfderiv I I (φ (-t)) m‖ ≤ K * Real.exp (t * (c * hA.isHermitian.minEigenvalue)))
    (ω : BoundedC1Map I M ℝ) :
    ‖linearGSCLM hA C φ hφ hc hK hφ_bound ω‖ ≤
      (‖C‖ / hA.isHermitian.minEigenvalue) * ω.normC0 +
        (K * ‖C‖ / ((1 - c) * hA.isHermitian.minEigenvalue)) * ω.normC1 := by
  rw [BoundedC1Map.norm_def]
  exact add_le_add (normC0_linearGSLM_le hA C φ hφ hc hK hφ_bound ω)
    (normC1_linearGSLM_le hA C φ hφ hc hK hφ_bound ω)

/-- Operator-norm bound for `linearGSCLM` (`L658-688`). -/
theorem norm_linearGSCLM_le {N : ℕ} [NeZero N]
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.PosDef) (C : EuclideanSpace ℝ (Fin N))
    (φ : Flow ℝ M) (hφ : ∀ t : ℝ, ContMDiff I I 1 (φ t))
    {c K : ℝ} (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hK : 0 < K)
    (hφ_bound : ∀ t ≥ 0, ∀ m : M,
      ‖mfderiv I I (φ (-t)) m‖ ≤ K * Real.exp (t * (c * hA.isHermitian.minEigenvalue))) :
    ‖linearGSCLM hA C φ hφ hc hK hφ_bound‖ ≤
      ‖C‖ / hA.isHermitian.minEigenvalue +
        K * ‖C‖ / ((1 - c) * hA.isHermitian.minEigenvalue) := by
  have hσ := hA.minEigenvalue_pos
  have hc1 : 0 < 1 - c := sub_pos.mpr hc.2
  exact LinearMap.mkContinuous_norm_le _
    (add_nonneg (div_nonneg (norm_nonneg C) hσ.le)
      (div_nonneg (mul_nonneg hK.le (norm_nonneg C)) (mul_pos hc1 hσ).le)) _

/-- **Lemma 4.5 (`\label{open_lemma}`, `L641-690`)**: for any compact subset `X ⊆ M`, the set of
bounded `C¹` observables `ω ∈ BoundedC1Map I M ℝ` for which `linearGS A C φ ω` is an embedding on
`X` is open in `BoundedC1Map I M ℝ`. -/
theorem open_lemma {N : ℕ} [NeZero N]
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.PosDef) (C : EuclideanSpace ℝ (Fin N))
    (φ : Flow ℝ M) (hφ : ∀ t : ℝ, ContMDiff I I 1 (φ t))
    {c K : ℝ} (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hK : 0 < K)
    (hφ_bound : ∀ t ≥ 0, ∀ m : M,
      ‖mfderiv I I (φ (-t)) m‖ ≤ K * Real.exp (t * (c * hA.isHermitian.minEigenvalue)))
    {X : Set M} (hX : IsCompact X) :
    IsOpen {ω : BoundedC1Map I M ℝ | IsEmbeddingOn I (linearGS A C φ ω) X} := by
  simpa only [Set.preimage_ofPred_eq, coe_linearGSCLM] using
    (isOpen_embeddingOn_compact (I := I) (F := EuclideanSpace ℝ (Fin N)) hX).preimage
      (linearGSCLM hA C φ hφ hc hK hφ_bound).continuous

/-- **Lemma 4.5 (weak Whitney `C¹` topology on compact manifolds)**: when `M` is compact, the
set of `ω ∈ C^1⟮I, M; 𝓘(ℝ), ℝ⟯` making `linearGS A C φ ω` an embedding on compact `X` is open
in `TauCeti.ManifoldWeakWhitney` (which agrees with `ManifoldStrongWhitney` on compact `M`). -/
theorem open_lemma_manifoldWeakWhitney [CompactSpace M] {N : ℕ} [NeZero N]
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.PosDef) (C : EuclideanSpace ℝ (Fin N))
    (φ : Flow ℝ M) (hφ : ∀ t : ℝ, ContMDiff I I 1 (φ t))
    {c K : ℝ} (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hK : 0 < K)
    (hφ_bound : ∀ t ≥ 0, ∀ m : M,
      ‖mfderiv I I (φ (-t)) m‖ ≤ K * Real.exp (t * (c * hA.isHermitian.minEigenvalue)))
    {X : Set M} (hX : IsCompact X) :
    IsOpen {ω : C^1⟮I, M; 𝓘(ℝ), ℝ⟯ | IsEmbeddingOn I (linearGS A C φ ω) X} := by
  let e := BoundedC1Map.homeomorph_toContMDiffMap_of_compactSpace (I := I) (M := M) (F := ℝ)
  have hpre : {ω : C^1⟮I, M; 𝓘(ℝ), ℝ⟯ | IsEmbeddingOn I (linearGS A C φ ω) X} =
      e.symm ⁻¹' {ω : BoundedC1Map I M ℝ | IsEmbeddingOn I (linearGS A C φ ω) X} := by
    ext ω
    simp [e]
  rw [hpre]
  exact (open_lemma hA C φ hφ hc hK hφ_bound hX).preimage e.symm.continuous

end OpenLemma

private lemma coe_sum_boundedC1Map
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s : Finset M) (g : M → BoundedC1Map I M F) (m : M) :
    ((∑ x ∈ s, g x : BoundedC1Map I M F) : M → F) m = ∑ x ∈ s, g x m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
      simp [Finset.sum_insert ha, BoundedC1Map.coe_add, ih]

/-! ### 2. Density and Generic Embedding on Fixed Points (Theorem 4.6) -/

section EmbeddingTheorem

open TensorProduct

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [BoundarylessManifold I M]
  [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

private lemma exists_close_immersionOn_finset {N : ℕ} [NeZero N]
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.PosDef) (C : EuclideanSpace ℝ (Fin N))
    (φ : Flow ℝ M) (hφ : ∀ t : ℝ, ContMDiff I I 1 (φ t))
    {c K : ℝ} (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hK : 0 < K)
    (hφ_bound : ∀ t ≥ 0, ∀ m : M,
      ‖mfderiv I I (φ (-t)) m‖ ≤ K * Real.exp (t * (c * hA.isHermitian.minEigenvalue)))
    {J : ∀ m ∈ fixedPoints φ, TangentSpace I m →L[ℝ] TangentSpace I m}
    (hJ : ∀ m (hm : m ∈ fixedPoints φ), HasDerivAt (fixedPointDeriv I φ hm) (J m hm) 0)
    (hSpec : ∀ m (hm : m ∈ fixedPoints φ),
      ∃ lam : Fin (Module.finrank ℝ E) → ℂ, Function.Injective lam ∧
        (∀ j, Module.End.HasEigenvalue ((J m hm).toLinearMap.baseChange ℂ) (lam j)) ∧
        LinearIndependent ℂ (fun j : Fin (Module.finrank ℝ E) ↦
          (A.map Complex.ofReal + lam j • 1)⁻¹ *ᵥ (fun k ↦ (C.ofLp k : ℂ))))
    (s : Finset M) (hs : (s : Set M) ⊆ fixedPoints φ)
    (ω : BoundedC1Map I M ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ω₁ : BoundedC1Map I M ℝ, ‖ω₁ - ω‖ < ε ∧
      ∀ m ∈ s, IsImmersionAt I (linearGS A C φ ω₁) m := by
  classical
  induction s using Finset.induction_on generalizing ω ε with
  | empty => exact ⟨ω, by simpa using hε, fun _ hm ↦ absurd hm (Finset.notMem_empty _)⟩
  | @insert m₀ t hm₀ ih =>
      have ht_sub : (t : Set M) ⊆ fixedPoints φ :=
        (Finset.coe_subset.mpr (Finset.subset_insert m₀ t)).trans hs
      obtain ⟨ω', hω'_dist, hω'_imm⟩ := ih ht_sub ω (half_pos hε)
      have hm₀_fix : m₀ ∈ fixedPoints φ := hs (Finset.mem_coe.mpr (Finset.mem_insert_self m₀ t))
      obtain ⟨lam, hlam_inj, hlam_eig, hC_li⟩ := hSpec m₀ hm₀_fix
      obtain ⟨bV, ℓ, hb_eig, hℓ_eq⟩ :=
        exists_conjSymmetric_eigenbasis_and_real_dual (J m₀ hm₀_fix).toLinearMap hlam_inj hlam_eig
      obtain ⟨ψ, -, hψ_deriv, hψ_van⟩ := exists_boundedC1Map_deriv_at_fixedPoint (I := I)
        (Finset.finite_toSet (insert m₀ t)) (Finset.mem_coe.mpr (Finset.mem_insert_self m₀ t)) ℓ
      let u : Fin (Module.finrank ℝ E) → (Fin N → ℂ) := fun j ↦
        complexifyToFin (mvfderiv I (linearGS A C φ ω') m₀).toLinearMap (bV j)
      let w : Fin (Module.finrank ℝ E) → (Fin N → ℂ) := fun j ↦
        (A.map Complex.ofReal + lam j • 1)⁻¹ *ᵥ (fun k ↦ (C.ofLp k : ℂ))
      have hev_li := eventually_linearIndependent_add_smul u w hC_li
      have hev_small : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), δ * ‖ψ‖ < ε / 2 := by
        have hcont : ContinuousAt (fun δ : ℝ ↦ δ * ‖ψ‖) 0 :=
          continuousAt_id.mul continuousAt_const
        exact nhdsWithin_le_nhds
          (hcont.eventually_lt continuousAt_const (by simpa using half_pos hε))
      obtain ⟨δ, ⟨hδ_li, hδ_small⟩, hδ_pos⟩ :=
        ((hev_li.and hev_small).and eventually_mem_nhdsWithin).exists
      let ω₁ : BoundedC1Map I M ℝ := ω' + δ • ψ
      refine ⟨ω₁, ?_, fun m hm ↦ ?_⟩
      · calc ‖ω₁ - ω‖
          _ = ‖(ω' - ω) + δ • ψ‖ := by congr 1; simp only [ω₁]; abel
          _ ≤ ‖ω' - ω‖ + ‖δ • ψ‖ := norm_add_le _ _
          _ = ‖ω' - ω‖ + δ * ‖ψ‖ := by rw [norm_smul, Real.norm_of_nonneg hδ_pos.le]
          _ < ε / 2 + ε / 2 := add_lt_add hω'_dist hδ_small
          _ = ε := add_halves ε
      · have hlin_eq : linearGS A C φ ω₁ =
            linearGS A C φ ω' + δ • linearGS A C φ ψ := by
          ext1 p
          have h2 := map_add (linearGSCLM hA C φ hφ hc hK hφ_bound) ω' (δ • ψ)
          have h3 := congrArg (fun f : BoundedC1Map I M (EuclideanSpace ℝ (Fin N)) ↦ f p) h2
          simpa only [ω₁, map_smul, BoundedC1Map.coe_add, BoundedC1Map.coe_smul, Pi.add_apply,
            Pi.smul_apply, linearGSCLM_apply] using h3
        have hgs_c1 : ∀ f : BoundedC1Map I M ℝ,
            ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) 1 (linearGS A C φ f) := fun f ↦
          contMDiff_linearGS hA C φ hφ f.contMDiff hc hK hφ_bound
            ⟨f.normC0, fun p ↦ by simpa only [Real.norm_eq_abs] using f.norm_apply_le_normC0 p⟩
            ⟨f.normC1, f.norm_mvfderiv_le_normC1⟩
        have hdiff₁ : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin N))
            (linearGS A C φ ω₁) m := (hgs_c1 ω₁ m).mdifferentiableAt one_ne_zero
        rcases Finset.mem_insert.mp hm with rfl | hm_t
        · have hmvf : (mvfderiv I (linearGS A C φ ω₁) m).toLinearMap =
              (mvfderiv I (linearGS A C φ ω') m).toLinearMap +
                δ • (mvfderiv I (linearGS A C φ ψ) m).toLinearMap := by
            ext1 v
            rw [hlin_eq, mvfderiv_add ((hgs_c1 ω' m).mdifferentiableAt one_ne_zero)
                (((hgs_c1 ψ m).mdifferentiableAt one_ne_zero).const_smul δ),
              show (δ • linearGS A C φ ⇑ψ) = fun y ↦ δ • linearGS A C φ ⇑ψ y from rfl,
              TauCeti.mvfderiv_const_smul ((hgs_c1 ψ m).mdifferentiableAt one_ne_zero) δ]
            rfl
          have hcomp : (fun j ↦ complexifyToFin (mvfderiv I (linearGS A C φ ω₁) m).toLinearMap
              (bV j)) = fun j ↦ u j + (δ : ℂ) • w j := by
            ext1 j
            rw [hmvf, complexifyToFin_add_smul]
            have hbump := complexifyToFin_mvfderiv_linearGS_bump hA C φ hφ hc hK hφ_bound
              hm₀_fix (hJ m hm₀_fix) hψ_deriv (hb_eig j).2 (hb_eig j).apply_eq_smul (hℓ_eq j)
            rw [hbump]
          refine (isImmersionAt_iff_mvfderiv I (linearGS A C φ ω₁) m).mpr ⟨hdiff₁, ?_⟩
          exact injective_of_linearIndependent_complexifyToFin bV (hcomp ▸ hδ_li)
        · have hm_ne : m ≠ m₀ := fun heq ↦ hm₀ (heq ▸ hm_t)
          have hvan := hψ_van m (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hm_t)) hm_ne
          have hψ_bdd : ∃ B₀ : ℝ, ∀ p : M, |ψ p| ≤ B₀ :=
            ⟨ψ.normC0, fun p ↦ by simpa only [Real.norm_eq_abs] using ψ.norm_apply_le_normC0 p⟩
          have hψ'_bdd : ∃ B₁ : ℝ, ∀ p : M, ‖mvfderiv I (ψ : M → ℝ) p‖ ≤ B₁ :=
            ⟨ψ.normC1, ψ.norm_mvfderiv_le_normC1⟩
          have hmvf_ψ : mvfderiv I (linearGS A C φ ψ) m = 0 := by
            rw [mvfderiv_linearGS_eq hA C φ hφ ψ.contMDiff hc hK hφ_bound hψ_bdd hψ'_bdd m]
            have hz : (fun τ : ℝ ↦
                ((mvfderiv I (ψ : M → ℝ) (φ (-τ) m)).comp (mfderiv I I (φ (-τ)) m)).smulRight
                  ((NormedSpace.exp ((-τ) • A)).toEuclideanLin C)) = 0 := by
              ext1 τ
              ext1 v
              have hz_m : mvfderiv I (ψ : M → ℝ) m = 0 := by
                rw [hvan.mvfderiv_eq]
                change mvfderiv I (fun _ : M ↦ (0 : ℝ)) m = 0
                ext1 w; rw [mvfderiv_apply_eq_mfderiv_apply, mfderiv_const]; rfl
              change (mvfderiv I (ψ : M → ℝ) (φ (-τ) m) (mfderiv I I (φ (-τ)) m v)) •
                (NormedSpace.exp ((-τ) • A)).toEuclideanLin C = 0
              rw [mvfderiv_comp_mfderiv_fixedPoint I (ψ : M → ℝ) φ (ht_sub hm_t), hz_m,
                zero_apply, zero_smul]
            rw [hz]
            simp
          have hmvf_eq : mvfderiv I (linearGS A C φ ω₁) m = mvfderiv I (linearGS A C φ ω') m := by
            rw [hlin_eq, mvfderiv_add ((hgs_c1 ω' m).mdifferentiableAt one_ne_zero)
                (((hgs_c1 ψ m).mdifferentiableAt one_ne_zero).const_smul δ),
              show (δ • linearGS A C φ ⇑ψ) = fun y ↦ δ • linearGS A C φ ⇑ψ y from rfl,
              TauCeti.mvfderiv_const_smul ((hgs_c1 ψ m).mdifferentiableAt one_ne_zero) δ,
              hmvf_ψ, smul_zero, add_zero]
          refine (isImmersionAt_iff_mvfderiv I (linearGS A C φ ω₁) m).mpr ⟨hdiff₁, ?_⟩
          rw [hmvf_eq]
          exact ((isImmersionAt_iff_mvfderiv I (linearGS A C φ ω') m).mp (hω'_imm m hm_t)).2

private lemma exists_distinct_small_shifts {M : Type*} (f : M → ℝ)
    (s : Finset M) {r : ℝ} (hr : 0 < r) :
    ∃ η : M → ℝ, (∀ m ∈ s, 0 < η m ∧ η m < r) ∧ Set.InjOn (fun m ↦ f m + η m) s := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun _ h ↦ absurd h (Finset.notMem_empty _), by simp⟩
  | @insert a t ha ih =>
      obtain ⟨η', hη'_bd, hη'_inj⟩ := ih
      let bad : Finset ℝ := t.image (fun m ↦ f m + η' m - f a)
      obtain ⟨c, hc_ioo, hc_not⟩ := ((Set.Ioo_infinite hr).sdiff bad.finite_toSet).nonempty
      refine ⟨Function.update η' a c, fun m hm ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
      · rcases Finset.mem_insert.mp hm with rfl | hm_t
        · simpa using hc_ioo
        · rw [Function.update_of_ne (ne_of_mem_of_not_mem hm_t ha)]
          exact hη'_bd m hm_t
      · dsimp only at hxy
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hx_t <;>
          rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy) with rfl | hy_t
        · rfl
        · rw [Function.update_self,
            Function.update_of_ne (ne_of_mem_of_not_mem hy_t ha)] at hxy
          exact False.elim (hc_not (Finset.mem_coe.mpr (Finset.mem_image.mpr
            ⟨y, hy_t, by linarith⟩)))
        · rw [Function.update_self,
            Function.update_of_ne (ne_of_mem_of_not_mem hx_t ha)] at hxy
          exact False.elim (hc_not (Finset.mem_coe.mpr (Finset.mem_image.mpr
            ⟨x, hx_t, by linarith⟩)))
        · rw [Function.update_of_ne (ne_of_mem_of_not_mem hx_t ha),
            Function.update_of_ne (ne_of_mem_of_not_mem hy_t ha)] at hxy
          exact hη'_inj hx_t hy_t hxy

/-- **Theorem 4.6 (density on fixed points, `L714-792`)**: under the hypotheses of Theorem 4.6
(with repaired dimension hypothesis `1 ≤ Module.finrank ℝ E`), the set of `ω : BoundedC1Map I M ℝ`
such that `linearGS A C φ ω` is an embedding on `fixedPoints φ` is dense in
`BoundedC1Map I M ℝ`. -/
theorem dense_embeddingOn_fixedPoints {N : ℕ} [NeZero N]
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.PosDef) (C : EuclideanSpace ℝ (Fin N))
    (φ : Flow ℝ M) (hφ : ∀ t : ℝ, ContMDiff I I 1 (φ t))
    {c K : ℝ} (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hK : 0 < K)
    (hφ_bound : ∀ t ≥ 0, ∀ m : M,
      ‖mfderiv I I (φ (-t)) m‖ ≤ K * Real.exp (t * (c * hA.isHermitian.minEigenvalue)))
    (hq_pos : 1 ≤ Module.finrank ℝ E)
    (hFix_fin : (fixedPoints φ).Finite)
    {J : ∀ m ∈ fixedPoints φ, TangentSpace I m →L[ℝ] TangentSpace I m}
    (hJ : ∀ m (hm : m ∈ fixedPoints φ), HasDerivAt (fixedPointDeriv I φ hm) (J m hm) 0)
    (hSpec : ∀ m (hm : m ∈ fixedPoints φ),
      ∃ lam : Fin (Module.finrank ℝ E) → ℂ, Function.Injective lam ∧
        (∀ j, Module.End.HasEigenvalue ((J m hm).toLinearMap.baseChange ℂ) (lam j)) ∧
        LinearIndependent ℂ (fun j : Fin (Module.finrank ℝ E) ↦
          (A.map Complex.ofReal + lam j • 1)⁻¹ *ᵥ (fun k ↦ (C.ofLp k : ℂ)))) :
    Dense {ω : BoundedC1Map I M ℝ | IsEmbeddingOn I (linearGS A C φ ω) (fixedPoints φ)} := by
  classical
  rw [Metric.dense_iff]
  intro ω ε hε
  by_cases hne : (fixedPoints φ).Nonempty
  · let s : Finset M := hFix_fin.toFinset
    have hs_eq : (s : Set M) = fixedPoints φ := hFix_fin.coe_toFinset
    obtain ⟨ω₁, hω₁_dist, hω₁_imm⟩ := exists_close_immersionOn_finset hA C φ hφ hc hK
      hφ_bound hJ hSpec s (hs_eq.le) ω (half_pos hε)
    have hopen := isOpen_immersionOn_finite (I := I) (F := EuclideanSpace ℝ (Fin N)) hFix_fin
    let Φ := linearGSCLM hA C φ hφ hc hK hφ_bound
    have hpre_open : IsOpen {f : BoundedC1Map I M ℝ |
        ∀ m ∈ fixedPoints φ, IsImmersionAt I (linearGS A C φ f) m} := by
      simpa only [Set.preimage_ofPred_eq, Φ, coe_linearGSCLM] using hopen.preimage Φ.continuous
    have hω₁_mem : ω₁ ∈ {f : BoundedC1Map I M ℝ |
        ∀ m ∈ fixedPoints φ, IsImmersionAt I (linearGS A C φ f) m} := fun m hm ↦
      hω₁_imm m (hFix_fin.mem_toFinset.mpr hm)
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp hpre_open ω₁ hω₁_mem
    let δ₁ : ℝ := min δ (ε / 2)
    have hδ₁ : 0 < δ₁ := lt_min hδ_pos (half_pos hε)
    have hbump : ∀ m : M, ∃ ρ : SmoothBumpFunction I m,
        m ∈ s → tsupport ρ ⊆ (↑(s.erase m) : Set M)ᶜ := fun m ↦ by
      by_cases hm : m ∈ s
      · have hnhds : (↑(s.erase m) : Set M)ᶜ ∈ 𝓝 m :=
          (s.erase m).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)
        obtain ⟨ρ, -, hρ⟩ :=
          (SmoothBumpFunction.nhds_basis_tsupport (I := I) m).mem_iff.mp hnhds
        exact ⟨ρ, fun _ ↦ hρ⟩
      · exact ⟨Classical.arbitrary _, fun h ↦ absurd h hm⟩
    choose bump hbump_supp using hbump
    let β : M → BoundedC1Map I M ℝ := fun m ↦ BoundedC1Map.ofHasCompactSupport
      ((bump m).contMDiff.of_le (by simp)) (bump m).hasCompactSupport
    let Mnorm : ℝ := (∑ m ∈ s, ‖β m‖) + 1
    have hMnorm : 0 < Mnorm := by
      have : 0 ≤ ∑ m ∈ s, ‖β m‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      linarith
    obtain ⟨η, hη_bd, hη_inj⟩ := exists_distinct_small_shifts (fun m ↦ ω₁ m) s
      (div_pos hδ₁ hMnorm)
    let ω₂ : BoundedC1Map I M ℝ := ω₁ + ∑ m ∈ s, η m • β m
    have hω₂_sub : ‖ω₂ - ω₁‖ < δ₁ := by
      have hnorm : ‖ω₂ - ω₁‖ ≤ ∑ m ∈ s, η m * ‖β m‖ := by
        rw [show ω₂ - ω₁ = ∑ m ∈ s, η m • β m by simp [ω₂]]
        refine (norm_sum_le s (fun m ↦ η m • β m)).trans (Finset.sum_le_sum fun m hm ↦ ?_)
        rw [norm_smul, Real.norm_of_nonneg (hη_bd m hm).1.le]
      have hsum_lt : ∑ m ∈ s, η m * ‖β m‖ ≤ (δ₁ / Mnorm) * ∑ m ∈ s, ‖β m‖ := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun m hm ↦ ?_
        exact mul_le_mul_of_nonneg_right (hη_bd m hm).2.le (norm_nonneg _)
      calc ‖ω₂ - ω₁‖
        _ ≤ (δ₁ / Mnorm) * ∑ m ∈ s, ‖β m‖ := hnorm.trans hsum_lt
        _ < (δ₁ / Mnorm) * Mnorm :=
            mul_lt_mul_of_pos_left (by dsimp [Mnorm]; linarith) (div_pos hδ₁ hMnorm)
        _ = δ₁ := div_mul_cancel₀ δ₁ hMnorm.ne'
    have hω₂_dist : dist ω₂ ω < ε := by
      rw [dist_eq_norm]
      calc ‖ω₂ - ω‖
        _ ≤ ‖ω₂ - ω₁‖ + ‖ω₁ - ω‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ < ε / 2 + ε / 2 := add_lt_add (hω₂_sub.trans_le (min_le_right _ _)) hω₁_dist
        _ = ε := add_halves ε
    have hω₂_imm : ∀ m ∈ fixedPoints φ, IsImmersionAt I (linearGS A C φ ω₂) m :=
      hδ_ball (mem_ball_iff_norm.mpr (hω₂_sub.trans_le (min_le_left _ _)))
    have hAC_ne : A⁻¹.toEuclideanLin C ≠ 0 := by
      obtain ⟨m₀, hm₀⟩ := hne
      obtain ⟨lam, -, -, hC_li⟩ := hSpec m₀ hm₀
      let j₀ : Fin (Module.finrank ℝ E) := ⟨0, hq_pos⟩
      have hvec_ne := hC_li.ne_zero j₀
      have hCc_ne : (fun k : Fin N ↦ (C.ofLp k : ℂ)) ≠ 0 := fun h0 ↦ by
        apply hvec_ne
        simp [h0]
      have hC_ne : C ≠ 0 := fun h0 ↦ hCc_ne (by ext k; simp [h0])
      intro hinv0
      have hmul := congrArg A.toEuclideanLin hinv0
      have hcomp : A.toEuclideanLin (A⁻¹.toEuclideanLin C) = C := by
        have h := congrArg (fun L ↦ L C) (Matrix.toLpLin_mul_same (R := ℝ) 2 A A⁻¹)
        simpa only [LinearMap.comp_apply, Matrix.mul_nonsing_inv A hA.det_pos.ne'.isUnit,
          Matrix.toLpLin_one, LinearMap.id_apply] using h.symm
      rw [hcomp, map_zero] at hmul
      exact hC_ne hmul
    have hω₂_val : ∀ m ∈ s, ω₂ m = ω₁ m + η m := fun m hm ↦ by
      have hsum_val : (∑ m' ∈ s, (η m' • β m') m) = η m := by
        refine (Finset.sum_eq_single m ?_ (fun h ↦ absurd hm h)).trans ?_
        · intro m' hm' hne'
          simp only [BoundedC1Map.coe_smul, Pi.smul_apply, smul_eq_mul]
          have hm'_not : m ∉ tsupport (bump m') :=
            fun hmem ↦ (hbump_supp m' hm' hmem) (Finset.mem_coe.mpr (Finset.mem_erase.mpr
              ⟨hne'.symm, hm⟩))
          have hb0 : β m' m = 0 := image_eq_zero_of_notMem_tsupport hm'_not
          rw [hb0, mul_zero]
        · simp only [BoundedC1Map.coe_smul, Pi.smul_apply, smul_eq_mul]
          have hb1 : β m m = 1 := (bump m).eq_one
          rw [hb1, mul_one]
      have hcoe : ω₂ m = ω₁ m + ∑ m' ∈ s, (η m' • β m') m := by
        change (ω₁ + ∑ m' ∈ s, η m' • β m') m = _
        rw [BoundedC1Map.coe_add, Pi.add_apply, coe_sum_boundedC1Map]
      rw [hcoe, hsum_val]
    have hω₂_inj : Set.InjOn (linearGS A C φ ω₂) (fixedPoints φ) := fun x hx y hy hxy ↦ by
      rw [linearGS_fixedPoint_eq hA C φ ω₂ (mem_fixedPoints_iff.mp hx),
        linearGS_fixedPoint_eq hA C φ ω₂ (mem_fixedPoints_iff.mp hy)] at hxy
      have hval_eq := smul_left_injective ℝ hAC_ne hxy
      have hx_s : x ∈ s := hFix_fin.mem_toFinset.mpr hx
      have hy_s : y ∈ s := hFix_fin.mem_toFinset.mpr hy
      rw [hω₂_val x hx_s, hω₂_val y hy_s] at hval_eq
      exact hη_inj hx_s hy_s hval_eq
    exact ⟨ω₂, hω₂_dist, (isEmbeddingOn_def _ _ _).mpr ⟨hω₂_imm, hω₂_inj⟩⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    refine ⟨ω, by simpa using hε, (isEmbeddingOn_def _ _ _).mpr ⟨fun m hm ↦ ?_, fun x hx ↦ ?_⟩⟩
    · rw [hne] at hm; exact False.elim hm
    · rw [hne] at hx; exact False.elim hx

/-- **Theorem 4.6 (`\label{embedding_thm}`, `L694-792`)**: for a `C^∞` boundaryless manifold `M`
of dimension `1 ≤ q ≤ N`, flow `φ` with finitely many fixed points and contracting inverse
differential bound `‖T_m φ^{-t}‖ ≤ K e^{c λ_min(A) t}`, distinct eigenvalues `λ_j` of the
fixed-point Jacobian `J_m`, and linearly independent `(A + λ_j I)⁻¹ C`, it is a generic
(`IsOpen` and `Dense`) property in `BoundedC1Map I M ℝ` that `linearGS A C φ ω` is an embedding
on `fixedPoints φ`. -/
theorem embedding_thm {N : ℕ} [NeZero N]
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.PosDef) (C : EuclideanSpace ℝ (Fin N))
    (φ : Flow ℝ M) (hφ : ∀ t : ℝ, ContMDiff I I 1 (φ t))
    {c K : ℝ} (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hK : 0 < K)
    (hφ_bound : ∀ t ≥ 0, ∀ m : M,
      ‖mfderiv I I (φ (-t)) m‖ ≤ K * Real.exp (t * (c * hA.isHermitian.minEigenvalue)))
    (hq_pos : 1 ≤ Module.finrank ℝ E)
    (_hqN : Module.finrank ℝ E ≤ N)
    (hFix_fin : (fixedPoints φ).Finite)
    {J : ∀ m ∈ fixedPoints φ, TangentSpace I m →L[ℝ] TangentSpace I m}
    (hJ : ∀ m (hm : m ∈ fixedPoints φ), HasDerivAt (fixedPointDeriv I φ hm) (J m hm) 0)
    (hSpec : ∀ m (hm : m ∈ fixedPoints φ),
      ∃ lam : Fin (Module.finrank ℝ E) → ℂ, Function.Injective lam ∧
        (∀ j, Module.End.HasEigenvalue ((J m hm).toLinearMap.baseChange ℂ) (lam j)) ∧
        LinearIndependent ℂ (fun j : Fin (Module.finrank ℝ E) ↦
          (A.map Complex.ofReal + lam j • 1)⁻¹ *ᵥ (fun k ↦ (C.ofLp k : ℂ)))) :
    IsGenericProperty
      (fun ω : BoundedC1Map I M ℝ ↦ IsEmbeddingOn I (linearGS A C φ ω) (fixedPoints φ)) :=
  (isGenericProperty_def _).mpr
    ⟨open_lemma hA C φ hφ hc hK hφ_bound hFix_fin.isCompact,
      dense_embeddingOn_fixedPoints hA C φ hφ hc hK hφ_bound hq_pos hFix_fin hJ hSpec⟩

/-- **Theorem 4.6 (weak Whitney `C¹` topology on compact manifolds)**: when `M` is compact, the
fixed-point embedding property holds generically (`IsOpen` and `Dense`) in `C^1⟮I, M; 𝓘(ℝ), ℝ⟯`
equipped with `TauCeti.ManifoldWeakWhitney` (equivalently `ManifoldStrongWhitney`). -/
theorem embedding_thm_manifoldWeakWhitney [CompactSpace M] {N : ℕ} [NeZero N]
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.PosDef) (C : EuclideanSpace ℝ (Fin N))
    (φ : Flow ℝ M) (hφ : ∀ t : ℝ, ContMDiff I I 1 (φ t))
    {c K : ℝ} (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hK : 0 < K)
    (hφ_bound : ∀ t ≥ 0, ∀ m : M,
      ‖mfderiv I I (φ (-t)) m‖ ≤ K * Real.exp (t * (c * hA.isHermitian.minEigenvalue)))
    (hq_pos : 1 ≤ Module.finrank ℝ E)
    (hqN : Module.finrank ℝ E ≤ N)
    (hFix_fin : (fixedPoints φ).Finite)
    {J : ∀ m ∈ fixedPoints φ, TangentSpace I m →L[ℝ] TangentSpace I m}
    (hJ : ∀ m (hm : m ∈ fixedPoints φ), HasDerivAt (fixedPointDeriv I φ hm) (J m hm) 0)
    (hSpec : ∀ m (hm : m ∈ fixedPoints φ),
      ∃ lam : Fin (Module.finrank ℝ E) → ℂ, Function.Injective lam ∧
        (∀ j, Module.End.HasEigenvalue ((J m hm).toLinearMap.baseChange ℂ) (lam j)) ∧
        LinearIndependent ℂ (fun j : Fin (Module.finrank ℝ E) ↦
          (A.map Complex.ofReal + lam j • 1)⁻¹ *ᵥ (fun k ↦ (C.ofLp k : ℂ)))) :
    IsGenericProperty
      (fun ω : C^1⟮I, M; 𝓘(ℝ), ℝ⟯ ↦ IsEmbeddingOn I (linearGS A C φ ω) (fixedPoints φ)) := by
  let e := BoundedC1Map.homeomorph_toContMDiffMap_of_compactSpace (I := I) (M := M) (F := ℝ)
  have hgen := embedding_thm hA C φ hφ hc hK hφ_bound hq_pos hqN hFix_fin hJ hSpec
  rw [isGenericProperty_def] at hgen
  have hpre : {ω : C^1⟮I, M; 𝓘(ℝ), ℝ⟯ | IsEmbeddingOn I (linearGS A C φ ω) (fixedPoints φ)} =
      e.symm ⁻¹'
        {ω : BoundedC1Map I M ℝ | IsEmbeddingOn I (linearGS A C φ ω) (fixedPoints φ)} := by
    ext ω; simp [e]
  rw [isGenericProperty_def, hpre]
  exact ⟨hgen.1.preimage e.symm.continuous, hgen.2.preimage e.symm.isOpenMap⟩

end EmbeddingTheorem

/-! ### 3. Non-Vacuity Witness on `M = ℝ`, `q = 1`, `N = 2` -/

section NonVacuity

/-- Concrete non-vacuity witness on `M = ℝ`, `q = 1`, `N = 2`, non-diagonal positive definite
matrix `A = ![![2, 1], ![1, 2]]`, `C = ![1, 2]`, and contracting flow
`φ t m = Real.exp (-(1 / 2) * t) * m` with unique fixed point `m = 0`: jointly verifies every
hypothesis of `embedding_thm` and concludes `IsGenericProperty` (and existence of an embedding
observable `ω ∈ BoundedC1Map 𝓘(ℝ) ℝ ℝ`). -/
theorem embedding_thm_nonempty_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]
    let C : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
    let φ : Flow ℝ ℝ :=
      { toFun := fun t m ↦ Real.exp (-(1 / 2 : ℝ) * t) * m
        cont' := (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).mul
          continuous_snd
        map_add' := fun t₁ t₂ m ↦ by rw [mul_add, Real.exp_add]; ring
        map_zero' := fun m ↦ by simp }
    ∃ (rb : Bundle.RiemannianBundle (fun x : ℝ ↦ TangentSpace 𝓘(ℝ) x)) (hA : A.PosDef),
      let _ := rb
      IsContinuousRiemannianBundle ℝ (fun x : ℝ ↦ TangentSpace 𝓘(ℝ) x) ∧
      hA.isHermitian.minEigenvalue = 1 ∧
      Module.finrank ℝ ℝ = 1 ∧
      fixedPoints φ = {0} ∧
      (∀ t : ℝ, ContMDiff 𝓘(ℝ) 𝓘(ℝ) 1 (φ t)) ∧
      (∀ t ≥ 0, ∀ m : ℝ,
        ‖mfderiv 𝓘(ℝ) 𝓘(ℝ) (φ (-t)) m‖ ≤
          1 * Real.exp (t * ((1 / 2 : ℝ) * hA.isHermitian.minEigenvalue))) ∧
      IsGenericProperty
        (fun ω : BoundedC1Map 𝓘(ℝ) ℝ ℝ ↦
          IsEmbeddingOn 𝓘(ℝ) (linearGS A C φ ω) (fixedPoints φ)) ∧
      (∃ ω : BoundedC1Map 𝓘(ℝ) ℝ ℝ,
        IsEmbeddingOn 𝓘(ℝ) (linearGS A C φ ω) (fixedPoints φ)) := by
  intro A C φ
  have hAs : A.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hAtr : A.trace = 4 := by simp [A, Matrix.trace_fin_two]; norm_num
  have hAdet : A.det = 3 := by simp [A, Matrix.det_fin_two]; norm_num
  have hsq : A.trace ^ 2 - 4 * A.det = (2 : ℝ) ^ 2 := by rw [hAtr, hAdet]; norm_num
  have hA : A.PosDef := (Matrix.isHermitian_iff_isSymm.mpr hAs)
    |>.posDef_fin_two_iff_trace_pos_and_det_pos.mpr (by rw [hAtr, hAdet]; norm_num)
  have hAmin : hA.isHermitian.minEigenvalue = 1 := by
    rw [Matrix.minEigenvalue_fin_two_of_isSymm hAs, hsq, Real.sqrt_sq (by norm_num), hAtr]
    norm_num
  have hContRB : IsContinuousRiemannianBundle ℝ (fun x : ℝ ↦ TangentSpace 𝓘(ℝ) x) :=
    ⟨⟨(riemannianMetricVectorSpace ℝ).inner,
      (riemannianMetricVectorSpace ℝ).contMDiff.continuous, fun _ _ _ ↦ rfl⟩⟩
  have hfix : fixedPoints φ = {0} := by
    ext m
    rw [mem_fixedPoints_iff, Set.mem_singleton_iff]
    refine ⟨fun hm ↦ ?_, fun hm t ↦ by subst hm; simp [φ]⟩
    have h1 := hm 1
    simp only [φ, mul_one] at h1
    have hne : Real.exp (-(1 / 2 : ℝ)) - 1 ≠ 0 := by
      have hlt : Real.exp (-(1 / 2 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      linarith
    exact (mul_eq_zero.mp (by linarith : (Real.exp (-(1 / 2 : ℝ)) - 1) * m = 0)).resolve_left hne
  have hφ_c1 : ∀ t : ℝ, ContMDiff 𝓘(ℝ) 𝓘(ℝ) 1 (φ t) := fun t ↦
    (contDiff_const.mul contDiff_id).contMDiff
  have hφ_eq : ∀ t : ℝ, ∀ m : ℝ, (hm : m ∈ fixedPoints φ) →
      fixedPointDeriv 𝓘(ℝ) φ hm t =
        Real.exp (-(1 / 2 : ℝ) * t) • ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ) m) := by
    intro t m hm
    have hm0 : m = 0 := by rwa [hfix, Set.mem_singleton_iff] at hm
    subst hm0
    have hfun : φ t = fun x : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * t) * x := rfl
    let L : ℝ →L[ℝ] ℝ :=
      Real.exp (-(1 / 2 : ℝ) * t) • ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ) (0 : ℝ))
    have hmf : mfderiv 𝓘(ℝ) 𝓘(ℝ) (φ t) 0 = L := by
      apply ContinuousLinearMap.ext
      intro v
      let v' : ℝ := NormedSpace.fromTangentSpace (0 : ℝ) v
      change NormedSpace.fromTangentSpace (φ t 0) (mfderiv 𝓘(ℝ) 𝓘(ℝ) (φ t) 0 v) = L v'
      rw [NormedSpace.fromTangentSpace_apply, ← mvfderiv_apply_eq_mfderiv_apply,
        TauCeti.mvfderiv_eq_fderiv_apply, hfun]
      have hfd : HasDerivAt (fun x : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * t) * x)
          (Real.exp (-(1 / 2 : ℝ) * t)) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (Real.exp (-(1 / 2 : ℝ) * t))
      rw [hfd.hasFDerivAt.fderiv]
      change (ContinuousLinearMap.toSpanSingleton ℝ (Real.exp (-(1 / 2 : ℝ) * t))) v' = L v'
      rw [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm]
      rfl
    apply ContinuousLinearMap.ext
    intro v
    rw [fixedPointDeriv_apply]
    have haux : ∀ (q : ℝ) (hq : q = 0) (w : TangentSpace 𝓘(ℝ) q),
        (w : ℝ) = (L v : ℝ) → (hq ▸ w : TangentSpace 𝓘(ℝ) (0 : ℝ)) = L v := by
      rintro q rfl w hw; exact hw
    exact haux (φ t 0) (mem_fixedPoints_iff.mp hm t) (mfderiv 𝓘(ℝ) 𝓘(ℝ) (φ t) 0 v)
      (congrArg (fun M : TangentSpace 𝓘(ℝ) (0 : ℝ) →L[ℝ] TangentSpace 𝓘(ℝ) (φ t 0) ↦
        (M v : ℝ)) hmf)
  have hφ_bound : ∀ t ≥ 0, ∀ m : ℝ,
      ‖mfderiv 𝓘(ℝ) 𝓘(ℝ) (φ (-t)) m‖ ≤
        1 * Real.exp (t * ((1 / 2 : ℝ) * hA.isHermitian.minEigenvalue)) := fun t _ m ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      fun (vT : TangentSpace 𝓘(ℝ) m) ↦ ?_
    let v : ℝ := NormedSpace.fromTangentSpace m vT
    have hv_norm : ‖vT‖ = ‖v‖ := norm_tangentSpace_vectorSpace
    have hout_norm : ‖mfderiv 𝓘(ℝ) 𝓘(ℝ) (φ (-t)) m vT‖ =
        ‖NormedSpace.fromTangentSpace (φ (-t) m) (mfderiv 𝓘(ℝ) 𝓘(ℝ) (φ (-t)) m vT)‖ :=
      norm_tangentSpace_vectorSpace
    have hval : NormedSpace.fromTangentSpace (φ (-t) m) (mfderiv 𝓘(ℝ) 𝓘(ℝ) (φ (-t)) m vT) =
        Real.exp (t * (1 / 2 : ℝ)) * v := by
      rw [NormedSpace.fromTangentSpace_apply, ← mvfderiv_apply_eq_mfderiv_apply,
        TauCeti.mvfderiv_eq_fderiv_apply]
      have hfun : φ (-t) = fun x : ℝ ↦ Real.exp (t * (1 / 2 : ℝ)) * x := by
        ext x; simp only [φ]; ring_nf
      rw [hfun]
      have hfd : HasDerivAt (fun x : ℝ ↦ Real.exp (t * (1 / 2 : ℝ)) * x)
          (Real.exp (t * (1 / 2 : ℝ))) m := by
        simpa using (hasDerivAt_id m).const_mul (Real.exp (t * (1 / 2 : ℝ)))
      rw [hfd.hasFDerivAt.fderiv]
      change (ContinuousLinearMap.toSpanSingleton ℝ (Real.exp (t * (1 / 2 : ℝ)))) v =
        Real.exp (t * (1 / 2 : ℝ)) * v
      rw [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm]
    rw [hout_norm, hval, hv_norm, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, hAmin,
      mul_one, one_mul]
  let J : ∀ m ∈ fixedPoints φ, TangentSpace 𝓘(ℝ) m →L[ℝ] TangentSpace 𝓘(ℝ) m :=
    fun m _ ↦ -(1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ) m)
  have hJ : ∀ m (hm : m ∈ fixedPoints φ), HasDerivAt (fixedPointDeriv 𝓘(ℝ) φ hm) (J m hm) 0 := by
    intro m hm
    have hfun : fixedPointDeriv 𝓘(ℝ) φ hm = fun t : ℝ ↦
        Real.exp (-(1 / 2 : ℝ) * t) • ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ) m) :=
      funext fun t ↦ hφ_eq t m hm
    rw [hfun]
    have hd : HasDerivAt (fun t : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * t)) (-(1 / 2 : ℝ)) 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).const_mul (-(1 / 2 : ℝ))).exp
      simpa using this
    exact hd.smul_const (ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ) m))
  have hSpec : ∀ m (hm : m ∈ fixedPoints φ),
      ∃ lam : Fin (Module.finrank ℝ ℝ) → ℂ, Function.Injective lam ∧
        (∀ j, Module.End.HasEigenvalue ((J m hm).toLinearMap.baseChange ℂ) (lam j)) ∧
        LinearIndependent ℂ (fun j : Fin (Module.finrank ℝ ℝ) ↦
          (A.map Complex.ofReal + lam j • 1)⁻¹ *ᵥ (fun k ↦ (C.ofLp k : ℂ))) := by
    intro m hm
    have hfin : Module.finrank ℝ ℝ = 1 := Module.finrank_self ℝ
    have hsub_fin : Subsingleton (Fin (Module.finrank ℝ ℝ)) := by rw [hfin]; infer_instance
    let lam : Fin (Module.finrank ℝ ℝ) → ℂ := fun _ ↦ -(1 / 2 : ℂ)
    refine ⟨lam, fun i j _ ↦ hsub_fin.elim i j, fun j ↦ ?_, ?_⟩
    · refine Module.End.hasEigenvalue_of_hasEigenvector
        (x := (1 : ℂ) ⊗ₜ[ℝ] (1 : TangentSpace 𝓘(ℝ) m))
        ⟨Module.End.mem_eigenspace_iff.mpr ?_, fun h0 ↦ ?_⟩
      · simp only [LinearMap.baseChange_tmul, ContinuousLinearMap.coe_coe, J, smul_apply,
          ContinuousLinearMap.coe_id', id_eq]
        rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Complex.real_smul, mul_one,
          TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        congr 1
        norm_num [lam]
      · have hre := congrArg rePartV h0
        simp only [rePartV_tmul, Complex.one_re, one_smul, map_zero] at hre
        change (1 : ℝ) = 0 at hre
        exact one_ne_zero hre
    · have hpos : 0 < hA.isHermitian.minEigenvalue + (-(1 / 2 : ℂ)).re := by
        rw [hAmin]; norm_num
      have hunit := isUnit_ofReal_add_smul_one hA (lam := -(1 / 2 : ℂ)) hpos
      have hdet : IsUnit (A.map Complex.ofReal + (-(1 / 2 : ℂ)) • 1).det :=
        (Matrix.isUnit_iff_isUnit_det _).mp hunit
      have hC_ne : (fun k : Fin 2 ↦ (C.ofLp k : ℂ)) ≠ 0 := fun h0 ↦ by
        have h := congrFun h0 0
        simp [C] at h
      have hvec_ne : (A.map Complex.ofReal + (-(1 / 2 : ℂ)) • 1)⁻¹ *ᵥ
          (fun k ↦ (C.ofLp k : ℂ)) ≠ 0 := fun h0 ↦ by
        have hmul := congrArg (fun v ↦ (A.map Complex.ofReal + (-(1 / 2 : ℂ)) • 1) *ᵥ v) h0
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec,
          Matrix.mulVec_zero] at hmul
        exact hC_ne hmul
      rw [Fintype.linearIndependent_iff]
      intro c hc j
      have hc0 := hc
      have hsum : (∑ i : Fin (Module.finrank ℝ ℝ), c i •
          ((A.map Complex.ofReal + lam i • 1)⁻¹ *ᵥ fun k ↦ (C.ofLp k : ℂ))) =
          c j • ((A.map Complex.ofReal + (-(1 / 2 : ℂ)) • 1)⁻¹ *ᵥ
            fun k ↦ (C.ofLp k : ℂ)) := by
        rw [Finset.sum_eq_single j (fun i _ hij ↦ absurd (hsub_fin.elim i j) hij)
          (fun h ↦ absurd (Finset.mem_univ j) h)]
      rw [hsum, smul_eq_zero] at hc0
      exact hc0.resolve_right hvec_ne
  have hgen := embedding_thm hA C φ hφ_c1 (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioo 0 1) one_pos
    hφ_bound (by simp) (by simp) (by rw [hfix]; exact Set.finite_singleton 0) hJ hSpec
  obtain ⟨ω, hω⟩ := ((isGenericProperty_def _).mp hgen).2.nonempty
  exact ⟨inferInstance, hA, hContRB, hAmin, Module.finrank_self ℝ, hfix, hφ_c1, hφ_bound, hgen,
    ⟨ω, hω⟩⟩

end NonVacuity

end Papers.arxiv_2211_09515
