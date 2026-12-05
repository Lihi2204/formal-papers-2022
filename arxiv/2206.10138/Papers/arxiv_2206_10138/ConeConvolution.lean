module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Armine Bagyan, Donald Richards,
   "Hoffmann-J{\o}rgensen Inequalities for Random Walks on the Cone of Positive Definite
   Matrices", arXiv:2206.10138, https://arxiv.org/abs/2206.10138. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_10138.ConeAction
public import Mathlib.MeasureTheory.Group.LIntegral
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Probability.Independence.Basic
public import TauCeti.MeasureTheory.Measure.Haar.Unique

/-!
# Distributional Associativity, Commutativity, and Permutation Invariance of Cone Convolution

This module formalizes Lemmas 2.1 and 2.2 of Bagyan and Richards (`arXiv:2206.10138`), proving that
for mutually independent, orthogonally invariant random matrices in `TauCeti.PosDefMatrix m`:

* `(X₁ ∘ X₂) ∘ X₃ ≟ X₁ ∘ (X₂ ∘ X₃)` in distribution (Lemma 2.1, `coneConv_assoc_identDistrib`);
* `X₁ ∘ X₂ ≟ X₂ ∘ X₁` in distribution (Lemma 2.2, `coneConv_comm_identDistrib`);
* `X₁ ∘ X₂` is itself orthogonally invariant (`isOrthogonallyInvariant_coneConv`); and
* finite left-associated cone products `X₁ ∘ ⋯ ∘ Xₙ` are invariant in distribution under all
  permutations `τ ∈ Sₙ` (Lemma 2.2, `coneConvProd_perm_identDistrib`).

## Main declarations

* `Papers.arxiv_2206_10138.coneConv_assoc_identDistrib`: Lemma 2.1.
* `Papers.arxiv_2206_10138.coneConv_comm_identDistrib`: Lemma 2.2, binary case.
* `Papers.arxiv_2206_10138.coneConvProd`: left-associated `n`-fold cone product
  `((X₁ ∘ X₂) ∘ ⋯ ) ∘ Xₙ`.
* `Papers.arxiv_2206_10138.coneConvProd_perm_identDistrib`: Lemma 2.2, `Sₙ`-invariance.

## Source correspondence

* `main.tex`, Section 2, Lemma 2.1 (`\label{K_invariance_assoc}`,
  lines 206–225) and Lemma 2.2 (`\label{K_invariance_commut}`, lines 229–252).

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Matrix ENNReal ComplexOrder MatrixOrder

namespace Papers.arxiv_2206_10138

variable {m : ℕ}

/-! ### Deterministic algebraic identities for cone product and orthogonal conjugation -/

/-- Algebraic associativity up to orthogonal conjugation: for any `A, B ∈ 𝒫_m`, there exists
`k ∈ O(m)` such that `A ∘ (B ∘ C) = (A ∘ B) ∘ (k⁻¹ C (k⁻¹)ᵀ)` for all `C ∈ 𝒫_m`. -/
theorem exists_orthConj_coneConv_assoc (A B : TauCeti.PosDefMatrix m) :
    ∃ k : Matrix.orthogonalGroup (Fin m) ℝ,
      ∀ C : TauCeti.PosDefMatrix m,
        coneConv A (coneConv B C) = coneConv (coneConv A B) (orthConj k⁻¹ C) := by
  let g : Matrix.GeneralLinearGroup (Fin m) ℝ := posDefSqrtGL B * posDefSqrtGL A
  let G := mkPosDef ((g : Matrix (Fin m) (Fin m) ℝ)ᵀ * (g : Matrix (Fin m) (Fin m) ℝ))
    (posDef_transpose_mul_self g.isUnit)
  have hG_eq : G = coneConv A B := by
    apply posDefMatrix_ext
    simp only [G, g, coe_mkPosDef, Units.val_mul, coe_posDefSqrtGL, Matrix.transpose_mul,
      transpose_coe, coe_coneConv, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (posDefSqrt B : Matrix (Fin m) (Fin m) ℝ), posDefSqrt_mul_self]
  obtain ⟨k, hk⟩ := exists_orthogonalGroup_mul_posDefSqrt_right g
  refine ⟨k, fun C ↦ ?_⟩
  apply posDefMatrix_ext
  have hS_eq : (posDefSqrt G : Matrix (Fin m) (Fin m) ℝ) =
      (posDefSqrt (coneConv A B) : Matrix (Fin m) (Fin m) ℝ) := by
    rw [hG_eq]
  have hk_eq : (posDefSqrt B : Matrix (Fin m) (Fin m) ℝ) *
      (posDefSqrt A : Matrix (Fin m) (Fin m) ℝ) =
      (k : Matrix (Fin m) (Fin m) ℝ) *
        (posDefSqrt (coneConv A B) : Matrix (Fin m) (Fin m) ℝ) := by
    rw [← hS_eq]
    simpa [g, G, coe_posDefSqrtGL, coe_posDefSqrt, coe_mkPosDef] using hk
  have hkT_eq : (posDefSqrt A : Matrix (Fin m) (Fin m) ℝ) *
      (posDefSqrt B : Matrix (Fin m) (Fin m) ℝ) =
      (posDefSqrt (coneConv A B) : Matrix (Fin m) (Fin m) ℝ) *
        (k : Matrix (Fin m) (Fin m) ℝ)ᵀ := by
    have := congrArg Matrix.transpose hk_eq
    simpa only [Matrix.transpose_mul, transpose_coe] using this
  calc
    (coneConv A (coneConv B C) : Matrix (Fin m) (Fin m) ℝ)
      = ((posDefSqrt A : Matrix (Fin m) (Fin m) ℝ) *
          (posDefSqrt B : Matrix (Fin m) (Fin m) ℝ)) *
          (C : Matrix (Fin m) (Fin m) ℝ) *
          ((posDefSqrt B : Matrix (Fin m) (Fin m) ℝ) *
            (posDefSqrt A : Matrix (Fin m) (Fin m) ℝ)) := by
        simp only [coe_coneConv, Matrix.mul_assoc]
    _ = ((posDefSqrt (coneConv A B) : Matrix (Fin m) (Fin m) ℝ) *
          (k : Matrix (Fin m) (Fin m) ℝ)ᵀ) *
          (C : Matrix (Fin m) (Fin m) ℝ) *
          ((k : Matrix (Fin m) (Fin m) ℝ) *
            (posDefSqrt (coneConv A B) : Matrix (Fin m) (Fin m) ℝ)) := by
        rw [hkT_eq, hk_eq]
    _ = (coneConv (coneConv A B) (orthConj k⁻¹ C) : Matrix (Fin m) (Fin m) ℝ) := by
        simp only [coe_coneConv, coe_orthConj, coe_inv_orthogonalGroup,
          Matrix.transpose_transpose, Matrix.mul_assoc]

/-- Algebraic commutativity up to orthogonal conjugation: for any `A, B ∈ 𝒫_m`, there exists
`k ∈ O(m)` such that `A ∘ B = k (B ∘ A) kᵀ`. -/
theorem exists_orthConj_coneConv_comm (A B : TauCeti.PosDefMatrix m) :
    ∃ k : Matrix.orthogonalGroup (Fin m) ℝ,
      coneConv A B = orthConj k (coneConv B A) := by
  let g : Matrix.GeneralLinearGroup (Fin m) ℝ := posDefSqrtGL A * posDefSqrtGL B
  let G := mkPosDef ((g : Matrix (Fin m) (Fin m) ℝ)ᵀ * (g : Matrix (Fin m) (Fin m) ℝ))
    (posDef_transpose_mul_self g.isUnit)
  have hG_eq : G = coneConv B A := by
    apply posDefMatrix_ext
    simp only [G, g, coe_mkPosDef, Units.val_mul, coe_posDefSqrtGL, Matrix.transpose_mul,
      transpose_coe, coe_coneConv, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (posDefSqrt A : Matrix (Fin m) (Fin m) ℝ), posDefSqrt_mul_self]
  obtain ⟨k, hk⟩ := exists_orthogonalGroup_mul_posDefSqrt_right g
  refine ⟨k, ?_⟩
  apply posDefMatrix_ext
  have hS_eq : (posDefSqrt G : Matrix (Fin m) (Fin m) ℝ) =
      (posDefSqrt (coneConv B A) : Matrix (Fin m) (Fin m) ℝ) := by
    rw [hG_eq]
  have hk_eq : (g : Matrix (Fin m) (Fin m) ℝ) =
      (k : Matrix (Fin m) (Fin m) ℝ) *
        (posDefSqrt (coneConv B A) : Matrix (Fin m) (Fin m) ℝ) := by
    rw [← hS_eq]
    simpa [G, coe_posDefSqrt, coe_mkPosDef] using hk
  calc
    (coneConv A B : Matrix (Fin m) (Fin m) ℝ)
      = (g : Matrix (Fin m) (Fin m) ℝ) * (g : Matrix (Fin m) (Fin m) ℝ)ᵀ := by
        simp only [g, Units.val_mul, coe_posDefSqrtGL, Matrix.transpose_mul, transpose_coe,
          coe_coneConv, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (posDefSqrt B : Matrix (Fin m) (Fin m) ℝ), posDefSqrt_mul_self]
    _ = ((k : Matrix (Fin m) (Fin m) ℝ) *
          (posDefSqrt (coneConv B A) : Matrix (Fin m) (Fin m) ℝ)) *
          ((k : Matrix (Fin m) (Fin m) ℝ) *
            (posDefSqrt (coneConv B A) : Matrix (Fin m) (Fin m) ℝ))ᵀ := by
        rw [hk_eq]
    _ = (orthConj k (coneConv B A) : Matrix (Fin m) (Fin m) ℝ) := by
        rw [Matrix.transpose_mul, transpose_coe (posDefSqrt (coneConv B A))]
        simp only [coe_orthConj, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (posDefSqrt (coneConv B A) : Matrix (Fin m) (Fin m) ℝ),
          posDefSqrt_mul_self]

/-- Orthogonal conjugation distributes over cone convolution:
`(k A kᵀ) ∘ B = k (A ∘ (k⁻¹ B (k⁻¹)ᵀ)) kᵀ`. -/
theorem coneConv_orthConj_left (k : Matrix.orthogonalGroup (Fin m) ℝ)
    (A B : TauCeti.PosDefMatrix m) :
    coneConv (orthConj k A) B = orthConj k (coneConv A (orthConj k⁻¹ B)) := by
  apply posDefMatrix_ext
  simp only [coe_coneConv, posDefSqrt_orthConj, coe_orthConj, coe_inv_orthogonalGroup,
    Matrix.transpose_transpose, Matrix.mul_assoc]

/-! ### Lemma 2.1: Distributional associativity `(X₁ ∘ X₂) ∘ X₃ ≟ X₁ ∘ (X₂ ∘ X₃)` -/

/-- Orthogonal invariance of a random matrix `X` implies that the law `P.map X` is invariant under
pushforward by `orthConj k` for every `k ∈ O(m)`. -/
theorem map_orthConj_eq_of_isOrthogonallyInvariant {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → TauCeti.PosDefMatrix m} (hinv : IsOrthogonallyInvariant P X)
    (k : Matrix.orthogonalGroup (Fin m) ℝ) :
    (P.map X).map (orthConj k) = P.map X := by
  have hk : IdentDistrib X (fun ω ↦ orthConj k (X ω)) P P := isOrthogonallyInvariant_def.mp hinv k
  exact (AEMeasurable.map_map_of_aemeasurable
    (measurable_orthConj k).aemeasurable hk.aemeasurable_fst).trans hk.map_eq.symm

/-- **Lemma 2.1**: If `X₁, X₂, X₃ ∈ 𝒫_m` are mutually independent
and orthogonally invariant (here formulated via independence of `(X₁, X₂)` from `X₃` and
orthogonal invariance of `X₃`), then `(X₁ ∘ X₂) ∘ X₃ ≟ X₁ ∘ (X₂ ∘ X₃)` in distribution. -/
theorem coneConv_assoc_identDistrib {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X₁ X₂ X₃ : Ω → TauCeti.PosDefMatrix m}
    (hX₁ : Measurable X₁) (hX₂ : Measurable X₂) (hX₃ : Measurable X₃)
    (hindep : IndepFun (fun ω ↦ (X₁ ω, X₂ ω)) X₃ P)
    (hinv₃ : IsOrthogonallyInvariant P X₃) :
    IdentDistrib (fun ω ↦ coneConv (coneConv (X₁ ω) (X₂ ω)) (X₃ ω))
      (fun ω ↦ coneConv (X₁ ω) (coneConv (X₂ ω) (X₃ ω))) P P := by
  have hmeas_lhs : Measurable (fun ω ↦ coneConv (coneConv (X₁ ω) (X₂ ω)) (X₃ ω)) :=
    measurable_coneConv.comp ((measurable_coneConv.comp (hX₁.prodMk hX₂)).prodMk hX₃)
  have hmeas_rhs : Measurable (fun ω ↦ coneConv (X₁ ω) (coneConv (X₂ ω) (X₃ ω))) :=
    measurable_coneConv.comp (hX₁.prodMk (measurable_coneConv.comp (hX₂.prodMk hX₃)))
  refine ⟨hmeas_lhs.aemeasurable, hmeas_rhs.aemeasurable, ?_⟩
  let μ₁₂ : Measure (TauCeti.PosDefMatrix m × TauCeti.PosDefMatrix m) :=
    P.map (fun ω ↦ (X₁ ω, X₂ ω))
  let ν₃ : Measure (TauCeti.PosDefMatrix m) := P.map X₃
  have hprod : P.map (fun ω ↦ ((X₁ ω, X₂ ω), X₃ ω)) = μ₁₂.prod ν₃ :=
    (indepFun_iff_map_prod_eq_prod_map_map (hX₁.prodMk hX₂).aemeasurable hX₃.aemeasurable).mp hindep
  let fL : (TauCeti.PosDefMatrix m × TauCeti.PosDefMatrix m) × TauCeti.PosDefMatrix m →
      TauCeti.PosDefMatrix m := fun p ↦ coneConv (coneConv p.1.1 p.1.2) p.2
  let fR : (TauCeti.PosDefMatrix m × TauCeti.PosDefMatrix m) × TauCeti.PosDefMatrix m →
      TauCeti.PosDefMatrix m := fun p ↦ coneConv p.1.1 (coneConv p.1.2 p.2)
  have hfL : Measurable fL :=
    measurable_coneConv.comp
      ((measurable_coneConv.comp ((measurable_fst.comp measurable_fst).prodMk
        (measurable_snd.comp measurable_fst))).prodMk measurable_snd)
  have hfR : Measurable fR :=
    measurable_coneConv.comp
      ((measurable_fst.comp measurable_fst).prodMk
        (measurable_coneConv.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
  have hmapL : P.map (fun ω ↦ coneConv (coneConv (X₁ ω) (X₂ ω)) (X₃ ω)) =
      (μ₁₂.prod ν₃).map fL := by
    rw [← hprod, Measure.map_map hfL ((hX₁.prodMk hX₂).prodMk hX₃)]
    rfl
  have hmapR : P.map (fun ω ↦ coneConv (X₁ ω) (coneConv (X₂ ω) (X₃ ω))) =
      (μ₁₂.prod ν₃).map fR := by
    rw [← hprod, Measure.map_map hfR ((hX₁.prodMk hX₂).prodMk hX₃)]
    rfl
  rw [hmapL, hmapR]
  ext S hS
  rw [Measure.map_apply hfL hS, Measure.map_apply hfR hS,
    Measure.prod_apply (hfL hS), Measure.prod_apply (hfR hS)]
  refine lintegral_congr fun ab ↦ ?_
  obtain ⟨k, hk⟩ := exists_orthConj_coneConv_assoc ab.1 ab.2
  have hpre : Prod.mk ab ⁻¹' (fR ⁻¹' S) = orthConj k⁻¹ ⁻¹' (Prod.mk ab ⁻¹' (fL ⁻¹' S)) := by
    ext C
    simp [fL, fR, hk C]
  rw [hpre, ← Measure.map_apply (measurable_orthConj k⁻¹) (measurable_prodMk_left (hfL hS)),
    map_orthConj_eq_of_isOrthogonallyInvariant hinv₃ k⁻¹]

/-! ### Compactness and Haar measure on `O(m)` for Lemma 2.2 -/

/-- Helper: `Matrix.orthogonalGroup (Fin m) ℝ` is compact and a topological group, so it carries
a normalized Haar probability measure. -/
private instance instCompactSpaceOrthogonalGroup :
    CompactSpace (Matrix.orthogonalGroup (Fin m) ℝ) := by
  let _ : TopologicalSpace (Matrix (Fin m) (Fin m) ℝ) := Pi.topologicalSpace
  refine ⟨?_⟩
  have hemb : Topology.IsEmbedding
      (Subtype.val : Matrix.orthogonalGroup (Fin m) ℝ → Matrix (Fin m) (Fin m) ℝ) :=
    @Topology.IsEmbedding.subtypeVal (Matrix (Fin m) (Fin m) ℝ) _
      (fun M ↦ M ∈ Matrix.orthogonalGroup (Fin m) ℝ)
  refine hemb.isCompact_iff.mpr ?_
  have hclosed : IsClosed (Matrix.orthogonalGroup (Fin m) ℝ : Set (Matrix (Fin m) (Fin m) ℝ)) := by
    have heq : (Matrix.orthogonalGroup (Fin m) ℝ : Set (Matrix (Fin m) (Fin m) ℝ)) =
        {M | M * Mᵀ = 1} ∩ {M | Mᵀ * M = 1} := by
      ext M
      exact ⟨fun h ↦ ⟨(Matrix.mem_orthogonalGroup_iff (Fin m) ℝ).mp h,
        (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp h⟩,
        fun h ↦ (Matrix.mem_orthogonalGroup_iff (Fin m) ℝ).mpr h.1⟩
    rw [heq]
    have hid : Continuous (id : Matrix (Fin m) (Fin m) ℝ → Matrix (Fin m) (Fin m) ℝ) :=
      continuous_id
    have hmul1 : Continuous (fun M : Matrix (Fin m) (Fin m) ℝ ↦ M * Mᵀ) :=
      hid.matrix_mul hid.matrix_transpose
    have hmul2 : Continuous (fun M : Matrix (Fin m) (Fin m) ℝ ↦ Mᵀ * M) :=
      hid.matrix_transpose.matrix_mul hid
    have : T2Space (Matrix (Fin m) (Fin m) ℝ) :=
      @Pi.t2Space _ _ _ fun _ ↦ @Pi.t2Space _ _ _ fun _ ↦ inferInstance
    have hc1 : IsClosed {M : Matrix (Fin m) (Fin m) ℝ | M * Mᵀ = 1} :=
      isClosed_eq hmul1 continuous_const
    have hc2 : IsClosed {M : Matrix (Fin m) (Fin m) ℝ | Mᵀ * M = 1} :=
      isClosed_eq hmul2 continuous_const
    exact hc1.inter hc2
  let box : Set (Matrix (Fin m) (Fin m) ℝ) :=
    Set.pi Set.univ fun _ : Fin m ↦ Set.pi Set.univ fun _ : Fin m ↦ Set.Icc (-1 : ℝ) 1
  have hbox : IsCompact box :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  rw [Set.image_univ, Subtype.range_coe_subtype]
  refine hbox.of_isClosed_subset hclosed fun M hM i _ j _ ↦ ?_
  have hrow : (M * Mᵀ) i i = 1 := by
    rw [(Matrix.mem_orthogonalGroup_iff (Fin m) ℝ).mp hM, Matrix.one_apply_eq]
  have hsum : ∑ r : Fin m, M i r * M i r = 1 := by
    simpa [Matrix.mul_apply, Matrix.transpose_apply] using hrow
  have hsq_le : M i j ^ 2 ≤ 1 := by
    calc
      M i j ^ 2 = M i j * M i j := sq (M i j)
      _ ≤ ∑ r : Fin m, M i r * M i r :=
        Finset.single_le_sum (f := fun r : Fin m ↦ M i r * M i r)
          (fun r _ ↦ mul_self_nonneg (M i r)) (Finset.mem_univ j)
      _ = 1 := hsum
  have habs : |M i j| ≤ 1 := by
    nlinarith [abs_nonneg (M i j), sq_abs (M i j)]
  exact abs_le.mp habs

private instance instIsTopologicalGroupOrthogonalGroup :
    IsTopologicalGroup (Matrix.orthogonalGroup (Fin m) ℝ) where
  continuous_mul := by
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd)
  continuous_inv := by
    apply Continuous.subtype_mk
    have heq : (fun k : Matrix.orthogonalGroup (Fin m) ℝ ↦
        ((k⁻¹ : Matrix.orthogonalGroup (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ)) =
        Matrix.transpose ∘ Subtype.val :=
      funext coe_inv_orthogonalGroup
    change Continuous (fun k : Matrix.orthogonalGroup (Fin m) ℝ ↦
      ((k⁻¹ : Matrix.orthogonalGroup (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ))
    rw [heq]
    exact continuous_subtype_val.matrix_transpose

/-! ### Lemma 2.2: Distributional commutativity `X₁ ∘ X₂ ≟ X₂ ∘ X₁` and `Sₙ`-invariance -/

/-- **Lemma 2.2 (binary commutativity)**: If `X₁, X₂ ∈ 𝒫_m` are
independent and orthogonally invariant, then `X₁ ∘ X₂ ≟ X₂ ∘ X₁` in distribution. -/
theorem coneConv_comm_identDistrib {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X₁ X₂ : Ω → TauCeti.PosDefMatrix m}
    (hX₁ : Measurable X₁) (hX₂ : Measurable X₂)
    (hindep : IndepFun X₁ X₂ P)
    (hinv₁ : IsOrthogonallyInvariant P X₁) (hinv₂ : IsOrthogonallyInvariant P X₂) :
    IdentDistrib (fun ω ↦ coneConv (X₁ ω) (X₂ ω))
      (fun ω ↦ coneConv (X₂ ω) (X₁ ω)) P P := by
  classical
  have hmeas_lhs : Measurable (fun ω ↦ coneConv (X₁ ω) (X₂ ω)) :=
    measurable_coneConv.comp (hX₁.prodMk hX₂)
  have hmeas_rhs : Measurable (fun ω ↦ coneConv (X₂ ω) (X₁ ω)) :=
    measurable_coneConv.comp (hX₂.prodMk hX₁)
  refine ⟨hmeas_lhs.aemeasurable, hmeas_rhs.aemeasurable, ?_⟩
  let ν₁ : Measure (TauCeti.PosDefMatrix m) := P.map X₁
  let ν₂ : Measure (TauCeti.PosDefMatrix m) := P.map X₂
  have hprod₁₂ : P.map (fun ω ↦ (X₁ ω, X₂ ω)) = ν₁.prod ν₂ :=
    (indepFun_iff_map_prod_eq_prod_map_map hX₁.aemeasurable hX₂.aemeasurable).mp hindep
  have hprod₂₁ : P.map (fun ω ↦ (X₂ ω, X₁ ω)) = ν₂.prod ν₁ :=
    (indepFun_iff_map_prod_eq_prod_map_map hX₂.aemeasurable hX₁.aemeasurable).mp hindep.symm
  let K₀ : TopologicalSpace.PositiveCompacts (Matrix.orthogonalGroup (Fin m) ℝ) :=
    { carrier := Set.univ
      isCompact' := @isCompact_univ (Matrix.orthogonalGroup (Fin m) ℝ) _ _
      interior_nonempty' := by simp }
  let γ : Measure (Matrix.orthogonalGroup (Fin m) ℝ) := Measure.haarMeasure K₀
  have : IsProbabilityMeasure γ := ⟨Measure.haarMeasure_self⟩
  have : γ.IsHaarMeasure := Measure.isHaarMeasure_haarMeasure K₀
  have : γ.IsMulRightInvariant :=
    Measure.isMulRightInvariant_of_isHaarMeasure_of_isFiniteMeasure γ
  have hconj_meas : Measurable (fun p : Matrix.orthogonalGroup (Fin m) ℝ ×
      TauCeti.PosDefMatrix m ↦ orthConj p.1 p.2) := by
    refine Continuous.measurable ?_
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    simp_rw [coe_orthConj]
    exact ((continuous_subtype_val.comp continuous_fst).mul
      (continuous_posDefVal.comp continuous_snd)).mul
      (continuous_subtype_val.comp continuous_fst).matrix_transpose
  have haar_avg : ∀ (μ : Measure (TauCeti.PosDefMatrix m)) [IsProbabilityMeasure μ],
      (∀ k : Matrix.orthogonalGroup (Fin m) ℝ, μ.map (orthConj k) = μ) →
      ∀ (f : TauCeti.PosDefMatrix m → ℝ≥0∞), Measurable f →
        ∫⁻ A, f A ∂μ = ∫⁻ A, ∫⁻ k, f (orthConj k A) ∂γ ∂μ := by
    intro μ _ hμ f hf
    have hstep : ∀ k : Matrix.orthogonalGroup (Fin m) ℝ,
        ∫⁻ A, f A ∂μ = ∫⁻ A, f (orthConj k A) ∂μ := fun k ↦ by
      conv_lhs => rw [← hμ k]
      exact lintegral_map hf (measurable_orthConj k)
    calc
      ∫⁻ A, f A ∂μ
        = ∫⁻ _ : Matrix.orthogonalGroup (Fin m) ℝ, (∫⁻ A, f A ∂μ) ∂γ := by
          rw [lintegral_const, measure_univ, mul_one]
      _ = ∫⁻ k, ∫⁻ A, f (orthConj k A) ∂μ ∂γ := lintegral_congr hstep
      _ = ∫⁻ A, ∫⁻ k, f (orthConj k A) ∂γ ∂μ :=
          lintegral_lintegral_swap (hf.comp hconj_meas).aemeasurable
  have haar_conv_symm : ∀ {A B : TauCeti.PosDefMatrix m} {S : Set (TauCeti.PosDefMatrix m)},
      MeasurableSet S →
      (∫⁻ k, S.indicator (1 : TauCeti.PosDefMatrix m → ℝ≥0∞) (orthConj k (coneConv A B)) ∂γ) =
      (∫⁻ k, S.indicator (1 : TauCeti.PosDefMatrix m → ℝ≥0∞)
        (orthConj k (coneConv B A)) ∂γ) := by
    intro A B S hS
    obtain ⟨k₀, hk₀⟩ := exists_orthConj_coneConv_comm A B
    have hrew : (fun k : Matrix.orthogonalGroup (Fin m) ℝ ↦
        S.indicator (1 : TauCeti.PosDefMatrix m → ℝ≥0∞) (orthConj k (coneConv A B))) =
        (fun k : Matrix.orthogonalGroup (Fin m) ℝ ↦
        S.indicator (1 : TauCeti.PosDefMatrix m → ℝ≥0∞)
          (orthConj (k * k₀) (coneConv B A))) := by
      ext k
      rw [hk₀, ← orthConj_mul]
    rw [hrew]
    exact lintegral_mul_right_eq_self
      (fun k ↦ S.indicator (1 : TauCeti.PosDefMatrix m → ℝ≥0∞) (orthConj k (coneConv B A))) k₀
  ext S hS
  let convFn : TauCeti.PosDefMatrix m × TauCeti.PosDefMatrix m → TauCeti.PosDefMatrix m :=
    fun p ↦ coneConv p.1 p.2
  have hconvFn : Measurable convFn := measurable_coneConv
  have hmap₁₂ : P.map (fun ω ↦ coneConv (X₁ ω) (X₂ ω)) = (ν₁.prod ν₂).map convFn := by
    rw [← hprod₁₂, Measure.map_map hconvFn (hX₁.prodMk hX₂)]
    rfl
  have hmap₂₁ : P.map (fun ω ↦ coneConv (X₂ ω) (X₁ ω)) = (ν₂.prod ν₁).map convFn := by
    rw [← hprod₂₁, Measure.map_map hconvFn (hX₂.prodMk hX₁)]
    rfl
  rw [hmap₁₂, hmap₂₁, Measure.map_apply hconvFn hS, Measure.map_apply hconvFn hS,
    Measure.prod_apply (hconvFn hS), Measure.prod_apply (hconvFn hS)]
  have hmeas_ind : Measurable (S.indicator (1 : TauCeti.PosDefMatrix m → ℝ≥0∞)) :=
    measurable_const.indicator hS
  have h1 : (∫⁻ A, ν₂ {B | (A, B) ∈ convFn ⁻¹' S} ∂ν₁) =
      ∫⁻ A, ∫⁻ B, ∫⁻ k,
        S.indicator (1 : TauCeti.PosDefMatrix m → ℝ≥0∞) (orthConj k (coneConv A B)) ∂γ ∂ν₂ ∂ν₁ := by
    have houter : ∀ A : TauCeti.PosDefMatrix m,
        ν₂ {B | (A, B) ∈ convFn ⁻¹' S} =
        ∫⁻ B, S.indicator (1 : TauCeti.PosDefMatrix m → ℝ≥0∞) (coneConv A B) ∂ν₂ := fun A ↦ by
      calc
        ν₂ {B | (A, B) ∈ convFn ⁻¹' S}
          = ν₂ (Prod.mk A ⁻¹' (convFn ⁻¹' S)) := rfl
        _ = ∫⁻ B, (Prod.mk A ⁻¹' (convFn ⁻¹' S)).indicator 1 B ∂ν₂ :=
            (lintegral_indicator_one (measurable_prodMk_left (hconvFn hS))).symm
        _ = ∫⁻ B, S.indicator (1 : TauCeti.PosDefMatrix m → ℝ≥0∞) (coneConv A B) ∂ν₂ :=
            lintegral_congr fun B ↦ by simp [Set.indicator, convFn]
    simp_rw [houter]
    rw [haar_avg ν₁ (map_orthConj_eq_of_isOrthogonallyInvariant hinv₁)
      (fun A ↦ ∫⁻ B, S.indicator (1 : TauCeti.PosDefMatrix m → ℝ≥0∞) (coneConv A B) ∂ν₂)
      (Measurable.lintegral_prod_right' (hmeas_ind.comp hconvFn))]
    refine lintegral_congr fun A ↦ ?_
    have hswap_k : ∀ k : Matrix.orthogonalGroup (Fin m) ℝ,
        (∫⁻ B, S.indicator (1 : TauCeti.PosDefMatrix m → ℝ≥0∞)
          (coneConv (orthConj k A) B) ∂ν₂) =
        (∫⁻ B, S.indicator (1 : TauCeti.PosDefMatrix m → ℝ≥0∞)
          (orthConj k (coneConv A B)) ∂ν₂) := fun k ↦ by
      have h_eq : (fun B ↦ S.indicator (1 : TauCeti.PosDefMatrix m → ℝ≥0∞)
          (coneConv (orthConj k A) B)) =
          (fun B ↦ S.indicator (1 : TauCeti.PosDefMatrix m → ℝ≥0∞)
          (orthConj k (coneConv A (orthConj k⁻¹ B)))) := by
        ext B
        rw [coneConv_orthConj_left]
      rw [h_eq]
      have hν₂ : ν₂ = ν₂.map (orthConj k⁻¹) :=
        (map_orthConj_eq_of_isOrthogonallyInvariant hinv₂ k⁻¹).symm
      conv_rhs => rw [hν₂]
      exact (lintegral_map (hmeas_ind.comp ((measurable_orthConj k).comp
        (hconvFn.comp ((measurable_const (a := A)).prodMk measurable_id))))
        (measurable_orthConj k⁻¹)).symm
    simp_rw [hswap_k]
    exact lintegral_lintegral_swap
      ((hmeas_ind.comp hconj_meas).comp
        (measurable_fst.prodMk
          (hconvFn.comp ((measurable_const (a := A)).prodMk measurable_snd)))).aemeasurable
  have h2 : (∫⁻ B, ν₁ {A | (B, A) ∈ convFn ⁻¹' S} ∂ν₂) =
      ∫⁻ B, ∫⁻ A, ∫⁻ k,
        S.indicator (1 : TauCeti.PosDefMatrix m → ℝ≥0∞) (orthConj k (coneConv B A)) ∂γ ∂ν₁ ∂ν₂ := by
    have houter : ∀ B : TauCeti.PosDefMatrix m,
        ν₁ {A | (B, A) ∈ convFn ⁻¹' S} =
        ∫⁻ A, S.indicator (1 : TauCeti.PosDefMatrix m → ℝ≥0∞) (coneConv B A) ∂ν₁ := fun B ↦ by
      calc
        ν₁ {A | (B, A) ∈ convFn ⁻¹' S}
          = ν₁ (Prod.mk B ⁻¹' (convFn ⁻¹' S)) := rfl
        _ = ∫⁻ A, (Prod.mk B ⁻¹' (convFn ⁻¹' S)).indicator 1 A ∂ν₁ :=
            (lintegral_indicator_one (measurable_prodMk_left (hconvFn hS))).symm
        _ = ∫⁻ A, S.indicator (1 : TauCeti.PosDefMatrix m → ℝ≥0∞) (coneConv B A) ∂ν₁ :=
            lintegral_congr fun A ↦ by simp [Set.indicator, convFn]
    simp_rw [houter]
    rw [haar_avg ν₂ (map_orthConj_eq_of_isOrthogonallyInvariant hinv₂)
      (fun B ↦ ∫⁻ A, S.indicator (1 : TauCeti.PosDefMatrix m → ℝ≥0∞) (coneConv B A) ∂ν₁)
      (Measurable.lintegral_prod_right' (hmeas_ind.comp hconvFn))]
    refine lintegral_congr fun B ↦ ?_
    have hswap_k : ∀ k : Matrix.orthogonalGroup (Fin m) ℝ,
        (∫⁻ A, S.indicator (1 : TauCeti.PosDefMatrix m → ℝ≥0∞)
          (coneConv (orthConj k B) A) ∂ν₁) =
        (∫⁻ A, S.indicator (1 : TauCeti.PosDefMatrix m → ℝ≥0∞)
          (orthConj k (coneConv B A)) ∂ν₁) := fun k ↦ by
      have h_eq : (fun A ↦ S.indicator (1 : TauCeti.PosDefMatrix m → ℝ≥0∞)
          (coneConv (orthConj k B) A)) =
          (fun A ↦ S.indicator (1 : TauCeti.PosDefMatrix m → ℝ≥0∞)
          (orthConj k (coneConv B (orthConj k⁻¹ A)))) := by
        ext A
        rw [coneConv_orthConj_left]
      rw [h_eq]
      have hν₁ : ν₁ = ν₁.map (orthConj k⁻¹) :=
        (map_orthConj_eq_of_isOrthogonallyInvariant hinv₁ k⁻¹).symm
      conv_rhs => rw [hν₁]
      exact (lintegral_map (hmeas_ind.comp ((measurable_orthConj k).comp
        (hconvFn.comp ((measurable_const (a := B)).prodMk measurable_id))))
        (measurable_orthConj k⁻¹)).symm
    simp_rw [hswap_k]
    exact lintegral_lintegral_swap
      ((hmeas_ind.comp hconj_meas).comp
        (measurable_fst.prodMk
          (hconvFn.comp ((measurable_const (a := B)).prodMk measurable_snd)))).aemeasurable
  change (∫⁻ A, ν₂ {B | (A, B) ∈ convFn ⁻¹' S} ∂ν₁) =
    (∫⁻ B, ν₁ {A | (B, A) ∈ convFn ⁻¹' S} ∂ν₂)
  rw [h1, h2]
  have h1_symm : (∫⁻ A, ∫⁻ B, ∫⁻ k,
      S.indicator (1 : TauCeti.PosDefMatrix m → ℝ≥0∞) (orthConj k (coneConv A B)) ∂γ ∂ν₂ ∂ν₁) =
      ∫⁻ A, ∫⁻ B, ∫⁻ k,
        S.indicator (1 : TauCeti.PosDefMatrix m → ℝ≥0∞) (orthConj k (coneConv B A)) ∂γ ∂ν₂ ∂ν₁ :=
    lintegral_congr fun A ↦ lintegral_congr fun B ↦ haar_conv_symm hS
  rw [h1_symm]
  refine lintegral_lintegral_swap ?_
  have hm_all : Measurable (fun p : TauCeti.PosDefMatrix m × TauCeti.PosDefMatrix m ↦
      ∫⁻ k, S.indicator (1 : TauCeti.PosDefMatrix m → ℝ≥0∞)
        (orthConj k (coneConv p.2 p.1)) ∂γ) := by
    refine Measurable.lintegral_prod_right'
      (f := fun q : (TauCeti.PosDefMatrix m × TauCeti.PosDefMatrix m) ×
        Matrix.orthogonalGroup (Fin m) ℝ ↦
        S.indicator (1 : TauCeti.PosDefMatrix m → ℝ≥0∞) (orthConj q.2 (coneConv q.1.2 q.1.1))) ?_
    exact (hmeas_ind.comp hconj_meas).comp
      (measurable_snd.prodMk (hconvFn.comp
        ((measurable_snd.comp measurable_fst).prodMk (measurable_fst.comp measurable_fst))))
  exact hm_all.aemeasurable

/-- The cone product `X₁ ∘ X₂` of two independent orthogonally invariant random matrices is
itself orthogonally invariant. -/
theorem isOrthogonallyInvariant_coneConv {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X₁ X₂ : Ω → TauCeti.PosDefMatrix m}
    (hX₁ : Measurable X₁) (hX₂ : Measurable X₂)
    (hindep : IndepFun X₁ X₂ P)
    (hinv₁ : IsOrthogonallyInvariant P X₁) (hinv₂ : IsOrthogonallyInvariant P X₂) :
    IsOrthogonallyInvariant P (fun ω ↦ coneConv (X₁ ω) (X₂ ω)) := by
  rw [isOrthogonallyInvariant_def]
  intro k
  have hmeas : Measurable (fun ω ↦ coneConv (X₁ ω) (X₂ ω)) :=
    measurable_coneConv.comp (hX₁.prodMk hX₂)
  refine ⟨hmeas.aemeasurable, ((measurable_orthConj k).comp hmeas).aemeasurable, ?_⟩
  let ν₁ : Measure (TauCeti.PosDefMatrix m) := P.map X₁
  let ν₂ : Measure (TauCeti.PosDefMatrix m) := P.map X₂
  have hprod : P.map (fun ω ↦ (X₁ ω, X₂ ω)) = ν₁.prod ν₂ :=
    (indepFun_iff_map_prod_eq_prod_map_map hX₁.aemeasurable hX₂.aemeasurable).mp hindep
  have h1 : P.map (fun ω ↦ orthConj k (coneConv (X₁ ω) (X₂ ω))) =
      (ν₁.prod ν₂).map (fun p ↦ orthConj k (coneConv p.1 p.2)) := by
    rw [← hprod]
    exact (Measure.map_map (μ := P)
      ((measurable_orthConj k).comp measurable_coneConv) (hX₁.prodMk hX₂)).symm
  have h2 : P.map (fun ω ↦ coneConv (X₁ ω) (X₂ ω)) =
      (ν₁.prod ν₂).map (fun p ↦ coneConv p.1 p.2) := by
    rw [← hprod]
    exact (Measure.map_map (μ := P) measurable_coneConv (hX₁.prodMk hX₂)).symm
  rw [h1, h2]
  have hmap₁ : ν₁.map (orthConj k⁻¹) = ν₁ := map_orthConj_eq_of_isOrthogonallyInvariant hinv₁ k⁻¹
  have hmap₂ : ν₂.map (orthConj k⁻¹) = ν₂ := map_orthConj_eq_of_isOrthogonallyInvariant hinv₂ k⁻¹
  have hprod_inv : (ν₁.prod ν₂).map (Prod.map (orthConj k⁻¹) (orthConj k⁻¹)) = ν₁.prod ν₂ := by
    rw [← Measure.map_prod_map _ _ (measurable_orthConj k⁻¹) (measurable_orthConj k⁻¹),
      hmap₁, hmap₂]
  have hf : Measurable (fun p : TauCeti.PosDefMatrix m × TauCeti.PosDefMatrix m ↦
      orthConj k (coneConv p.1 p.2)) :=
    (measurable_orthConj k).comp measurable_coneConv
  have hg : Measurable (Prod.map (orthConj k⁻¹) (orthConj k⁻¹)) :=
    (measurable_orthConj k⁻¹).prodMap (measurable_orthConj k⁻¹)
  calc
    (ν₁.prod ν₂).map (fun p ↦ coneConv p.1 p.2)
      = ((ν₁.prod ν₂).map (Prod.map (orthConj k⁻¹) (orthConj k⁻¹))).map
          (fun p ↦ orthConj k (coneConv p.1 p.2)) := by
        rw [Measure.map_map hf hg]
        congr 1
        funext ⟨A, B⟩
        simp [coneConv_orthConj_left, ← orthConj_mul, orthConj_one]
    _ = (ν₁.prod ν₂).map (fun p ↦ orthConj k (coneConv p.1 p.2)) := by
        rw [hprod_inv]

/-- Left-associated `n`-fold cone product `X 0 ∘ X 1 ∘ ⋯ ∘ X (n - 1)` (with `I_m` for `n = 0`). -/
def coneConvProd : ∀ {n : ℕ}, (Fin n → TauCeti.PosDefMatrix m) → TauCeti.PosDefMatrix m
  | 0, _ => posDefOne m
  | 1, X => X 0
  | n + 2, X => coneConv (coneConvProd (fun i : Fin (n + 1) ↦ X i.castSucc)) (X (Fin.last (n + 1)))

@[simp]
theorem coneConvProd_zero (X : Fin 0 → TauCeti.PosDefMatrix m) :
    coneConvProd X = posDefOne m := by
  simp only [coneConvProd]

@[simp]
theorem coneConvProd_one (X : Fin 1 → TauCeti.PosDefMatrix m) :
    coneConvProd X = X 0 := by
  simp only [coneConvProd]

@[simp]
theorem coneConvProd_succ_succ {n : ℕ} (X : Fin (n + 2) → TauCeti.PosDefMatrix m) :
    coneConvProd X =
      coneConv (coneConvProd (fun i : Fin (n + 1) ↦ X i.castSucc)) (X (Fin.last (n + 1))) := by
  simp only [coneConvProd]

/-- Measurability of `coneConvProd`. -/
theorem measurable_coneConvProd :
    ∀ {n : ℕ},
      Measurable (coneConvProd : (Fin n → TauCeti.PosDefMatrix m) → TauCeti.PosDefMatrix m)
  | 0 => measurable_const
  | 1 => measurable_pi_apply 0
  | n + 2 => by
    change Measurable (fun X : Fin (n + 2) → TauCeti.PosDefMatrix m ↦
      coneConv (coneConvProd (fun i : Fin (n + 1) ↦ X (Fin.castSucc i)))
        (X (Fin.last (n + 1))))
    have hproj : Measurable (fun (X : Fin (n + 2) → TauCeti.PosDefMatrix m) (i : Fin (n + 1)) ↦
        X (Fin.castSucc i)) :=
      Measurable.of_eval fun i ↦ measurable_pi_apply (Fin.castSucc i)
    have hc : Measurable
        (coneConvProd : (Fin (n + 1) → TauCeti.PosDefMatrix m) → TauCeti.PosDefMatrix m) :=
      measurable_coneConvProd
    have hhead_comp : Measurable
        (coneConvProd ∘ fun (X : Fin (n + 2) → TauCeti.PosDefMatrix m) (i : Fin (n + 1)) ↦
          X (Fin.castSucc i)) :=
      hc.comp hproj
    have hhead : Measurable (fun X : Fin (n + 2) → TauCeti.PosDefMatrix m ↦
        coneConvProd (fun i : Fin (n + 1) ↦ X (Fin.castSucc i))) :=
      hhead_comp
    have hlast : Measurable (fun X : Fin (n + 2) → TauCeti.PosDefMatrix m ↦
        X (Fin.last (n + 1))) :=
      measurable_pi_apply (Fin.last (n + 1))
    have hpair : Measurable (fun X : Fin (n + 2) → TauCeti.PosDefMatrix m ↦
        (coneConvProd (fun i : Fin (n + 1) ↦ X (Fin.castSucc i)), X (Fin.last (n + 1)))) :=
      hhead.prodMk hlast
    have htot : Measurable ((fun p : TauCeti.PosDefMatrix m × TauCeti.PosDefMatrix m ↦
        coneConv p.1 p.2) ∘ fun X : Fin (n + 2) → TauCeti.PosDefMatrix m ↦
        (coneConvProd (fun i : Fin (n + 1) ↦ X (Fin.castSucc i)), X (Fin.last (n + 1)))) :=
      measurable_coneConv.comp hpair
    exact htot

/-- `coneConvProd` of mutually independent orthogonally invariant random matrices is orthogonally
invariant. -/
theorem isOrthogonallyInvariant_coneConvProd {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] :
    ∀ {n : ℕ} {X : Fin n → Ω → TauCeti.PosDefMatrix m},
      (∀ i, Measurable (X i)) →
      iIndepFun X P →
      (∀ i, IsOrthogonallyInvariant P (X i)) →
      IsOrthogonallyInvariant P (fun ω ↦ coneConvProd (fun i ↦ X i ω))
  | 0, _, _, _, _ => by
    rw [isOrthogonallyInvariant_def]
    intro k
    simp only [coneConvProd_zero, orthConj_posDefOne]
    exact IdentDistrib.refl
      (@measurable_const (TauCeti.PosDefMatrix m) Ω _ _ (posDefOne m)).aemeasurable
  | 1, X, _, _, hinv => hinv 0
  | n + 2, X, hX, hindep, hinv => by
    let Y : Fin (n + 1) → Ω → TauCeti.PosDefMatrix m := fun i ↦ X i.castSucc
    have hY_meas : ∀ i, Measurable (Y i) := fun i ↦ hX i.castSucc
    have hY_indep : iIndepFun Y P :=
      hindep.precomp (@Fin.castSucc_injective (n + 1))
    have hY_inv : ∀ i, IsOrthogonallyInvariant P (Y i) := fun i ↦ hinv i.castSucc
    have hhead_inv : IsOrthogonallyInvariant P (fun ω ↦ coneConvProd (fun i ↦ Y i ω)) :=
      isOrthogonallyInvariant_coneConvProd hY_meas hY_indep hY_inv
    have hhead_meas : Measurable (fun ω ↦ coneConvProd (fun i ↦ Y i ω)) :=
      measurable_coneConvProd.comp (Measurable.of_eval hY_meas)
    have hindep_pair :
        IndepFun (fun ω ↦ coneConvProd (fun i ↦ Y i ω)) (X (Fin.last (n + 1))) P := by
      have hdisj : Disjoint (Finset.image Fin.castSucc Finset.univ) {Fin.last (n + 1)} := by
        rw [Finset.disjoint_singleton_right, Finset.mem_image]
        rintro ⟨i, _, hi⟩
        exact Fin.castSucc_ne_last i hi
      have hindep_fin := hindep.indepFun_finset (Finset.image Fin.castSucc Finset.univ)
        {Fin.last (n + 1)} hdisj hX
      let g1 : (∀ i : Finset.image Fin.castSucc Finset.univ, TauCeti.PosDefMatrix m) →
          TauCeti.PosDefMatrix m := fun f ↦
        coneConvProd (fun i : Fin (n + 1) ↦
          f ⟨i.castSucc, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
      let g2 : (∀ i : ({Fin.last (n + 1)} : Finset (Fin (n + 2))), TauCeti.PosDefMatrix m) →
          TauCeti.PosDefMatrix m := fun f ↦ f ⟨Fin.last (n + 1), Finset.mem_singleton_self _⟩
      have hg1 : Measurable g1 :=
        measurable_coneConvProd.comp (Measurable.of_eval fun _ ↦ measurable_pi_apply _)
      have hg2 : Measurable g2 := measurable_pi_apply _
      exact hindep_fin.comp hg1 hg2
    exact isOrthogonallyInvariant_coneConv hhead_meas (hX (Fin.last (n + 1)))
      hindep_pair hhead_inv (hinv (Fin.last (n + 1)))

/-- Helper: swapping the last two entries `(Fin.last n).castSucc` and `Fin.last (n + 1)`
in `coneConvProd` preserves the distribution. -/
private theorem coneConvProd_swap_last_identDistrib {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {X : Fin (n + 2) → Ω → TauCeti.PosDefMatrix m}
    (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P)
    (hinv : ∀ i, IsOrthogonallyInvariant P (X i)) :
    IdentDistrib
      (fun ω ↦ coneConvProd (fun i ↦ X (Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1)) i) ω))
      (fun ω ↦ coneConvProd (fun i ↦ X i ω)) P P := by
  let τ := Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1))
  cases n with
  | zero =>
    have hsw : (fun ω ↦ coneConvProd (fun i : Fin 2 ↦ X (τ i) ω)) =
        (fun ω ↦ coneConv (X 1 ω) (X 0 ω)) := by
      ext ω
      simp [τ]
    have hid : (fun ω ↦ coneConvProd (fun i : Fin 2 ↦ X i ω)) =
        (fun ω ↦ coneConv (X 0 ω) (X 1 ω)) := by
      ext ω
      simp
    rw [hsw, hid]
    exact coneConv_comm_identDistrib (hX 1) (hX 0)
      ((hindep.indepFun (by decide : (0 : Fin 2) ≠ 1)).symm) (hinv 1) (hinv 0)
  | succ k =>
    let Z : Fin (k + 1) → Ω → TauCeti.PosDefMatrix m := fun i ↦ X i.castSucc.castSucc
    let W : Ω → TauCeti.PosDefMatrix m := fun ω ↦ coneConvProd (fun i ↦ Z i ω)
    let A : Ω → TauCeti.PosDefMatrix m := X (Fin.last (k + 1)).castSucc
    let B : Ω → TauCeti.PosDefMatrix m := X (Fin.last (k + 2))
    have hZ_meas : ∀ i, Measurable (Z i) := fun i ↦ hX i.castSucc.castSucc
    have hZ_indep : iIndepFun Z P :=
      hindep.precomp ((@Fin.castSucc_injective (k + 2)).comp (@Fin.castSucc_injective (k + 1)))
    have hZ_inv : ∀ i, IsOrthogonallyInvariant P (Z i) := fun i ↦ hinv i.castSucc.castSucc
    have hW_meas : Measurable W :=
      measurable_coneConvProd.comp (Measurable.of_eval hZ_meas)
    have hW_inv : IsOrthogonallyInvariant P W :=
      isOrthogonallyInvariant_coneConvProd hZ_meas hZ_indep hZ_inv
    have hA_meas : Measurable A := hX _
    have hB_meas : Measurable B := hX _
    have hA_inv : IsOrthogonallyInvariant P A := hinv _
    have hB_inv : IsOrthogonallyInvariant P B := hinv _
    have h_lhs_eq : (fun ω ↦ coneConvProd (fun i : Fin (k + 3) ↦ X (τ i) ω)) =
        (fun ω ↦ coneConv (coneConv (W ω) (B ω)) (A ω)) := by
      ext ω
      simp only [coneConvProd_succ_succ]
      have hZ_eq : (fun i : Fin (k + 1) ↦ X (τ i.castSucc.castSucc) ω) =
          (fun i : Fin (k + 1) ↦ Z i ω) := by
        funext i
        have hne1 : i.castSucc.castSucc ≠ (Fin.last (k + 1)).castSucc := by
          intro h
          have := congrArg Fin.val h
          simp at this
          omega
        have hne2 : i.castSucc.castSucc ≠ Fin.last (k + 2) := by
          intro h
          have := congrArg Fin.val h
          simp at this
          omega
        simp [Z, τ, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
      have hB_eq : X (τ (Fin.last (k + 1)).castSucc) ω = B ω := by simp [B, τ]
      have hA_eq : X (τ (Fin.last (k + 2))) ω = A ω := by simp [A, τ]
      rw [hZ_eq, hB_eq, hA_eq]
    have h_rhs_eq : (fun ω ↦ coneConvProd (fun i : Fin (k + 3) ↦ X i ω)) =
        (fun ω ↦ coneConv (coneConv (W ω) (A ω)) (B ω)) := by
      ext ω
      simp [W, Z, A, B]
    rw [h_lhs_eq, h_rhs_eq]
    have hdisj_WAB :
        Disjoint (Finset.image (fun i : Fin (k + 1) ↦ i.castSucc.castSucc) Finset.univ)
          {(Fin.last (k + 1)).castSucc, Fin.last (k + 2)} := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨i, _, rfl⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx2
      rcases hx2 with h1 | h2
      · have := congrArg Fin.val h1; simp at this; omega
      · have := congrArg Fin.val h2; simp at this; omega
    have hindep_W_AB : IndepFun W (fun ω ↦ (A ω, B ω)) P := by
      have hf := hindep.indepFun_finset
        (Finset.image (fun i : Fin (k + 1) ↦ i.castSucc.castSucc) Finset.univ)
        {(Fin.last (k + 1)).castSucc, Fin.last (k + 2)} hdisj_WAB hX
      let g1 : (∀ i : Finset.image (fun i : Fin (k + 1) ↦ i.castSucc.castSucc) Finset.univ,
          TauCeti.PosDefMatrix m) → TauCeti.PosDefMatrix m := fun f ↦
        coneConvProd (fun i : Fin (k + 1) ↦
          f ⟨i.castSucc.castSucc, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
      let g2 : (∀ i : ({(Fin.last (k + 1)).castSucc, Fin.last (k + 2)} : Finset (Fin (k + 3))),
          TauCeti.PosDefMatrix m) → TauCeti.PosDefMatrix m × TauCeti.PosDefMatrix m := fun f ↦
        (f ⟨(Fin.last (k + 1)).castSucc, by simp⟩, f ⟨Fin.last (k + 2), by simp⟩)
      have hg1 : Measurable g1 :=
        measurable_coneConvProd.comp (Measurable.of_eval fun _ ↦ measurable_pi_apply _)
      have hg2 : Measurable g2 :=
        (measurable_pi_apply _).prodMk (measurable_pi_apply _)
      exact hf.comp hg1 hg2
    have hindep_A_B : IndepFun A B P :=
      hindep.indepFun (by simp [Fin.ext_iff])
    have hindep_WB_A : IndepFun (fun ω ↦ (W ω, B ω)) A P := by
      have hdisj : Disjoint
          (insert (Fin.last (k + 2))
            (Finset.image (fun i : Fin (k + 1) ↦ i.castSucc.castSucc) Finset.univ))
          {(Fin.last (k + 1)).castSucc} := by
        rw [Finset.disjoint_singleton_right, Finset.mem_insert, Finset.mem_image]
        rintro (h1 | ⟨i, _, h2⟩)
        · have := congrArg Fin.val h1; simp at this
        · have := congrArg Fin.val h2; simp at this; omega
      have hf := hindep.indepFun_finset _ _ hdisj hX
      exact hf.comp
        ((measurable_coneConvProd.comp (Measurable.of_eval fun i ↦
            measurable_pi_apply ⟨i.castSucc.castSucc, Finset.mem_insert_of_mem
              (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩)).prodMk
          (measurable_pi_apply ⟨Fin.last (k + 2), Finset.mem_insert_self _ _⟩))
        (measurable_pi_apply ⟨(Fin.last (k + 1)).castSucc, Finset.mem_singleton_self _⟩)
    have hindep_WA_B : IndepFun (fun ω ↦ (W ω, A ω)) B P := by
      have hdisj : Disjoint
          (insert (Fin.last (k + 1)).castSucc
            (Finset.image (fun i : Fin (k + 1) ↦ i.castSucc.castSucc) Finset.univ))
          {Fin.last (k + 2)} := by
        rw [Finset.disjoint_singleton_right, Finset.mem_insert, Finset.mem_image]
        rintro (h1 | ⟨i, _, h2⟩)
        · have := congrArg Fin.val h1; simp at this
        · have := congrArg Fin.val h2; simp at this; omega
      have hf := hindep.indepFun_finset _ _ hdisj hX
      exact hf.comp
        ((measurable_coneConvProd.comp (Measurable.of_eval fun i ↦
            measurable_pi_apply ⟨i.castSucc.castSucc, Finset.mem_insert_of_mem
              (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩)).prodMk
          (measurable_pi_apply ⟨(Fin.last (k + 1)).castSucc, Finset.mem_insert_self _ _⟩))
        (measurable_pi_apply ⟨Fin.last (k + 2), Finset.mem_singleton_self _⟩)
    have step1 := coneConv_assoc_identDistrib hW_meas hB_meas hA_meas hindep_WB_A hA_inv
    have step2 : IdentDistrib (fun ω ↦ coneConv (W ω) (coneConv (B ω) (A ω)))
        (fun ω ↦ coneConv (W ω) (coneConv (A ω) (B ω))) P P := by
      have hBA_AB := coneConv_comm_identDistrib hB_meas hA_meas hindep_A_B.symm hB_inv hA_inv
      have hpair : IdentDistrib (fun ω ↦ (W ω, coneConv (B ω) (A ω)))
          (fun ω ↦ (W ω, coneConv (A ω) (B ω))) P P := by
        have hind1 : IndepFun W (fun ω ↦ coneConv (B ω) (A ω)) P :=
          hindep_W_AB.comp measurable_id
            (measurable_coneConv.comp (measurable_snd.prodMk measurable_fst))
        have hind2 : IndepFun W (fun ω ↦ coneConv (A ω) (B ω)) P :=
          hindep_W_AB.comp measurable_id measurable_coneConv
        refine ⟨(hW_meas.prodMk (measurable_coneConv.comp (hB_meas.prodMk hA_meas))).aemeasurable,
          (hW_meas.prodMk (measurable_coneConv.comp (hA_meas.prodMk hB_meas))).aemeasurable, ?_⟩
        have hmap1 := (indepFun_iff_map_prod_eq_prod_map_map hW_meas.aemeasurable
          (measurable_coneConv.comp (hB_meas.prodMk hA_meas)).aemeasurable).mp hind1
        have hmap2 := (indepFun_iff_map_prod_eq_prod_map_map hW_meas.aemeasurable
          (measurable_coneConv.comp (hA_meas.prodMk hB_meas)).aemeasurable).mp hind2
        change Measure.map (fun ω ↦ (W ω, ((fun p ↦ coneConv p.1 p.2) ∘ fun a ↦ (B a, A a)) ω)) P =
          Measure.map (fun ω ↦ (W ω, ((fun p ↦ coneConv p.1 p.2) ∘ fun a ↦ (A a, B a)) ω)) P
        rw [hmap1, hmap2]
        congr 1
        exact hBA_AB.map_eq
      exact hpair.comp measurable_coneConv
    have step3 := (coneConv_assoc_identDistrib hW_meas hA_meas hB_meas hindep_WA_B hB_inv).symm
    exact (step1.trans step2).trans step3

/-- **Lemma 2.2 (permutation invariance)**: If `X₁, …, Xₙ ∈ 𝒫_m`
are mutually independent and orthogonally invariant, then for every permutation `τ ∈ Sₙ`,
`X_{τ(1)} ∘ ⋯ ∘ X_{τ(n)} ≟ X₁ ∘ ⋯ ∘ Xₙ` in distribution. -/
theorem coneConvProd_perm_identDistrib {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] :
    ∀ {n : ℕ} {X : Fin n → Ω → TauCeti.PosDefMatrix m} (τ : Equiv.Perm (Fin n)),
      (∀ i, Measurable (X i)) →
      iIndepFun X P →
      (∀ i, IsOrthogonallyInvariant P (X i)) →
      IdentDistrib (fun ω ↦ coneConvProd (fun i ↦ X (τ i) ω))
        (fun ω ↦ coneConvProd (fun i ↦ X i ω)) P P
  | 0, _, _, _, _, _ => IdentDistrib.refl measurable_const.aemeasurable
  | 1, X, τ, hX, _, _ => by
    have h0 : τ 0 = 0 := Subsingleton.elim _ _
    simp [h0, IdentDistrib.refl (hX 0).aemeasurable]
  | n + 2, X, τ, hX, hindep, hinv => by
    let d : Fin (n + 2) := Fin.last (n + 1)
    let c : Fin (n + 2) := (Fin.last n).castSucc
    have hcd : c ≠ d := by simp [c, d, Fin.ext_iff]
    have h_fix_last : ∀ {W : Fin (n + 2) → Ω → TauCeti.PosDefMatrix m}
        (τ₀ : Equiv.Perm (Fin (n + 2))),
        (∀ i, Measurable (W i)) → iIndepFun W P → (∀ i, IsOrthogonallyInvariant P (W i)) →
        τ₀ d = d →
        IdentDistrib (fun ω ↦ coneConvProd (fun i ↦ W (τ₀ i) ω))
          (fun ω ↦ coneConvProd (fun i ↦ W i ω)) P P := by
      intro W τ₀ hW hindW hinvW hτ₀d
      let ρ : Equiv.Perm (Fin (n + 1)) :=
        { toFun := fun i ↦ ⟨(τ₀ i.castSucc).val, by
            have hne : τ₀ i.castSucc ≠ d := fun heq ↦
              Fin.castSucc_ne_last i (τ₀.injective (heq.trans hτ₀d.symm))
            have hlt := (τ₀ i.castSucc).isLt
            have hne_val : (τ₀ i.castSucc).val ≠ n + 1 := fun hv ↦ hne (Fin.ext hv)
            omega⟩
          invFun := fun i ↦ ⟨(τ₀.symm i.castSucc).val, by
            have hd_symm : τ₀.symm d = d := τ₀.injective (by simp [hτ₀d])
            have hne : τ₀.symm i.castSucc ≠ d := fun heq ↦
              Fin.castSucc_ne_last i (τ₀.symm.injective (heq.trans hd_symm.symm))
            have hlt := (τ₀.symm i.castSucc).isLt
            have hne_val : (τ₀.symm i.castSucc).val ≠ n + 1 := fun hv ↦ hne (Fin.ext hv)
            omega⟩
          left_inv := fun i ↦ by ext; simp
          right_inv := fun i ↦ by ext; simp }
      have hρ_cast : ∀ i : Fin (n + 1), (ρ i).castSucc = τ₀ i.castSucc := fun i ↦ by
        ext; rfl
      have hhead : IdentDistrib
          (fun ω ↦ coneConvProd (fun i : Fin (n + 1) ↦ W (τ₀ i.castSucc) ω))
          (fun ω ↦ coneConvProd (fun i : Fin (n + 1) ↦ W i.castSucc ω)) P P := by
        simp_rw [← hρ_cast]
        exact coneConvProd_perm_identDistrib ρ
          (fun i ↦ hW i.castSucc) (hindW.precomp (@Fin.castSucc_injective (n + 1)))
          (fun i ↦ hinvW i.castSucc)
      have hdisj : Disjoint (Finset.image Fin.castSucc Finset.univ) {d} := by
        rw [Finset.disjoint_singleton_right, Finset.mem_image]
        rintro ⟨i, _, hi⟩
        exact Fin.castSucc_ne_last i hi
      have hind_base : IndepFun
          (fun ω ↦ coneConvProd (fun i : Fin (n + 1) ↦ W i.castSucc ω)) (W d) P := by
        have hf := hindW.indepFun_finset _ _ hdisj hW
        exact hf.comp
          (measurable_coneConvProd.comp (Measurable.of_eval fun i ↦
            measurable_pi_apply ⟨i.castSucc, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩))
          (measurable_pi_apply ⟨d, Finset.mem_singleton_self _⟩)
      have hind_perm : IndepFun
          (fun ω ↦ coneConvProd (fun i : Fin (n + 1) ↦ W (τ₀ i.castSucc) ω)) (W d) P := by
        have hdisj' : Disjoint
            (Finset.image (fun i : Fin (n + 1) ↦ τ₀ i.castSucc) Finset.univ) {d} := by
          rw [Finset.disjoint_singleton_right, Finset.mem_image]
          rintro ⟨i, _, hi⟩
          exact Fin.castSucc_ne_last i (τ₀.injective (hi.trans hτ₀d.symm))
        have hf := hindW.indepFun_finset _ _ hdisj' hW
        exact hf.comp
          (measurable_coneConvProd.comp (Measurable.of_eval fun i ↦
            measurable_pi_apply ⟨τ₀ i.castSucc, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩))
          (measurable_pi_apply ⟨d, Finset.mem_singleton_self _⟩)
      have hm1 : Measurable (fun ω ↦ coneConvProd (fun i : Fin (n + 1) ↦ W (τ₀ i.castSucc) ω)) :=
        measurable_coneConvProd.comp (Measurable.of_eval fun i ↦ hW _)
      have hm2 : Measurable (fun ω ↦ coneConvProd (fun i : Fin (n + 1) ↦ W i.castSucc ω)) :=
        measurable_coneConvProd.comp (Measurable.of_eval fun i ↦ hW _)
      have hpair : IdentDistrib
          (fun ω ↦ (coneConvProd (fun i : Fin (n + 1) ↦ W (τ₀ i.castSucc) ω), W d ω))
          (fun ω ↦ (coneConvProd (fun i : Fin (n + 1) ↦ W i.castSucc ω), W d ω)) P P := by
        refine ⟨(hm1.prodMk (hW d)).aemeasurable, (hm2.prodMk (hW d)).aemeasurable, ?_⟩
        have hmap1 := (indepFun_iff_map_prod_eq_prod_map_map
          hm1.aemeasurable (hW d).aemeasurable).mp hind_perm
        have hmap2 := (indepFun_iff_map_prod_eq_prod_map_map
          hm2.aemeasurable (hW d).aemeasurable).mp hind_base
        rw [hmap1, hmap2, hhead.map_eq]
      have hcomp := hpair.comp measurable_coneConv
      have heqL : (fun ω ↦ coneConvProd (fun i ↦ W (τ₀ i) ω)) =
          (fun ω ↦ coneConv (coneConvProd (fun i : Fin (n + 1) ↦ W (τ₀ i.castSucc) ω))
            (W d ω)) := by
        ext ω
        simp [coneConvProd_succ_succ, d, hτ₀d]
      rw [heqL]
      exact hcomp
    have h_swap_last : ∀ (k : Fin (n + 2)),
        IdentDistrib (fun ω ↦ coneConvProd (fun i ↦ X (Equiv.swap k d i) ω))
          (fun ω ↦ coneConvProd (fun i ↦ X i ω)) P P := by
      intro k
      by_cases hkd : k = d
      · subst hkd
        simp only [Equiv.swap_self, Equiv.refl_apply]
        exact IdentDistrib.refl
          (measurable_coneConvProd.comp (Measurable.of_eval hX)).aemeasurable
      · by_cases hck : c = k
        · subst hck
          exact coneConvProd_swap_last_identDistrib hX hindep hinv
        · let η : Equiv.Perm (Fin (n + 2)) := Equiv.swap c k
          have hηd : η d = d := Equiv.swap_apply_of_ne_of_ne (Ne.symm hcd) (Ne.symm hkd)
          have hηinv_d : η⁻¹ d = d := η.injective (by simp [hηd])
          have hconj : Equiv.swap k d = η * Equiv.swap c d * η⁻¹ := by
            ext x
            simp only [η, Equiv.Perm.mul_apply, Equiv.swap_inv, Equiv.swap_apply_def]
            split_ifs <;> simp_all [Ne.symm hcd, Ne.symm hkd, Ne.symm hck]
          let Xη : Fin (n + 2) → Ω → TauCeti.PosDefMatrix m := fun i ↦ X (η i)
          have hXη_meas : ∀ i, Measurable (Xη i) := fun i ↦ hX (η i)
          have hXη_indep : iIndepFun Xη P := hindep.precomp η.injective
          have hXη_inv : ∀ i, IsOrthogonallyInvariant P (Xη i) := fun i ↦ hinv (η i)
          let Xη_sw : Fin (n + 2) → Ω → TauCeti.PosDefMatrix m :=
            fun i ↦ Xη (Equiv.swap c d i)
          have hXη_sw_meas : ∀ i, Measurable (Xη_sw i) := fun i ↦ hXη_meas _
          have hXη_sw_indep : iIndepFun Xη_sw P :=
            hXη_indep.precomp (Equiv.swap c d).injective
          have hXη_sw_inv : ∀ i, IsOrthogonallyInvariant P (Xη_sw i) := fun i ↦ hXη_inv _
          have s1 : IdentDistrib (fun ω ↦ coneConvProd (fun i ↦ X (Equiv.swap k d i) ω))
              (fun ω ↦ coneConvProd (fun i ↦ Xη_sw i ω)) P P := by
            have heq : (fun ω ↦ coneConvProd (fun i ↦ X (Equiv.swap k d i) ω)) =
                (fun ω ↦ coneConvProd (fun i ↦ Xη_sw (η⁻¹ i) ω)) := by
              ext ω
              simp [Xη_sw, Xη, hconj, Equiv.Perm.mul_apply]
            rw [heq]
            exact h_fix_last η⁻¹ hXη_sw_meas hXη_sw_indep hXη_sw_inv hηinv_d
          have s2 : IdentDistrib (fun ω ↦ coneConvProd (fun i ↦ Xη_sw i ω))
              (fun ω ↦ coneConvProd (fun i ↦ Xη i ω)) P P :=
            coneConvProd_swap_last_identDistrib hXη_meas hXη_indep hXη_inv
          have s3 : IdentDistrib (fun ω ↦ coneConvProd (fun i ↦ Xη i ω))
              (fun ω ↦ coneConvProd (fun i ↦ X i ω)) P P :=
            h_fix_last η hX hindep hinv hηd
          exact (s1.trans s2).trans s3
    let k := τ d
    let τ₀ : Equiv.Perm (Fin (n + 2)) := Equiv.swap k d * τ
    have hτ₀d : τ₀ d = d := by simp [τ₀, k]
    have hτ_decomp : τ = Equiv.swap k d * τ₀ := by
      simp [τ₀, ← mul_assoc]
    let Xsw : Fin (n + 2) → Ω → TauCeti.PosDefMatrix m := fun i ↦ X (Equiv.swap k d i)
    have hXsw_meas : ∀ i, Measurable (Xsw i) := fun i ↦ hX _
    have hXsw_indep : iIndepFun Xsw P := hindep.precomp (Equiv.swap k d).injective
    have hXsw_inv : ∀ i, IsOrthogonallyInvariant P (Xsw i) := fun i ↦ hinv _
    have stepA : IdentDistrib (fun ω ↦ coneConvProd (fun i ↦ X (τ i) ω))
        (fun ω ↦ coneConvProd (fun i ↦ Xsw i ω)) P P := by
      have heq : (fun ω ↦ coneConvProd (fun i ↦ X (τ i) ω)) =
          (fun ω ↦ coneConvProd (fun i ↦ Xsw (τ₀ i) ω)) := by
        ext ω
        simp [Xsw, hτ_decomp]
      rw [heq]
      exact h_fix_last τ₀ hXsw_meas hXsw_indep hXsw_inv hτ₀d
    exact stepA.trans (h_swap_last k)

end Papers.arxiv_2206_10138
