module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter G. Casazza, Laura De Carli, Tin T.
   Tran, "Piecewise scalable frames", arXiv:2203.12678, https://arxiv.org/abs/2203.12678, DOI:
   https://doi.org/10.1016/j.laa.2024.04.008. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_12678.Characterizations

/-!
# Standard Piecewise Scalable Frames and Unitary Invariance

Standard piecewise scalable finite frames on `EuclideanSpace 𝕜 (Fin n)` and unitary invariance of
piecewise scalability on Hilbert spaces under standard Lean axioms: `IsStandardPiecewiseScalable`,
prefix-projection span identities and three-way Parseval and row-orthogonality characterizations,
explicit `ℝ⁴` and positive-octant `ℝⁿ` (`n ≥ 3`) counterexamples, intertwining preservation with
identical scaling constants, unitary invariance, equal-rank unitary transitivity in finite
dimensions, and unitary reduction on `EuclideanSpace 𝕜 (Fin n)` to prefix canonical projections.

## Main declarations

- **Standard piecewise scalable frames**: `IsStandardPiecewiseScalable`,
  `isStandardPiecewiseScalable_def`, `isStandardPiecewiseScalable_iff`,
  `IsStandardPiecewiseScalable.isPiecewiseScalable`, `IsStandardPiecewiseScalable.isFrame`,
  `IsPiecewiseScalableWith.isStandardPiecewiseScalable_of_prefix`.
- **Prefix-projection characterizations**: `span_range_canonicalProjPrefix_eq`,
  `span_range_one_sub_canonicalProjPrefix_eq`,
  `sum_canonicalProjPrefix_mul_eq_zero_iff_row_orthog`,
  `isParseval_canonicalProjPrefix_iff_coord_orthog`, `exists_isParseval_canonicalProjPrefix_tfae`,
  `isPiecewiseScalableWith_canonicalProjPrefix_iff_coord_orthog`,
  `isPiecewiseScalableWith_canonicalProjPrefix_iff_sum_inner_eq_zero`.
- **Counterexamples**: `exampleE3Frame`, `isFrame_exampleE3Frame`,
  `isParseval_exampleE3Frame_projPrefix_two`, `isParseval_exampleE3Frame_one_sub_projPrefix_two`,
  `not_isFrame_exampleE3Frame_scaled_sum`, `not_isParseval_exampleE3Frame_projPrefix_two`,
  `not_isPiecewiseScalableWith_exampleE3Frame`, `exampleE3_scaled_span_counterexample`,
  `not_isScalable_projToRange_canonicalProj_of_pos`,
  `not_isScalable_projToRange_canonicalProj_or_one_sub_of_pos`,
  `not_isStandardPiecewiseScalable_of_pos`, `positiveOctantBasisFinThree`,
  `positiveOctantBasisFinThree_pos`, `isFrame_positiveOctantBasisFinThree`,
  `not_isStandardPiecewiseScalable_positiveOctantBasisFinThree`.
- **Unitary invariance & reduction**: `isParseval_piecewise_comp_linearIsometryEquiv_iff`,
  `isPiecewiseScalableWith_comp_linearIsometryEquiv_iff`,
  `isPiecewiseScalableWith_comp_unitary_iff`, `isPiecewiseScalable_comp_linearIsometryEquiv_iff`,
  `isPiecewiseScalable_comp_unitary_iff`, `exists_linearIsometryEquiv_intertwine_of_finrank_eq`,
  `IsPiecewiseScalableWith.exists_linearIsometryEquiv_of_finrank_eq`,
  `IsPiecewiseScalableWith.exists_unitary_of_finrank_eq`,
  `isPiecewiseScalable_iff_exists_linearIsometryEquiv_canonicalProjPrefix`,
  `isPiecewiseScalable_iff_exists_unitary_canonicalProjPrefix`,
  `isPiecewiseScalable_iff_exists_linearIsometryEquiv_standard`.

## Source correspondence

Corresponds to Peter G. Casazza, Laura De Carli, and Tin T. Tran, *Piecewise scalable frames*,
`arXiv:2203.12678` (`main.tex`), Section 3 (`lines 423–545`):
Definition , Theorem , Examples  and
, Lemma , Theorem , and Corollary .

## Formalization Notes

In Theorem 3.2 (, `lines 448–457` of `arXiv:2203.12678`), conditions
`(2)(a)` and `(3)(a)` state that `{a_i y_i}` and `{b_i z_i}` are Parseval frames for "their span",
and line 449 writes `k + 1 ≤ ℓ ≤ m`. Since Theorem 3.2 reformulates Theorem
 for `P = Π_{[k]}` (`line 439`), the intended subspaces in `(2)(a)` and
`(3)(a)` are the unscaled projected subspaces `ran Π_{[k]} = span {y_i}` and
`ran (I - Π_{[k]}) = span {z_i}` (`span_range_canonicalProjPrefix_eq`,
`span_range_one_sub_canonicalProjPrefix_eq`), and the row bound in `(2)(b)` is `k + 1 ≤ ℓ ≤ n`
(`line 453`). Under the literal scaled spans `span {a_i y_i}` and `span {b_i z_i}`, vanishing
weights shrink the spans and break `(2) → (1)` and `(3) → (1)`, as witnessed with nontrivial
scaled spans on `exampleE3Frame` (`k = 2`, `a = ![1, 0, 0, 0]`, `b = ![0, 0, 1, 0]`) in
`exampleE3_scaled_span_counterexample`.
-/

public section
noncomputable section

namespace Papers.arxiv_2203_12678

open ContinuousLinearMap FiniteFrame
open Module (finrank)
open scoped InnerProductSpace InnerProduct

/-! ### Standard Piecewise Scalable Frames -/

/-- A finite family `Φ : ι → EuclideanSpace 𝕜 (Fin n)` is **standard piecewise scalable** over `𝕜`
if it is piecewise scalable with respect to some `canonicalProj 𝕜 J` (`J : Finset (Fin n)`). -/
def IsStandardPiecewiseScalable (𝕜 : Type*) {n : ℕ} {ι : Type*} [RCLike 𝕜] [Fintype ι]
    (Φ : ι → EuclideanSpace 𝕜 (Fin n)) : Prop :=
  ∃ J : Finset (Fin n), IsPiecewiseScalableWith 𝕜 (canonicalProj 𝕜 J) Φ

/-- Definitional equation for `IsStandardPiecewiseScalable`. -/
theorem isStandardPiecewiseScalable_def (𝕜 : Type*) {n : ℕ} {ι : Type*} [RCLike 𝕜] [Fintype ι]
    (Φ : ι → EuclideanSpace 𝕜 (Fin n)) :
    IsStandardPiecewiseScalable 𝕜 Φ =
      ∃ J : Finset (Fin n), IsPiecewiseScalableWith 𝕜 (canonicalProj 𝕜 J) Φ := by rfl

@[simp, grind =]
theorem isStandardPiecewiseScalable_iff {𝕜 : Type*} {n : ℕ} {ι : Type*} [RCLike 𝕜] [Fintype ι]
    {Φ : ι → EuclideanSpace 𝕜 (Fin n)} :
    IsStandardPiecewiseScalable 𝕜 Φ ↔
      ∃ J : Finset (Fin n), IsPiecewiseScalableWith 𝕜 (canonicalProj 𝕜 J) Φ := by rfl

/-- Every standard piecewise scalable family is piecewise scalable. -/
theorem IsStandardPiecewiseScalable.isPiecewiseScalable {𝕜 : Type*} {n : ℕ} {ι : Type*}
    [RCLike 𝕜] [Fintype ι] {Φ : ι → EuclideanSpace 𝕜 (Fin n)}
    (h : IsStandardPiecewiseScalable 𝕜 Φ) : IsPiecewiseScalable 𝕜 Φ :=
  let ⟨_, hJ⟩ := h; hJ.isPiecewiseScalable

/-- Every standard piecewise scalable family is a finite frame. -/
theorem IsStandardPiecewiseScalable.isFrame {𝕜 : Type*} {n : ℕ} {ι : Type*} [RCLike 𝕜]
    [Fintype ι] {Φ : ι → EuclideanSpace 𝕜 (Fin n)} (h : IsStandardPiecewiseScalable 𝕜 Φ) :
    IsFrame 𝕜 Φ := h.isPiecewiseScalable.isFrame

/-- `canonicalProjPrefix 𝕜 k`-piecewise scalability implies standard piecewise scalability. -/
theorem IsPiecewiseScalableWith.isStandardPiecewiseScalable_of_prefix {𝕜 : Type*} {n k : ℕ}
    {ι : Type*} [RCLike 𝕜] [Fintype ι] {Φ : ι → EuclideanSpace 𝕜 (Fin n)}
    (h : IsPiecewiseScalableWith 𝕜 (canonicalProjPrefix 𝕜 k) Φ) :
    IsStandardPiecewiseScalable 𝕜 Φ := by rw [canonicalProjPrefix_def] at h; exact ⟨_, h⟩

/-! ### Prefix-Projection Characterizations on `EuclideanSpace ℝ (Fin n)` -/

section PrefixCharacterizations

variable {n m : ℕ}

private lemma span_range_proj_eq_range {Φ : Fin m → EuclideanSpace ℝ (Fin n)} (hΦ : IsFrame ℝ Φ)
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    Submodule.span ℝ (Set.range fun i ↦ L (Φ i)) = LinearMap.range L.toLinearMap := by
  have hcomp : (Set.range fun i ↦ L (Φ i)) = L.toLinearMap '' Set.range Φ := by ext; simp
  rw [hcomp, ← LinearMap.map_span, isFrame_iff_span_range_eq_top.mp hΦ, ← LinearMap.range_eq_map]

/-- For a finite frame `Φ`, `span {Π_{[k]} (Φ i)} = LinearMap.range (canonicalProjPrefix ℝ k)`. -/
theorem span_range_canonicalProjPrefix_eq {Φ : Fin m → EuclideanSpace ℝ (Fin n)}
    (hΦ : IsFrame ℝ Φ) (k : ℕ) :
    Submodule.span ℝ (Set.range fun i ↦ canonicalProjPrefix ℝ k (Φ i)) =
      LinearMap.range (canonicalProjPrefix ℝ (n := n) k).toLinearMap :=
  span_range_proj_eq_range hΦ (canonicalProjPrefix ℝ k)

/-- For a finite frame `Φ`, `span {(1 - Π_{[k]}) (Φ i)} = LinearMap.range (1 - Π_{[k]})`. -/
theorem span_range_one_sub_canonicalProjPrefix_eq {Φ : Fin m → EuclideanSpace ℝ (Fin n)}
    (hΦ : IsFrame ℝ Φ) (k : ℕ) :
    Submodule.span ℝ (Set.range fun i ↦ (1 - canonicalProjPrefix ℝ k) (Φ i)) =
      LinearMap.range (1 - canonicalProjPrefix ℝ (n := n) k).toLinearMap :=
  span_range_proj_eq_range hΦ (1 - canonicalProjPrefix ℝ k)

private lemma one_sub_canonicalProjPrefix_apply {𝕜 : Type*} [RCLike 𝕜] (k : ℕ)
    (x : EuclideanSpace 𝕜 (Fin n)) (j : Fin n) :
    (1 - canonicalProjPrefix 𝕜 k) x j = if j.val < k then 0 else x j := by
  rw [canonicalProjPrefix_def, one_sub_canonicalProj_apply]; simp

private lemma forall_colMatrix_prefix_eq_zero_iff_coord_orthog (k : ℕ) (a b : Fin m → ℝ)
    (Φ : Fin m → EuclideanSpace ℝ (Fin n)) :
    (∀ j ℓ : Fin n, ∑ i : Fin m,
        colMatrix (fun i ↦ a i • canonicalProjPrefix ℝ k (Φ i)) j i *
          colMatrix (fun i ↦ b i • (1 - canonicalProjPrefix ℝ k) (Φ i)) ℓ i = 0) ↔
      ∀ j ℓ : Fin n, j.val < k → k ≤ ℓ.val → ∑ i : Fin m,
        a i * canonicalProjPrefix ℝ k (Φ i) j *
          (b i * (1 - canonicalProjPrefix ℝ k) (Φ i) ℓ) = 0 := by
  refine ⟨fun hall j ℓ _ _ ↦ by
    simpa only [colMatrix_apply, PiLp.smul_apply, smul_eq_mul] using hall j ℓ, fun hlt j ℓ ↦ ?_⟩
  by_cases hj : j.val < k
  · by_cases hℓ : k ≤ ℓ.val
    · simpa only [colMatrix_apply, PiLp.smul_apply, smul_eq_mul] using hlt j ℓ hj hℓ
    · exact Finset.sum_eq_zero fun i _ ↦ by
        simp only [colMatrix_apply, PiLp.smul_apply, smul_eq_mul,
          one_sub_canonicalProjPrefix_apply, not_le.mp hℓ, ↓reduceIte, mul_zero]
  · exact Finset.sum_eq_zero fun i _ ↦ by simp [colMatrix_apply, hj]

/-- Equivalence between cross-coordinate orthogonality for `canonicalProjPrefix ℝ k` and
orthogonality of row `j` (`j.val < k`) with row `ℓ` (`k ≤ ℓ.val`) of the combined matrix. -/
theorem sum_canonicalProjPrefix_mul_eq_zero_iff_row_orthog (k : ℕ) (a b : Fin m → ℝ)
    (Φ : Fin m → EuclideanSpace ℝ (Fin n)) :
    (∀ j ℓ : Fin n, j.val < k → k ≤ ℓ.val → ∑ i : Fin m,
        a i * canonicalProjPrefix ℝ k (Φ i) j *
          (b i * (1 - canonicalProjPrefix ℝ k) (Φ i) ℓ) = 0) ↔
      ∀ j ℓ : Fin n, j.val < k → k ≤ ℓ.val → ∑ i : Fin m,
        colMatrix (fun i ↦ a i • canonicalProjPrefix ℝ k (Φ i) +
            b i • (1 - canonicalProjPrefix ℝ k) (Φ i)) j i *
          colMatrix (fun i ↦ a i • canonicalProjPrefix ℝ k (Φ i) +
            b i • (1 - canonicalProjPrefix ℝ k) (Φ i)) ℓ i = 0 := by
  refine forall_congr' fun j ↦ forall_congr' fun ℓ ↦ imp_congr_right fun hj ↦
    imp_congr_right fun hℓ ↦ ?_
  have heq : ∑ i : Fin m, a i * canonicalProjPrefix ℝ k (Φ i) j *
        (b i * (1 - canonicalProjPrefix ℝ k) (Φ i) ℓ) =
      ∑ i : Fin m, colMatrix (fun i ↦ a i • canonicalProjPrefix ℝ k (Φ i) +
          b i • (1 - canonicalProjPrefix ℝ k) (Φ i)) j i *
        colMatrix (fun i ↦ a i • canonicalProjPrefix ℝ k (Φ i) +
          b i • (1 - canonicalProjPrefix ℝ k) (Φ i)) ℓ i :=
    Finset.sum_congr rfl fun i _ ↦ by
      have hz_j : (1 - canonicalProjPrefix ℝ k) (Φ i) j = 0 := by
        rw [one_sub_canonicalProjPrefix_apply]; simp [hj]
      have hy_ℓ : canonicalProjPrefix ℝ k (Φ i) ℓ = 0 := canonicalProjPrefix_apply_of_le (Φ i) hℓ
      simp only [colMatrix_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hz_j, hy_ℓ,
        mul_zero, add_zero, zero_add]
  rw [heq]

/-- **Fixed-scaling prefix-projection Parseval characterization (coordinate form).** -/
theorem isParseval_canonicalProjPrefix_iff_coord_orthog (k : ℕ) (a b : Fin m → ℝ)
    (Φ : Fin m → EuclideanSpace ℝ (Fin n)) :
    IsParseval ℝ (fun i ↦ a i • canonicalProjPrefix ℝ k (Φ i) +
        b i • (1 - canonicalProjPrefix ℝ k) (Φ i)) ↔
      IsParseval ℝ (fun i ↦ a i • projToRange (canonicalProjPrefix ℝ k) (Φ i)) ∧
        IsParseval ℝ (fun i ↦ b i • projToRange (1 - canonicalProjPrefix ℝ k) (Φ i)) ∧
        ∀ j ℓ : Fin n, j.val < k → k ≤ ℓ.val → ∑ i : Fin m,
          a i * canonicalProjPrefix ℝ k (Φ i) j *
            (b i * (1 - canonicalProjPrefix ℝ k) (Φ i) ℓ) = 0 := by
  rw [isParseval_piecewise_iff_proj_parseval_and_colMatrix_orthog
      (isStarProjection_canonicalProjPrefix ℝ k) a b Φ,
    forall_colMatrix_prefix_eq_zero_iff_coord_orthog k a b Φ]

/-- **Three-way equivalence for prefix-projection Parseval scaling.** -/
theorem exists_isParseval_canonicalProjPrefix_tfae (k : ℕ)
    (Φ : Fin m → EuclideanSpace ℝ (Fin n)) :
    List.TFAE
      [∃ a b : Fin m → ℝ, IsParseval ℝ (fun i ↦ a i • canonicalProjPrefix ℝ k (Φ i) +
          b i • (1 - canonicalProjPrefix ℝ k) (Φ i)),
        ∃ a b : Fin m → ℝ,
          IsParseval ℝ (fun i ↦ a i • projToRange (canonicalProjPrefix ℝ k) (Φ i)) ∧
            IsParseval ℝ (fun i ↦ b i • projToRange (1 - canonicalProjPrefix ℝ k) (Φ i)) ∧
            ∀ j ℓ : Fin n, j.val < k → k ≤ ℓ.val → ∑ i : Fin m,
              a i * canonicalProjPrefix ℝ k (Φ i) j *
                (b i * (1 - canonicalProjPrefix ℝ k) (Φ i) ℓ) = 0,
        ∃ a b : Fin m → ℝ,
          IsParseval ℝ (fun i ↦ a i • projToRange (canonicalProjPrefix ℝ k) (Φ i)) ∧
            IsParseval ℝ (fun i ↦ b i • projToRange (1 - canonicalProjPrefix ℝ k) (Φ i)) ∧
            ∀ x : EuclideanSpace ℝ (Fin n), ∑ i : Fin m,
              a i * b i * ⟪x, canonicalProjPrefix ℝ k (Φ i)⟫_ℝ *
                ⟪x, (1 - canonicalProjPrefix ℝ k) (Φ i)⟫_ℝ = 0] := by
  tfae_have 1 ↔ 2 := exists_congr fun a ↦ exists_congr fun b ↦
    isParseval_canonicalProjPrefix_iff_coord_orthog k a b Φ
  tfae_have 1 ↔ 3 := exists_congr fun a ↦ exists_congr fun b ↦
    isParseval_piecewise_iff_proj_parseval_and_sum_eq_zero
      (isStarProjection_canonicalProjPrefix ℝ k) a b Φ
  tfae_finish

/-- **Prefix-projection piecewise scalability characterization (coordinate form).** -/
theorem isPiecewiseScalableWith_canonicalProjPrefix_iff_coord_orthog
    {Φ : Fin m → EuclideanSpace ℝ (Fin n)} (hΦ : IsFrame ℝ Φ) (k : ℕ) :
    IsPiecewiseScalableWith ℝ (canonicalProjPrefix ℝ k) Φ ↔
      ∃ a b : Fin m → ℝ,
        IsParseval ℝ (fun i ↦ a i • projToRange (canonicalProjPrefix ℝ k) (Φ i)) ∧
          IsParseval ℝ (fun i ↦ b i • projToRange (1 - canonicalProjPrefix ℝ k) (Φ i)) ∧
          ∀ j ℓ : Fin n, j.val < k → k ≤ ℓ.val → ∑ i : Fin m,
            a i * canonicalProjPrefix ℝ k (Φ i) j *
              (b i * (1 - canonicalProjPrefix ℝ k) (Φ i) ℓ) = 0 := by
  rw [isPiecewiseScalableWith_iff_proj_parseval_and_colMatrix_orthog hΦ
    (isStarProjection_canonicalProjPrefix ℝ k)]
  exact exists_congr fun a ↦ exists_congr fun b ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ forall_colMatrix_prefix_eq_zero_iff_coord_orthog k a b Φ

/-- **Prefix-projection piecewise scalability characterization (inner-product form).** -/
theorem isPiecewiseScalableWith_canonicalProjPrefix_iff_sum_inner_eq_zero
    {Φ : Fin m → EuclideanSpace ℝ (Fin n)} (hΦ : IsFrame ℝ Φ) (k : ℕ) :
    IsPiecewiseScalableWith ℝ (canonicalProjPrefix ℝ k) Φ ↔
      ∃ a b : Fin m → ℝ,
        IsParseval ℝ (fun i ↦ a i • projToRange (canonicalProjPrefix ℝ k) (Φ i)) ∧
          IsParseval ℝ (fun i ↦ b i • projToRange (1 - canonicalProjPrefix ℝ k) (Φ i)) ∧
          ∀ x : EuclideanSpace ℝ (Fin n), ∑ i : Fin m,
            a i * b i * ⟪x, canonicalProjPrefix ℝ k (Φ i)⟫_ℝ *
              ⟪x, (1 - canonicalProjPrefix ℝ k) (Φ i)⟫_ℝ = 0 :=
  isPiecewiseScalableWith_iff_proj_parseval_and_orthog hΦ
    (isStarProjection_canonicalProjPrefix ℝ k)

end PrefixCharacterizations

/-! ### Explicit Counterexamples in `ℝ⁴` and Positive Octants -/

section Counterexamples

/-- The `4`-vector frame `((1, 0, 1, 1), (0, 1, 1, -1), (0, 0, 1, 0), (1, 0, 0, 0))` on `ℝ⁴`. -/
def exampleE3Frame (i : Fin 4) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 (![![1, 0, 1, 1], ![0, 1, 1, -1], ![0, 0, 1, 0], ![1, 0, 0, 0]] i)

/-- Definitional vector formula for `exampleE3Frame`. -/
theorem exampleE3Frame_def (i : Fin 4) : exampleE3Frame i =
    WithLp.toLp 2 (![![1, 0, 1, 1], ![0, 1, 1, -1], ![0, 0, 1, 0], ![1, 0, 0, 0]] i) := by rfl

@[simp, grind =]
theorem exampleE3Frame_apply (i j : Fin 4) :
    exampleE3Frame i j = ![![1, 0, 1, 1], ![0, 1, 1, -1], ![0, 0, 1, 0], ![1, 0, 0, 0]] i j := by
  rfl

/-- `exampleE3Frame` is a finite frame on `EuclideanSpace ℝ (Fin 4)`. -/
theorem isFrame_exampleE3Frame : IsFrame ℝ exampleE3Frame := by
  rw [isFrame_iff_span_range_eq_top, eq_top_iff]; intro v _
  have hv : v = (v 3 + v 1) • exampleE3Frame 0 + v 1 • exampleE3Frame 1 +
      (v 2 - v 3 - 2 * v 1) • exampleE3Frame 2 + (v 0 - v 3 - v 1) • exampleE3Frame 3 := by
    ext j; (fin_cases j <;> simp); ring
  rw [hv]
  refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_ <;>
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

/-- Scaling `Π_{[2]} (exampleE3Frame i)` by `![1, 1, 0, 0]` gives a Parseval subspace frame. -/
theorem isParseval_exampleE3Frame_projPrefix_two :
    IsParseval ℝ (fun i : Fin 4 ↦
      (![(1 : ℝ), 1, 0, 0] i) • projToRange (canonicalProjPrefix ℝ 2) (exampleE3Frame i)) := by
  refine (isParseval_smul_projToRange_iff (𝕜 := ℝ)
    (isStarProjection_canonicalProjPrefix ℝ 2) ![1, 1, 0, 0] exampleE3Frame).mpr fun x ↦ ?_
  simp only [RCLike.ofReal_real_eq_id, id_eq, Fin.sum_univ_four, EuclideanSpace.norm_sq_eq,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]; simp

/-- Scaling `(1 - Π_{[2]}) (exampleE3Frame i)` by `![(√2)⁻¹, (√2)⁻¹, 0, 0]` gives a Parseval
subspace frame. -/
theorem isParseval_exampleE3Frame_one_sub_projPrefix_two :
    IsParseval ℝ (fun i : Fin 4 ↦ (![(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹, 0, 0] i) •
      projToRange (1 - canonicalProjPrefix ℝ 2) (exampleE3Frame i)) := by
  refine (isParseval_smul_projToRange_iff (𝕜 := ℝ)
    (isStarProjection_canonicalProjPrefix ℝ (n := 4) 2).one_sub
    ![(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹, 0, 0] exampleE3Frame).mpr fun x ↦ ?_
  have hsq2 : (Real.sqrt 2)⁻¹ ^ 2 = (2 : ℝ)⁻¹ := by rw [inv_pow, Real.sq_sqrt (by norm_num)]
  simp only [RCLike.ofReal_real_eq_id, id_eq, Fin.sum_univ_four, EuclideanSpace.norm_sq_eq,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs,
    one_sub_canonicalProjPrefix_apply, PiLp.smul_apply, smul_eq_mul]
  simp; linear_combination ((x 2 + x 3) ^ 2 + (x 2 - x 3) ^ 2) * hsq2

/-- With `a = ![1, 1, 0, 0]` and `b = ![(√2)⁻¹, (√2)⁻¹, 0, 0]`, the combined vectors
`a i • y i + b i • z i` do not form a frame for `EuclideanSpace ℝ (Fin 4)`. -/
theorem not_isFrame_exampleE3Frame_scaled_sum :
    ¬ IsFrame ℝ (fun i : Fin 4 ↦ (![(1 : ℝ), 1, 0, 0] i) •
      canonicalProjPrefix ℝ 2 (exampleE3Frame i) + (![(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹, 0, 0] i) •
        (1 - canonicalProjPrefix ℝ 2) (exampleE3Frame i)) := by
  rintro ⟨A, _, hA, _, hBds⟩
  let x : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![2, 0, -Real.sqrt 2, -Real.sqrt 2]
  have hx_norm : ‖x‖ ^ 2 = 8 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp [x, Real.norm_eq_abs, sq_abs]; norm_num
  have hlow := (hBds x).1
  have hsum0 : ∑ i : Fin 4,
      ‖⟪(![(1 : ℝ), 1, 0, 0] i) • canonicalProjPrefix ℝ 2 (exampleE3Frame i) +
        (![(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹, 0, 0] i) •
          (1 - canonicalProjPrefix ℝ 2) (exampleE3Frame i), x⟫_ℝ‖ ^ 2 = 0 := by
    rw [Fin.sum_univ_four]
    simp only [PiLp.inner_apply, Fin.sum_univ_four, RCLike.inner_apply, conj_trivial,
      Real.norm_eq_abs, sq_abs, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      canonicalProjPrefix_apply, one_sub_canonicalProjPrefix_apply]
    simp [x, mul_neg]; norm_num
  rw [hx_norm, hsum0] at hlow; linarith

/-- No `a b : Fin 4 → ℝ` makes `a i • Π_{[2]} (exampleE3Frame i) +
b i • (1 - Π_{[2]}) (exampleE3Frame i)` Parseval on `EuclideanSpace ℝ (Fin 4)`. -/
theorem not_isParseval_exampleE3Frame_projPrefix_two (a b : Fin 4 → ℝ) :
    ¬ IsParseval ℝ (fun i : Fin 4 ↦ a i • canonicalProjPrefix ℝ 2 (exampleE3Frame i) +
      b i • (1 - canonicalProjPrefix ℝ 2) (exampleE3Frame i)) := by
  intro hp
  have h1 := isParseval_iff.mp hp (WithLp.toLp 2 ![0, 1, 0, 0])
  have h2 := isParseval_iff.mp hp (WithLp.toLp 2 ![0, 0, 0, 1])
  have h3 := isParseval_iff.mp hp (WithLp.toLp 2 ![0, 1, 0, 1])
  have h4 := isParseval_iff.mp hp (WithLp.toLp 2 ![0, 0, 1, 1])
  simp only [Fin.sum_univ_four, EuclideanSpace.norm_sq_eq, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, Real.norm_eq_abs, sq_abs, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    canonicalProjPrefix_apply, one_sub_canonicalProjPrefix_apply] at h1 h2 h3 h4
  simp only [Fin.isValue, Matrix.cons_val_zero, Fin.coe_ofNat_eq_mod, Nat.zero_mod,
    Order.lt_two_iff, zero_le, ↓reduceIte, exampleE3Frame_apply, Nat.succ_eq_add_one,
    Nat.reduceAdd, Matrix.cons_val', Matrix.cons_val_fin_one, mul_one, mul_zero, add_zero,
    zero_mul, Matrix.cons_val_one, Nat.one_mod, Std.le_refl, Matrix.cons_val, Nat.reduceMod,
    lt_self_iff_false, zero_add, Nat.mod_succ, Nat.not_ofNat_le_one, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, one_mul, mul_neg, neg_zero, one_pow, sq_eq_one_iff, even_two,
    Even.neg_pow, add_neg_cancel] at h1 h2 h3 h4
  rcases h1 with ha1 | ha1 <;> rw [ha1] at h3 <;> nlinarith [sq_nonneg (b 2)]

/-- `exampleE3Frame` is not piecewise scalable with respect to `canonicalProjPrefix ℝ 2`. -/
theorem not_isPiecewiseScalableWith_exampleE3Frame :
    ¬ IsPiecewiseScalableWith ℝ (canonicalProjPrefix ℝ 2) exampleE3Frame := by
  rw [isPiecewiseScalableWith_iff]
  rintro ⟨_, _, a, b, hp⟩; exact not_isParseval_exampleE3Frame_projPrefix_two a b hp

private lemma isParseval_singleton_span {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} (v : Fin m → E) (i₀ : Fin m) (hnorm : ‖v i₀‖ = 1) (hzero : ∀ i, i ≠ i₀ → v i = 0) :
    Nontrivial (Submodule.span ℝ (Set.range v)) ∧ IsParseval ℝ (fun i : Fin m ↦
      (⟨v i, Submodule.subset_span ⟨i, rfl⟩⟩ : Submodule.span ℝ (Set.range v))) := by
  have hv_ne : v i₀ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hnorm; norm_num at hnorm
  have hmem_eq : ∀ u : Submodule.span ℝ (Set.range v), (u : E) = ⟪v i₀, (u : E)⟫_ℝ • v i₀ :=
    fun u ↦ by
      refine Submodule.span_induction (p := fun w _ ↦ w = ⟪v i₀, w⟫_ℝ • v i₀) ?_ (by simp)
        (fun x y _ _ hx hy ↦ by rw [inner_add_right, add_smul, ← hx, ← hy])
        (fun c x _ hx ↦ by rw [real_inner_smul_right, mul_smul, ← hx]) u.2
      rintro _ ⟨i, rfl⟩; by_cases hi : i = i₀
      · subst hi; rw [real_inner_self_eq_norm_sq, hnorm, one_pow, one_smul]
      · rw [hzero i hi, inner_zero_right, zero_smul]
  refine ⟨⟨⟨⟨v i₀, Submodule.subset_span ⟨i₀, rfl⟩⟩, 0, fun h ↦ hv_ne (congrArg Subtype.val h)⟩⟩,
    isParseval_iff.mpr fun u ↦ ?_⟩
  rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ by simp [Submodule.coe_inner, hzero i hi])
    (fun hi₀ ↦ False.elim (hi₀ (Finset.mem_univ i₀)))]
  change ‖⟪v i₀, (u : E)⟫_ℝ‖ ^ 2 = ‖(u : E)‖ ^ 2
  conv_rhs => rw [hmem_eq u, norm_smul, hnorm, mul_one]

/-- **Counterexample to the literal scaled-span reading of the prefix-projection theorem.** -/
theorem exampleE3_scaled_span_counterexample :
    let y : Fin 4 → EuclideanSpace ℝ (Fin 4) := fun i ↦ canonicalProjPrefix ℝ 2 (exampleE3Frame i)
    let z : Fin 4 → EuclideanSpace ℝ (Fin 4) :=
      fun i ↦ (1 - canonicalProjPrefix ℝ 2) (exampleE3Frame i)
    let a : Fin 4 → ℝ := ![1, 0, 0, 0]
    let b : Fin 4 → ℝ := ![0, 0, 1, 0]
    IsFrame ℝ exampleE3Frame ∧ (0 < 2 ∧ 2 < 4) ∧
      Nontrivial (Submodule.span ℝ (Set.range fun i ↦ a i • y i)) ∧
      Nontrivial (Submodule.span ℝ (Set.range fun i ↦ b i • z i)) ∧
      IsParseval ℝ (fun i ↦ (⟨a i • y i, Submodule.subset_span ⟨i, rfl⟩⟩ :
        Submodule.span ℝ (Set.range fun i ↦ a i • y i))) ∧
      IsParseval ℝ (fun i ↦ (⟨b i • z i, Submodule.subset_span ⟨i, rfl⟩⟩ :
        Submodule.span ℝ (Set.range fun i ↦ b i • z i))) ∧
      (∀ j ℓ : Fin 4, j.val < 2 → 2 ≤ ℓ.val → ∑ i : Fin 4, a i * y i j * (b i * z i ℓ) = 0) ∧
      (∀ x : EuclideanSpace ℝ (Fin 4), ∑ i : Fin 4, a i * b i * ⟪x, y i⟫_ℝ * ⟪x, z i⟫_ℝ = 0) ∧
      ¬ IsPiecewiseScalableWith ℝ (canonicalProjPrefix ℝ 2) exampleE3Frame := by
  intro y z a b
  have hy : ‖a 0 • y 0‖ = 1 := by
    have hsq : ‖a 0 • y 0‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp [a, y]
    nlinarith [norm_nonneg (a 0 • y 0)]
  have hz : ‖b 2 • z 2‖ = 1 := by
    have hsq : ‖b 2 • z 2‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp [b, z]
    nlinarith [norm_nonneg (b 2 • z 2)]
  obtain ⟨hntY, hpY⟩ := isParseval_singleton_span (fun i ↦ a i • y i) 0 hy
    fun i hi ↦ by fin_cases i <;> simp_all [a]
  obtain ⟨hntZ, hpZ⟩ := isParseval_singleton_span (fun i ↦ b i • z i) 2 hz
    fun i hi ↦ by fin_cases i <;> simp_all [b]
  have hab : ∀ i : Fin 4, a i * b i = 0 := fun i ↦ by fin_cases i <;> simp [a, b]
  refine ⟨isFrame_exampleE3Frame, ⟨by omega, by omega⟩, hntY, hntZ, hpY, hpZ,
    fun _ _ _ _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_,
    fun _ ↦ Finset.sum_eq_zero fun i _ ↦ by rw [hab i, zero_mul, zero_mul],
    not_isPiecewiseScalableWith_exampleE3Frame⟩
  calc a i * y i _ * (b i * z i _) = (a i * b i) * (y i _ * z i _) := by ring
    _ = 0 := by rw [hab i, zero_mul]

/-- If `2 ≤ J.card` and `Φ i` is strictly positive on `J` for all `i`, then
`projToRange (canonicalProj ℝ J) (Φ i)` is not scalable. -/
theorem not_isScalable_projToRange_canonicalProj_of_pos {n : ℕ} {ι : Type*} [Fintype ι]
    {J : Finset (Fin n)} (hJ : 2 ≤ J.card) {Φ : ι → EuclideanSpace ℝ (Fin n)}
    (hpos : ∀ i : ι, ∀ j ∈ J, 0 < Φ i j) :
    ¬ IsScalable ℝ (fun i ↦ projToRange (canonicalProj ℝ J) (Φ i)) := by
  intro hscal; obtain ⟨a, hp⟩ := isScalable_iff_exists_real.mp hscal
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hp
  have hparseval :=
    (isParseval_smul_projToRange_iff (𝕜 := ℝ) (isStarProjection_canonicalProj ℝ J) a Φ).mp hp
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hparseval
  obtain ⟨j₁, j₂, hj₁, hj₂, hj12⟩ := Finset.one_lt_card_iff.mp (by omega : 1 < J.card)
  let u : Fin n → EuclideanSpace ℝ (Fin n) :=
    fun j ↦ WithLp.toLp 2 fun k ↦ if k = j then 1 else 0
  have hu : ∀ j k : Fin n, u j k = if k = j then 1 else 0 := fun _ _ ↦ rfl
  have hinner : ∀ (i : ι) (j : Fin n), j ∈ J →
      ⟪a i • canonicalProj ℝ J (Φ i), u j⟫_ℝ = a i * Φ i j := fun i j hj ↦ by
    rw [PiLp.inner_apply, Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hu, hkj])
      (fun h ↦ False.elim (h (Finset.mem_univ j)))]; simp [hu, hj]
  have hproj_u : ∀ j ∈ J, canonicalProj ℝ J (u j) = u j := fun j hj ↦ by
    ext k; by_cases hkj : k = j
    · subst hkj; simp [hu, hj]
    · simp [hu, hkj]
  have hnorm_u : ∀ j : Fin n, ‖u j‖ ^ 2 = 1 := fun j ↦ by
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hu, hkj])
      (fun h ↦ False.elim (h (Finset.mem_univ j)))]; simp [hu]
  have horth_u : ⟪u j₁, u j₂⟫_ℝ = 0 := by
    rw [PiLp.inner_apply]; refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hk1 : k = j₁
    · subst hk1; simp [hu, hj12]
    · simp [hu, hk1]
  have he1 := hparseval (u j₁); have he2 := hparseval (u j₂); have he12 := hparseval (u j₁ + u j₂)
  rw [hproj_u j₁ hj₁, hnorm_u j₁] at he1; rw [hproj_u j₂ hj₂, hnorm_u j₂] at he2
  have hnorm12 : ‖canonicalProj ℝ J (u j₁ + u j₂)‖ ^ 2 = 2 := by
    rw [map_add, hproj_u j₁ hj₁, hproj_u j₂ hj₂, norm_add_sq_real, hnorm_u j₁, hnorm_u j₂,
      horth_u]; norm_num
  simp only [hinner _ j₁ hj₁, Real.norm_eq_abs, sq_abs] at he1
  simp only [hinner _ j₂ hj₂, Real.norm_eq_abs, sq_abs] at he2
  have hinner12 : ∀ i : ι, ‖⟪a i • canonicalProj ℝ J (Φ i), u j₁ + u j₂⟫_ℝ‖ ^ 2 =
      (a i * Φ i j₁) ^ 2 + (a i * Φ i j₂) ^ 2 + 2 * (a i ^ 2 * (Φ i j₁ * Φ i j₂)) := fun i ↦ by
    rw [inner_add_right, hinner i j₁ hj₁, hinner i j₂ hj₂, Real.norm_eq_abs, sq_abs]; ring
  simp_rw [hinner12, Finset.sum_add_distrib, ← Finset.mul_sum, hnorm12] at he12
  have hcross : ∑ i : ι, a i ^ 2 * (Φ i j₁ * Φ i j₂) = 0 := by linarith
  have ha0 : ∀ i : ι, a i = 0 := fun i ↦ by
    have hi0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ mul_nonneg (sq_nonneg (a k))
      (mul_pos (hpos k j₁ hj₁) (hpos k j₂ hj₂)).le).mp hcross i (Finset.mem_univ i)
    exact (mul_eq_zero.mp hi0).elim sq_eq_zero_iff.mp fun hp0 ↦
      False.elim ((mul_pos (hpos i j₁ hj₁) (hpos i j₂ hj₂)).ne' hp0)
  have hzero : ∑ i : ι, (a i * Φ i j₁) ^ 2 = 0 := Finset.sum_eq_zero fun i _ ↦ by simp [ha0 i]
  linarith

/-- In dimension `n ≥ 3`, if `Φ` has strictly positive coordinates everywhere, then for every
`J : Finset (Fin n)` at least one of the two projected families is not scalable. -/
theorem not_isScalable_projToRange_canonicalProj_or_one_sub_of_pos {n : ℕ} (hn : 3 ≤ n)
    {ι : Type*} [Fintype ι] {Φ : ι → EuclideanSpace ℝ (Fin n)} (hpos : ∀ i j, 0 < Φ i j)
    (J : Finset (Fin n)) :
    ¬ IsScalable ℝ (fun i ↦ projToRange (canonicalProj ℝ J) (Φ i)) ∨
      ¬ IsScalable ℝ (fun i ↦ projToRange (1 - canonicalProj ℝ J) (Φ i)) := by
  have hcards : J.card + (Jᶜ : Finset (Fin n)).card = n := by simp
  by_cases hJ : 2 ≤ J.card
  · exact Or.inl (not_isScalable_projToRange_canonicalProj_of_pos hJ fun i j _ ↦ hpos i j)
  · rw [one_sub_canonicalProj ℝ J]
    exact Or.inr (not_isScalable_projToRange_canonicalProj_of_pos (by omega) fun i j _ ↦ hpos i j)

/-- In dimension `n ≥ 3`, no finite family with strictly positive coordinates is standard
piecewise scalable. -/
theorem not_isStandardPiecewiseScalable_of_pos {n : ℕ} (hn : 3 ≤ n) {ι : Type*} [Fintype ι]
    {Φ : ι → EuclideanSpace ℝ (Fin n)} (hpos : ∀ i j, 0 < Φ i j) :
    ¬ IsStandardPiecewiseScalable ℝ Φ := fun ⟨J, hJ⟩ ↦
  (not_isScalable_projToRange_canonicalProj_or_one_sub_of_pos hn hpos J).elim
    (· hJ.isScalable_projToRange) (· hJ.isScalable_projToRange_one_sub)

/-- Concrete positive-octant frame `((2, 1, 1), (1, 2, 1), (1, 1, 2))` on `ℝ³`. -/
def positiveOctantBasisFinThree (i : Fin 3) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (![![2, 1, 1], ![1, 2, 1], ![1, 1, 2]] i)

/-- Definitional vector formula for `positiveOctantBasisFinThree`. -/
theorem positiveOctantBasisFinThree_def (i : Fin 3) : positiveOctantBasisFinThree i =
    WithLp.toLp 2 (![![2, 1, 1], ![1, 2, 1], ![1, 1, 2]] i) := by rfl

@[simp, grind =]
theorem positiveOctantBasisFinThree_apply (i j : Fin 3) :
    positiveOctantBasisFinThree i j = ![![2, 1, 1], ![1, 2, 1], ![1, 1, 2]] i j := by rfl

/-- Every entry of `positiveOctantBasisFinThree` is strictly positive. -/
theorem positiveOctantBasisFinThree_pos (i j : Fin 3) :
    0 < positiveOctantBasisFinThree i j := by fin_cases i <;> fin_cases j <;> norm_num

/-- `positiveOctantBasisFinThree` is a finite frame on `EuclideanSpace ℝ (Fin 3)`. -/
theorem isFrame_positiveOctantBasisFinThree : IsFrame ℝ positiveOctantBasisFinThree := by
  rw [isFrame_iff_span_range_eq_top, eq_top_iff]; intro v _
  have hv : v = ((3 * v 0 - v 1 - v 2) / 4) • positiveOctantBasisFinThree 0 +
      ((3 * v 1 - v 0 - v 2) / 4) • positiveOctantBasisFinThree 1 +
      ((3 * v 2 - v 0 - v 1) / 4) • positiveOctantBasisFinThree 2 := by
    ext j; fin_cases j <;> simp <;> ring
  rw [hv]
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_ <;>
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

/-- `positiveOctantBasisFinThree` is not standard piecewise scalable. -/
theorem not_isStandardPiecewiseScalable_positiveOctantBasisFinThree :
    ¬ IsStandardPiecewiseScalable ℝ positiveOctantBasisFinThree :=
  not_isStandardPiecewiseScalable_of_pos (by omega) positiveOctantBasisFinThree_pos

end Counterexamples

/-! ### Unitary Intertwining, Invariance, and Equal-Rank Transitivity -/

section GeneralHilbert

variable {𝕜 E F ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [Fintype ι]

private lemma isFrame_comp_linearIsometryEquiv_iff (U : E ≃ₗᵢ[𝕜] F) (Φ : ι → E) :
    IsFrame 𝕜 (fun i ↦ U (Φ i)) ↔ IsFrame 𝕜 Φ := by
  have hbds : ∀ A B : ℝ, HasBounds 𝕜 A B (fun i ↦ U (Φ i)) ↔ HasBounds 𝕜 A B Φ := fun A B ↦ by
    simp only [hasBounds_iff]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h x ↦ ?_, fun h y ↦ ?_⟩
    · simpa only [fun i ↦ U.inner_map_map (Φ i) x, U.norm_map] using h (U x)
    · have hterm : ∀ i, ⟪U (Φ i), y⟫_𝕜 = ⟪Φ i, U.symm y⟫_𝕜 := fun i ↦ by
        conv_lhs => rw [← U.apply_symm_apply y]; exact U.inner_map_map (Φ i) (U.symm y)
      simpa only [hterm, U.symm.norm_map] using h (U.symm y)
  simp_rw [isFrame_iff, hbds]

/-- **Intertwining preservation of piecewise Parseval scaling (`LinearIsometryEquiv` form).** -/
theorem isParseval_piecewise_comp_linearIsometryEquiv_iff (U : E ≃ₗᵢ[𝕜] F) {P : E →L[𝕜] E}
    {Q : F →L[𝕜] F} (hUP : ∀ x, U (P x) = Q (U x)) (a b : ι → ℝ) (Φ : ι → E) :
    IsParseval 𝕜 (fun i ↦ (a i : 𝕜) • Q (U (Φ i)) + (b i : 𝕜) • (1 - Q) (U (Φ i))) ↔
      IsParseval 𝕜 (fun i ↦ (a i : 𝕜) • P (Φ i) + (b i : 𝕜) • (1 - P) (Φ i)) := by
  have hfun : (fun i ↦ (a i : 𝕜) • Q (U (Φ i)) + (b i : 𝕜) • (1 - Q) (U (Φ i))) =
      fun i ↦ U ((a i : 𝕜) • P (Φ i) + (b i : 𝕜) • (1 - P) (Φ i)) := by
    ext i; simp [map_add, map_smul, map_sub, hUP (Φ i)]
  rw [hfun]; exact isParseval_comp_linearIsometryEquiv_iff U _

variable [CompleteSpace E] [CompleteSpace F]

omit [Fintype ι] in
private lemma isStarProjection_of_intertwine (U : E ≃ₗᵢ[𝕜] F) {P : E →L[𝕜] E} {Q : F →L[𝕜] F}
    (hUP : ∀ x, U (P x) = Q (U x)) (hP : IsStarProjection P) : IsStarProjection Q := by
  refine ⟨?_, ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun y₁ y₂ ↦ ?_⟩
  · ext y; change Q (Q y) = Q y
    have hPP : P (P (U.symm y)) = P (U.symm y) :=
      DFunLike.congr_fun hP.isIdempotentElem.eq (U.symm y)
    conv_lhs => rw [← U.apply_symm_apply y, ← hUP, ← hUP, hPP]
    rw [hUP, U.apply_symm_apply]
  · change ⟪Q y₁, y₂⟫_𝕜 = ⟪y₁, Q y₂⟫_𝕜
    conv_lhs => rw [← U.apply_symm_apply y₁, ← U.apply_symm_apply y₂]
    conv_rhs => rw [← U.apply_symm_apply y₁, ← U.apply_symm_apply y₂]
    rw [← hUP, ← hUP, U.inner_map_map, U.inner_map_map]
    exact hP.isSelfAdjoint.isSymmetric (U.symm y₁) (U.symm y₂)

/-- **Intertwining preservation of `IsPiecewiseScalableWith` (`LinearIsometryEquiv` form).** -/
theorem isPiecewiseScalableWith_comp_linearIsometryEquiv_iff (U : E ≃ₗᵢ[𝕜] F) {P : E →L[𝕜] E}
    {Q : F →L[𝕜] F} (hUP : ∀ x, U (P x) = Q (U x)) (Φ : ι → E) :
    IsPiecewiseScalableWith 𝕜 Q (fun i ↦ U (Φ i)) ↔ IsPiecewiseScalableWith 𝕜 P Φ := by
  have hsymm : ∀ y, U.symm (Q y) = P (U.symm y) := fun y ↦
    U.injective (by rw [U.apply_symm_apply, hUP, U.apply_symm_apply])
  have hPQ : IsStarProjection Q ↔ IsStarProjection P :=
    ⟨isStarProjection_of_intertwine U.symm hsymm, isStarProjection_of_intertwine U hUP⟩
  rw [isPiecewiseScalableWith_iff, isPiecewiseScalableWith_iff,
    isFrame_comp_linearIsometryEquiv_iff U Φ, hPQ]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ exists_congr fun a ↦ exists_congr fun b ↦
    isParseval_piecewise_comp_linearIsometryEquiv_iff U hUP a b Φ

private lemma map_isPiecewiseScalable (U : E ≃ₗᵢ[𝕜] F) {Φ : ι → E}
    (h : IsPiecewiseScalable 𝕜 Φ) : IsPiecewiseScalable 𝕜 (fun i ↦ U (Φ i)) := by
  rw [isPiecewiseScalable_iff] at h ⊢; obtain ⟨P, hPW⟩ := h
  let Q : F →L[𝕜] F := U.toContinuousLinearEquiv.toContinuousLinearMap ∘L P ∘L
    U.symm.toContinuousLinearEquiv.toContinuousLinearMap
  exact ⟨Q, (isPiecewiseScalableWith_comp_linearIsometryEquiv_iff U (fun x ↦ by simp [Q]) Φ).mpr
    hPW⟩

/-- **Unitary invariance of piecewise scalability (`LinearIsometryEquiv` form).** -/
theorem isPiecewiseScalable_comp_linearIsometryEquiv_iff (U : E ≃ₗᵢ[𝕜] F) (Φ : ι → E) :
    IsPiecewiseScalable 𝕜 (fun i ↦ U (Φ i)) ↔ IsPiecewiseScalable 𝕜 Φ :=
  ⟨fun h ↦ by simpa using map_isPiecewiseScalable U.symm h, map_isPiecewiseScalable U⟩

end GeneralHilbert

section UnitaryEndomorphisms

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E] [Fintype ι]

omit [Fintype ι] in
private lemma coe_unitary_apply (U : unitary (E →L[𝕜] E)) (x : E) :
    Unitary.linearIsometryEquiv U x = (U : E →L[𝕜] E) x := by
  rw [← Unitary.coe_linearIsometryEquiv_apply]; rfl

omit [Fintype ι] in
private lemma coe_unitary_symm_apply (U : E ≃ₗᵢ[𝕜] E) (x : E) :
    ((Unitary.linearIsometryEquiv.symm U : unitary (E →L[𝕜] E)) : E →L[𝕜] E) x = U x := by
  rw [Unitary.coe_symm_linearIsometryEquiv_apply]; rfl

/-- **Intertwining preservation of `IsPiecewiseScalableWith` (`unitary` form).** -/
theorem isPiecewiseScalableWith_comp_unitary_iff (U : unitary (E →L[𝕜] E)) {P Q : E →L[𝕜] E}
    (hUP : (U : E →L[𝕜] E) ∘L P = Q ∘L (U : E →L[𝕜] E)) (Φ : ι → E) :
    IsPiecewiseScalableWith 𝕜 Q (fun i ↦ (U : E →L[𝕜] E) (Φ i)) ↔
      IsPiecewiseScalableWith 𝕜 P Φ := by
  have hUP' : ∀ x, Unitary.linearIsometryEquiv U (P x) = Q (Unitary.linearIsometryEquiv U x) :=
    fun x ↦ by simpa only [coe_unitary_apply, comp_apply] using DFunLike.congr_fun hUP x
  rw [funext fun i ↦ (coe_unitary_apply U (Φ i)).symm]
  exact isPiecewiseScalableWith_comp_linearIsometryEquiv_iff
    (Unitary.linearIsometryEquiv U) hUP' Φ

/-- **Unitary invariance of piecewise scalability (`unitary` form).** -/
theorem isPiecewiseScalable_comp_unitary_iff (U : unitary (E →L[𝕜] E)) (Φ : ι → E) :
    IsPiecewiseScalable 𝕜 (fun i ↦ (U : E →L[𝕜] E) (Φ i)) ↔ IsPiecewiseScalable 𝕜 Φ := by
  rw [funext fun i ↦ (coe_unitary_apply U (Φ i)).symm]
  exact isPiecewiseScalable_comp_linearIsometryEquiv_iff (Unitary.linearIsometryEquiv U) Φ

variable [FiniteDimensional 𝕜 E]

omit [CompleteSpace E] [FiniteDimensional 𝕜 E] [Fintype ι] in
private def glueProjLin (P Q : E →L[𝕜] E)
    (uY : LinearMap.range P.toLinearMap ≃ₗᵢ[𝕜] LinearMap.range Q.toLinearMap)
    (uZ : LinearMap.range (1 - P).toLinearMap ≃ₗᵢ[𝕜] LinearMap.range (1 - Q).toLinearMap) :
    E →ₗ[𝕜] E :=
  (LinearMap.range Q.toLinearMap).subtype.comp
      (uY.toLinearEquiv.toLinearMap.comp P.toLinearMap.rangeRestrict) +
    (LinearMap.range (1 - Q).toLinearMap).subtype.comp
      (uZ.toLinearEquiv.toLinearMap.comp (1 - P).toLinearMap.rangeRestrict)

omit [CompleteSpace E] [FiniteDimensional 𝕜 E] [Fintype ι] in
private lemma glueProjLin_apply (P Q : E →L[𝕜] E)
    (uY : LinearMap.range P.toLinearMap ≃ₗᵢ[𝕜] LinearMap.range Q.toLinearMap)
    (uZ : LinearMap.range (1 - P).toLinearMap ≃ₗᵢ[𝕜] LinearMap.range (1 - Q).toLinearMap)
    (x : E) :
    glueProjLin P Q uY uZ x = (uY (projToRange P x) : E) + (uZ (projToRange (1 - P) x) : E) := by
  have hr : ∀ R : E →L[𝕜] E, R.toLinearMap.rangeRestrict x = projToRange R x :=
    fun _ ↦ Subtype.ext (by simp)
  dsimp only [glueProjLin, LinearMap.add_apply, LinearMap.comp_apply, Submodule.coe_subtype,
    LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv]
  rw [hr P, hr (1 - P)]

omit [FiniteDimensional 𝕜 E] [Fintype ι] in
private lemma glueProjLin_props {P Q : E →L[𝕜] E} (hQ : IsStarProjection Q)
    (uY : LinearMap.range P.toLinearMap ≃ₗᵢ[𝕜] LinearMap.range Q.toLinearMap)
    (uZ : LinearMap.range (1 - P).toLinearMap ≃ₗᵢ[𝕜] LinearMap.range (1 - Q).toLinearMap)
    (x : E) :
    Q (glueProjLin P Q uY uZ x) = (uY (projToRange P x) : E) ∧
      (1 - Q) (glueProjLin P Q uY uZ x) = (uZ (projToRange (1 - P) x) : E) ∧
      glueProjLin Q P uY.symm uZ.symm (glueProjLin P Q uY uZ x) = x := by
  have hQQ : ∀ z : E, Q (Q z) = Q z := fun z ↦ DFunLike.congr_fun hQ.isIdempotentElem.eq z
  have hQY : ∀ v : LinearMap.range Q.toLinearMap, Q v = v :=
    fun ⟨_, z, hz⟩ ↦ by dsimp only; rw [← hz]; exact hQQ z
  have hQZ : ∀ w : LinearMap.range (1 - Q).toLinearMap, Q w = 0 := fun ⟨_, z, hz⟩ ↦ by
    dsimp only; rw [← hz]; change Q ((1 - Q) z) = 0
    rw [sub_apply, one_apply_eq_self, map_sub, hQQ z, sub_self]
  have h1 : Q (glueProjLin P Q uY uZ x) = (uY (projToRange P x) : E) := by
    rw [glueProjLin_apply, map_add, hQY, hQZ, add_zero]
  have h2 : (1 - Q) (glueProjLin P Q uY uZ x) = (uZ (projToRange (1 - P) x) : E) := by
    rw [sub_apply, one_apply_eq_self, h1, glueProjLin_apply]; abel
  refine ⟨h1, h2, ?_⟩
  rw [glueProjLin_apply,
    show projToRange Q (glueProjLin P Q uY uZ x) = uY (projToRange P x) from
      Subtype.ext (by rw [coe_projToRange, h1]),
    show projToRange (1 - Q) (glueProjLin P Q uY uZ x) = uZ (projToRange (1 - P) x) from
      Subtype.ext (by rw [coe_projToRange, h2]),
    uY.symm_apply_apply, uZ.symm_apply_apply, coe_projToRange, coe_projToRange]; simp

omit [Fintype ι] in
/-- **Equal-rank projection intertwining (`LinearIsometryEquiv` form).** -/
theorem exists_linearIsometryEquiv_intertwine_of_finrank_eq {P Q : E →L[𝕜] E}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (hrank : finrank 𝕜 (LinearMap.range Q.toLinearMap) =
      finrank 𝕜 (LinearMap.range P.toLinearMap)) :
    ∃ U : E ≃ₗᵢ[𝕜] E, ∀ x : E, U (P x) = Q (U x) := by
  have hsumP := finrank_range_add_finrank_range_one_sub hP
  have hsumQ := finrank_range_add_finrank_range_one_sub hQ
  have hrankZ : finrank 𝕜 (LinearMap.range (1 - Q).toLinearMap) =
      finrank 𝕜 (LinearMap.range (1 - P).toLinearMap) := by omega
  let uY := (stdOrthonormalBasis 𝕜 (LinearMap.range P.toLinearMap)).repr.trans
    ((stdOrthonormalBasis 𝕜 (LinearMap.range Q.toLinearMap)).reindex (finCongr hrank)).repr.symm
  let uZ := (stdOrthonormalBasis 𝕜 (LinearMap.range (1 - P).toLinearMap)).repr.trans
    ((stdOrthonormalBasis 𝕜 (LinearMap.range (1 - Q).toLinearMap)).reindex
      (finCongr hrankZ)).repr.symm
  let eLin : E ≃ₗ[𝕜] E := LinearEquiv.ofLinearMap (glueProjLin P Q uY uZ)
    (glueProjLin Q P uY.symm uZ.symm)
    (LinearMap.ext fun y ↦ (glueProjLin_props hP uY.symm uZ.symm y).2.2)
    (LinearMap.ext fun x ↦ (glueProjLin_props hQ uY uZ x).2.2)
  refine ⟨{ eLin with norm_map' := fun x ↦ ?_ }, fun x ↦ ?_⟩
  · obtain ⟨h1, h2, _⟩ := glueProjLin_props hQ uY uZ x
    have hsq : ‖glueProjLin P Q uY uZ x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [← norm_proj_sq_add_norm_one_sub_sq hQ (glueProjLin P Q uY uZ x), h1, h2,
        Submodule.norm_coe, Submodule.norm_coe, uY.norm_map, uZ.norm_map,
        norm_projToRange, norm_projToRange, norm_proj_sq_add_norm_one_sub_sq hP x]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  · change glueProjLin P Q uY uZ (P x) = Q (glueProjLin P Q uY uZ x)
    have hPP : P (P x) = P x := DFunLike.congr_fun hP.isIdempotentElem.eq x
    have h1pP : projToRange (1 - P) (P x) = 0 := Subtype.ext (by
      rw [coe_projToRange, Submodule.coe_zero, sub_apply, one_apply_eq_self, hPP, sub_self])
    rw [glueProjLin_apply, show projToRange P (P x) = projToRange P x from
      Subtype.ext (by rw [coe_projToRange, coe_projToRange, hPP]),
      h1pP, map_zero, Submodule.coe_zero, add_zero, (glueProjLin_props hQ uY uZ x).1]

/-- **Equal-rank orthogonal-projection transitivity (`LinearIsometryEquiv` form).** -/
theorem IsPiecewiseScalableWith.exists_linearIsometryEquiv_of_finrank_eq {P Q : E →L[𝕜] E}
    {Φ : ι → E} (hΦ : IsPiecewiseScalableWith 𝕜 P Φ) (hQ : IsStarProjection Q)
    (hrank : finrank 𝕜 (LinearMap.range Q.toLinearMap) =
      finrank 𝕜 (LinearMap.range P.toLinearMap)) :
    ∃ U : E ≃ₗᵢ[𝕜] E, IsPiecewiseScalableWith 𝕜 Q (fun i ↦ U (Φ i)) := by
  obtain ⟨U, hUP⟩ :=
    exists_linearIsometryEquiv_intertwine_of_finrank_eq hΦ.isStarProjection hQ hrank
  exact ⟨U, (isPiecewiseScalableWith_comp_linearIsometryEquiv_iff U hUP Φ).mpr hΦ⟩

/-- **Equal-rank orthogonal-projection transitivity (`unitary` form).** -/
theorem IsPiecewiseScalableWith.exists_unitary_of_finrank_eq {P Q : E →L[𝕜] E} {Φ : ι → E}
    (hΦ : IsPiecewiseScalableWith 𝕜 P Φ) (hQ : IsStarProjection Q)
    (hrank : finrank 𝕜 (LinearMap.range Q.toLinearMap) =
      finrank 𝕜 (LinearMap.range P.toLinearMap)) :
    ∃ U : unitary (E →L[𝕜] E),
      IsPiecewiseScalableWith 𝕜 Q (fun i ↦ (U : E →L[𝕜] E) (Φ i)) := by
  obtain ⟨U, hU⟩ := hΦ.exists_linearIsometryEquiv_of_finrank_eq hQ hrank
  refine ⟨Unitary.linearIsometryEquiv.symm U, ?_⟩
  rwa [funext fun i ↦ coe_unitary_symm_apply U (Φ i)]

end UnitaryEndomorphisms

section EuclideanReduction

variable {𝕜 : Type*} {n : ℕ} {ι : Type*} [RCLike 𝕜] [Fintype ι]

/-- **Unitary reduction to canonical prefix projections (`LinearIsometryEquiv` form).** -/
theorem isPiecewiseScalable_iff_exists_linearIsometryEquiv_canonicalProjPrefix
    (Φ : ι → EuclideanSpace 𝕜 (Fin n)) :
    IsPiecewiseScalable 𝕜 Φ ↔
      ∃ (U : EuclideanSpace 𝕜 (Fin n) ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 (Fin n)) (k : ℕ),
        k ≤ n ∧ IsPiecewiseScalableWith 𝕜 (canonicalProjPrefix 𝕜 k) (fun i ↦ U (Φ i)) := by
  constructor
  · intro h; rw [isPiecewiseScalable_iff] at h; obtain ⟨P, hPW⟩ := h
    let k : ℕ := finrank 𝕜 (LinearMap.range P.toLinearMap)
    have hk : k ≤ n := by
      simpa [k, finrank_euclideanSpace_fin] using
        Submodule.finrank_le (LinearMap.range P.toLinearMap)
    have hrank : finrank 𝕜 (LinearMap.range (canonicalProjPrefix 𝕜 (n := n) k).toLinearMap) = k :=
      by rw [finrank_range_canonicalProjPrefix, Nat.min_eq_left hk]
    obtain ⟨U, hU⟩ := hPW.exists_linearIsometryEquiv_of_finrank_eq
      (isStarProjection_canonicalProjPrefix 𝕜 k) hrank
    exact ⟨U, k, hk, hU⟩
  · rintro ⟨U, _, _, hU⟩
    exact (isPiecewiseScalable_comp_linearIsometryEquiv_iff U Φ).mp hU.isPiecewiseScalable

/-- **Unitary reduction to canonical prefix projections (`unitary` form).** -/
theorem isPiecewiseScalable_iff_exists_unitary_canonicalProjPrefix
    (Φ : ι → EuclideanSpace 𝕜 (Fin n)) :
    IsPiecewiseScalable 𝕜 Φ ↔
      ∃ (U : unitary (EuclideanSpace 𝕜 (Fin n) →L[𝕜] EuclideanSpace 𝕜 (Fin n))) (k : ℕ),
        k ≤ n ∧ IsPiecewiseScalableWith 𝕜 (canonicalProjPrefix 𝕜 k)
          (fun i ↦ (U : EuclideanSpace 𝕜 (Fin n) →L[𝕜] EuclideanSpace 𝕜 (Fin n)) (Φ i)) := by
  rw [isPiecewiseScalable_iff_exists_linearIsometryEquiv_canonicalProjPrefix]
  refine ⟨fun ⟨U, k, hk, hU⟩ ↦ ⟨Unitary.linearIsometryEquiv.symm U, k, hk, ?_⟩,
    fun ⟨U, k, hk, hU⟩ ↦ ⟨Unitary.linearIsometryEquiv U, k, hk, ?_⟩⟩
  · rwa [funext fun i ↦ coe_unitary_symm_apply U (Φ i)]
  · rwa [funext fun i ↦ coe_unitary_apply U (Φ i)]

/-- **Unitary reduction to standard piecewise scalability.** -/
theorem isPiecewiseScalable_iff_exists_linearIsometryEquiv_standard
    (Φ : ι → EuclideanSpace 𝕜 (Fin n)) :
    IsPiecewiseScalable 𝕜 Φ ↔
      ∃ U : EuclideanSpace 𝕜 (Fin n) ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 (Fin n),
        IsStandardPiecewiseScalable 𝕜 (fun i ↦ U (Φ i)) := by
  refine ⟨fun h ↦ ?_, fun ⟨U, hU⟩ ↦
    (isPiecewiseScalable_comp_linearIsometryEquiv_iff U Φ).mp hU.isPiecewiseScalable⟩
  obtain ⟨U, _, _, hU⟩ :=
    (isPiecewiseScalable_iff_exists_linearIsometryEquiv_canonicalProjPrefix Φ).mp h
  exact ⟨U, hU.isStandardPiecewiseScalable_of_prefix⟩

end EuclideanReduction

end Papers.arxiv_2203_12678
