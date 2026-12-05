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

public import Papers.arxiv_2203_12678.Defs

/-!
# Piecewise Scalable Frames: Necessary and Sufficient Conditions and Operator Form

Characterizations and sufficient conditions for piecewise scalable finite frames under standard
Lean axioms: the subspace-Parseval and cross-term vanishing characterization, scalability of
projected unions, piecewise scalability from scalable complementary index subsets and from
`(finrank - 1)`-element orthogonal projected subsets, extended subspace analysis and diagonal
scaling operators into `EuclideanSpace ℝ ι`, the operator-algebraic characterization, and the
synthesis-matrix row-orthogonality characterization on `EuclideanSpace ℝ (Fin n)`.

## Main declarations

- **Subspace-Parseval & cross-term characterization**:
  `IsPiecewiseScalableWith.isScalable_projToRange_one_sub`,
  `isParseval_piecewise_iff_proj_parseval_and_sum_eq_zero`,
  `isPiecewiseScalableWith_iff_proj_parseval_and_orthog`,
  `isPiecewiseScalable_iff_exists_proj_parseval_and_orthog`.
- **Union scalability & subset sufficient conditions**:
  `IsPiecewiseScalableWith.isScalable_sum_elim`, `isPiecewiseScalableWith_of_disjoint_scalable`,
  `isPiecewiseScalableWith_of_set_scalable`, `isPiecewiseScalableWith_of_compl_scalable`,
  `isPiecewiseScalable_of_compl_scalable`, `finrank_range_add_finrank_range_one_sub`,
  `finrank_range_eq_of_orthogonal_card_pred`, `isPiecewiseScalableWith_of_orthogonal_card_pred`,
  `isPiecewiseScalable_of_orthogonal_card_pred`.
- **Operator form & synthesis-matrix row orthogonality**:
  `projAnalysisOp`, `diagOp`, `isParseval_piecewise_iff_projAnalysisOp_eq`,
  `isPiecewiseScalableWith_iff_exists_projAnalysisOp_eq`,
  `forall_sum_colMatrix_mul_eq_zero_iff_sum_inner_eq_zero`,
  `isParseval_piecewise_iff_proj_parseval_and_colMatrix_orthog`,
  `isPiecewiseScalableWith_iff_proj_parseval_and_colMatrix_orthog`.

## Source correspondence

Corresponds to Peter G. Casazza, Laura De Carli, and Tin T. Tran, *Piecewise scalable frames*,
`arXiv:2203.12678` (`main.tex`), Section 2:
- Theorem  (`lines 192–240`) and Corollaries ,
  ,  (`lines 245–278`),
- Theorem  (`lines 342–376`) and row-orthogonality corollary (`lines 380–407`).

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2203_12678

open ContinuousLinearMap FiniteFrame
open Module (finrank)
open scoped InnerProductSpace InnerProduct

/-! ### Subspace-Parseval and Cross-Term Vanishing Characterization -/

section SubspaceCharacterization

private lemma isParseval_projToRange_of_isParseval_piecewise {𝕜 E ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E] [Fintype ι]
    {P : E →L[𝕜] E} (hP : IsStarProjection P) {a b : ι → ℝ} {Φ : ι → E}
    (hp : IsParseval 𝕜 (fun i ↦ (a i : 𝕜) • P (Φ i) + (b i : 𝕜) • (1 - P) (Φ i))) :
    IsParseval 𝕜 (fun i ↦ (a i : 𝕜) • projToRange P (Φ i)) := by
  refine (isParseval_smul_projToRange_iff hP a Φ).mpr fun x ↦ ?_
  have hpx := isParseval_iff.mp hp (P x)
  have hterm : ∀ i, ⟪(a i : 𝕜) • P (Φ i) + (b i : 𝕜) • (1 - P) (Φ i), P x⟫_𝕜 =
      ⟪(a i : 𝕜) • P (Φ i), x⟫_𝕜 := fun i ↦ by
    have hsym : ⟪P ((a i : 𝕜) • P (Φ i)), x⟫_𝕜 = ⟪(a i : 𝕜) • P (Φ i), P x⟫_𝕜 :=
      hP.isSelfAdjoint.isSymmetric ((a i : 𝕜) • P (Φ i)) x
    have hPP : P (P (Φ i)) = P (Φ i) := DFunLike.congr_fun hP.isIdempotentElem.eq (Φ i)
    rw [inner_add_left, inner_smul_left (x := (1 - P) (Φ i)),
      inner_one_sub_proj_eq_zero hP (Φ i) x, mul_zero, add_zero, ← hsym, map_smul, hPP]
  simpa only [hterm] using hpx

/-- If `Φ` is piecewise scalable with respect to `P`, then `fun i ↦ projToRange (1 - P) (Φ i)` is
a scalable frame in `LinearMap.range (1 - P)`. -/
theorem IsPiecewiseScalableWith.isScalable_projToRange_one_sub {𝕜 E ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E] [Fintype ι]
    {P : E →L[𝕜] E} {Φ : ι → E} (h : IsPiecewiseScalableWith 𝕜 P Φ) :
    IsScalable 𝕜 (fun i ↦ projToRange (1 - P) (Φ i)) :=
  h.one_sub.isScalable_projToRange

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [Fintype ι]

omit [CompleteSpace E] in
private lemma sum_norm_inner_piecewise_sq (P : E →L[ℝ] E) (a b : ι → ℝ) (Φ : ι → E) (x : E) :
    ∑ i : ι, ‖⟪a i • P (Φ i) + b i • (1 - P) (Φ i), x⟫_ℝ‖ ^ 2 =
      (∑ i : ι, ‖⟪a i • P (Φ i), x⟫_ℝ‖ ^ 2) + (∑ i : ι, ‖⟪b i • (1 - P) (Φ i), x⟫_ℝ‖ ^ 2) +
        2 * ∑ i : ι, a i * b i * ⟪x, P (Φ i)⟫_ℝ * ⟪x, (1 - P) (Φ i)⟫_ℝ := by
  have hterm : ∀ i : ι, ‖⟪a i • P (Φ i) + b i • (1 - P) (Φ i), x⟫_ℝ‖ ^ 2 =
      ‖⟪a i • P (Φ i), x⟫_ℝ‖ ^ 2 + ‖⟪b i • (1 - P) (Φ i), x⟫_ℝ‖ ^ 2 +
        2 * (a i * b i * ⟪x, P (Φ i)⟫_ℝ * ⟪x, (1 - P) (Φ i)⟫_ℝ) := fun i ↦ by
    simp only [Real.norm_eq_abs, sq_abs, inner_add_left, real_inner_smul_left,
      real_inner_comm _ x]; ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- **Fixed-scaling subspace-Parseval and cross-term characterization.** For an orthogonal
projection `P` and `a b : ι → ℝ`, `fun i ↦ a i • P (Φ i) + b i • (1 - P) (Φ i)` is Parseval for
`E` iff the scaled projected families are Parseval in `LinearMap.range P` and
`LinearMap.range (1 - P)` and `∑ i, a i * b i * ⟪x, P (Φ i)⟫_ℝ * ⟪x, (1 - P) (Φ i)⟫_ℝ = 0`. -/
theorem isParseval_piecewise_iff_proj_parseval_and_sum_eq_zero {P : E →L[ℝ] E}
    (hP : IsStarProjection P) (a b : ι → ℝ) (Φ : ι → E) :
    IsParseval ℝ (fun i ↦ a i • P (Φ i) + b i • (1 - P) (Φ i)) ↔
      IsParseval ℝ (fun i ↦ a i • projToRange P (Φ i)) ∧
        IsParseval ℝ (fun i ↦ b i • projToRange (1 - P) (Φ i)) ∧
        ∀ x : E, ∑ i : ι, a i * b i * ⟪x, P (Φ i)⟫_ℝ * ⟪x, (1 - P) (Φ i)⟫_ℝ = 0 := by
  constructor
  · intro hp
    have hpP := isParseval_projToRange_of_isParseval_piecewise (𝕜 := ℝ) hP hp
    have hpQ : IsParseval ℝ (fun i ↦ b i • projToRange (1 - P) (Φ i)) := by
      have hp' : IsParseval ℝ (fun i ↦ b i • (1 - P) (Φ i) + a i • (1 - (1 - P)) (Φ i)) := by
        convert hp using 1; ext i; rw [sub_sub_cancel, add_comm]
      exact isParseval_projToRange_of_isParseval_piecewise (𝕜 := ℝ) hP.one_sub hp'
    refine ⟨hpP, hpQ, fun x ↦ ?_⟩
    have hx := isParseval_iff.mp hp x
    have hxP := (isParseval_smul_projToRange_iff (𝕜 := ℝ) hP a Φ).mp hpP x
    have hxQ := (isParseval_smul_projToRange_iff (𝕜 := ℝ) hP.one_sub b Φ).mp hpQ x
    have hpyth := norm_proj_sq_add_norm_one_sub_sq (𝕜 := ℝ) hP x
    simp only [RCLike.ofReal_real_eq_id, id_eq] at hxP hxQ
    rw [sum_norm_inner_piecewise_sq P a b Φ x, hxP, hxQ] at hx; linarith
  · rintro ⟨hpP, hpQ, hsum⟩
    refine isParseval_iff.mpr fun x ↦ ?_
    have hxP := (isParseval_smul_projToRange_iff (𝕜 := ℝ) hP a Φ).mp hpP x
    have hxQ := (isParseval_smul_projToRange_iff (𝕜 := ℝ) hP.one_sub b Φ).mp hpQ x
    simp only [RCLike.ofReal_real_eq_id, id_eq] at hxP hxQ
    rw [sum_norm_inner_piecewise_sq P a b Φ x, hxP, hxQ, hsum x, mul_zero, add_zero,
      norm_proj_sq_add_norm_one_sub_sq (𝕜 := ℝ) hP x]

/-- **Fixed-projection characterization of `P`-piecewise scalability.** A finite frame `Φ` on `E`
is `P`-piecewise scalable iff some `a b : ι → ℝ` scale the projected families to Parseval frames
in `LinearMap.range P` and `LinearMap.range (1 - P)` with vanishing cross-term sum. -/
theorem isPiecewiseScalableWith_iff_proj_parseval_and_orthog {Φ : ι → E} (hΦ : IsFrame ℝ Φ)
    {P : E →L[ℝ] E} (hP : IsStarProjection P) :
    IsPiecewiseScalableWith ℝ P Φ ↔
      ∃ a b : ι → ℝ, IsParseval ℝ (fun i ↦ a i • projToRange P (Φ i)) ∧
        IsParseval ℝ (fun i ↦ b i • projToRange (1 - P) (Φ i)) ∧
        ∀ x : E, ∑ i : ι, a i * b i * ⟪x, P (Φ i)⟫_ℝ * ⟪x, (1 - P) (Φ i)⟫_ℝ = 0 := by
  rw [isPiecewiseScalableWith_iff]
  simp only [RCLike.ofReal_real_eq_id, id_eq,
    isParseval_piecewise_iff_proj_parseval_and_sum_eq_zero hP]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hΦ, hP, h⟩⟩

/-- **Necessary and sufficient condition for piecewise scalability.** A finite frame `Φ : ι → E`
is piecewise scalable iff there exist an orthogonal projection `P` and scalars `a b : ι → ℝ`
scaling the projected families to Parseval frames in `LinearMap.range P` and
`LinearMap.range (1 - P)` with `∑ i, a i * b i * ⟪x, P (Φ i)⟫_ℝ * ⟪x, (1 - P) (Φ i)⟫_ℝ = 0`. -/
theorem isPiecewiseScalable_iff_exists_proj_parseval_and_orthog {Φ : ι → E} (hΦ : IsFrame ℝ Φ) :
    IsPiecewiseScalable ℝ Φ ↔
      ∃ (P : E →L[ℝ] E) (a b : ι → ℝ), IsStarProjection P ∧
        IsParseval ℝ (fun i ↦ a i • projToRange P (Φ i)) ∧
        IsParseval ℝ (fun i ↦ b i • projToRange (1 - P) (Φ i)) ∧
        ∀ x : E, ∑ i : ι, a i * b i * ⟪x, P (Φ i)⟫_ℝ * ⟪x, (1 - P) (Φ i)⟫_ℝ = 0 := by
  rw [isPiecewiseScalable_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨P, hPW⟩
    obtain ⟨a, b, hpP, hpQ, hsum⟩ :=
      (isPiecewiseScalableWith_iff_proj_parseval_and_orthog hΦ hPW.isStarProjection).mp hPW
    exact ⟨P, a, b, hPW.isStarProjection, hpP, hpQ, hsum⟩
  · rintro ⟨P, a, b, hP, hpP, hpQ, hsum⟩
    exact ⟨P, (isPiecewiseScalableWith_iff_proj_parseval_and_orthog hΦ hP).mpr
      ⟨a, b, hpP, hpQ, hsum⟩⟩

end SubspaceCharacterization

/-! ### Scalability of Projected Unions and Subset Sufficient Conditions -/

section SubsetCriteria

/-- **Scalability of the union of complementary projections.** If `Φ : ι → E` is piecewise
scalable with respect to `P`, then `Sum.elim (fun i ↦ P (Φ i)) (fun i ↦ (1 - P) (Φ i))` is a
scalable frame for `E`. -/
theorem IsPiecewiseScalableWith.isScalable_sum_elim {𝕜 E ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E] [Fintype ι]
    {P : E →L[𝕜] E} {Φ : ι → E} (h : IsPiecewiseScalableWith 𝕜 P Φ) :
    IsScalable 𝕜 (Sum.elim (fun i ↦ P (Φ i)) (fun i ↦ (1 - P) (Φ i))) := by
  rw [isPiecewiseScalableWith_iff] at h
  obtain ⟨_, hP, a, b, hp⟩ := h
  have hpP := isParseval_projToRange_of_isParseval_piecewise hP hp
  have hpQ : IsParseval 𝕜 (fun i ↦ (b i : 𝕜) • projToRange (1 - P) (Φ i)) := by
    have hp' : IsParseval 𝕜
        (fun i ↦ (b i : 𝕜) • (1 - P) (Φ i) + (a i : 𝕜) • (1 - (1 - P)) (Φ i)) := by
      convert hp using 1; ext i; rw [sub_sub_cancel, add_comm]
    exact isParseval_projToRange_of_isParseval_piecewise hP.one_sub hp'
  refine isScalable_iff_exists_real.mpr ⟨Sum.elim a b, isParseval_iff.mpr fun x ↦ ?_⟩
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [(isParseval_smul_projToRange_iff hP a Φ).mp hpP x,
    (isParseval_smul_projToRange_iff hP.one_sub b Φ).mp hpQ x,
    norm_proj_sq_add_norm_one_sub_sq hP x]

private lemma isParseval_extend_zero_of_finset {F ι : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [Fintype ι] (I : Finset ι) {a₀ : I → ℝ} {a : ι → ℝ} {Ψ : ι → F}
    (ha_in : ∀ i : I, a i = a₀ i) (ha_out : ∀ i, i ∉ I → a i = 0)
    (hp : IsParseval ℝ (fun i : I ↦ a₀ i • Ψ i)) :
    IsParseval ℝ (fun i : ι ↦ a i • Ψ i) := by
  classical
  rw [isParseval_iff] at hp ⊢
  intro y
  let f : ι → ℝ := fun i ↦ ‖⟪a i • Ψ i, y⟫_ℝ‖ ^ 2
  have hsub : ∑ i : ι, f i = ∑ i ∈ I, f i :=
    (Finset.sum_subset (Finset.subset_univ I) fun i _ hi ↦ by simp [f, ha_out i hi]).symm
  have hcoe : ∑ i : I, f i = ∑ i ∈ I, f i := Finset.sum_coe_sort I f
  have heq : ∑ i : I, f i = ∑ i : I, ‖⟪a₀ i • Ψ i, y⟫_ℝ‖ ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by simp [f, ha_in i]
  change ∑ i : ι, f i = ‖y‖ ^ 2
  rw [hsub, ← hcoe, heq, hp y]

section DisjointAndCompl

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [Fintype ι]

/-- **Piecewise scalability from disjoint scalable index subsets.** If `I, J : Finset ι` are
disjoint and `{P (Φ i)}_{i ∈ I}` and `{(1 - P) (Φ j)}_{j ∈ J}` are scalable in `LinearMap.range P`
and `LinearMap.range (1 - P)`, then the frame `Φ` is `P`-piecewise scalable. -/
theorem isPiecewiseScalableWith_of_disjoint_scalable {Φ : ι → E} (hΦ : IsFrame ℝ Φ)
    {P : E →L[ℝ] E} (hP : IsStarProjection P) (I J : Finset ι) (hIJ : Disjoint I J)
    (hI : IsScalable ℝ (fun i : I ↦ projToRange P (Φ i)))
    (hJ : IsScalable ℝ (fun i : J ↦ projToRange (1 - P) (Φ i))) :
    IsPiecewiseScalableWith ℝ P Φ := by
  classical
  obtain ⟨a₀, hpI⟩ := isScalable_iff_exists_real.mp hI
  obtain ⟨b₀, hpJ⟩ := isScalable_iff_exists_real.mp hJ
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hpI hpJ
  let a : ι → ℝ := fun i ↦ if hi : i ∈ I then a₀ ⟨i, hi⟩ else 0
  let b : ι → ℝ := fun i ↦ if hj : i ∈ J then b₀ ⟨i, hj⟩ else 0
  have hpP : IsParseval ℝ (fun i ↦ a i • projToRange P (Φ i)) :=
    isParseval_extend_zero_of_finset I (fun i ↦ by simp [a, i.2]) (fun i hi ↦ by simp [a, hi]) hpI
  have hpQ : IsParseval ℝ (fun i ↦ b i • projToRange (1 - P) (Φ i)) :=
    isParseval_extend_zero_of_finset J (fun j ↦ by simp [b, j.2]) (fun j hj ↦ by simp [b, hj]) hpJ
  have hab : ∀ i : ι, a i * b i = 0 := fun i ↦ by
    by_cases hi : i ∈ I
    · simp [a, b, hi, Finset.disjoint_left.mp hIJ hi]
    · simp [a, b, hi]
  refine (isPiecewiseScalableWith_iff_proj_parseval_and_orthog hΦ hP).mpr
    ⟨a, b, hpP, hpQ, fun x ↦ Finset.sum_eq_zero fun i _ ↦ ?_⟩
  rw [hab i, zero_mul, zero_mul]

/-- **Complementary `Set` criterion for `P`-piecewise scalability.** -/
theorem isPiecewiseScalableWith_of_set_scalable {Φ : ι → E} (hΦ : IsFrame ℝ Φ)
    {P : E →L[ℝ] E} (hP : IsStarProjection P) (s : Set ι) [Fintype s] [Fintype (sᶜ : Set ι)]
    (hs : IsScalable ℝ (fun i : s ↦ projToRange P (Φ i)))
    (hsc : IsScalable ℝ (fun i : (sᶜ : Set ι) ↦ projToRange (1 - P) (Φ i))) :
    IsPiecewiseScalableWith ℝ P Φ := by
  classical
  have hdisj : Disjoint s.toFinset (sᶜ : Set ι).toFinset :=
    Finset.disjoint_left.mpr fun _ hi hic ↦ (Set.mem_toFinset.mp hic) (Set.mem_toFinset.mp hi)
  let e₁ : s.toFinset ≃ s := Equiv.subtypeEquivRight fun _ ↦ Set.mem_toFinset
  let e₂ : (sᶜ : Set ι).toFinset ≃ (sᶜ : Set ι) :=
    Equiv.subtypeEquivRight fun _ ↦ Set.mem_toFinset
  exact isPiecewiseScalableWith_of_disjoint_scalable hΦ hP _ _ hdisj
    ((isScalable_comp_equiv_iff e₁ (fun i : s ↦ projToRange P (Φ i))).mpr hs)
    ((isScalable_comp_equiv_iff e₂ (fun i : (sᶜ : Set ι) ↦ projToRange (1 - P) (Φ i))).mpr hsc)

/-- **Complementary `Finset` criterion for `P`-piecewise scalability.** If `{P (Φ i)}_{i ∈ I}` and
`{(1 - P) (Φ i)}_{i ∈ Iᶜ}` are scalable in `LinearMap.range P` and `LinearMap.range (1 - P)`, then
the frame `Φ` is `P`-piecewise scalable. -/
theorem isPiecewiseScalableWith_of_compl_scalable [DecidableEq ι] {Φ : ι → E} (hΦ : IsFrame ℝ Φ)
    {P : E →L[ℝ] E} (hP : IsStarProjection P) (I : Finset ι)
    (hI : IsScalable ℝ (fun i : I ↦ projToRange P (Φ i)))
    (hIc : IsScalable ℝ (fun i : (Iᶜ : Finset ι) ↦ projToRange (1 - P) (Φ i))) :
    IsPiecewiseScalableWith ℝ P Φ :=
  isPiecewiseScalableWith_of_disjoint_scalable hΦ hP I Iᶜ disjoint_compl_right hI hIc

/-- **Complementary `Finset` criterion for piecewise scalability.** -/
theorem isPiecewiseScalable_of_compl_scalable [DecidableEq ι] {Φ : ι → E} (hΦ : IsFrame ℝ Φ)
    {P : E →L[ℝ] E} (hP : IsStarProjection P) (I : Finset ι)
    (hI : IsScalable ℝ (fun i : I ↦ projToRange P (Φ i)))
    (hIc : IsScalable ℝ (fun i : (Iᶜ : Finset ι) ↦ projToRange (1 - P) (Φ i))) :
    IsPiecewiseScalable ℝ Φ :=
  (isPiecewiseScalableWith_of_compl_scalable hΦ hP I hI hIc).isPiecewiseScalable

end DisjointAndCompl

/-- For an orthogonal projection `P` on a finite-dimensional Hilbert space `E`, the dimensions of
`LinearMap.range P` and `LinearMap.range (1 - P)` sum to `finrank 𝕜 E`. -/
theorem finrank_range_add_finrank_range_one_sub {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E] [FiniteDimensional 𝕜 E]
    {P : E →L[𝕜] E} (hP : IsStarProjection P) :
    finrank 𝕜 (LinearMap.range (P : E →ₗ[𝕜] E)) +
      finrank 𝕜 (LinearMap.range ((1 - P : E →L[𝕜] E) : E →ₗ[𝕜] E)) = finrank 𝕜 E := by
  let Y : Submodule 𝕜 E := LinearMap.range (P : E →ₗ[𝕜] E)
  let Z : Submodule 𝕜 E := LinearMap.range ((1 - P : E →L[𝕜] E) : E →ₗ[𝕜] E)
  have hsup : Y ⊔ Z = ⊤ := eq_top_iff.mpr fun x _ ↦ by
    have hsum : P x + (1 - P) x = x := by simp
    exact hsum ▸ Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
  have hinf : Y ⊓ Z = ⊥ := by
    rw [eq_bot_iff]; rintro u ⟨⟨x, rfl⟩, ⟨y, hy⟩⟩
    have horth : ⟪P x, (1 - P) y⟫_𝕜 = 0 := inner_proj_one_sub_eq_zero hP x y
    change (1 - P) y = P x at hy; rw [hy] at horth
    exact (Submodule.mem_bot 𝕜).mpr (inner_self_eq_zero.mp horth)
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq Y Z
  rw [hsup, hinf, finrank_top, finrank_bot, add_zero] at hdim
  exact hdim.symm

/-- If `I : Finset ι` has cardinality `finrank ℝ E - 1`, `{P (Φ i)}_{i ∈ I}` is a pairwise
orthogonal family of nonzero vectors, and `(1 - P) (Φ j) ≠ 0` for some `j ∉ I`, then
`LinearMap.range P` has dimension `finrank ℝ E - 1` and `LinearMap.range (1 - P)` has dimension
`1`. -/
theorem finrank_range_eq_of_orthogonal_card_pred {E ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {P : E →L[ℝ] E} (hP : IsStarProjection P) {Φ : ι → E} (I : Finset ι)
    (hcard : I.card = finrank ℝ E - 1) (hne : ∀ i ∈ I, P (Φ i) ≠ 0)
    (horth : ∀ i ∈ I, ∀ k ∈ I, i ≠ k → ⟪P (Φ i), P (Φ k)⟫_ℝ = 0)
    (hj : ∃ j ∉ I, (1 - P) (Φ j) ≠ 0) :
    finrank ℝ (LinearMap.range (P : E →ₗ[ℝ] E)) = finrank ℝ E - 1 ∧
      finrank ℝ (LinearMap.range ((1 - P : E →L[ℝ] E) : E →ₗ[ℝ] E)) = 1 := by
  have hv_ne : ∀ i : I, projToRange P (Φ i) ≠ 0 := fun i hi0 ↦
    hne i.1 i.2 (by simpa using congrArg Subtype.val hi0)
  have hv_orth : Pairwise fun i k : I ↦ ⟪projToRange P (Φ i), projToRange P (Φ k)⟫_ℝ = 0 :=
    fun i k hik ↦ by
      dsimp only; rw [inner_projToRange]; exact horth i.1 i.2 k.1 k.2 (Subtype.coe_ne_coe.mpr hik)
  have hv_li := linearIndependent_of_ne_zero_of_inner_eq_zero hv_ne hv_orth
  have hY_ge : finrank ℝ E - 1 ≤ finrank ℝ (LinearMap.range (P : E →ₗ[ℝ] E)) := by
    rw [← hcard]; simpa [Fintype.card_coe] using hv_li.fintype_card_le_finrank
  obtain ⟨j₀, _, hj₀_ne⟩ := hj
  have hz₀_ne : projToRange (1 - P) (Φ j₀) ≠ 0 :=
    fun hz ↦ hj₀_ne (by simpa using congrArg Subtype.val hz)
  have : Nontrivial (LinearMap.range ((1 - P : E →L[ℝ] E) : E →ₗ[ℝ] E)) :=
    ⟨⟨projToRange (1 - P) (Φ j₀), 0, hz₀_ne⟩⟩
  have hZ_pos : 0 < finrank ℝ (LinearMap.range ((1 - P : E →L[ℝ] E) : E →ₗ[ℝ] E)) :=
    Module.finrank_pos
  have hsum := finrank_range_add_finrank_range_one_sub hP
  omega

/-- **Codimension-one orthogonal subset criterion for `P`-piecewise scalability.** If `I` has size
`finrank ℝ E - 1`, `{P (Φ i)}_{i ∈ I}` is a pairwise orthogonal family of nonzero vectors, and
`(1 - P) (Φ j) ≠ 0` for some `j ∉ I`, then the frame `Φ` is `P`-piecewise scalable. -/
theorem isPiecewiseScalableWith_of_orthogonal_card_pred {E ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι]
    {Φ : ι → E} (hΦ : IsFrame ℝ Φ) {P : E →L[ℝ] E} (hP : IsStarProjection P)
    (I : Finset ι) (hcard : I.card = finrank ℝ E - 1) (hne : ∀ i ∈ I, P (Φ i) ≠ 0)
    (horth : ∀ i ∈ I, ∀ k ∈ I, i ≠ k → ⟪P (Φ i), P (Φ k)⟫_ℝ = 0)
    (hj : ∃ j ∉ I, (1 - P) (Φ j) ≠ 0) :
    IsPiecewiseScalableWith ℝ P Φ := by
  have ⟨hdimY, hdimZ⟩ := finrank_range_eq_of_orthogonal_card_pred hP I hcard hne horth hj
  obtain ⟨j₀, hj₀_mem, hj₀_ne⟩ := hj
  refine isPiecewiseScalableWith_of_disjoint_scalable hΦ hP I {j₀}
    (Finset.disjoint_singleton_right.mpr hj₀_mem) ?_ ?_
  · have hcardI : Fintype.card I = finrank ℝ (LinearMap.range (P : E →ₗ[ℝ] E)) := by
      rw [Fintype.card_coe, hcard, hdimY]
    rw [isScalable_iff_orthogonal_basis hcardI]
    refine ⟨fun i hi0 ↦ hne i.1 i.2 (by simpa using congrArg Subtype.val hi0), fun i k hik ↦ ?_⟩
    dsimp only; rw [inner_projToRange]; exact horth i.1 i.2 k.1 k.2 (Subtype.coe_ne_coe.mpr hik)
  · have hcardJ : Fintype.card ({j₀} : Finset ι) =
        finrank ℝ (LinearMap.range ((1 - P : E →L[ℝ] E) : E →ₗ[ℝ] E)) := by
      rw [Fintype.card_coe, Finset.card_singleton, hdimZ]
    rw [isScalable_iff_orthogonal_basis hcardJ]
    refine ⟨fun k hk0 ↦ ?_, fun k₁ k₂ hk12 ↦ ?_⟩
    · have hk : (k : ι) = j₀ := Finset.mem_singleton.mp k.2
      exact hj₀_ne (by simpa [hk] using congrArg Subtype.val hk0)
    · exact False.elim (hk12 (Subtype.ext
        ((Finset.mem_singleton.mp k₁.2).trans (Finset.mem_singleton.mp k₂.2).symm)))

/-- **Codimension-one orthogonal subset criterion for piecewise scalability.** -/
theorem isPiecewiseScalable_of_orthogonal_card_pred {E ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι]
    {Φ : ι → E} (hΦ : IsFrame ℝ Φ) {P : E →L[ℝ] E} (hP : IsStarProjection P)
    (I : Finset ι) (hcard : I.card = finrank ℝ E - 1) (hne : ∀ i ∈ I, P (Φ i) ≠ 0)
    (horth : ∀ i ∈ I, ∀ k ∈ I, i ≠ k → ⟪P (Φ i), P (Φ k)⟫_ℝ = 0)
    (hj : ∃ j ∉ I, (1 - P) (Φ j) ≠ 0) :
    IsPiecewiseScalable ℝ Φ :=
  (isPiecewiseScalableWith_of_orthogonal_card_pred hΦ hP I hcard hne horth hj).isPiecewiseScalable

end SubsetCriteria

/-! ### Operator Form and Synthesis-Matrix Row Orthogonality -/

section OperatorForm

section BasicOperators

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]

/-- Extended subspace analysis operator `x ↦ (⟪x, P (Φ i)⟫_ℝ)_{i ∈ ι}` into
`EuclideanSpace ℝ ι`. -/
def projAnalysisOp (P : E →L[ℝ] E) (Φ : ι → E) : E →L[ℝ] EuclideanSpace ℝ ι :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp 2 fun i ↦ ⟪x, P (Φ i)⟫_ℝ
      map_add' := fun x y ↦ by ext i; simp [inner_add_left]
      map_smul' := fun c x ↦ by ext i; simp [real_inner_smul_left] }
    (Real.sqrt (∑ i : ι, ‖P (Φ i)‖ ^ 2))
    fun x ↦ by
      have hsum_nonneg : 0 ≤ ∑ i : ι, ‖P (Φ i)‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hsq : ‖(WithLp.toLp 2 fun i : ι ↦ ⟪x, P (Φ i)⟫_ℝ : EuclideanSpace ℝ ι)‖ ^ 2 ≤
          (Real.sqrt (∑ i : ι, ‖P (Φ i)‖ ^ 2) * ‖x‖) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt hsum_nonneg, Finset.sum_mul]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hcs : ‖⟪x, P (Φ i)⟫_ℝ‖ ≤ ‖P (Φ i)‖ * ‖x‖ :=
          mul_comm ‖x‖ ‖P (Φ i)‖ ▸ norm_inner_le_norm x (P (Φ i))
        simpa only [mul_pow] using
          (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr hcs
      exact (sq_le_sq₀ (norm_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp hsq

/-- Definitional vector formula for `projAnalysisOp`. -/
theorem projAnalysisOp_def (P : E →L[ℝ] E) (Φ : ι → E) (x : E) :
    projAnalysisOp P Φ x = WithLp.toLp 2 fun i ↦ ⟪x, P (Φ i)⟫_ℝ := by rfl

@[simp, grind =]
theorem projAnalysisOp_apply (P : E →L[ℝ] E) (Φ : ι → E) (x : E) (i : ι) :
    projAnalysisOp P Φ x i = ⟪x, P (Φ i)⟫_ℝ := by rfl

/-- `projAnalysisOp P Φ` vanishes on `(LinearMap.range P)ᗮ`. -/
theorem projAnalysisOp_eq_zero_of_mem_orthogonal (P : E →L[ℝ] E) (Φ : ι → E) {x : E}
    (hx : x ∈ (LinearMap.range (P : E →ₗ[ℝ] E))ᗮ) :
    projAnalysisOp P Φ x = 0 := by
  ext i
  rw [projAnalysisOp_apply, PiLp.zero_apply, real_inner_comm]
  exact hx (P (Φ i)) ⟨Φ i, rfl⟩

/-- Continuous diagonal multiplication operator `v ↦ (d i * v i)_{i ∈ ι}` on
`EuclideanSpace ℝ ι`. -/
def diagOp (d : ι → ℝ) : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ WithLp.toLp 2 fun i ↦ d i * v i
      map_add' := fun u v ↦ by ext i; simp [mul_add]
      map_smul' := fun c v ↦ by ext i; simp [mul_left_comm] }
    (Real.sqrt (∑ j : ι, d j ^ 2))
    fun v ↦ by
      have hsum_nonneg : 0 ≤ ∑ j : ι, d j ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hsq : ‖(WithLp.toLp 2 fun i : ι ↦ d i * v i : EuclideanSpace ℝ ι)‖ ^ 2 ≤
          (Real.sqrt (∑ j : ι, d j ^ 2) * ‖v‖) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq v,
          Real.sq_sqrt hsum_nonneg, Finset.mul_sum]
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hdi := Finset.single_le_sum (fun j _ ↦ sq_nonneg (d j)) hi
        calc ‖d i * v i‖ ^ 2 = d i ^ 2 * ‖v i‖ ^ 2 := by
              rw [norm_mul, mul_pow, Real.norm_eq_abs, sq_abs]
          _ ≤ (∑ j : ι, d j ^ 2) * ‖v i‖ ^ 2 :=
              mul_le_mul_of_nonneg_right hdi (sq_nonneg _)
      exact (sq_le_sq₀ (norm_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp hsq

/-- Definitional vector formula for `diagOp`. -/
theorem diagOp_def (d : ι → ℝ) (v : EuclideanSpace ℝ ι) :
    diagOp d v = WithLp.toLp 2 fun i ↦ d i * v i := by rfl

@[simp, grind =]
theorem diagOp_apply (d : ι → ℝ) (v : EuclideanSpace ℝ ι) (i : ι) :
    diagOp d v i = d i * v i := by rfl

/-- Every real diagonal operator `diagOp d` on `EuclideanSpace ℝ ι` is self-adjoint. -/
theorem isSelfAdjoint_diagOp (d : ι → ℝ) : IsSelfAdjoint (diagOp d) := by
  refine ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun u v ↦ ?_
  simp only [ContinuousLinearMap.coe_coe, PiLp.inner_apply, diagOp_apply, RCLike.inner_apply,
    conj_trivial]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp]
theorem adjoint_diagOp (d : ι → ℝ) : (diagOp d).adjoint = diagOp d :=
  (isSelfAdjoint_diagOp d).adjoint_eq

@[simp]
theorem diagOp_comp_diagOp (d₁ d₂ : ι → ℝ) :
    diagOp d₁ ∘L diagOp d₂ = diagOp (fun i ↦ d₁ i * d₂ i) := by
  ext v i; simp [mul_assoc]

end BasicOperators

section HilbertOperatorIdentities

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [Fintype ι]

/-- For an orthogonal projection `P`, `projAnalysisOp P Φ ∘L P = projAnalysisOp P Φ`. -/
theorem projAnalysisOp_comp_proj {P : E →L[ℝ] E} (hP : IsStarProjection P) (Φ : ι → E) :
    projAnalysisOp P Φ ∘L P = projAnalysisOp P Φ := by
  ext x i
  have hsym : ⟪P x, P (Φ i)⟫_ℝ = ⟪x, P (P (Φ i))⟫_ℝ :=
    hP.isSelfAdjoint.isSymmetric x (P (Φ i))
  have hPP : P (P (Φ i)) = P (Φ i) := DFunLike.congr_fun hP.isIdempotentElem.eq (Φ i)
  simp only [comp_apply, projAnalysisOp_apply, hsym, hPP]

/-- For an orthogonal projection `P`, `projAnalysisOp P Φ` vanishes after `1 - P`. -/
theorem projAnalysisOp_comp_one_sub {P : E →L[ℝ] E} (hP : IsStarProjection P) (Φ : ι → E) :
    projAnalysisOp P Φ ∘L (1 - P) = 0 := by
  ext x i
  simp only [comp_apply, projAnalysisOp_apply, zero_apply, PiLp.zero_apply,
    inner_one_sub_proj_eq_zero (𝕜 := ℝ) hP x (Φ i)]

/-- For an orthogonal projection `P`, `projAnalysisOp P Φ` vanishes on
`LinearMap.range (1 - P)`. -/
theorem projAnalysisOp_eq_zero_of_mem_range_one_sub {P : E →L[ℝ] E} (hP : IsStarProjection P)
    (Φ : ι → E) {z : E} (hz : z ∈ LinearMap.range ((1 - P : E →L[ℝ] E) : E →ₗ[ℝ] E)) :
    projAnalysisOp P Φ z = 0 := by
  obtain ⟨x, rfl⟩ := hz
  exact DFunLike.congr_fun (projAnalysisOp_comp_one_sub hP Φ) x

/-- Explicit synthesis-operator formula for `(projAnalysisOp P Φ).adjoint`. -/
theorem adjoint_projAnalysisOp_apply (P : E →L[ℝ] E) (Φ : ι → E) (v : EuclideanSpace ℝ ι) :
    (projAnalysisOp P Φ).adjoint v = ∑ i : ι, v i • P (Φ i) := by
  refine ext_inner_right ℝ fun x ↦ ?_
  rw [adjoint_inner_left, PiLp.inner_apply, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [projAnalysisOp_apply, RCLike.inner_apply, conj_trivial, real_inner_smul_left,
    real_inner_comm (P (Φ i)) x]; ring

private lemma eq_of_isSelfAdjoint_real_inner_eq {A B : E →L[ℝ] E}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (h : ∀ x : E, ⟪A x, x⟫_ℝ = ⟪B x, x⟫_ℝ) : A = B := by
  have hS_sa : IsSelfAdjoint (A - B) := hA.sub hB
  have hS0 : ∀ z : E, ⟪(A - B) z, z⟫_ℝ = 0 := fun z ↦ by
    rw [sub_apply, inner_sub_left, h z, sub_self]
  refine sub_eq_zero.mp ?_
  ext x; rw [zero_apply]; refine ext_inner_right ℝ fun y ↦ ?_
  rw [inner_zero_left]
  have hpol := hS0 (x + y)
  have hsym : ⟪(A - B) y, x⟫_ℝ = ⟪(A - B) x, y⟫_ℝ :=
    (hS_sa.isSymmetric y x).trans (real_inner_comm ((A - B) x) y)
  rw [map_add, inner_add_left, inner_add_right, inner_add_right, hS0 x, hS0 y, hsym] at hpol
  linarith

private lemma adjoint_comp_diagOp_sq_comp_projAnalysisOp (P : E →L[ℝ] E) (a : ι → ℝ)
    (Φ : ι → E) :
    (projAnalysisOp P Φ).adjoint ∘L (diagOp a ∘L diagOp a) ∘L projAnalysisOp P Φ =
      frameOp ℝ (fun i ↦ a i • P (Φ i)) := by
  ext x
  simp only [comp_apply, diagOp_comp_diagOp, adjoint_projAnalysisOp_apply, diagOp_apply,
    projAnalysisOp_apply, frameOp_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_smul_left, real_inner_comm (P (Φ i)) x]; module

private lemma isParseval_projToRange_iff_projAnalysisOp_sq_eq {P : E →L[ℝ] E}
    (hP : IsStarProjection P) (a : ι → ℝ) (Φ : ι → E) :
    IsParseval ℝ (fun i ↦ a i • projToRange P (Φ i)) ↔
      (projAnalysisOp P Φ).adjoint ∘L (diagOp a ∘L diagOp a) ∘L projAnalysisOp P Φ = P := by
  have hiff := isParseval_smul_projToRange_iff (𝕜 := ℝ) hP a Φ
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hiff
  rw [hiff, adjoint_comp_diagOp_sq_comp_projAnalysisOp]
  have hquad_P : ∀ x : E, ⟪P x, x⟫_ℝ = ‖P x‖ ^ 2 := fun x ↦ by
    have hPP : P (P x) = P x := DFunLike.congr_fun hP.isIdempotentElem.eq x
    have hsym : ⟪P (P x), x⟫_ℝ = ⟪P x, P x⟫_ℝ := hP.isSelfAdjoint.isSymmetric (P x) x
    rw [← hPP, hsym, real_inner_self_eq_norm_sq, hPP]
  have hquad_S : ∀ x : E,
      ⟪frameOp ℝ (fun i ↦ a i • P (Φ i)) x, x⟫_ℝ = ∑ i : ι, ‖⟪a i • P (Φ i), x⟫_ℝ‖ ^ 2 :=
    fun x ↦ re_inner_frameOp_self (𝕜 := ℝ) (fun i ↦ a i • P (Φ i)) x
  refine ⟨fun hx ↦ eq_of_isSelfAdjoint_real_inner_eq (isSelfAdjoint_frameOp _) hP.isSelfAdjoint
    fun x ↦ by rw [hquad_S x, hquad_P x, hx x],
    fun hS x ↦ by rw [← hquad_S x, ← hquad_P x, hS]⟩

private lemma frameOp_piecewise_eq_projAnalysisOp (P : E →L[ℝ] E) (a b : ι → ℝ) (Φ : ι → E) :
    frameOp ℝ (fun i ↦ a i • P (Φ i) + b i • (1 - P) (Φ i)) =
      ((projAnalysisOp P Φ).adjoint ∘L (diagOp a ∘L diagOp a) ∘L projAnalysisOp P Φ) +
        ((projAnalysisOp (1 - P) Φ).adjoint ∘L (diagOp b ∘L diagOp b) ∘L
          projAnalysisOp (1 - P) Φ) +
        ((projAnalysisOp P Φ).adjoint ∘L diagOp a ∘L diagOp b ∘L projAnalysisOp (1 - P) Φ) +
        ((projAnalysisOp (1 - P) Φ).adjoint ∘L diagOp b ∘L diagOp a ∘L projAnalysisOp P Φ) := by
  ext x
  simp only [frameOp_apply, add_apply, comp_apply, diagOp_comp_diagOp,
    adjoint_projAnalysisOp_apply, diagOp_apply, projAnalysisOp_apply]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_comm (P (Φ i)) x, real_inner_comm ((1 - P) (Φ i)) x]; module

private lemma cross_projAnalysisOp_add_eq_zero_iff {P : E →L[ℝ] E} (hP : IsStarProjection P)
    (a b : ι → ℝ) (Φ : ι → E) :
    ((projAnalysisOp P Φ).adjoint ∘L diagOp a ∘L diagOp b ∘L projAnalysisOp (1 - P) Φ) +
        ((projAnalysisOp (1 - P) Φ).adjoint ∘L diagOp b ∘L diagOp a ∘L projAnalysisOp P Φ) = 0 ↔
      (projAnalysisOp P Φ).adjoint ∘L diagOp a ∘L diagOp b ∘L projAnalysisOp (1 - P) Φ = 0 ∧
        (projAnalysisOp (1 - P) Φ).adjoint ∘L diagOp b ∘L diagOp a ∘L projAnalysisOp P Φ = 0 := by
  let A := (projAnalysisOp P Φ).adjoint ∘L diagOp a ∘L diagOp b ∘L projAnalysisOp (1 - P) Φ
  let B := (projAnalysisOp (1 - P) Φ).adjoint ∘L diagOp b ∘L diagOp a ∘L projAnalysisOp P Φ
  change A + B = 0 ↔ A = 0 ∧ B = 0
  constructor
  · intro hAB
    have hAQ : A ∘L (1 - P) = A := by
      dsimp only [A]
      rw [comp_assoc, comp_assoc, comp_assoc, projAnalysisOp_comp_proj hP.one_sub Φ]
    have hBQ : B ∘L (1 - P) = 0 := by
      dsimp only [B]
      rw [comp_assoc, comp_assoc, comp_assoc, projAnalysisOp_comp_one_sub hP Φ,
        comp_zero, comp_zero, comp_zero]
    have hAP : A ∘L P = 0 := by
      have hT₂P : projAnalysisOp (1 - P) Φ ∘L P = 0 := by
        simpa only [sub_sub_cancel] using projAnalysisOp_comp_one_sub hP.one_sub Φ
      dsimp only [A]
      rw [comp_assoc, comp_assoc, comp_assoc, hT₂P, comp_zero, comp_zero, comp_zero]
    have hBP : B ∘L P = B := by
      dsimp only [B]; rw [comp_assoc, comp_assoc, comp_assoc, projAnalysisOp_comp_proj hP Φ]
    refine ⟨?_, ?_⟩
    · have h1 := congrArg (· ∘L (1 - P)) hAB
      rw [add_comp, zero_comp, hAQ, hBQ, add_zero] at h1; exact h1
    · have h2 := congrArg (· ∘L P) hAB
      rw [add_comp, zero_comp, hAP, hBP, zero_add] at h2; exact h2
  · rintro ⟨hA, hB⟩; rw [hA, hB, add_zero]

/-- **Operator-form characterization of piecewise Parseval scaling.** With
`T₁ = projAnalysisOp P Φ`, `T₂ = projAnalysisOp (1 - P) Φ`, `D₁ = diagOp a`, and `D₂ = diagOp b`,
`fun i ↦ a i • P (Φ i) + b i • (1 - P) (Φ i)` is Parseval iff `T₁* D₁² T₁ = P`,
`T₂* D₂² T₂ = 1 - P`, `T₁* D₁ D₂ T₂ = 0`, and `T₂* D₂ D₁ T₁ = 0`. -/
theorem isParseval_piecewise_iff_projAnalysisOp_eq {P : E →L[ℝ] E} (hP : IsStarProjection P)
    (a b : ι → ℝ) (Φ : ι → E) :
    IsParseval ℝ (fun i ↦ a i • P (Φ i) + b i • (1 - P) (Φ i)) ↔
      (projAnalysisOp P Φ).adjoint ∘L (diagOp a ∘L diagOp a) ∘L projAnalysisOp P Φ = P ∧
        (projAnalysisOp (1 - P) Φ).adjoint ∘L (diagOp b ∘L diagOp b) ∘L
          projAnalysisOp (1 - P) Φ = 1 - P ∧
        (projAnalysisOp P Φ).adjoint ∘L diagOp a ∘L diagOp b ∘L
          projAnalysisOp (1 - P) Φ = 0 ∧
        (projAnalysisOp (1 - P) Φ).adjoint ∘L diagOp b ∘L diagOp a ∘L
          projAnalysisOp P Φ = 0 := by
  constructor
  · intro hp
    obtain ⟨hpP, hpQ, _⟩ :=
      (isParseval_piecewise_iff_proj_parseval_and_sum_eq_zero hP a b Φ).mp hp
    have hY := (isParseval_projToRange_iff_projAnalysisOp_sq_eq hP a Φ).mp hpP
    have hZ := (isParseval_projToRange_iff_projAnalysisOp_sq_eq hP.one_sub b Φ).mp hpQ
    have hS := isParseval_iff_frameOp_eq_one.mp hp
    rw [frameOp_piecewise_eq_projAnalysisOp P a b Φ, hY, hZ, add_sub_cancel, add_assoc] at hS
    have hcross_sum :
        ((projAnalysisOp P Φ).adjoint ∘L diagOp a ∘L diagOp b ∘L projAnalysisOp (1 - P) Φ) +
          ((projAnalysisOp (1 - P) Φ).adjoint ∘L diagOp b ∘L diagOp a ∘L
            projAnalysisOp P Φ) = 0 := by simpa using sub_eq_zero.mpr hS
    obtain ⟨h12, h21⟩ := (cross_projAnalysisOp_add_eq_zero_iff hP a b Φ).mp hcross_sum
    exact ⟨hY, hZ, h12, h21⟩
  · rintro ⟨hY, hZ, h12, h21⟩
    rw [isParseval_iff_frameOp_eq_one, frameOp_piecewise_eq_projAnalysisOp P a b Φ,
      hY, hZ, h12, h21, add_zero, add_zero, add_sub_cancel]

/-- **Operator-form characterization of `P`-piecewise scalability.** -/
theorem isPiecewiseScalableWith_iff_exists_projAnalysisOp_eq {Φ : ι → E} (hΦ : IsFrame ℝ Φ)
    {P : E →L[ℝ] E} (hP : IsStarProjection P) :
    IsPiecewiseScalableWith ℝ P Φ ↔
      ∃ a b : ι → ℝ,
        (projAnalysisOp P Φ).adjoint ∘L (diagOp a ∘L diagOp a) ∘L projAnalysisOp P Φ = P ∧
          (projAnalysisOp (1 - P) Φ).adjoint ∘L (diagOp b ∘L diagOp b) ∘L
            projAnalysisOp (1 - P) Φ = 1 - P ∧
          (projAnalysisOp P Φ).adjoint ∘L diagOp a ∘L diagOp b ∘L
            projAnalysisOp (1 - P) Φ = 0 ∧
          (projAnalysisOp (1 - P) Φ).adjoint ∘L diagOp b ∘L diagOp a ∘L
            projAnalysisOp P Φ = 0 := by
  rw [isPiecewiseScalableWith_iff]
  simp only [RCLike.ofReal_real_eq_id, id_eq, isParseval_piecewise_iff_projAnalysisOp_eq hP]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hΦ, hP, h⟩⟩

private lemma inner_cross_projAnalysisOp_self (P Q : E →L[ℝ] E) (a b : ι → ℝ) (Φ : ι → E)
    (x : E) :
    ⟪((projAnalysisOp P Φ).adjoint ∘L diagOp a ∘L diagOp b ∘L projAnalysisOp Q Φ) x, x⟫_ℝ =
      ∑ i : ι, a i * b i * ⟪x, P (Φ i)⟫_ℝ * ⟪x, Q (Φ i)⟫_ℝ := by
  simp only [comp_apply]; rw [adjoint_inner_left, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [diagOp_apply, projAnalysisOp_apply, RCLike.inner_apply, conj_trivial]; ring

private lemma adjoint_cross_projAnalysisOp (P Q : E →L[ℝ] E) (a b : ι → ℝ) (Φ : ι → E) :
    ((projAnalysisOp P Φ).adjoint ∘L diagOp a ∘L diagOp b ∘L projAnalysisOp Q Φ).adjoint =
      (projAnalysisOp Q Φ).adjoint ∘L diagOp b ∘L diagOp a ∘L projAnalysisOp P Φ := by
  simp only [adjoint_comp, adjoint_adjoint, adjoint_diagOp]; rfl

end HilbertOperatorIdentities

private lemma forall_sum_colMatrix_mul_eq_zero_iff_cross_op_eq_zero {n m : ℕ}
    (P : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (a b : Fin m → ℝ) (Φ : Fin m → EuclideanSpace ℝ (Fin n)) :
    (∀ j ℓ : Fin n, ∑ i : Fin m, colMatrix (fun i ↦ a i • P (Φ i)) j i *
        colMatrix (fun i ↦ b i • (1 - P) (Φ i)) ℓ i = 0) ↔
      (projAnalysisOp P Φ).adjoint ∘L diagOp a ∘L diagOp b ∘L projAnalysisOp (1 - P) Φ = 0 ∧
        (projAnalysisOp (1 - P) Φ).adjoint ∘L diagOp b ∘L diagOp a ∘L
          projAnalysisOp P Φ = 0 := by
  let A := (projAnalysisOp P Φ).adjoint ∘L diagOp a ∘L diagOp b ∘L projAnalysisOp (1 - P) Φ
  let B := (projAnalysisOp (1 - P) Φ).adjoint ∘L diagOp b ∘L diagOp a ∘L projAnalysisOp P Φ
  have hAdj : A.adjoint = B := adjoint_cross_projAnalysisOp P (1 - P) a b Φ
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  have hentry : ∀ j ℓ : Fin n, ⟪A (e ℓ), e j⟫_ℝ = ∑ i : Fin m,
      colMatrix (fun i ↦ a i • P (Φ i)) j i * colMatrix (fun i ↦ b i • (1 - P) (Φ i)) ℓ i :=
    fun j ℓ ↦ by
      simp only [A, comp_apply]; rw [adjoint_inner_left, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hej : ⟪e j, P (Φ i)⟫_ℝ = P (Φ i) j := by
        rw [← e.repr_apply_apply (P (Φ i)) j, EuclideanSpace.basisFun_repr]
      have heℓ : ⟪e ℓ, (1 - P) (Φ i)⟫_ℝ = (1 - P) (Φ i) ℓ := by
        rw [← e.repr_apply_apply ((1 - P) (Φ i)) ℓ, EuclideanSpace.basisFun_repr]
      simp only [diagOp_apply, projAnalysisOp_apply, RCLike.inner_apply, conj_trivial,
        colMatrix_apply, PiLp.smul_apply, smul_eq_mul, hej, heℓ]; ring
  change _ ↔ A = 0 ∧ B = 0
  constructor
  · intro hrow
    have hA : A = 0 := by
      refine ContinuousLinearMap.coe_inj.mp (e.toBasis.ext fun ℓ ↦ ?_)
      ext j
      simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.toLinearMap_zero,
        LinearMap.zero_apply, PiLp.zero_apply, OrthonormalBasis.coe_toBasis]
      rw [← EuclideanSpace.basisFun_repr, e.repr_apply_apply, real_inner_comm,
        hentry j ℓ, hrow j ℓ]
    exact ⟨hA, by rw [← hAdj, hA, map_zero]⟩
  · rintro ⟨hA, _⟩ j ℓ; rw [← hentry j ℓ, hA, zero_apply, inner_zero_left]

/-- **Equivalence of synthesis-matrix row orthogonality and cross-term inner-product vanishing.**
On `EuclideanSpace ℝ (Fin n)`, for an orthogonal projection `P` and `a b : Fin m → ℝ`, every row
of `colMatrix (fun i ↦ a i • P (Φ i))` is orthogonal to every row of
`colMatrix (fun i ↦ b i • (1 - P) (Φ i))` iff
`∑ i, a i * b i * ⟪x, P (Φ i)⟫_ℝ * ⟪x, (1 - P) (Φ i)⟫_ℝ = 0` for every `x`. -/
theorem forall_sum_colMatrix_mul_eq_zero_iff_sum_inner_eq_zero {n m : ℕ}
    {P : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)} (hP : IsStarProjection P)
    (a b : Fin m → ℝ) (Φ : Fin m → EuclideanSpace ℝ (Fin n)) :
    (∀ j ℓ : Fin n, ∑ i : Fin m, colMatrix (fun i ↦ a i • P (Φ i)) j i *
        colMatrix (fun i ↦ b i • (1 - P) (Φ i)) ℓ i = 0) ↔
      ∀ x : EuclideanSpace ℝ (Fin n),
        ∑ i : Fin m, a i * b i * ⟪x, P (Φ i)⟫_ℝ * ⟪x, (1 - P) (Φ i)⟫_ℝ = 0 := by
  rw [forall_sum_colMatrix_mul_eq_zero_iff_cross_op_eq_zero]
  let A := (projAnalysisOp P Φ).adjoint ∘L diagOp a ∘L diagOp b ∘L projAnalysisOp (1 - P) Φ
  let B := (projAnalysisOp (1 - P) Φ).adjoint ∘L diagOp b ∘L diagOp a ∘L projAnalysisOp P Φ
  change A = 0 ∧ B = 0 ↔ _
  constructor
  · rintro ⟨hA, _⟩ x
    rw [← inner_cross_projAnalysisOp_self P (1 - P) a b Φ x]
    change ⟪A x, x⟫_ℝ = 0; rw [hA, zero_apply, inner_zero_left]
  · intro hsum
    have hAdj : A.adjoint = B := adjoint_cross_projAnalysisOp P (1 - P) a b Φ
    have hAB_sa : IsSelfAdjoint (A + B) := by
      rw [ContinuousLinearMap.isSelfAdjoint_iff', map_add, hAdj,
        ← ContinuousLinearMap.adjoint_adjoint A, hAdj, add_comm]
    have hAB_zero : A + B = 0 := by
      refine eq_of_isSelfAdjoint_real_inner_eq hAB_sa (IsSelfAdjoint.zero _) fun x ↦ ?_
      have hAx : ⟪A x, x⟫_ℝ = 0 := by
        dsimp only [A]; rw [inner_cross_projAnalysisOp_self P (1 - P) a b Φ x, hsum x]
      have hBx : ⟪B x, x⟫_ℝ = 0 := by
        dsimp only [B]
        have hcomm : ∑ i : Fin m, b i * a i * ⟪x, (1 - P) (Φ i)⟫_ℝ * ⟪x, P (Φ i)⟫_ℝ =
            ∑ i : Fin m, a i * b i * ⟪x, P (Φ i)⟫_ℝ * ⟪x, (1 - P) (Φ i)⟫_ℝ :=
          Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [inner_cross_projAnalysisOp_self (1 - P) P b a Φ x, hcomm, hsum x]
      rw [add_apply, inner_add_left, hAx, hBx, add_zero, zero_apply, inner_zero_left]
    exact (cross_projAnalysisOp_add_eq_zero_iff hP a b Φ).mp hAB_zero

/-- **Synthesis-matrix row-orthogonality characterization of piecewise Parseval scaling.** -/
theorem isParseval_piecewise_iff_proj_parseval_and_colMatrix_orthog {n m : ℕ}
    {P : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)} (hP : IsStarProjection P)
    (a b : Fin m → ℝ) (Φ : Fin m → EuclideanSpace ℝ (Fin n)) :
    IsParseval ℝ (fun i ↦ a i • P (Φ i) + b i • (1 - P) (Φ i)) ↔
      IsParseval ℝ (fun i ↦ a i • projToRange P (Φ i)) ∧
        IsParseval ℝ (fun i ↦ b i • projToRange (1 - P) (Φ i)) ∧
        ∀ j ℓ : Fin n, ∑ i : Fin m, colMatrix (fun i ↦ a i • P (Φ i)) j i *
          colMatrix (fun i ↦ b i • (1 - P) (Φ i)) ℓ i = 0 := by
  rw [isParseval_piecewise_iff_proj_parseval_and_sum_eq_zero hP a b Φ,
    forall_sum_colMatrix_mul_eq_zero_iff_sum_inner_eq_zero hP a b Φ]

/-- **Synthesis-matrix row-orthogonality characterization of `P`-piecewise scalability.** -/
theorem isPiecewiseScalableWith_iff_proj_parseval_and_colMatrix_orthog {n m : ℕ}
    {Φ : Fin m → EuclideanSpace ℝ (Fin n)} (hΦ : IsFrame ℝ Φ)
    {P : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)} (hP : IsStarProjection P) :
    IsPiecewiseScalableWith ℝ P Φ ↔
      ∃ a b : Fin m → ℝ, IsParseval ℝ (fun i ↦ a i • projToRange P (Φ i)) ∧
        IsParseval ℝ (fun i ↦ b i • projToRange (1 - P) (Φ i)) ∧
        ∀ j ℓ : Fin n, ∑ i : Fin m, colMatrix (fun i ↦ a i • P (Φ i)) j i *
          colMatrix (fun i ↦ b i • (1 - P) (Φ i)) ℓ i = 0 := by
  rw [isPiecewiseScalableWith_iff_proj_parseval_and_orthog hΦ hP]
  refine exists_congr fun a ↦ exists_congr fun b ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  exact (forall_sum_colMatrix_mul_eq_zero_iff_sum_inner_eq_zero hP a b Φ).symm

end OperatorForm

end Papers.arxiv_2203_12678
