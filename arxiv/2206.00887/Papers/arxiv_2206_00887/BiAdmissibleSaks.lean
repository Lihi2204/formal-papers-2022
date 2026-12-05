module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karsten Kruse, Christian Seifert, "A note
   on the Lumer--Phillips theorem for bi-continuous semigroups", arXiv:2206.00887,
   https://arxiv.org/abs/2206.00887, DOI: https://doi.org/10.4171/ZAA/1709. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LocallyConvex.MixedTopology
public import PaperLib.Analysis.LocallyConvex.SubmixedTopology
public import PaperLib.Analysis.LocallyConvex.SemiReflexive
public import PaperLib.Analysis.LocallyConvex.SaksCompleteness
public import PaperLib.Analysis.Semigroups.LocallyConvexDissipative
public import PaperLib.Analysis.Semigroups.BiContinuous
public import PaperLib.Analysis.Semigroups.BiContinuousGeneration

/-!
# Section 2: Saks Spaces, Bi-Admissible Spaces, and Bi-Continuous Semigroups

This module formalizes Section 2 (`sect:notions`) of Karsten Kruse and Christian Seifert,
*A note on the Lumer--Phillips theorem for bi-continuous semigroups* (`arXiv:2206.00887v1`,
`lumer_phillips-rev01.tex`, lines 129–408), using only standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence (`arXiv:2206.00887v1`)

* Definition 2.1 (`defn:mixed_top_Saks`, `eq:saks`): `mixedTopology_characterization`
* Definition 2.2: `IsCompleteSaks`, `IsSeqCompleteSaks`, `IsSemiReflexiveSaks`,
  `IsCSequentialSaks`
* Remark 2.3 (`rem:mixed_norming`): `toMixedSaks_seqComplete_and_norming`
* Definition 2.4 (`defn:submixed_top`) & Remark 2.5 (`rem:mixed=submixed`):
  `submixed_sandwich_and_same_sequences`, `submixed_eq_mixed_of_decompose`,
  `submixed_eq_mixed_of_isCompact_closedBall`
* Remark 2.6 (`rem:submixed_norming`): `isNormingSeminormSystem_submixedUnit`
* Definition & Lemma 2.7 (`lumer_phillips-rev01.tex:262–279`): `IsBiAdmissibleSpace`,
  `isSeqCompleteSet_closedBall_iff_bounded_cauchy`, `isSeqComplete_saksSpace_iff_isBiAdmissible`
* Definition 2.8 (`defn:bi_continuous`) & Remark 2.9 (`rem:sequentially_mixed_bi_cont`):
  `tendsto_mixed_iff_bounded_and_coarse`, `biContinuous_iff_seqEquicontinuous_of_seqEq`,
  `biContinuous_iff_seqEquicontinuous_mixed`, `biContinuous_iff_seqEquicontinuous_submixed`
* Definition 2.10 & Remark 2.11 (`rem:relation_gamma_bi_cont_sg`):
  `biContinuous_of_lcSemigroup_locallyEquicontinuous`, `quasiEquicontinuous_of_isCSequential`
* Definition 2.12 (`defn:equitight`) & lines 375–380:
  `isEquicontinuous_mixed_of_isEquitight`, `isQuasiEquitight_iff_quasiEquicontinuous_mixed`,
  `isQuasiEquitight_and_equiv_of_isCSequential`
* Definition 2.13 (`defn:bi_cont_generator`) & Proposition 2.14 (`prop:generator`):
  `generator_isBiClosed_and_isBiDense`
* Joint non-vacuity witness on `ℓ^∞`: `section2_nonvacuity_ellInfty`
-/

public section

namespace Papers.arxiv_2206_00887

open Filter Set Topology LocallyConvex
open scoped NNReal ENNReal

universe u v

/-! ### 1. Mixed Topology and Saks Spaces (Definitions 2.1–2.2, Remark 2.3) -/

section MixedAndSaks

variable {𝕜 : Type u} [RCLike 𝕜] {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [CompleteSpace X]

/-- **Definition 2.1** (`defn:mixed_top_Saks`): the mixed topology `γ = S.mixedTopology` sits
between the norm topology and `τ = S.coarseTopology`, coincides with `τ` on every norm-bounded
set, and is the finest linear topology (`IsTopologicalAddGroup`) coinciding with `τ` on
norm-bounded sets. (In Mathlib's `TopologicalSpace` order, `τ₁ ≤ τ₂` means `τ₁` is finer than
`τ₂`.) -/
theorem mixedTopology_characterization (S : SaksSpace 𝕜 X) :
    (UniformSpace.toTopologicalSpace : TopologicalSpace X) ≤ S.mixedTopology ∧
      S.mixedTopology ≤ S.coarseTopology ∧
      (∀ B : Set X, Bornology.IsBounded B →
        TopologicalSpace.induced (Subtype.val : B → X) S.mixedTopology =
          TopologicalSpace.induced (Subtype.val : B → X) S.coarseTopology) ∧
      ∀ υ : TopologicalSpace X, @IsTopologicalAddGroup X υ _ →
        (∀ B : Set X, Bornology.IsBounded B →
          TopologicalSpace.induced (Subtype.val : B → X) υ =
            TopologicalSpace.induced (Subtype.val : B → X) S.coarseTopology) →
        S.mixedTopology ≤ υ :=
  ⟨S.norm_le_mixed, S.mixed_le_coarse,
    fun _ hB ↦ S.induced_mixedTopology_eq_coarse_of_isBounded hB,
    fun _ hυ heq ↦ S.mixedTopology_le_of_eq_on_bounded hυ heq⟩

/-- **Definition 2.2 (1)**: a Saks space `(X, ‖·‖, τ)` is *complete* if `(X, γ)` is complete. -/
def IsCompleteSaks (S : SaksSpace 𝕜 X) : Prop := CompleteSpace S.Mixed

theorem isCompleteSaks_def (S : SaksSpace 𝕜 X) :
    IsCompleteSaks S = CompleteSpace S.Mixed := by rfl

@[simp]
theorem isCompleteSaks_iff (S : SaksSpace 𝕜 X) : IsCompleteSaks S ↔ CompleteSpace S.Mixed := by
  rfl

/-- **Definition 2.2 (1)**: a Saks space `(X, ‖·‖, τ)` is *sequentially complete* if `(X, γ)` is
sequentially complete. -/
def IsSeqCompleteSaks (S : SaksSpace 𝕜 X) : Prop := IsSeqComplete S.Mixed

theorem isSeqCompleteSaks_def (S : SaksSpace 𝕜 X) :
    IsSeqCompleteSaks S = IsSeqComplete S.Mixed := by rfl

@[simp]
theorem isSeqCompleteSaks_iff (S : SaksSpace 𝕜 X) :
    IsSeqCompleteSaks S ↔ IsSeqComplete S.Mixed := by rfl

/-- **Definition 2.2 (2)**: a Saks space `(X, ‖·‖, τ)` is *semi-reflexive* if `(X, γ)` is
semi-reflexive. -/
def IsSemiReflexiveSaks (S : SaksSpace 𝕜 X) : Prop := IsSemiReflexive 𝕜 S.Mixed

theorem isSemiReflexiveSaks_def (S : SaksSpace 𝕜 X) :
    IsSemiReflexiveSaks S = IsSemiReflexive 𝕜 S.Mixed := by rfl

@[simp]
theorem isSemiReflexiveSaks_iff (S : SaksSpace 𝕜 X) :
    IsSemiReflexiveSaks S ↔ IsSemiReflexive 𝕜 S.Mixed := by rfl

/-- **Definition 2.2 (3)**: a Saks space `(X, ‖·‖, τ)` is *C-sequential* if `(X, γ)` is
C-sequential (every convex sequentially open subset of `(X, γ)` is open). -/
def IsCSequentialSaks [Module ℝ X] (S : SaksSpace 𝕜 X) : Prop := IsCSequential S.Mixed

theorem isCSequentialSaks_def [Module ℝ X] (S : SaksSpace 𝕜 X) :
    IsCSequentialSaks S = IsCSequential S.Mixed := by rfl

@[simp]
theorem isCSequentialSaks_iff [Module ℝ X] (S : SaksSpace 𝕜 X) :
    IsCSequentialSaks S ↔ IsCSequential S.Mixed := by rfl

omit [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X] in
private lemma isSeqComplete_congr_top [AddCommGroup X] {τ₁ τ₂ : TopologicalSpace X} (h : τ₁ = τ₂)
    [IsTopologicalAddGroup (WithLinTop τ₁)] [IsTopologicalAddGroup (WithLinTop τ₂)]
    [h₁ : IsSeqComplete (WithLinTop τ₁)] : IsSeqComplete (WithLinTop τ₂) := by
  subst h; exact h₁

/-- **Remark 2.3** (`rem:mixed_norming`): if `(X, ‖·‖, τ)` is a sequentially complete Saks space,
then `(X, ‖·‖, γ)` is also a sequentially complete Saks space, and `S.mixedCanonicalSeminorms` is a
norming directed system of continuous seminorms generating `γ`. -/
theorem toMixedSaks_seqComplete_and_norming (S : SaksSpace 𝕜 X) [IsSeqComplete S.Mixed] :
    IsSeqComplete S.toMixedSaks.Mixed ∧
      IsNormingSeminormSystem 𝕜 S.mixedTopology S.mixedCanonicalSeminorms := by
  refine ⟨?_, S.isNormingSeminormSystem_mixedCanonicalSeminorms⟩
  have htop : S.toMixedSaks.mixedTopology = S.mixedTopology := by
    rw [S.toMixedSaks.mixedTopology_def, S.toMixedSaks_coarseTopology,
      S.mixedTopology_mixedTopology]
  exact isSeqComplete_congr_top htop.symm

end MixedAndSaks

/-! ### 2. Submixed Topology (Definition 2.4, Remarks 2.5–2.6) -/

section Submixed

variable {𝕜 : Type u} [RCLike 𝕜] {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [CompleteSpace X]

/-- **Remark 2.5 (a)** (`rem:mixed=submixed`): the submixed topology `γ_s` satisfies
`τ ⊆ γ_s ⊆ γ` (i.e., `S.mixedTopology ≤ S.submixedTopologyOf hΓ ≤ S.coarseTopology`) and has the
same convergent sequences as `γ`. -/
theorem submixed_sandwich_and_same_sequences (S : SaksSpace 𝕜 X) {Γ : Set (Seminorm 𝕜 X)}
    (hΓ : IsNormingSeminormSystem 𝕜 S.coarseTopology Γ) :
    S.mixedTopology ≤ S.submixedTopologyOf hΓ ∧
      S.submixedTopologyOf hΓ ≤ S.coarseTopology ∧
      ∀ (u : ℕ → X) (x : X),
        Tendsto u atTop (@nhds X (S.submixedTopologyOf hΓ) x) ↔
          Tendsto u atTop (@nhds X S.mixedTopology x) :=
  ⟨S.mixed_le_submixedOf hΓ, S.submixedOf_le_coarse hΓ,
    fun _ _ ↦ S.tendsto_submixedTopologyOf_iff hΓ⟩

/-- **Remark 2.5 (b)(i)** (`rem:mixed=submixed`): under the approximate decomposition condition
for every `x ∈ X`, `ε > 0`, and `p ∈ Γ`, we have `γ_s = γ`. -/
theorem submixed_eq_mixed_of_decompose (S : SaksSpace 𝕜 X) {Γ : Set (Seminorm 𝕜 X)}
    (hΓ : IsNormingSeminormSystem 𝕜 S.coarseTopology Γ)
    (hdec : ∀ (x : X) (ε : ℝ), 0 < ε → ∀ p ∈ Γ,
      ∃ y z : X, x = y + z ∧ p z = 0 ∧ ‖y‖ ≤ p x + ε) :
    S.submixedTopologyOf hΓ = S.mixedTopology :=
  S.submixedTopologyOf_eq_mixedTopology_of_decompose hΓ hdec

/-- **Remark 2.5 (b)(ii)** (`rem:mixed=submixed`): if the closed `‖·‖`-unit ball is `τ`-compact,
then `γ_s = γ`. -/
theorem submixed_eq_mixed_of_isCompact_closedBall (S : SaksSpace 𝕜 X) {Γ : Set (Seminorm 𝕜 X)}
    (hΓ : IsNormingSeminormSystem 𝕜 S.coarseTopology Γ)
    (hcpt : @IsCompact X S.coarseTopology (Metric.closedBall (0 : X) 1)) :
    S.submixedTopologyOf hΓ = S.mixedTopology :=
  S.submixedTopologyOf_eq_mixedTopology_of_isCompact_closedBall hΓ hcpt

/-- **Remark 2.6** (`rem:submixed_norming`): the family `submixedUnitSeminorms` (with null
weights in `[0, 1]`) is a norming directed system of continuous seminorms generating `γ_s`. -/
theorem isNormingSeminormSystem_submixedUnit (S : SaksSpace 𝕜 X) {Γ : Set (Seminorm 𝕜 X)}
    (hΓ : IsNormingSeminormSystem 𝕜 S.coarseTopology Γ) :
    IsNormingSeminormSystem 𝕜 (S.submixedTopologyOf hΓ)
      (submixedUnitSeminorms 𝕜 fun _ hp ↦ hΓ.le_norm_of_mem hp) := by
  rw [S.submixedTopologyOf_def]
  exact isNormingSeminormSystem_submixedUnitSeminorms hΓ

end Submixed

/-! ### 3. Bi-Admissible Spaces (Definition & Lemma 2.7) -/

section BiAdmissible

/-- **Definition 2.7** (`lumer_phillips-rev01.tex:262`): a triple `(X, ‖·‖, τ)` (with `(X, ‖·‖)` a
Banach space and `τ` Hausdorff locally convex) is a *bi-admissible space* if `τ` is coarser than
the norm topology, `τ` is sequentially complete on the closed `‖·‖`-unit ball, and `(X, τ)'` is
norming for `X`. -/
def IsBiAdmissibleSpace (𝕜 : Type u) [RCLike 𝕜] {X : Type v} [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (τ : TopologicalSpace X) [hτ : IsHausdorffLCS 𝕜 τ] :
    Prop :=
  let _ : IsTopologicalAddGroup (WithLinTop τ) := hτ.toIsTopologicalAddGroup
  (UniformSpace.toTopologicalSpace : TopologicalSpace X) ≤ τ ∧
    IsSeqCompleteSet (toWithLinTop 𝕜 τ '' Metric.closedBall (0 : X) 1) ∧
    ∀ x : X, ‖x‖ = sSup {‖φ (toWithLinTop 𝕜 τ x)‖ |
      (φ : StrongDual 𝕜 (WithLinTop τ)) (_ : ∀ y : X, ‖φ (toWithLinTop 𝕜 τ y)‖ ≤ ‖y‖)}

theorem isBiAdmissibleSpace_def (𝕜 : Type u) [RCLike 𝕜] {X : Type v} [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (τ : TopologicalSpace X) [hτ : IsHausdorffLCS 𝕜 τ] :
    IsBiAdmissibleSpace 𝕜 τ =
      (let _ : IsTopologicalAddGroup (WithLinTop τ) := hτ.toIsTopologicalAddGroup
       (UniformSpace.toTopologicalSpace : TopologicalSpace X) ≤ τ ∧
        IsSeqCompleteSet (toWithLinTop 𝕜 τ '' Metric.closedBall (0 : X) 1) ∧
        ∀ x : X, ‖x‖ = sSup {‖φ (toWithLinTop 𝕜 τ x)‖ |
          (φ : StrongDual 𝕜 (WithLinTop τ)) (_ : ∀ y : X, ‖φ (toWithLinTop 𝕜 τ y)‖ ≤ ‖y‖)}) := by
  rfl

@[simp]
theorem isBiAdmissibleSpace_iff (𝕜 : Type u) [RCLike 𝕜] {X : Type v} [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (τ : TopologicalSpace X) [hτ : IsHausdorffLCS 𝕜 τ] :
    IsBiAdmissibleSpace 𝕜 τ ↔
      let _ : IsTopologicalAddGroup (WithLinTop τ) := hτ.toIsTopologicalAddGroup
      (UniformSpace.toTopologicalSpace : TopologicalSpace X) ≤ τ ∧
        IsSeqCompleteSet (toWithLinTop 𝕜 τ '' Metric.closedBall (0 : X) 1) ∧
        ∀ x : X, ‖x‖ = sSup {‖φ (toWithLinTop 𝕜 τ x)‖ |
          (φ : StrongDual 𝕜 (WithLinTop τ)) (_ : ∀ y : X, ‖φ (toWithLinTop 𝕜 τ y)‖ ≤ ‖y‖)} := by
  rfl

/-- Equivalence of sequential completeness on the closed unit ball and on all `‖·‖`-bounded sets
when the closed unit ball is `τ`-closed (`lumer_phillips-rev01.tex:262, 274–276`). -/
theorem isSeqCompleteSet_closedBall_iff_bounded_cauchy {𝕜 : Type u} [RCLike 𝕜] {X : Type v}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (τ : TopologicalSpace X)
    [hτ : IsHausdorffLCS 𝕜 τ] (hclosed : @IsClosed X τ (Metric.closedBall (0 : X) 1)) :
    let _ : IsTopologicalAddGroup (WithLinTop τ) := hτ.toIsTopologicalAddGroup
    IsSeqCompleteSet (toWithLinTop 𝕜 τ '' Metric.closedBall (0 : X) 1) ↔
      ∀ u : ℕ → X, Bornology.IsBounded (Set.range u) →
        CauchySeq (fun n ↦ toWithLinTop 𝕜 τ (u n)) →
        ∃ x : X, Tendsto u atTop (@nhds X τ x) := by
  let _ : IsTopologicalAddGroup (WithLinTop τ) := hτ.toIsTopologicalAddGroup
  let _ : ContinuousSMul 𝕜 (WithLinTop τ) := hτ.toContinuousSMul
  dsimp only
  rw [isSeqCompleteSet_iff]
  constructor
  · intro hseq u hbdd hcau
    obtain ⟨R, hR⟩ := hbdd.exists_norm_le
    let C : ℝ := max R 1
    have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
    let c : 𝕜 := algebraMap ℝ 𝕜 C
    have hc_ne : c ≠ 0 := by
      simpa [c] using (map_ne_zero (algebraMap ℝ 𝕜)).mpr hC_pos.ne'
    have hnorm_inv : ‖c⁻¹‖ = C⁻¹ := by
      rw [norm_inv, show ‖c‖ = C by simp [c, abs_of_pos hC_pos]]
    let v : ℕ → WithLinTop τ := fun n ↦ c⁻¹ • toWithLinTop 𝕜 τ (u n)
    have hv_mem : ∀ n, v n ∈ toWithLinTop 𝕜 τ '' Metric.closedBall (0 : X) 1 := fun n ↦ by
      refine ⟨c⁻¹ • u n, ?_, map_smul _ _ _⟩
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, hnorm_inv]
      have hun : ‖u n‖ ≤ C := (hR _ (mem_range_self n)).trans (le_max_left R 1)
      exact (inv_mul_le_iff₀ hC_pos).mpr (by simpa using hun)
    have hv_uc : UniformContinuous fun y : WithLinTop τ ↦ c⁻¹ • y :=
      uniformContinuous_of_continuousAt_zero
        (AddMonoidHom.mk' (fun y : WithLinTop τ ↦ c⁻¹ • y) fun _ _ ↦ smul_add _ _ _)
        (continuous_const_smul c⁻¹).continuousAt
    have hv_cau : CauchySeq v := hv_uc.comp_cauchySeq hcau
    obtain ⟨y, _, hy⟩ := hseq v hv_mem hv_cau
    refine ⟨c • (toWithLinTop 𝕜 τ).symm y, ?_⟩
    have hmul : Tendsto (fun n ↦ c • v n) atTop (𝓝 (c • y)) :=
      (continuous_const_smul c).continuousAt.tendsto.comp hy
    have hfun : (fun n ↦ c • v n) = fun n ↦ toWithLinTop 𝕜 τ (u n) := by
      funext n; simp [v, smul_smul, mul_inv_cancel₀ hc_ne]
    rw [hfun] at hmul
    exact hmul
  · intro hbdd_cau u hu_mem hcau
    let v : ℕ → X := fun n ↦ (toWithLinTop 𝕜 τ).symm (u n)
    have hv_ball : ∀ n, v n ∈ Metric.closedBall (0 : X) 1 := fun n ↦ by
      rcases hu_mem n with ⟨x, hx, hux⟩
      simpa [v, ← hux] using hx
    have hv_bdd : Bornology.IsBounded (Set.range v) :=
      Metric.isBounded_closedBall.subset (by rintro _ ⟨n, rfl⟩; exact hv_ball n)
    have hv_cau : CauchySeq (fun n ↦ toWithLinTop 𝕜 τ (v n)) := by
      simpa [v] using hcau
    obtain ⟨x, hx⟩ := hbdd_cau v hv_bdd hv_cau
    have hx_ball : x ∈ Metric.closedBall (0 : X) 1 :=
      hclosed.isSeqClosed hv_ball hx
    refine ⟨toWithLinTop 𝕜 τ x, ⟨x, hx_ball, rfl⟩, ?_⟩
    exact hx

/-- **Lemma 2.7** (`lumer_phillips-rev01.tex:264–279`): a Banach space `(X, ‖·‖)` with a Hausdorff
locally convex topology `τ` is a sequentially complete Saks space if and only if `(X, ‖·‖, τ)` is
a bi-admissible space. -/
theorem isSeqComplete_saksSpace_iff_isBiAdmissible {𝕜 : Type u} [RCLike 𝕜] {X : Type v}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X] (τ : TopologicalSpace X)
    [hτ : IsHausdorffLCS 𝕜 τ] :
    (∃ S : SaksSpace 𝕜 X, S.coarseTopology = τ ∧ IsSeqComplete S.Mixed) ↔
      IsBiAdmissibleSpace 𝕜 τ := by
  rw [isBiAdmissibleSpace_iff]
  constructor
  · rintro ⟨S, rfl, hseq⟩
    refine ⟨S.norm_le_coarse, ?_, ?_⟩
    · exact S.isSeqComplete_mixed_iff_isSeqCompleteSet_closedBall.mp hseq
    · exact (isClosed_closedBall_iff_norm_eq_sSup_strongDual (𝕜 := 𝕜)
        (τ := S.coarseTopology)).mp (S.isClosed_closedBall_coarse 1)
  · rintro ⟨h_le, hseq_ball, hnorm⟩
    have hclosed : @IsClosed X τ (Metric.closedBall (0 : X) 1) :=
      (isClosed_closedBall_iff_norm_eq_sSup_strongDual (𝕜 := 𝕜) (τ := τ)).mpr hnorm
    have hex : ∃ Γ : Set (Seminorm 𝕜 X), IsNormingSeminormSystem 𝕜 τ Γ :=
      (exists_isNormingSeminormSystem_iff_isClosed_closedBall h_le).mpr hclosed
    let S : SaksSpace 𝕜 X := ⟨τ, hτ, h_le, hex⟩
    refine ⟨S, rfl, ?_⟩
    exact S.isSeqComplete_mixed_iff_isSeqCompleteSet_closedBall.mpr hseq_ball

end BiAdmissible

/-! ### 4. Bi-Continuous Semigroups & Sequential Equivalence (Def. 2.8, Remark 2.9) -/

section BiContinuousSequential

variable {𝕜 : Type u} [RCLike 𝕜] {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [CompleteSpace X]

/-- **Remark 2.9 (a)** (`rem:sequentially_mixed_bi_cont`): a sequence in `X` converges in the mixed
topology `γ` if and only if it is `‖·‖`-bounded and converges in `τ`. -/
theorem tendsto_mixed_iff_bounded_and_coarse (S : SaksSpace 𝕜 X) {u : ℕ → X} {x : X} :
    Tendsto u atTop (@nhds X S.mixedTopology x) ↔
      Bornology.IsBounded (Set.range u) ∧ Tendsto u atTop (@nhds X S.coarseTopology x) :=
  S.tendsto_mixedTopology_iff

/-- **Remark 2.9 (b)** (`rem:sequentially_mixed_bi_cont`): for any topological additive group
topology `υ` on `X` sharing its convergent sequences with `γ = S.mixedTopology` (in particular,
any Hausdorff LCS topology `υ` with the same convergent sequences as `γ`, such as `γ` itself or
`γ_s`), a linear semigroup `(T(t))_{t ≥ 0}` extends to a `τ`-bi-continuous semigroup if and only if
it is `υ`-strongly continuous and locally sequentially `υ`-equicontinuous.
(The paper states this for sequentially complete Saks spaces, where Definition 2.8 is set; the
equivalence holds for every Saks space `(X, ‖·‖, τ)`.) -/
theorem biContinuous_iff_seqEquicontinuous_of_seqEq (S : SaksSpace 𝕜 X)
    {υ : TopologicalSpace X} (hυ : @IsTopologicalAddGroup X υ _)
    (h_seq : ∀ (u : ℕ → X) (x : X),
      Tendsto u atTop (@nhds X υ x) ↔ Tendsto u atTop (@nhds X S.mixedTopology x))
    (T : ℝ≥0 → X →ₗ[𝕜] X) (h0 : T 0 = LinearMap.id)
    (hadd : ∀ t s : ℝ≥0, T (t + s) = (T t).comp (T s)) :
    (∃ U : BiContinuousSemigroup S, ∀ (t : ℝ≥0) (x : X), U t x = T t x) ↔
      (∀ x : X, Continuous (fun t : ℝ≥0 ↦ toWithLinTop 𝕜 υ (T t x))) ∧
        ∀ (T₀ : ℝ≥0) (u : ℕ → X), Tendsto u atTop (@nhds X υ 0) →
          let _ : IsTopologicalAddGroup (WithLinTop υ) := hυ
          TendstoUniformlyOn (fun (n : ℕ) (t : ℝ≥0) ↦ toWithLinTop 𝕜 υ (T t (u n)))
            0 atTop (Icc 0 T₀) := by
  let _ : IsTopologicalAddGroup (WithLinTop υ) := hυ
  constructor
  · rintro ⟨U, hU⟩
    have h := U.continuous_and_seqEquicontinuous_of_seqEq hυ h_seq
    refine ⟨fun x ↦ ?_, fun T₀ u hu ↦ ?_⟩
    · have hcongr : (fun t : ℝ≥0 ↦ toWithLinTop 𝕜 υ (T t x)) =
          fun t : ℝ≥0 ↦ toWithLinTop 𝕜 υ (U t x) := by
        funext t; rw [hU t x]
      rw [hcongr]; exact h.1 x
    · have hcongr : (fun (n : ℕ) (t : ℝ≥0) ↦ toWithLinTop 𝕜 υ (T t (u n))) =
          fun (n : ℕ) (t : ℝ≥0) ↦ toWithLinTop 𝕜 υ (U t (u n)) := by
        funext n t; rw [hU t (u n)]
      rw [hcongr]; exact h.2 T₀ u hu
  · rintro ⟨hcont, heq⟩
    exact ⟨BiContinuousSemigroup.ofSeqEquicontinuous hυ h_seq T h0 hadd hcont heq,
      fun t x ↦ BiContinuousSemigroup.ofSeqEquicontinuous_apply hυ h_seq T h0 hadd hcont heq t x⟩

/-- **Remark 2.9 (b)** specialized to `υ = S.mixedTopology` (`γ`). -/
theorem biContinuous_iff_seqEquicontinuous_mixed (S : SaksSpace 𝕜 X)
    (T : ℝ≥0 → X →ₗ[𝕜] X) (h0 : T 0 = LinearMap.id)
    (hadd : ∀ t s : ℝ≥0, T (t + s) = (T t).comp (T s)) :
    (∃ U : BiContinuousSemigroup S, ∀ (t : ℝ≥0) (x : X), U t x = T t x) ↔
      (∀ x : X, Continuous (fun t : ℝ≥0 ↦ toWithLinTop 𝕜 S.mixedTopology (T t x))) ∧
        ∀ (T₀ : ℝ≥0) (u : ℕ → X), Tendsto u atTop (@nhds X S.mixedTopology 0) →
          TendstoUniformlyOn (fun (n : ℕ) (t : ℝ≥0) ↦ toWithLinTop 𝕜 S.mixedTopology (T t (u n)))
            0 atTop (Icc 0 T₀) :=
  biContinuous_iff_seqEquicontinuous_of_seqEq S
    S.isHausdorffLCS_mixed.toIsTopologicalAddGroup (fun _ _ ↦ Iff.rfl) T h0 hadd

/-- **Remark 2.9 (b)** specialized to any submixed topology `γ_s = S.submixedTopologyOf hΓ`. -/
theorem biContinuous_iff_seqEquicontinuous_submixed (S : SaksSpace 𝕜 X)
    {Γ : Set (Seminorm 𝕜 X)} (hΓ : IsNormingSeminormSystem 𝕜 S.coarseTopology Γ)
    (T : ℝ≥0 → X →ₗ[𝕜] X) (h0 : T 0 = LinearMap.id)
    (hadd : ∀ t s : ℝ≥0, T (t + s) = (T t).comp (T s)) :
    (∃ U : BiContinuousSemigroup S, ∀ (t : ℝ≥0) (x : X), U t x = T t x) ↔
      (∀ x : X, Continuous (fun t : ℝ≥0 ↦ toWithLinTop 𝕜 (S.submixedTopologyOf hΓ) (T t x))) ∧
        ∀ (T₀ : ℝ≥0) (u : ℕ → X), Tendsto u atTop (@nhds X (S.submixedTopologyOf hΓ) 0) →
          TendstoUniformlyOn
            (fun (n : ℕ) (t : ℝ≥0) ↦ toWithLinTop 𝕜 (S.submixedTopologyOf hΓ) (T t (u n)))
            0 atTop (Icc 0 T₀) :=
  biContinuous_iff_seqEquicontinuous_of_seqEq S
    (S.isHausdorffLCS_submixedOf hΓ).toIsTopologicalAddGroup
    (fun _ _ ↦ S.tendsto_submixedTopologyOf_iff hΓ) T h0 hadd

end BiContinuousSequential

/-! ### 5. Locally / Quasi-Equicontinuous Semigroups & Equitightness (Defs. 2.10–2.12) -/

section EquicontinuityAndEquitightness

variable {𝕜 : Type u} [RCLike 𝕜] {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [CompleteSpace X]

/-- **Remark 2.11 (forward direction)** (`rem:relation_gamma_bi_cont_sg`): every `γ`-strongly
continuous, locally `γ`-equicontinuous semigroup on `S.Mixed` defines a `τ`-bi-continuous
semigroup on `S`. -/
theorem biContinuous_of_lcSemigroup_locallyEquicontinuous [Module ℝ X] [IsScalarTower ℝ 𝕜 X]
    (S : SaksSpace 𝕜 X) (U : LCSemigroup 𝕜 S.Mixed) (hU : U.IsLocallyEquicontinuous) :
    ∃ T : BiContinuousSemigroup S, ∀ (t : ℝ≥0) (x : X),
      T t x = (toWithLinTop 𝕜 S.mixedTopology).symm (U t (toWithLinTop 𝕜 S.mixedTopology x)) :=
  ⟨U.toBiContinuousSemigroup hU.isLocallySeqEquicontinuous,
    fun t x ↦ U.toBiContinuousSemigroup_apply hU.isLocallySeqEquicontinuous t x⟩

/-- **Remark 2.11 (converse under C-sequentiality)** (`rem:relation_gamma_bi_cont_sg`): if
`(X, ‖·‖, τ)` is C-sequential, then every `τ`-bi-continuous semigroup `T` induces a
quasi-`γ`-equicontinuous (and hence locally `γ`-equicontinuous) semigroup on `S.Mixed`. -/
theorem quasiEquicontinuous_of_isCSequential [Module ℝ X] [IsScalarTower ℝ 𝕜 X]
    (S : SaksSpace 𝕜 X) [IsCSequential S.Mixed] (T : BiContinuousSemigroup S) :
    T.toLCSemigroupMixed.IsQuasiEquicontinuous ∧ T.toLCSemigroupMixed.IsLocallyEquicontinuous :=
  ⟨T.isQuasiEquicontinuous_toLCSemigroupMixed, T.isLocallyEquicontinuous_toLCSemigroupMixed⟩

/-- **Equitightness implies `γ`-equicontinuity** (`lumer_phillips-rev01.tex:375–376`, cf.
Kruse–Schwenninger Proposition 3.16): every uniformly norm-bounded, `(‖·‖, τ)`-equitight family
of bounded linear operators is `γ`-equicontinuous. -/
theorem isEquicontinuous_mixed_of_isEquitight {S : SaksSpace 𝕜 X} {I : Type*}
    {F : I → X →L[𝕜] X} (hbdd : Bornology.IsBounded (Set.range fun i : I ↦ ‖F i‖))
    (heq : S.IsEquitightFamily I (fun i ↦ (F i).toLinearMap)) :
    IsEquicontinuousFamily (E := S.Mixed) I (fun i ↦
      (toWithLinTop 𝕜 S.mixedTopology).toLinearMap.comp
        ((F i).toLinearMap.comp (toWithLinTop 𝕜 S.mixedTopology).symm.toLinearMap)) :=
  heq.isEquicontinuousFamily_mixed hbdd

/-- **Equivalence of quasi-`γ`-equicontinuity and quasi-`(‖·‖, τ)`-equitightness**
(`lumer_phillips-rev01.tex:379–380`): for any bi-continuous semigroup `T` on a Saks space `S`,
`T` is quasi-`(‖·‖, τ)`-equitight if and only if some exponential rescaling `T.rescale α` is
`γ`-equicontinuous. -/
theorem isQuasiEquitight_iff_quasiEquicontinuous_mixed {S : SaksSpace 𝕜 X}
    (T : BiContinuousSemigroup S) :
    T.IsQuasiEquitight ↔
      ∃ α : ℝ, IsEquicontinuousFamily (E := S.Mixed) ℝ≥0 (fun t ↦
        (toWithLinTop 𝕜 S.mixedTopology).toLinearMap.comp
          ((T.rescale α t).toLinearMap.comp
            (toWithLinTop 𝕜 S.mixedTopology).symm.toLinearMap)) := by
  rw [T.isQuasiEquitight_iff]
  constructor
  · rintro ⟨α₁, hα₁⟩
    obtain ⟨M, ω, hM, hexp⟩ := T.exp_bounded
    let α : ℝ := max α₁ ω
    have hbdd : Bornology.IsBounded (Set.range fun t : ℝ≥0 ↦ ‖T.rescale α t‖) := by
      refine Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨M, ?_⟩
      rintro _ ⟨t, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)]
      have hres_norm : ‖T.rescale α t‖ ≤ Real.exp (-α * (t : ℝ)) * ‖T t‖ := by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
        rw [T.rescale_apply, norm_smul, norm_algebraMap', Real.norm_eq_abs,
          abs_of_pos (Real.exp_pos _), mul_assoc]
        exact mul_le_mul_of_nonneg_left ((T t).le_opNorm x) (Real.exp_pos _).le
      have hωα : ω - α ≤ 0 := sub_nonpos.mpr (le_max_right α₁ ω)
      have hM_nn : 0 ≤ M := by linarith
      calc ‖T.rescale α t‖ ≤ Real.exp (-α * (t : ℝ)) * (M * Real.exp (ω * (t : ℝ))) :=
            hres_norm.trans (mul_le_mul_of_nonneg_left (hexp t) (Real.exp_pos _).le)
        _ = M * Real.exp ((ω - α) * (t : ℝ)) := by
            rw [mul_left_comm, ← Real.exp_add,
              show -α * (t : ℝ) + ω * (t : ℝ) = (ω - α) * (t : ℝ) by ring]
        _ ≤ M * Real.exp 0 := mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (mul_nonpos_of_nonpos_of_nonneg hωα t.2)) hM_nn
        _ = M := by simp
    have heq_α : S.IsEquitightFamily ℝ≥0 (fun t ↦ (T.rescale α t).toLinearMap) := by
      rw [S.isEquitightFamily_iff] at hα₁ ⊢
      intro ε hε p hp
      obtain ⟨p', hp', C, hC, hbd⟩ := hα₁ ε hε p hp
      refine ⟨p', hp', C, hC, fun t x ↦ ?_⟩
      have hdiff : α₁ - α ≤ 0 := sub_nonpos.mpr (le_max_left α₁ ω)
      have hexp_le : Real.exp ((α₁ - α) * (t : ℝ)) ≤ 1 := by
        simpa using Real.exp_le_exp.mpr (mul_nonpos_of_nonpos_of_nonneg hdiff t.2)
      have hscale : T.rescale α t x =
          algebraMap ℝ 𝕜 (Real.exp ((α₁ - α) * (t : ℝ))) • T.rescale α₁ t x := by
        rw [T.rescale_apply, T.rescale_apply, smul_smul, ← map_mul, ← Real.exp_add,
          show (α₁ - α) * (t : ℝ) + -α₁ * (t : ℝ) = -α * (t : ℝ) by ring]
      have hp_le : p (T.rescale α t x) ≤ p (T.rescale α₁ t x) := by
        rw [hscale, map_smul_eq_mul, norm_algebraMap', Real.norm_eq_abs,
          abs_of_pos (Real.exp_pos _)]
        calc Real.exp ((α₁ - α) * (t : ℝ)) * p (T.rescale α₁ t x)
            ≤ 1 * p (T.rescale α₁ t x) :=
              mul_le_mul_of_nonneg_right hexp_le (apply_nonneg p _)
          _ = p (T.rescale α₁ t x) := one_mul _
      exact hp_le.trans (hbd t x)
    exact ⟨α, heq_α.isEquicontinuousFamily_mixed hbdd⟩
  · rintro ⟨α, hα⟩
    exact ⟨α, S.isEquitightFamily_of_isEquicontinuousFamily_mixed hα⟩

/-- **Quasi-equicontinuity and quasi-equitightness under C-sequentiality**
(`lumer_phillips-rev01.tex:376–380`): if `(X, ‖·‖, τ)` is C-sequential, then every
`τ`-bi-continuous semigroup `T` is both quasi-`γ`-equicontinuous and quasi-`(‖·‖, τ)`-equitight,
and the two properties are equivalent. (The paper states this under sequential completeness and
`γ = γ_s`; the direct seminorm characterization of `γ` establishes it for every C-sequential
Saks space.) -/
theorem isQuasiEquitight_and_equiv_of_isCSequential [Module ℝ X] [IsScalarTower ℝ 𝕜 X]
    (S : SaksSpace 𝕜 X) [IsCSequential S.Mixed] (T : BiContinuousSemigroup S) :
    T.toLCSemigroupMixed.IsQuasiEquicontinuous ∧
      T.IsQuasiEquitight ∧
      (T.toLCSemigroupMixed.IsQuasiEquicontinuous ↔ T.IsQuasiEquitight) := by
  have hqe : T.toLCSemigroupMixed.IsQuasiEquicontinuous :=
    T.isQuasiEquicontinuous_toLCSemigroupMixed
  have hqt : T.IsQuasiEquitight := T.isQuasiEquitight_of_isCSequential
  exact ⟨hqe, hqt, iff_of_true hqe hqt⟩

end EquicontinuityAndEquitightness

/-! ### 6. Generator of a Bi-Continuous Semigroup (Definition 2.13, Proposition 2.14) -/

section GeneratorProperties

variable {𝕜 : Type u} [RCLike 𝕜] {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [CompleteSpace X]

/-- **Proposition 2.14** (`prop:generator`): the generator `(A, D(A))` of a `τ`-bi-continuous
semigroup on a sequentially complete Saks space `(X, ‖·‖, τ)` is bi-closed and bi-densely
defined. -/
theorem generator_isBiClosed_and_isBiDense (S : SaksSpace 𝕜 X) [IsSeqComplete S.Mixed]
    (T : BiContinuousSemigroup S) :
    S.IsBiClosed T.generator ∧ S.IsBiDenseDomain T.generator :=
  ⟨T.isBiClosed_generator, T.isBiDenseDomain_generator⟩

end GeneratorProperties

/-! ### 7. Joint Non-Vacuity Witness on `ℓ^∞` -/

section NonVacuity

private noncomputable def scalarDampingLC {X : Type v} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (S : SaksSpace ℝ X) : LCSemigroup ℝ S.Mixed where
  toFun t := Real.exp (-(t : ℝ)) • ContinuousLinearMap.id ℝ S.Mixed
  map_zero' := by ext x; simp
  map_add' t s := by
    ext x
    simp [smul_smul, ← Real.exp_add]
  strong_continuous' x :=
    (Real.continuous_exp.comp continuous_subtype_val.neg).smul continuous_const

private lemma isLocallyEquicontinuous_scalarDampingLC {X : Type v} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (S : SaksSpace ℝ X) :
    (scalarDampingLC S).IsLocallyEquicontinuous := by
  rw [LCSemigroup.isLocallyEquicontinuous_iff]
  intro T₀
  rw [isEquicontinuousFamily_iff]
  intro q hq
  refine ⟨q, hq, fun t x ↦ ?_⟩
  change q (Real.exp (-(t.1 : ℝ)) • x) ≤ q x
  rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hexp_le : Real.exp (-(t.1 : ℝ)) ≤ 1 := by simp
  exact (mul_le_mul_of_nonneg_right hexp_le (apply_nonneg q x)).trans_eq (one_mul _)

/-- **Joint non-vacuity witness for Section 2** on `ℓ^∞` equipped with the coordinatewise coarse
topology (`ellInftyPointwiseSaks`): simultaneously exhibits a nontrivial Banach space,
`IsBiAdmissibleSpace`, `γ_s = γ`, sequential completeness, C-sequentiality, and a nontrivial
bi-continuous semigroup (`T(1) ≠ T(0)`) whose generator is bi-closed and bi-densely defined and
which is quasi-equitight. -/
theorem section2_nonvacuity_ellInfty :
    Nontrivial (lp (fun _ : ℕ ↦ ℝ) ∞) ∧
      IsBiAdmissibleSpace ℝ ellInftyPointwiseSaks.coarseTopology ∧
      ellInftyPointwiseSaks.submixedTopology = ellInftyPointwiseSaks.mixedTopology ∧
      IsSeqCompleteSaks ellInftyPointwiseSaks ∧
      IsCSequentialSaks ellInftyPointwiseSaks ∧
      ∃ T : BiContinuousSemigroup ellInftyPointwiseSaks,
        T 1 ≠ T 0 ∧
        ellInftyPointwiseSaks.IsBiClosed T.generator ∧
        ellInftyPointwiseSaks.IsBiDenseDomain T.generator ∧
        T.IsQuasiEquitight := by
  obtain ⟨hnt, hsub_eq, hcomp, _, hcs⟩ := ellInftyPointwiseSaks_witnesses
  have hseq : IsSeqComplete ellInftyPointwiseSaks.Mixed :=
    @CompleteSpace.instIsSeqComplete _ _ hcomp
  have hbi : IsBiAdmissibleSpace ℝ ellInftyPointwiseSaks.coarseTopology :=
    (isSeqComplete_saksSpace_iff_isBiAdmissible
      ellInftyPointwiseSaks.coarseTopology).mp ⟨ellInftyPointwiseSaks, rfl, hseq⟩
  let U : LCSemigroup ℝ ellInftyPointwiseSaks.Mixed := scalarDampingLC ellInftyPointwiseSaks
  have hU_seq : U.IsLocallySeqEquicontinuous :=
    (isLocallyEquicontinuous_scalarDampingLC ellInftyPointwiseSaks).isLocallySeqEquicontinuous
  let T : BiContinuousSemigroup ellInftyPointwiseSaks := U.toBiContinuousSemigroup hU_seq
  have hT_ne : T 1 ≠ T 0 := by
    intro hEq
    obtain ⟨x, hx⟩ := exists_ne (0 : lp (fun _ : ℕ ↦ ℝ) ∞)
    have hx_eq : T 1 x = T 0 x := congrArg (fun L : _ →L[ℝ] _ ↦ L x) hEq
    have h1 : T 1 x = Real.exp (-1) • x := by
      rw [show T 1 x = U.toBiContinuousSemigroup hU_seq 1 x from rfl,
        U.toBiContinuousSemigroup_apply hU_seq]
      simp [U, scalarDampingLC]
    have h0 : T 0 x = x := T.map_zero_apply x
    rw [h1, h0] at hx_eq
    have hsub : (Real.exp (-1) - 1) • x = 0 := by
      rw [sub_smul, one_smul, hx_eq, sub_self]
    rcases smul_eq_zero.mp hsub with hc | hx0
    · have hlt : Real.exp (-1 : ℝ) < 1 := by simp
      linarith
    · exact hx hx0
  have hgen := generator_isBiClosed_and_isBiDense ellInftyPointwiseSaks T
  have hqt : T.IsQuasiEquitight :=
    (isQuasiEquitight_and_equiv_of_isCSequential ellInftyPointwiseSaks T).2.1
  exact ⟨hnt, hbi, hsub_eq, (isSeqCompleteSaks_iff _).mpr hseq,
    (isCSequentialSaks_iff _).mpr hcs, T, hT_ne, hgen.1, hgen.2, hqt⟩

end NonVacuity

end Papers.arxiv_2206_00887
