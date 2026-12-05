module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacek Gulgowski, Piotr Kasprzak, Piotr
   Maćkowiak, "Compactness in Lipschitz spaces and around", arXiv:2205.04543,
   https://arxiv.org/abs/2205.04543, DOI: https://doi.org/10.4064/sm221020-16-3. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Papers.arxiv_2205_04543.BoundedAndContinuous
public import Papers.arxiv_2205_04543.ComparisonLipschitz

/-!
# Off-Diagonal Strips, Uniform Diagonal Tubes, and Compactness in Little Lipschitz Spaces

This module formalizes the preparatory compact-domain lemmas on off-diagonal strips
$\tilde{X}_\delta$ and uniform diagonal tubes, followed by locally flat mappings, the little
Lipschitz spaces $\mathrm{lip}_\varphi(X, E)$ and $\mathrm{lip}_0(X, E)$, the continuous diagonal
extension of de Leeuw's map, and the characterization of precompact subsets of
$\mathrm{lip}_\varphi(X, E)$ and $\mathrm{lip}_0(X, E)$ on compact metric domains, proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2205_04543.offDiagStripSet`, `Papers.arxiv_2205_04543.OffDiagStrip`,
  `Papers.arxiv_2205_04543.deLeeuwStripBCF`,
  `Papers.arxiv_2205_04543.satisfiesConditionDSOpen_deLeeuwStripBCF`,
  `Papers.arxiv_2205_04543.exists_open_cover_offDiagStrip`: off-diagonal strips
  $\tilde{X}_\delta$, restricted de Leeuw maps, and uniform open-cover oscillation control.
* `Papers.arxiv_2205_04543.exists_uniform_tube_of_diagonal_cover`,
  `Papers.arxiv_2205_04543.exists_uniform_tube_of_diagonal_cover_one_div`: uniform diagonal tubes
  inside finite product-ball covers of the diagonal of a compact metric space.
* `Papers.arxiv_2205_04543.IsLocallyFlat`,
  `Papers.arxiv_2205_04543.isLocallyFlat_iff_tendsto_sSup`,
  `Papers.arxiv_2205_04543.IsUniformlyLocallyFlat`: local flatness, its right-hand limit supremum
  characterization, and uniform local flatness.
* `Papers.arxiv_2205_04543.littleLipSubmodule`, `Papers.arxiv_2205_04543.LittleLipSpace`,
  `Papers.arxiv_2205_04543.not_isLocallyFlat_unitIntervalCoord`,
  `Papers.arxiv_2205_04543.isLocallyFlat_idComparison_Icc_const`: the closed subspace
  $\mathrm{lip}_\varphi(X, E) \subseteq \mathrm{Lip}_\varphi(X, E)$, compact-domain norm
  equivalence with $\mathrm{BLip}_\varphi(X, E)$, and strictness/constancy on $[0, 1]$.
* `Papers.arxiv_2205_04543.extendedDeLeeuwFun`, `Papers.arxiv_2205_04543.extendedDeLeeuwBCF`,
  `Papers.arxiv_2205_04543.isometry_littleLipToProd`,
  `Papers.arxiv_2205_04543.totallyBounded_littleLipSpace_iff`,
  `Papers.arxiv_2205_04543.LittleLipZeroSpace`,
  `Papers.arxiv_2205_04543.totallyBounded_littleLipZeroSpace_iff`,
  `Papers.arxiv_2205_04543.totallyBounded_unitSlopeHolderFamily`: diagonal extension of de
  Leeuw's map, precompactness in $\mathrm{lip}_\varphi(X, E)$ and $\mathrm{lip}_0(X, E)$, and an
  infinite non-constant H\"older benchmark on $[0, 1]$.

## Source correspondence

* §5.6, Lemma 30 (`\label{lem:introGH}`, lines 568–594): `offDiagStripSet`, `OffDiagStrip`,
  `isClosed_offDiagStripSet`, `offDiagStripToOffDiag`, `deLeeuwStripBCF`,
  `satisfiesConditionDSOpen_deLeeuwStripBCF`, `exists_open_cover_offDiagStrip`.
* §5.6, Lemma 31 (`\label{lem:tube}`, lines 596–602): `exists_uniform_tube_of_diagonal_cover`,
  `exists_uniform_tube_of_diagonal_cover_one_div`.
* §5.7, Local flatness, $\mathrm{lip}_\varphi(X, E)$, and $[0, 1]$ example (lines 741–749):
  `IsLocallyFlat`, `isLocallyFlat_iff_tendsto_sSup`, `littleLipSubmodule`, `LittleLipSpace`,
  `LittleLipSpace.toLipSpaceLI`, `LittleLipSpace.norm_le_blipNorm`,
  `LittleLipSpace.exists_blipNorm_le_mul_norm`, `unitIntervalCoordLip`,
  `not_isLocallyFlat_unitIntervalCoord`, `IsLocallyFlat.apply_eq_of_Icc`,
  `isLocallyFlat_idComparison_Icc_const`.
* §5.7, Diagonal extension, Theorem 37 (`\label{th:little:lip}`, lines 752–777), and Remark 38
  (lines 779–781): `extendedDeLeeuwFun`, `continuous_extendedDeLeeuwFun`, `extendedDeLeeuwBCF`,
  `norm_extendedDeLeeuwBCF`, `littleLipToProd`, `isometry_littleLipToProd`,
  `IsUniformlyLocallyFlat`, `totallyBounded_littleLipSpace_iff`, `LittleLipZeroSpace`,
  `totallyBounded_littleLipZeroSpace_iff`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal Pointwise

namespace Papers.arxiv_2205_04543

private theorem totallyBounded_prod {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]
    {s : Set α} {t : Set β} (hs : TotallyBounded s) (ht : TotallyBounded t) :
    TotallyBounded (s ×ˢ t) := by
  rw [Metric.totallyBounded_iff] at hs ht ⊢
  intro ε hε
  obtain ⟨u, huf, husub⟩ := hs ε hε
  obtain ⟨v, hvf, hvsub⟩ := ht ε hε
  refine ⟨u ×ˢ v, huf.prod hvf, fun p hp ↦ ?_⟩
  obtain ⟨a, hau, hpa⟩ := Set.mem_iUnion₂.mp (husub hp.1)
  obtain ⟨b, hbv, hpb⟩ := Set.mem_iUnion₂.mp (hvsub hp.2)
  exact Set.mem_iUnion₂.mpr ⟨(a, b), ⟨hau, hbv⟩, Metric.mem_ball.mpr (max_lt hpa hpb)⟩

private theorem totallyBounded_smul_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S₁ S₂ : Set E} (h₁ : TotallyBounded S₁) (h₂ : TotallyBounded S₂) (c : ℝ) :
    TotallyBounded ((fun v : E × E ↦ c • (v.1 - v.2)) '' (S₁ ×ˢ S₂)) :=
  (totallyBounded_prod h₁ h₂).image ((uniformContinuous_fst.sub uniformContinuous_snd).const_smul c)

private theorem completeSpace_of_isometry_closedRange {α β : Type*} [MetricSpace α]
    [MetricSpace β] [CompleteSpace β] {j : α → β} (hj : Isometry j)
    (hcl : IsClosed (Set.range j)) : CompleteSpace α := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hu' : CauchySeq fun n ↦ j (u n) :=
    Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
      exact ⟨N, fun m hm n hn ↦ by rw [hj.dist_eq]; exact hN m hm n hn⟩
  obtain ⟨_, ⟨g, rfl⟩, hf_lim⟩ :=
    cauchySeq_tendsto_of_isComplete hcl.isComplete (fun n ↦ ⟨u n, rfl⟩) hu'
  refine ⟨g, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hf_lim ε hε
  exact ⟨N, fun n hn ↦ by simpa [hj.dist_eq] using hN n hn⟩

private theorem exists_compact_domain_phi_bound (X : Type*) [MetricSpace X] [CompactSpace X]
    (φ : ComparisonFunction) : ∃ D : ℝ, 0 ≤ D ∧ ∀ x y : X, φ (nndist x y) ≤ D := by
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨0, le_rfl, fun x ↦ hX.elim x⟩
  · let z₀ : X := hX.some
    obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall z₀).mp isCompact_univ.isBounded
    let D₀ : ℝ≥0 := Real.toNNReal (2 * max R 0)
    refine ⟨φ D₀, φ.apply_nonneg D₀, fun x y ↦ φ.monotone ?_⟩
    have hx : dist x z₀ ≤ max R 0 :=
      (Metric.mem_closedBall.mp (hR (Set.mem_univ x))).trans (le_max_left R 0)
    have hy : dist y z₀ ≤ max R 0 :=
      (Metric.mem_closedBall.mp (hR (Set.mem_univ y))).trans (le_max_left R 0)
    exact (Real.le_toNNReal_iff_coe_le (by positivity)).mpr
      ((dist_triangle_right x y z₀).trans (by linarith))

/-! ### Off-diagonal strips $\tilde{X}_\delta$, restricted de Leeuw maps, and uniform tubes -/

section OffDiagStripAndTubes
/-- The closed off-diagonal strip
$(X \times X) \setminus \bigcup_{x \in X} (B_X(x, \delta) \times B_X(x, \delta))$
in the product $X \times X$ of a pseudometric space $X$. -/
def offDiagStripSet (X : Type*) [PseudoMetricSpace X] (δ : ℝ) : Set (X × X) :=
  (⋃ x : X, Metric.ball x δ ×ˢ Metric.ball x δ)ᶜ
/-- Unfolding equation for `offDiagStripSet`. -/
theorem offDiagStripSet_def (X : Type*) [PseudoMetricSpace X] (δ : ℝ) :
    offDiagStripSet X δ = (⋃ x : X, Metric.ball x δ ×ˢ Metric.ball x δ)ᶜ := rfl
/-- Membership characterization for `offDiagStripSet`. -/
@[simp, grind =] theorem mem_offDiagStripSet {X : Type*} [PseudoMetricSpace X] {δ : ℝ} {p : X × X} :
    p ∈ offDiagStripSet X δ ↔ ∀ x : X, ¬(dist p.1 x < δ ∧ dist p.2 x < δ) := by
  simp [offDiagStripSet]
/-- Equivalent maximum-distance characterization of membership in `offDiagStripSet X δ`. -/
theorem mem_offDiagStripSet_iff_le_max {X : Type*} [PseudoMetricSpace X] {δ : ℝ} {p : X × X} :
    p ∈ offDiagStripSet X δ ↔ ∀ x : X, δ ≤ max (dist p.1 x) (dist p.2 x) := by
  simp only [mem_offDiagStripSet, ← max_lt_iff, not_lt]
/-- Type alias for the off-diagonal strip $\tilde{X}_\delta \subseteq X \times X$, endowed with the
inherited maximum pseudometric. -/
abbrev OffDiagStrip (X : Type*) [PseudoMetricSpace X] (δ : ℝ) : Type _ := ↥(offDiagStripSet X δ)

/-- The off-diagonal strip `offDiagStripSet X δ` is closed in `X × X`. -/
theorem isClosed_offDiagStripSet (X : Type*) [PseudoMetricSpace X] (δ : ℝ) :
    IsClosed (offDiagStripSet X δ) :=
  (isOpen_iUnion fun _ ↦ Metric.isOpen_ball.prod Metric.isOpen_ball).isClosed_compl
/-- When `X` is compact, `offDiagStripSet X δ` is a compact subset of `X × X`. -/
theorem isCompact_offDiagStripSet (X : Type*) [PseudoMetricSpace X] [CompactSpace X] (δ : ℝ) :
    IsCompact (offDiagStripSet X δ) := (isClosed_offDiagStripSet X δ).isCompact
instance instCompactSpaceOffDiagStrip (X : Type*) [PseudoMetricSpace X] [CompactSpace X]
    (δ : ℝ) : CompactSpace (OffDiagStrip X δ) :=
  isCompact_iff_compactSpace.mp (isCompact_offDiagStripSet X δ)

namespace OffDiagStrip
/-- For `δ > 0`, every pair `p : OffDiagStrip X δ` has coordinate distance at least `δ`. -/
theorem le_dist_of_pos {X : Type*} [PseudoMetricSpace X] {δ : ℝ} (hδ : 0 < δ)
    (p : OffDiagStrip X δ) : δ ≤ dist p.1.1 p.1.2 := by
  have hp := (mem_offDiagStripSet.mp p.2) p.1.1
  rw [dist_self, dist_comm p.1.2 p.1.1] at hp
  exact le_of_not_gt fun hlt ↦ hp ⟨hδ, hlt⟩
/-- For `δ > 0`, every pair `p : OffDiagStrip X δ` has strictly positive coordinate distance. -/
theorem dist_pos {X : Type*} [PseudoMetricSpace X] {δ : ℝ} (hδ : 0 < δ)
    (p : OffDiagStrip X δ) : 0 < dist p.1.1 p.1.2 := hδ.trans_le (le_dist_of_pos hδ p)
/-- For `δ > 0`, every pair `p : OffDiagStrip X δ` has strictly positive `nndist`. -/
theorem nndist_pos {X : Type*} [PseudoMetricSpace X] {δ : ℝ} (hδ : 0 < δ)
    (p : OffDiagStrip X δ) : 0 < nndist p.1.1 p.1.2 := by exact_mod_cast dist_pos hδ p
/-- For `δ > 0` in a metric space `X`, every `p : OffDiagStrip X δ` has distinct coordinates. -/
theorem fst_ne_snd {X : Type*} [MetricSpace X] {δ : ℝ} (hδ : 0 < δ)
    (p : OffDiagStrip X δ) : p.1.1 ≠ p.1.2 := _root_.dist_pos.mp (dist_pos hδ p)
end OffDiagStrip

section MetricStrip
variable {X : Type*} [MetricSpace X] {x₀ : X} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Canonical inclusion of `OffDiagStrip X δ` into `OffDiag X` when `0 < δ`. -/
def offDiagStripToOffDiag {δ : ℝ} (hδ : 0 < δ) (p : OffDiagStrip X δ) : OffDiag X :=
  ⟨p.1, OffDiagStrip.fst_ne_snd hδ p⟩
@[simp, grind =] theorem coe_offDiagStripToOffDiag {δ : ℝ} (hδ : 0 < δ) (p : OffDiagStrip X δ) :
    (offDiagStripToOffDiag hδ p : X × X) = p.1 := rfl
/-- The canonical inclusion `offDiagStripToOffDiag hδ` is an isometry. -/
theorem isometry_offDiagStripToOffDiag {δ : ℝ} (hδ : 0 < δ) :
    Isometry (offDiagStripToOffDiag (X := X) hδ) := Isometry.of_dist_eq fun _ _ ↦ rfl
/-- Continuity of the canonical inclusion `offDiagStripToOffDiag hδ`. -/
@[fun_prop] theorem continuous_offDiagStripToOffDiag {δ : ℝ} (hδ : 0 < δ) :
    Continuous (offDiagStripToOffDiag (X := X) hδ) :=
  (isometry_offDiagStripToOffDiag hδ).continuous

/-- Restriction $\Phi(f)|_{\tilde{X}_\delta}$ of de Leeuw's map to the off-diagonal strip
`OffDiagStrip X δ` for `0 < δ`, bundled as a bounded continuous map. -/
noncomputable def deLeeuwStripBCF (φ : ComparisonFunction) {δ : ℝ} (hδ : 0 < δ)
    (f : LipSpace φ X x₀ E) : OffDiagStrip X δ →ᵇ E :=
  (deLeeuwMap f).compContinuous ⟨offDiagStripToOffDiag hδ, by
    exact continuous_offDiagStripToOffDiag hδ⟩
@[simp, grind =] theorem deLeeuwStripBCF_apply (φ : ComparisonFunction) {δ : ℝ} (hδ : 0 < δ)
    (f : LipSpace φ X x₀ E) (p : OffDiagStrip X δ) :
    deLeeuwStripBCF φ hδ f p = (φ (nndist p.1.1 p.1.2))⁻¹ • (f p.1.1 - f p.1.2) := rfl
/-- Evaluation of `deLeeuwStripBCF` in terms of `deLeeuwMap` and `offDiagStripToOffDiag`. -/
theorem deLeeuwStripBCF_eq_deLeeuwMap (φ : ComparisonFunction) {δ : ℝ} (hδ : 0 < δ)
    (f : LipSpace φ X x₀ E) (p : OffDiagStrip X δ) :
    deLeeuwStripBCF φ hδ f p = deLeeuwMap f (offDiagStripToOffDiag hδ p) := rfl
@[simp, grind =] theorem deLeeuwStripBCF_sub (φ : ComparisonFunction) {δ : ℝ} (hδ : 0 < δ)
    (f g : LipSpace φ X x₀ E) :
    deLeeuwStripBCF φ hδ (f - g) = deLeeuwStripBCF φ hδ f - deLeeuwStripBCF φ hδ g := by
  ext p; simp only [deLeeuwStripBCF_apply, sub_apply, sub_sub_sub_comm, smul_sub]
/-- Norm bound `‖deLeeuwStripBCF φ hδ f‖ ≤ lipSeminorm φ f`. -/
theorem norm_deLeeuwStripBCF_le (φ : ComparisonFunction) {δ : ℝ} (hδ : 0 < δ)
    (f : LipSpace φ X x₀ E) : ‖deLeeuwStripBCF φ hδ f‖ ≤ lipSeminorm φ f :=
  (BoundedContinuousFunction.norm_compContinuous_le _ _).trans_eq (norm_deLeeuwMap f)

/-- On a compact metric space `X`, if `A ⊆ Lip_φ(X, E)` is nonempty, norm-bounded, and has
precompact evaluation sections, then the family of restricted de Leeuw maps on `OffDiagStrip X δ`
(`δ > 0`) satisfies the open-cover Condition (DS). -/
theorem satisfiesConditionDSOpen_deLeeuwStripBCF [CompactSpace X] {φ : ComparisonFunction}
    {A : Set (LipSpace φ X x₀ E)} (hA : A.Nonempty) (hbdd : Bornology.IsBounded A)
    (hsec : ∀ x : X, TotallyBounded (evalSection A x)) {δ : ℝ} (hδ : 0 < δ) :
    SatisfiesConditionDSOpen (deLeeuwStripBCF φ hδ '' A) := by
  let A_strip : Set (OffDiagStrip X δ →ᵇ E) := deLeeuwStripBCF φ hδ '' A
  rcases isEmpty_or_nonempty (OffDiagStrip X δ) with hEmpty | _
  · rw [satisfiesConditionDSOpen_def]
    exact fun _ _ ↦ ⟨0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0,
      Set.eq_univ_of_forall fun p ↦ hEmpty.elim p, fun i ↦ i.elim0⟩
  · rw [← satisfiesConditionDS_cxe_iff_open]
    have hsec_strip : ∀ p : OffDiagStrip X δ, TotallyBounded (evalSection A_strip p) := fun p ↦ by
      refine (totallyBounded_smul_sub (hsec p.1.1) (hsec p.1.2)
        (φ (nndist p.1.1 p.1.2))⁻¹).subset ?_
      rintro _ ⟨_, ⟨f, hfA, rfl⟩, rfl⟩
      exact ⟨(f p.1.1, f p.1.2), ⟨⟨f, hfA, rfl⟩, ⟨f, hfA, rfl⟩⟩, rfl⟩
    rw [satisfiesConditionDS_cxe_iff_conditionB_sub (hA.image _) hsec_strip,
      satisfiesConditionB_def]
    intro ε hε
    obtain ⟨B₀, hB₀⟩ := (Metric.isBounded_iff_subset_closedBall (0 : LipSpace φ X x₀ E)).mp hbdd
    obtain ⟨D, hD₀, hD⟩ := exists_compact_domain_phi_bound X φ
    let B₁ : ℝ := max B₀ 0
    have hB₁_nonneg : 0 ≤ B₁ := le_max_right B₀ 0
    have hnorm_le : ∀ f ∈ A, ‖f‖ ≤ B₁ := fun f hf ↦
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hB₀ hf : ‖f‖ ≤ B₀).trans
        (le_max_left B₀ 0)
    let M : ℝ := max 1 ((1 + D) * B₁ + D)
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hM_pt : ∀ f ∈ A, ∀ x : X, ‖f x‖ ≤ M := fun f hf x ↦ by
      have h2 : (1 + φ (nndist x x₀)) * ‖f‖ ≤ (1 + D) * B₁ :=
        mul_le_mul (by linarith [hD x x₀]) (hnorm_le f hf) (norm_nonneg f) (by linarith)
      exact ((LipSpace.norm_apply_le_mul_norm f x).trans h2).trans
        ((le_add_of_nonneg_right hD₀).trans (le_max_right _ _))
    have hM_sem : ∀ f ∈ A, lipSeminorm φ f ≤ M := fun f hf ↦
      ((LipSpace.lipSeminorm_le_norm f).trans (hnorm_le f hf)).trans
        ((by nlinarith : B₁ ≤ (1 + D) * B₁ + D).trans (le_max_right _ _))
    have hM_phi : ∀ x y : X, φ (nndist x y) ≤ M := fun x y ↦
      (hD x y).trans ((le_add_of_nonneg_left (by positivity)).trans (le_max_right _ _))
    let m : ℝ := φ (Real.toNNReal δ)
    have hm_pos : 0 < m := φ.apply_pos (Real.toNNReal_pos.mpr hδ)
    have hm_le : ∀ p : OffDiagStrip X δ, m ≤ φ (nndist p.1.1 p.1.2) := fun p ↦
      φ.monotone ((Real.toNNReal_le_iff_le_coe).mpr (OffDiagStrip.le_dist_of_pos hδ p))
    let K : ℝ := (4 * M ^ 2 + 8 * M) / m ^ 2
    have hK_pos : 0 < K := by positivity
    obtain ⟨r, hr_pos, hr_ball⟩ :=
      Metric.continuousAt_iff.mp φ.continuousAt_zero (ε / K) (div_pos hε hK_pos)
    let r₀ : ℝ := r / 2
    have hr₀_pos : 0 < r₀ := half_pos hr_pos
    have hphi_r₀ : φ (Real.toNNReal r₀) ≤ ε / K := by
      have hd : dist (Real.toNNReal r₀) 0 < r := by
        rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg (Real.toNNReal r₀).coe_nonneg,
          Real.coe_toNNReal r₀ hr₀_pos.le]
        exact half_lt_self hr_pos
      have hlt := hr_ball hd
      rw [φ.map_zero, Real.dist_0_eq_abs, abs_of_nonneg (φ.apply_nonneg _)] at hlt
      exact hlt.le
    obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
      (fun c : OffDiagStrip X δ ↦ Metric.ball c (r₀ / 2)) (fun _ ↦ Metric.isOpen_ball)
      (fun c _ ↦ Set.mem_iUnion.mpr ⟨c, Metric.mem_ball_self (half_pos hr₀_pos)⟩)
    classical
    let eqs : s ≃ Fin s.card := s.equivFin
    refine ⟨s.card, fun i ↦ Metric.ball (eqs.symm i).1 (r₀ / 2),
      Set.eq_univ_iff_forall.mpr fun p ↦ ?_, fun i p hp q hq z hz ↦ ?_⟩
    · obtain ⟨c, hcs, hpc⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ p))
      exact Set.mem_iUnion.mpr ⟨eqs ⟨c, hcs⟩, by simpa using hpc⟩
    · rcases Set.mem_sub.mp hz with ⟨_, ⟨f, hfA, rfl⟩, _, ⟨g, hgA, rfl⟩, rfl⟩
      rw [← deLeeuwStripBCF_sub]
      let k : LipSpace φ X x₀ E := f - g
      have hk_sem : lipSeminorm φ k ≤ 2 * M :=
        (lipSeminorm_sub_le f.isPhiLipschitz g.isPhiLipschitz).trans
          (by linarith [hM_sem f hfA, hM_sem g hgA])
      have hk_pt : ∀ u : X, ‖k u‖ ≤ 2 * M := fun u ↦
        (norm_sub_le (f u) (g u)).trans (by linarith [hM_pt f hfA u, hM_pt g hgA u])
      have hpq_dist : dist p q < r₀ :=
        (dist_triangle_right p q (eqs.symm i).1).trans_lt (by linarith [hp.out, hq.out])
      have hxξ : dist p.1.1 q.1.1 ≤ r₀ := (le_max_left _ _).trans hpq_dist.le
      have hyη : dist p.1.2 q.1.2 ≤ r₀ := (le_max_right _ _).trans hpq_dist.le
      have hphi_xξ : φ (nndist p.1.1 q.1.1) ≤ φ (Real.toNNReal r₀) :=
        φ.monotone ((Real.le_toNNReal_iff_coe_le hr₀_pos.le).mpr hxξ)
      have hphi_ηy : φ (nndist q.1.2 p.1.2) ≤ φ (Real.toNNReal r₀) :=
        φ.monotone ((Real.le_toNNReal_iff_coe_le hr₀_pos.le).mpr
          (by rw [coe_nndist, dist_comm]; exact hyη))
      let d₁ : ℝ := φ (nndist p.1.1 p.1.2)
      let d₂ : ℝ := φ (nndist q.1.1 q.1.2)
      have hd₁_pos : 0 < d₁ := hm_pos.trans_le (hm_le p)
      have hd₂_pos : 0 < d₂ := hm_pos.trans_le (hm_le q)
      have hdd_diff : |d₁ - d₂| ≤ 2 * φ (Real.toNNReal r₀) := by
        have hdist_sub : |dist p.1.1 p.1.2 - dist q.1.1 q.1.2| ≤ 2 * r₀ := by
          rw [abs_le]
          constructor <;> linarith [dist_triangle p.1.1 q.1.1 p.1.2,
            dist_triangle q.1.1 q.1.2 p.1.2, dist_triangle q.1.1 p.1.1 q.1.2,
            dist_triangle p.1.1 p.1.2 q.1.2, dist_comm p.1.1 q.1.1, dist_comm p.1.2 q.1.2]
        have hnnd_le : nndist (nndist p.1.1 p.1.2) (nndist q.1.1 q.1.2) ≤
            Real.toNNReal r₀ + Real.toNNReal r₀ := by
          rw [← NNReal.coe_le_coe, NNReal.coe_add, Real.coe_toNNReal r₀ hr₀_pos.le,
            coe_nndist, NNReal.dist_eq, coe_nndist, coe_nndist]
          linarith
        exact (φ.abs_apply_sub_apply_le _ _).trans
          ((φ.monotone hnnd_le).trans ((φ.apply_add_le _ _).trans_eq (by ring)))
      let A₁ : ℝ := ‖k p.1.1 - k p.1.2‖
      let A₂ : ℝ := ‖k q.1.1 - k q.1.2‖
      have hnorm_p : ‖deLeeuwStripBCF φ hδ k p‖ = A₁ / d₁ := by
        rw [deLeeuwStripBCF_apply, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hd₁_pos,
          inv_mul_eq_div]
      have hnorm_q : ‖deLeeuwStripBCF φ hδ k q‖ = A₂ / d₂ := by
        rw [deLeeuwStripBCF_apply, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hd₂_pos,
          inv_mul_eq_div]
      have hA_diff : |A₁ - A₂| ≤ 4 * M * φ (Real.toNNReal r₀) := by
        have htri : |A₁ - A₂| ≤ ‖(k p.1.1 - k p.1.2) - (k q.1.1 - k q.1.2)‖ :=
          abs_norm_sub_norm_le _ _
        have hrearrange : (k p.1.1 - k p.1.2) - (k q.1.1 - k q.1.2) =
            (k p.1.1 - k q.1.1) + (k q.1.2 - k p.1.2) := by abel
        rw [hrearrange] at htri
        have hkxξ : ‖k p.1.1 - k q.1.1‖ ≤ 2 * M * φ (Real.toNNReal r₀) :=
          (k.isPhiLipschitz.norm_sub_le _ _).trans <|
            (mul_le_mul_of_nonneg_right hk_sem (φ.apply_nonneg _)).trans
              (mul_le_mul_of_nonneg_left hphi_xξ (by positivity))
        have hkηy : ‖k q.1.2 - k p.1.2‖ ≤ 2 * M * φ (Real.toNNReal r₀) :=
          (k.isPhiLipschitz.norm_sub_le _ _).trans <|
            (mul_le_mul_of_nonneg_right hk_sem (φ.apply_nonneg _)).trans
              (mul_le_mul_of_nonneg_left hphi_ηy (by positivity))
        linarith [norm_add_le (k p.1.1 - k q.1.1) (k q.1.2 - k p.1.2)]
      have hA₂_le : A₂ ≤ 4 * M :=
        (norm_sub_le (k q.1.1) (k q.1.2)).trans (by linarith [hk_pt q.1.1, hk_pt q.1.2])
      have hm_sq_le : m ^ 2 ≤ d₁ * d₂ := by
        rw [sq]; exact mul_le_mul (hm_le p) (hm_le q) hm_pos.le hd₁_pos.le
      have hnum_le : |d₂ * A₁ - d₁ * A₂| ≤ (4 * M ^ 2 + 8 * M) * φ (Real.toNNReal r₀) := by
        calc
          |d₂ * A₁ - d₁ * A₂| = |d₂ * (A₁ - A₂) + (d₂ - d₁) * A₂| := by ring_nf
          _ ≤ |d₂ * (A₁ - A₂)| + |(d₂ - d₁) * A₂| := abs_add_le _ _
          _ = d₂ * |A₁ - A₂| + |d₁ - d₂| * A₂ := by
            rw [abs_mul, abs_of_pos hd₂_pos, abs_mul, abs_sub_comm d₂ d₁,
              abs_of_nonneg (norm_nonneg _)]
          _ ≤ M * (4 * M * φ (Real.toNNReal r₀)) + (2 * φ (Real.toNNReal r₀)) * (4 * M) :=
            add_le_add (mul_le_mul (hM_phi q.1.1 q.1.2) hA_diff (abs_nonneg _) hM_pos.le)
              (mul_le_mul hdd_diff hA₂_le (norm_nonneg _)
                (mul_nonneg zero_le_two (φ.apply_nonneg _)))
          _ = (4 * M ^ 2 + 8 * M) * φ (Real.toNNReal r₀) := by ring
      change |‖deLeeuwStripBCF φ hδ k p‖ - ‖deLeeuwStripBCF φ hδ k q‖| ≤ ε
      rw [hnorm_p, hnorm_q]
      have hquot_eq : |A₁ / d₁ - A₂ / d₂| = |d₂ * A₁ - d₁ * A₂| / (d₁ * d₂) := by
        have hsub_div : A₁ / d₁ - A₂ / d₂ = (d₂ * A₁ - d₁ * A₂) / (d₁ * d₂) := by
          field_simp [hd₁_pos.ne', hd₂_pos.ne']
        rw [hsub_div, abs_div, abs_of_pos (mul_pos hd₁_pos hd₂_pos)]
      calc
        |A₁ / d₁ - A₂ / d₂| = |d₂ * A₁ - d₁ * A₂| / (d₁ * d₂) := hquot_eq
        _ ≤ |d₂ * A₁ - d₁ * A₂| / m ^ 2 :=
          div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos hm_pos) hm_sq_le
        _ ≤ ((4 * M ^ 2 + 8 * M) * φ (Real.toNNReal r₀)) / m ^ 2 :=
          div_le_div_of_nonneg_right hnum_le (sq_nonneg m)
        _ = K * φ (Real.toNNReal r₀) := by simp only [K, div_mul_eq_mul_div]
        _ ≤ K * (ε / K) := mul_le_mul_of_nonneg_left hphi_r₀ hK_pos.le
        _ = ε := mul_div_cancel₀ ε hK_pos.ne'

/-- Explicit open-cover statement for restricted de Leeuw maps on `OffDiagStrip X δ`: on a compact
metric space `X`, if `A ⊆ Lip_φ(X, E)` is nonempty, bounded, and has precompact sections, then for
every `δ > 0` and `ε > 0` there is a finite open cover of `OffDiagStrip X δ` on each piece of which
`deLeeuwStripBCF φ hδ f` oscillates by at most `ε` uniformly over `f ∈ A`. -/
theorem exists_open_cover_offDiagStrip [CompactSpace X] {φ : ComparisonFunction}
    {A : Set (LipSpace φ X x₀ E)} (hA : A.Nonempty) (hbdd : Bornology.IsBounded A)
    (hsec : ∀ x : X, TotallyBounded (evalSection A x)) {δ : ℝ} (hδ : 0 < δ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (U : Fin N → Set (OffDiagStrip X δ)),
      (∀ i, IsOpen (U i)) ∧ (∀ i, (U i).Nonempty) ∧ (⋃ i, U i) = Set.univ ∧
        ∀ i : Fin N, ∀ p ∈ U i, ∀ q ∈ U i, ∀ f ∈ A,
          ‖deLeeuwStripBCF φ hδ f p - deLeeuwStripBCF φ hδ f q‖ ≤ ε := by
  obtain ⟨N, U, hopen, hne, hcov, hosc⟩ :=
    satisfiesConditionDSOpen_def (deLeeuwStripBCF φ hδ '' A) |>.mp
      (satisfiesConditionDSOpen_deLeeuwStripBCF hA hbdd hsec hδ) ε hε
  exact ⟨N, U, hopen, hne, hcov, fun i p hp q hq f hfA ↦ hosc i p hp q hq _ ⟨f, hfA, rfl⟩⟩

end MetricStrip

/-- Uniform diagonal tube lemma on a compact metric space: if the diagonal of `X × X` is covered by
a finite family of product balls `B(c_i, r) × B(c_i, r)` with `r > 0`, then there exists `δ > 0`
such that the uniform tube `⋃ x, B(x, δ) × B(x, δ)` is contained in that finite union. -/
theorem exists_uniform_tube_of_diagonal_cover {X : Type*} [MetricSpace X] [CompactSpace X]
    {m : ℕ} (c : Fin m → X) {r : ℝ} (hr : 0 < r)
    (hcov : {p : X × X | p.1 = p.2} ⊆ ⋃ i : Fin m, Metric.ball (c i) r ×ˢ Metric.ball (c i) r) :
    ∃ δ : ℝ, 0 < δ ∧
      (⋃ x : X, Metric.ball x δ ×ˢ Metric.ball x δ) ⊆
        ⋃ i : Fin m, Metric.ball (c i) r ×ˢ Metric.ball (c i) r := by
  have hdiag : ∀ z : X, ∃ i : Fin m, dist z (c i) < r := fun z ↦ by
    obtain ⟨i, hzi⟩ := Set.mem_iUnion.mp (hcov (rfl : (z, z).1 = (z, z).2))
    exact ⟨i, hzi.1⟩
  choose idx hidx using hdiag
  let rad : X → ℝ := fun z ↦ r - dist z (c (idx z))
  have hrad_pos : ∀ z : X, 0 < rad z := fun z ↦ sub_pos.mpr (hidx z)
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun z : X ↦ Metric.ball z (rad z / 2)) (fun _ ↦ Metric.isOpen_ball)
    (fun z _ ↦ Set.mem_iUnion.mpr ⟨z, Metric.mem_ball_self (half_pos (hrad_pos z))⟩)
  rcases s.eq_empty_or_nonempty with rfl | hsne
  · exact ⟨r, hr, Set.iUnion_subset fun x _ _ ↦ False.elim (by simpa using hs (Set.mem_univ x))⟩
  · let δ : ℝ := s.inf' hsne rad / 2
    have hδ_pos : 0 < δ := half_pos ((Finset.lt_inf'_iff hsne).mpr fun z _ ↦ hrad_pos z)
    refine ⟨δ, hδ_pos, Set.iUnion_subset fun x p hp ↦ ?_⟩
    obtain ⟨z, hzs, hxz⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
    rw [Metric.mem_ball] at hxz
    have hδ_le : δ ≤ rad z / 2 := div_le_div_of_nonneg_right (Finset.inf'_le rad hzs) zero_le_two
    have hsub : ∀ u : X, dist u x < δ → dist u (c (idx z)) < r := fun u hux ↦ by
      have htri1 := dist_triangle u x (c (idx z))
      have htri2 := dist_triangle x z (c (idx z))
      dsimp only [rad] at hxz hδ_le; linarith
    exact Set.mem_iUnion.mpr ⟨idx z, hsub p.1 hp.1, hsub p.2 hp.2⟩
/-- Specialization of `exists_uniform_tube_of_diagonal_cover` to balls of radius `1 / (n : ℝ)` for
`0 < n`. -/
theorem exists_uniform_tube_of_diagonal_cover_one_div {X : Type*} [MetricSpace X] [CompactSpace X]
    {m : ℕ} (c : Fin m → X) {n : ℕ} (hn : 0 < n)
    (hcov : {p : X × X | p.1 = p.2} ⊆
      ⋃ i : Fin m, Metric.ball (c i) (1 / (n : ℝ)) ×ˢ Metric.ball (c i) (1 / (n : ℝ))) :
    ∃ δ : ℝ, 0 < δ ∧
      (⋃ x : X, Metric.ball x δ ×ˢ Metric.ball x δ) ⊆
        ⋃ i : Fin m, Metric.ball (c i) (1 / (n : ℝ)) ×ˢ Metric.ball (c i) (1 / (n : ℝ)) :=
  exists_uniform_tube_of_diagonal_cover c (by positivity) hcov
end OffDiagStripAndTubes

/-! ### Local flatness and uniform local flatness -/

section LocalFlatness
/-- A mapping `f : X → E` is locally flat with respect to a comparison function `φ` if for every
`ε > 0` there exists `δ > 0` such that `‖f x - f y‖ ≤ ε * φ (nndist x y)` whenever
`dist x y ≤ δ`. -/
def IsLocallyFlat (φ : ComparisonFunction) {X E : Type*} [MetricSpace X] [NormedAddCommGroup E]
    (f : X → E) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ x y : X, dist x y ≤ δ → ‖f x - f y‖ ≤ ε * φ (nndist x y)
/-- Unfolding characterization of `IsLocallyFlat`. -/
theorem isLocallyFlat_def (φ : ComparisonFunction) {X E : Type*} [MetricSpace X]
    [NormedAddCommGroup E] (f : X → E) :
    IsLocallyFlat φ f ↔
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ x y : X, dist x y ≤ δ → ‖f x - f y‖ ≤ ε * φ (nndist x y) := Iff.rfl
/-- Right-hand limit characterization of local flatness for a $\varphi$-Lipschitz map `f : X → E`:
`IsLocallyFlat φ f` holds if and only if
$\lim_{\delta \to 0^+} \sup\{\|f(x) - f(y)\| / \varphi(d(x, y)) \mid 0 < d(x, y) \le \delta\} = 0$.
-/
theorem isLocallyFlat_iff_tendsto_sSup {φ : ComparisonFunction} {X E : Type*} [MetricSpace X]
    [NormedAddCommGroup E] {f : X → E} (hf : IsPhiLipschitz φ f) :
    IsLocallyFlat φ f ↔
      Filter.Tendsto
        (fun δ : ℝ ↦ sSup {q : ℝ | ∃ x y : X,
          0 < dist x y ∧ dist x y ≤ δ ∧ q = ‖f x - f y‖ / φ (nndist x y)})
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  let S : ℝ → Set ℝ := fun δ ↦
    {q : ℝ | ∃ x y : X, 0 < dist x y ∧ dist x y ≤ δ ∧ q = ‖f x - f y‖ / φ (nndist x y)}
  have hS_bdd : ∀ δ : ℝ, BddAbove (S δ) := fun δ ↦
    ⟨lipSeminorm φ f, by
      rintro _ ⟨x, y, hxy, _, rfl⟩; exact hf.div_le_lipSeminorm (dist_pos.mp hxy)⟩
  have hS_nonneg : ∀ δ : ℝ, 0 ≤ sSup (S δ) := fun δ ↦ by
    rcases (S δ).eq_empty_or_nonempty with h_emp | ⟨_, x, y, hxy, hle, rfl⟩
    · simp [h_emp]
    · exact (div_nonneg (norm_nonneg _) (φ.apply_nonneg _)).trans
        (le_csSup (hS_bdd δ) ⟨x, y, hxy, hle, rfl⟩)
  rw [Metric.tendsto_nhdsWithin_nhds]
  constructor
  · intro hflat ε hε
    obtain ⟨δ₀, hδ₀, hosc⟩ := hflat (ε / 2) (half_pos hε)
    refine ⟨δ₀, hδ₀, fun {δ} hδ_pos hδ_dist ↦ ?_⟩
    have hδ_le : δ ≤ δ₀ := by
      rw [Real.dist_0_eq_abs, abs_of_pos hδ_pos] at hδ_dist; exact hδ_dist.le
    have hsup_le : sSup (S δ) ≤ ε / 2 := by
      rcases (S δ).eq_empty_or_nonempty with h_emp | h_ne
      · rw [h_emp, Real.sSup_empty]; exact (half_pos hε).le
      · refine csSup_le h_ne ?_
        rintro _ ⟨x, y, hxy_pos, hxy_le, rfl⟩
        have hnnd : 0 < nndist x y := by exact_mod_cast hxy_pos
        exact (div_le_iff₀ (φ.apply_pos hnnd)).mpr (hosc x y (hxy_le.trans hδ_le))
    rw [Real.dist_0_eq_abs, abs_of_nonneg (hS_nonneg δ)]; exact hsup_le.trans_lt (half_lt_self hε)
  · intro htend ε hε
    obtain ⟨δ₁, hδ₁, hlim⟩ := htend ε hε
    let δ : ℝ := δ₁ / 2
    have hδ_pos : 0 < δ := half_pos hδ₁
    have hsup_lt : sSup (S δ) < ε := by
      have hd : dist δ 0 < δ₁ := by
        rw [Real.dist_0_eq_abs, abs_of_pos hδ_pos]; exact half_lt_self hδ₁
      have h := hlim hδ_pos hd; rwa [Real.dist_0_eq_abs, abs_of_nonneg (hS_nonneg δ)] at h
    refine ⟨δ, hδ_pos, fun x y hxy ↦ ?_⟩
    by_cases heq : x = y
    · subst heq; simp
    · have hxy_pos : 0 < dist x y := dist_pos.mpr heq
      have hnnd : 0 < nndist x y := by exact_mod_cast hxy_pos
      exact (div_le_iff₀ (φ.apply_pos hnnd)).mp
        ((le_csSup (hS_bdd δ) ⟨x, y, hxy_pos, hxy, rfl⟩).trans hsup_lt.le)

namespace IsLocallyFlat
variable {φ : ComparisonFunction} {X E : Type*} [MetricSpace X] [NormedAddCommGroup E]

/-- Every constant mapping is locally flat. -/
theorem const (φ : ComparisonFunction) (c : E) : IsLocallyFlat φ (fun _ : X ↦ c) :=
  fun ε hε ↦ ⟨1, zero_lt_one, fun x y _ ↦ by
    simp only [sub_self, norm_zero]; exact mul_nonneg hε.le (φ.apply_nonneg (nndist x y))⟩
/-- The zero mapping is locally flat. -/
theorem zero (φ : ComparisonFunction) : IsLocallyFlat φ (0 : X → E) := const φ 0
/-- Local flatness is preserved under negation. -/
theorem neg {f : X → E} (hf : IsLocallyFlat φ f) : IsLocallyFlat φ (-f) := fun ε hε ↦ by
  obtain ⟨δ, hδ, h⟩ := hf ε hε
  exact ⟨δ, hδ, fun x y hxy ↦ by simpa only [Pi.neg_apply, ← neg_sub', norm_neg] using h x y hxy⟩
/-- Local flatness is preserved under pointwise addition. -/
theorem add {f g : X → E} (hf : IsLocallyFlat φ f) (hg : IsLocallyFlat φ g) :
    IsLocallyFlat φ (f + g) := fun ε hε ↦ by
  obtain ⟨δ₁, hδ₁, h₁⟩ := hf (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, h₂⟩ := hg (ε / 2) (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x y hxy ↦ ?_⟩
  calc
    ‖(f + g) x - (f + g) y‖ ≤ ‖f x - f y‖ + ‖g x - g y‖ := by
      simpa [Pi.add_apply, add_sub_add_comm] using norm_add_le (f x - f y) (g x - g y)
    _ ≤ (ε / 2) * φ (nndist x y) + (ε / 2) * φ (nndist x y) :=
      add_le_add (h₁ x y (hxy.trans (min_le_left _ _))) (h₂ x y (hxy.trans (min_le_right _ _)))
    _ = ε * φ (nndist x y) := by ring
/-- Local flatness is preserved under pointwise subtraction. -/
theorem sub {f g : X → E} (hf : IsLocallyFlat φ f) (hg : IsLocallyFlat φ g) :
    IsLocallyFlat φ (f - g) := by rw [sub_eq_add_neg]; exact hf.add hg.neg
/-- Local flatness is preserved under `ℕ`-scalar multiplication. -/
theorem nsmul (n : ℕ) {f : X → E} (hf : IsLocallyFlat φ f) : IsLocallyFlat φ (n • f) := by
  induction n with
  | zero => simpa using zero φ
  | succ _ ih => rw [succ_nsmul]; exact ih.add hf
/-- Local flatness is preserved under `ℤ`-scalar multiplication. -/
theorem zsmul (z : ℤ) {f : X → E} (hf : IsLocallyFlat φ f) : IsLocallyFlat φ (z • f) := by
  cases z with
  | ofNat n => simpa using hf.nsmul n
  | negSucc n => rw [negSucc_zsmul]; exact (hf.nsmul (n + 1)).neg
/-- Local flatness is preserved under scalar multiplication over any `NormedField`. -/
theorem smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E] (c : 𝕜) {f : X → E}
    (hf : IsLocallyFlat φ f) : IsLocallyFlat φ (c • f) := by
  by_cases hc : c = 0
  · subst hc; simpa using zero φ
  · intro ε hε
    have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    obtain ⟨δ, hδ, h⟩ := hf (ε / ‖c‖) (div_pos hε hc_pos)
    refine ⟨δ, hδ, fun x y hxy ↦ ?_⟩
    calc
      ‖(c • f) x - (c • f) y‖ = ‖c‖ * ‖f x - f y‖ := by
        rw [Pi.smul_apply, Pi.smul_apply, ← smul_sub, norm_smul]
      _ ≤ ‖c‖ * ((ε / ‖c‖) * φ (nndist x y)) :=
        mul_le_mul_of_nonneg_left (h x y hxy) hc_pos.le
      _ = ε * φ (nndist x y) := by rw [← mul_assoc, mul_div_cancel₀ ε hc_pos.ne']
end IsLocallyFlat

/-- Uniform local flatness of a family `A` of mappings: for every `ε > 0` there exists `δ > 0` such
that `‖f x - f y‖ ≤ ε * φ (nndist x y)` for all `x, y : X` with `dist x y ≤ δ` and all `f ∈ A`. -/
def IsUniformlyLocallyFlat {X E F : Type*} [MetricSpace X] [NormedAddCommGroup E]
    [CoeFun F (fun _ ↦ X → E)] (φ : ComparisonFunction) (A : Set F) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ x y : X, dist x y ≤ δ → ∀ f ∈ A, ‖f x - f y‖ ≤ ε * φ (nndist x y)
/-- Unfolding characterization of `IsUniformlyLocallyFlat`. -/
theorem isUniformlyLocallyFlat_def {X E F : Type*} [MetricSpace X] [NormedAddCommGroup E]
    [CoeFun F (fun _ ↦ X → E)] (φ : ComparisonFunction) (A : Set F) :
    IsUniformlyLocallyFlat φ A ↔
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ x y : X, dist x y ≤ δ → ∀ f ∈ A, ‖f x - f y‖ ≤ ε * φ (nndist x y) := Iff.rfl
/-- Every member of a uniformly locally flat family is locally flat. -/
theorem IsUniformlyLocallyFlat.isLocallyFlat {X E F : Type*} [MetricSpace X]
    [NormedAddCommGroup E] [CoeFun F (fun _ ↦ X → E)] {φ : ComparisonFunction} {A : Set F}
    (h : IsUniformlyLocallyFlat φ A) {f : F} (hf : f ∈ A) : IsLocallyFlat φ (f : X → E) :=
  fun ε hε ↦ let ⟨δ, hδ, hosc⟩ := h ε hε; ⟨δ, hδ, fun x y hxy ↦ hosc x y hxy f hf⟩
/-- Uniform local flatness is hereditary under set inclusion. -/
theorem IsUniformlyLocallyFlat.mono {X E F : Type*} [MetricSpace X] [NormedAddCommGroup E]
    [CoeFun F (fun _ ↦ X → E)] {φ : ComparisonFunction} {A B : Set F}
    (hB : IsUniformlyLocallyFlat φ B) (hAB : A ⊆ B) : IsUniformlyLocallyFlat φ A :=
  fun ε hε ↦ let ⟨δ, hδ, hosc⟩ := hB ε hε
    ⟨δ, hδ, fun x y hxy f hf ↦ hosc x y hxy f (hAB hf)⟩
end LocalFlatness

/-! ### The little Lipschitz space $\mathrm{lip}_\varphi(X, E)$ and $[0, 1]$ constancy -/

section LittleLipSpace

/-- The subset of locally flat mappings in `LipSpace φ X x₀ E` is closed. -/
theorem isClosed_setOf_isLocallyFlat (φ : ComparisonFunction) (X : Type*) [MetricSpace X]
    (x₀ : X) (E : Type*) [NormedAddCommGroup E] :
    IsClosed {f : LipSpace φ X x₀ E | IsLocallyFlat φ f} := by
  rw [← closure_subset_iff_isClosed]
  intro f hf ε hε
  obtain ⟨g, hg_flat, hfg⟩ := Metric.mem_closure_iff.mp hf (ε / 2) (half_pos hε)
  rw [dist_eq_norm] at hfg
  have hsem : lipSeminorm φ (f - g) ≤ ε / 2 := (LipSpace.lipSeminorm_le_norm (f - g)).trans hfg.le
  obtain ⟨δ, hδ, hg_osc⟩ := hg_flat (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun x y hxy ↦ ?_⟩
  have hdiff : ‖(f - g) x - (f - g) y‖ ≤ (ε / 2) * φ (nndist x y) :=
    ((f - g).isPhiLipschitz.norm_sub_le x y).trans
      (mul_le_mul_of_nonneg_right hsem (φ.apply_nonneg _))
  calc
    ‖f x - f y‖ = ‖((f - g) x - (f - g) y) + (g x - g y)‖ := by simp only [sub_apply]; abel_nf
    _ ≤ ‖(f - g) x - (f - g) y‖ + ‖g x - g y‖ := norm_add_le _ _
    _ ≤ (ε / 2) * φ (nndist x y) + (ε / 2) * φ (nndist x y) := add_le_add hdiff (hg_osc x y hxy)
    _ = ε * φ (nndist x y) := by ring

/-- Closed `𝕜`-submodule of locally flat mappings inside `LipSpace φ X x₀ E`. -/
def littleLipSubmodule (𝕜 : Type*) [NormedField 𝕜] (φ : ComparisonFunction) (X : Type*)
    [MetricSpace X] (x₀ : X) (E : Type*) [NormedAddCommGroup E] [NormedSpace 𝕜 E] :
    Submodule 𝕜 (LipSpace φ X x₀ E) where
  carrier := {f | IsLocallyFlat φ f}
  zero_mem' := IsLocallyFlat.zero φ
  add_mem' hf hg := hf.add hg
  smul_mem' c _ hf := hf.smul c
@[simp, grind =] theorem mem_littleLipSubmodule_iff {𝕜 : Type*} [NormedField 𝕜]
    {φ : ComparisonFunction} {X : Type*} [MetricSpace X] {x₀ : X} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {f : LipSpace φ X x₀ E} :
    f ∈ littleLipSubmodule 𝕜 φ X x₀ E ↔ IsLocallyFlat φ f := Iff.rfl
/-- `littleLipSubmodule 𝕜 φ X x₀ E` is a closed subspace of `LipSpace φ X x₀ E`. -/
theorem isClosed_littleLipSubmodule (𝕜 : Type*) [NormedField 𝕜] (φ : ComparisonFunction)
    (X : Type*) [MetricSpace X] (x₀ : X) (E : Type*) [NormedAddCommGroup E] [NormedSpace 𝕜 E] :
    IsClosed (littleLipSubmodule 𝕜 φ X x₀ E : Set (LipSpace φ X x₀ E)) :=
  isClosed_setOf_isLocallyFlat φ X x₀ E
instance instIsClosedLittleLipSubmodule (𝕜 : Type*) [NormedField 𝕜] (φ : ComparisonFunction)
    (X : Type*) [MetricSpace X] (x₀ : X) (E : Type*) [NormedAddCommGroup E] [NormedSpace 𝕜 E] :
    IsClosed (littleLipSubmodule 𝕜 φ X x₀ E : Set (LipSpace φ X x₀ E)) :=
  isClosed_littleLipSubmodule 𝕜 φ X x₀ E

/-- The little Lipschitz space $\mathrm{lip}_\varphi(X, E)$ of locally flat $\varphi$-Lipschitz
mappings $f \colon X \to E$, equipped with the norm $\|f\|_\varphi = \|f(x_0)\|_E + |f|_\varphi$
inherited from $\mathrm{Lip}_\varphi(X, E)$. -/
@[ext] structure LittleLipSpace (φ : ComparisonFunction) (X : Type*) [MetricSpace X] (_x₀ : X)
    (E : Type*) [NormedAddCommGroup E] where
  /-- Underlying map `X → E` of an element of `lip_φ(X, E)`. -/
  toFun : X → E
  /-- Proof that `toFun` has finite `φ`-Lipschitz seminorm. -/
  isPhiLipschitz' : IsPhiLipschitz φ toFun
  /-- Proof that `toFun` is locally flat with respect to `φ`. -/
  isLocallyFlat' : IsLocallyFlat φ toFun

namespace LittleLipSpace
section MetricNormedGroup
variable {φ : ComparisonFunction} {X : Type*} [MetricSpace X] {x₀ : X}
  {E : Type*} [NormedAddCommGroup E]

instance instFunLike : FunLike (LittleLipSpace φ X x₀ E) X E where
  coe := LittleLipSpace.toFun
  coe_injective f g h := by cases f; cases g; congr
instance instContinuousMapClass : ContinuousMapClass (LittleLipSpace φ X x₀ E) X E where
  map_continuous f := by exact f.isPhiLipschitz'.continuous
@[simp, grind =] theorem coe_mk (f : X → E) (hf : IsPhiLipschitz φ f) (hflat : IsLocallyFlat φ f) :
    ⇑(mk (φ := φ) (X := X) (_x₀ := x₀) (E := E) f hf hflat) = f := rfl
/-- Every element of `LittleLipSpace φ X x₀ E` is $\varphi$-Lipschitz. -/
theorem isPhiLipschitz (f : LittleLipSpace φ X x₀ E) : IsPhiLipschitz φ f := f.isPhiLipschitz'
/-- Every element of `LittleLipSpace φ X x₀ E` is locally flat with respect to $\varphi$. -/
theorem isLocallyFlat (f : LittleLipSpace φ X x₀ E) : IsLocallyFlat φ f := f.isLocallyFlat'
/-- Canonical inclusion of `LittleLipSpace φ X x₀ E` into `LipSpace φ X x₀ E`. -/
def toLipSpace (f : LittleLipSpace φ X x₀ E) : LipSpace φ X x₀ E := ⟨f, by exact f.isPhiLipschitz⟩
@[simp, grind =] theorem coe_toLipSpace (f : LittleLipSpace φ X x₀ E) : ⇑f.toLipSpace = ⇑f := rfl
@[simp, grind =] theorem toLipSpace_apply (f : LittleLipSpace φ X x₀ E) (x : X) :
    f.toLipSpace x = f x := rfl
/-- Constant mapping as an element of `LittleLipSpace φ X x₀ E`. -/
def const (φ : ComparisonFunction) (x₀ : X) (c : E) : LittleLipSpace φ X x₀ E :=
  ⟨fun _ ↦ c, by exact IsPhiLipschitz.const φ c, by exact IsLocallyFlat.const φ c⟩
@[simp, grind =] theorem const_apply (φ : ComparisonFunction) (x₀ : X) (c : E) (x : X) :
    const φ x₀ c x = c := rfl

instance instZero : Zero (LittleLipSpace φ X x₀ E) :=
  ⟨⟨0, by exact IsPhiLipschitz.zero φ, by exact IsLocallyFlat.zero φ⟩⟩
instance : IsZeroApply (LittleLipSpace φ X x₀ E) where
instance instAdd : Add (LittleLipSpace φ X x₀ E) :=
  ⟨fun f g ↦ ⟨⇑f + ⇑g, by exact f.isPhiLipschitz.add g.isPhiLipschitz,
    by exact f.isLocallyFlat.add g.isLocallyFlat⟩⟩
instance : IsAddApply (LittleLipSpace φ X x₀ E) where
instance instNeg : Neg (LittleLipSpace φ X x₀ E) :=
  ⟨fun f ↦ ⟨-⇑f, by exact f.isPhiLipschitz.neg, by exact f.isLocallyFlat.neg⟩⟩
instance : IsNegApply (LittleLipSpace φ X x₀ E) where
instance instSub : Sub (LittleLipSpace φ X x₀ E) :=
  ⟨fun f g ↦ ⟨⇑f - ⇑g, by exact f.isPhiLipschitz.sub g.isPhiLipschitz,
    by exact f.isLocallyFlat.sub g.isLocallyFlat⟩⟩
instance : IsSubApply (LittleLipSpace φ X x₀ E) where
instance instSMulNat : SMul ℕ (LittleLipSpace φ X x₀ E) :=
  ⟨fun n f ↦ ⟨n • ⇑f, by exact f.isPhiLipschitz.nsmul n, by exact f.isLocallyFlat.nsmul n⟩⟩
instance : IsSMulApply ℕ (LittleLipSpace φ X x₀ E) where
instance instSMulInt : SMul ℤ (LittleLipSpace φ X x₀ E) :=
  ⟨fun z f ↦ ⟨z • ⇑f, by exact f.isPhiLipschitz.zsmul z, by exact f.isLocallyFlat.zsmul z⟩⟩
instance : IsSMulApply ℤ (LittleLipSpace φ X x₀ E) where
instance instAddCommGroup : AddCommGroup (LittleLipSpace φ X x₀ E) :=
  fast_instance% FunLike.addCommGroup

/-- Additive group norm $\|f\|_\varphi = \|f(x_0)\|_E + |f|_\varphi$ on
`LittleLipSpace φ X x₀ E`. -/
noncomputable def addGroupNorm : AddGroupNorm (LittleLipSpace φ X x₀ E) where
  toFun f := ‖f.toLipSpace‖
  map_zero' := by exact norm_zero (E := LipSpace φ X x₀ E)
  add_le' := by intro f g; exact norm_add_le f.toLipSpace g.toLipSpace
  neg' := by intro f; exact norm_neg f.toLipSpace
  eq_zero_of_map_eq_zero' := by
    intro f hf; ext x; exact DFunLike.congr_fun (norm_eq_zero.mp hf) x
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (LittleLipSpace φ X x₀ E) :=
  addGroupNorm.toNormedAddCommGroup
@[simp, grind =] theorem norm_toLipSpace (f : LittleLipSpace φ X x₀ E) :
    ‖f.toLipSpace‖ = ‖f‖ := rfl
/-- Explicit formula for the norm on `LittleLipSpace φ X x₀ E`:
`‖f‖ = ‖f x₀‖ + lipSeminorm φ f`. -/
theorem norm_def (f : LittleLipSpace φ X x₀ E) : ‖f‖ = ‖f x₀‖ + lipSeminorm φ f :=
  LipSpace.norm_def f.toLipSpace
@[simp, grind =] theorem norm_const (φ : ComparisonFunction) (x₀ : X) (c : E) :
    ‖const φ x₀ c‖ = ‖c‖ := by simp [norm_def, const, lipSeminorm_const]
/-- Basepoint evaluation is bounded by the norm on `LittleLipSpace φ X x₀ E`. -/
theorem norm_apply_basepoint_le (f : LittleLipSpace φ X x₀ E) : ‖f x₀‖ ≤ ‖f‖ :=
  LipSpace.norm_apply_basepoint_le f.toLipSpace
/-- The Lipschitz seminorm `lipSeminorm φ f` is bounded by `‖f‖`. -/
theorem lipSeminorm_le_norm (f : LittleLipSpace φ X x₀ E) : lipSeminorm φ f ≤ ‖f‖ :=
  LipSpace.lipSeminorm_le_norm f.toLipSpace
/-- Pointwise evaluation bound `‖f x‖ ≤ (1 + φ (nndist x x₀)) * ‖f‖`. -/
theorem norm_apply_le_mul_norm (f : LittleLipSpace φ X x₀ E) (x : X) :
    ‖f x‖ ≤ (1 + φ (nndist x x₀)) * ‖f‖ := LipSpace.norm_apply_le_mul_norm f.toLipSpace x
/-- The inclusion `toLipSpace : LittleLipSpace φ X x₀ E → LipSpace φ X x₀ E` is an isometry. -/
theorem isometry_toLipSpace :
    Isometry (toLipSpace (φ := φ) (X := X) (x₀ := x₀) (E := E)) :=
  Isometry.of_dist_eq fun f g ↦ by
    have hsub : f.toLipSpace - g.toLipSpace = (f - g).toLipSpace := by ext x; rfl
    rw [dist_eq_norm, dist_eq_norm, hsub, norm_toLipSpace]
/-- The range of `toLipSpace` is precisely `{f : LipSpace φ X x₀ E | IsLocallyFlat φ f}`. -/
theorem range_toLipSpace :
    Set.range (toLipSpace (φ := φ) (X := X) (x₀ := x₀) (E := E)) =
      {f : LipSpace φ X x₀ E | IsLocallyFlat φ f} := by
  ext f; exact ⟨fun ⟨g, hg⟩ ↦ hg ▸ g.isLocallyFlat, fun hf ↦ ⟨⟨f, f.isPhiLipschitz, hf⟩, rfl⟩⟩
/-- The range of `toLipSpace` is closed in `LipSpace φ X x₀ E`. -/
theorem isClosed_range_toLipSpace :
    IsClosed (Set.range (toLipSpace (φ := φ) (X := X) (x₀ := x₀) (E := E))) := by
  rw [range_toLipSpace]; exact isClosed_setOf_isLocallyFlat φ X x₀ E
/-- `LittleLipSpace φ X x₀ E` is a Banach space whenever `E` is complete. -/
instance instCompleteSpace [CompleteSpace E] : CompleteSpace (LittleLipSpace φ X x₀ E) :=
  completeSpace_of_isometry_closedRange isometry_toLipSpace isClosed_range_toLipSpace

/-- On a compact metric space `X`, every `f : LittleLipSpace φ X x₀ E` defines a bounded continuous
function `X →ᵇ E`. -/
noncomputable def toBCF [CompactSpace X] (f : LittleLipSpace φ X x₀ E) : X →ᵇ E :=
  BoundedContinuousFunction.mkOfCompact ⟨f, by exact f.isPhiLipschitz.continuous⟩
@[simp, grind =] theorem coe_toBCF [CompactSpace X] (f : LittleLipSpace φ X x₀ E) :
    ⇑f.toBCF = ⇑f := rfl
/-- On a compact metric space `X`, the `LittleLipSpace` norm is bounded above by the `BLipSpace`
norm `‖f.toBCF‖ + lipSeminorm φ f`. -/
theorem norm_le_blipNorm [CompactSpace X] (f : LittleLipSpace φ X x₀ E) :
    ‖f‖ ≤ ‖f.toBCF‖ + lipSeminorm φ f := by
  rw [norm_def]; exact add_le_add (BoundedContinuousFunction.norm_coe_le_norm f.toBCF x₀) le_rfl
/-- On a compact metric space `X`, the `BLipSpace` norm `‖f.toBCF‖ + lipSeminorm φ f` is bounded by
a fixed positive multiple of the `LittleLipSpace` norm `‖f‖`, establishing norm equivalence. -/
theorem exists_blipNorm_le_mul_norm [CompactSpace X] :
    ∃ C : ℝ, 0 < C ∧ ∀ f : LittleLipSpace φ X x₀ E, ‖f.toBCF‖ + lipSeminorm φ f ≤ C * ‖f‖ := by
  obtain ⟨D, _, hD⟩ := exists_compact_domain_phi_bound X φ
  refine ⟨2 + D, by linarith, fun f ↦ ?_⟩
  have hsup : ‖f.toBCF‖ ≤ (1 + D) * ‖f‖ := by
    refine (BoundedContinuousFunction.norm_le
      (mul_nonneg (by linarith) (norm_nonneg f))).mpr fun x ↦ ?_
    exact (norm_apply_le_mul_norm f x).trans
      (mul_le_mul_of_nonneg_right (by linarith [hD x x₀]) (norm_nonneg f))
  linarith [lipSeminorm_le_norm f]
end MetricNormedGroup

section NormedSpace
variable {𝕜 : Type*} [NormedField 𝕜] {φ : ComparisonFunction} {X : Type*} [MetricSpace X]
  {x₀ : X} {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

instance instSMul : SMul 𝕜 (LittleLipSpace φ X x₀ E) :=
  ⟨fun c f ↦ ⟨c • ⇑f, by exact f.isPhiLipschitz.smul c, by exact f.isLocallyFlat.smul c⟩⟩
instance : IsSMulApply 𝕜 (LittleLipSpace φ X x₀ E) where
instance instModule : Module 𝕜 (LittleLipSpace φ X x₀ E) := fast_instance% FunLike.module
instance instNormedSpace : NormedSpace 𝕜 (LittleLipSpace φ X x₀ E) where
  norm_smul_le c f := by
    have hsmul : (c • f).toLipSpace = c • f.toLipSpace := by ext x; rfl
    rw [← norm_toLipSpace, ← norm_toLipSpace, hsmul]; exact norm_smul_le c f.toLipSpace

variable (𝕜 φ X x₀ E) in
/-- Linear isometric embedding of `LittleLipSpace φ X x₀ E` into `LipSpace φ X x₀ E`. -/
noncomputable def toLipSpaceLI : LittleLipSpace φ X x₀ E →ₗᵢ[𝕜] LipSpace φ X x₀ E where
  toFun := toLipSpace
  map_add' := by intro _ _; rfl
  map_smul' := by intro _ _; rfl
  norm_map' := by exact norm_toLipSpace
@[simp, grind =] theorem toLipSpaceLI_apply (f : LittleLipSpace φ X x₀ E) (x : X) :
    toLipSpaceLI 𝕜 φ X x₀ E f x = f x := rfl
/-- The range of `toLipSpaceLI` is `littleLipSubmodule 𝕜 φ X x₀ E`. -/
theorem range_toLipSpaceLI :
    Set.range (toLipSpaceLI 𝕜 φ X x₀ E) =
      (littleLipSubmodule 𝕜 φ X x₀ E : Set (LipSpace φ X x₀ E)) :=
  range_toLipSpace (φ := φ) (X := X) (x₀ := x₀) (E := E)
end NormedSpace
end LittleLipSpace

/-- The coordinate inclusion `x ↦ (x : ℝ)` on `[0, 1]` as an element of
`LipSpace idComparison (Set.Icc (0 : ℝ) 1) ⟨0, _⟩ ℝ`. -/
def unitIntervalCoordLip :
    LipSpace idComparison (Set.Icc (0 : ℝ) 1) ⟨0, by norm_num⟩ ℝ where
  toFun x := (x : ℝ)
  isPhiLipschitz' := isPhiLipschitz_of_le (C := 1) fun x y ↦ by
    rw [one_mul, idComparison_apply, Real.norm_eq_abs, ← Real.dist_eq]; exact le_rfl
@[simp, grind =] theorem unitIntervalCoordLip_apply (x : Set.Icc (0 : ℝ) 1) :
    unitIntervalCoordLip x = (x : ℝ) := rfl

/-- The identity mapping `x ↦ (x : ℝ)` on `[0, 1]` is not locally flat with respect to
`idComparison`, witnessing strict inclusion $\mathrm{lip}([0, 1], \mathbb{R}) \subsetneq
\mathrm{Lip}([0, 1], \mathbb{R})$. -/
theorem not_isLocallyFlat_unitIntervalCoord :
    ¬ IsLocallyFlat idComparison (fun x : Set.Icc (0 : ℝ) 1 ↦ (x : ℝ)) := by
  intro hflat
  obtain ⟨δ, hδ, hosc⟩ := hflat (1 / 2) (by norm_num)
  let t : ℝ := min (δ / 2) 1
  have ht_pos : 0 < t := lt_min (half_pos hδ) zero_lt_one
  have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht_pos.le, min_le_right _ _⟩
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have ht_le_δ : dist (⟨t, ht_mem⟩ : Set.Icc (0 : ℝ) 1) ⟨0, h0_mem⟩ ≤ δ := by
    rw [Subtype.dist_eq, Real.dist_0_eq_abs, abs_of_pos ht_pos]
    exact (min_le_left _ _).trans (half_le_self hδ.le)
  have hle := hosc ⟨t, ht_mem⟩ ⟨0, h0_mem⟩ ht_le_δ
  rw [idComparison_apply, coe_nndist, Subtype.dist_eq, Real.dist_0_eq_abs,
    abs_of_pos ht_pos, sub_zero, Real.norm_eq_abs, abs_of_pos ht_pos] at hle
  linarith
/-- `unitIntervalCoordLip` lies in `Lip([0, 1], ℝ)` but not in `lip([0, 1], ℝ)`. -/
theorem unitIntervalCoordLip_notMem_littleLipSubmodule :
    unitIntervalCoordLip ∉
      littleLipSubmodule ℝ idComparison (Set.Icc (0 : ℝ) 1) ⟨0, by norm_num⟩ ℝ :=
  not_isLocallyFlat_unitIntervalCoord

/-- Every mapping `f : Set.Icc (0 : ℝ) 1 → E` into a normed group `E` that is locally flat with
respect to `idComparison` is constant on `[0, 1]`. -/
theorem IsLocallyFlat.apply_eq_of_Icc {E : Type*} [NormedAddCommGroup E]
    {f : Set.Icc (0 : ℝ) 1 → E} (hf : IsLocallyFlat idComparison f)
    (x y : Set.Icc (0 : ℝ) 1) : f x = f y := by
  suffices hzero : ‖f y - f x‖ ≤ 0 from (sub_eq_zero.mp (norm_le_zero_iff.mp hzero)).symm
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  obtain ⟨δ, hδ, hosc⟩ := hf ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  let M : ℕ := N + 1
  have hM_pos : 0 < (M : ℝ) := by positivity
  have hinv_le : 1 / (M : ℝ) ≤ δ := (by simp [M] : 1 / (M : ℝ) ≤ 1 / (N + 1 : ℝ)).trans hN.le
  let pt : ∀ k ≤ M, Set.Icc (0 : ℝ) 1 := fun k hk ↦
    ⟨(1 - (k : ℝ) / M) * (x : ℝ) + ((k : ℝ) / M) * (y : ℝ), by
      have hk0 : 0 ≤ (k : ℝ) / M := div_nonneg (Nat.cast_nonneg k) hM_pos.le
      have hk1 : (k : ℝ) / M ≤ 1 := (div_le_one hM_pos).mpr (by exact_mod_cast hk)
      exact ⟨by nlinarith [x.2.1, y.2.1], by nlinarith [x.2.2, y.2.2]⟩⟩
  have hpt_zero : pt 0 (Nat.zero_le M) = x := by ext; simp [pt]
  have hpt_M : pt M le_rfl = y := by ext; simp [pt]
  have hxy_abs : |(y : ℝ) - (x : ℝ)| ≤ 1 :=
    abs_le.mpr ⟨by linarith [x.2.1, x.2.2, y.2.1, y.2.2], by linarith [x.2.1, x.2.2, y.2.1, y.2.2]⟩
  have hstep : ∀ (k : ℕ) (hk : k + 1 ≤ M),
      ‖f (pt (k + 1) hk) - f (pt k (Nat.le_of_succ_le hk))‖ ≤ ε / M := fun k hk ↦ by
    have hdiff_val : (pt (k + 1) hk : ℝ) - (pt k (Nat.le_of_succ_le hk) : ℝ) =
        ((y : ℝ) - (x : ℝ)) / M := by
      simp only [pt, Nat.cast_add, Nat.cast_one]; field_simp [hM_pos.ne']; ring
    have hdist : dist (pt (k + 1) hk) (pt k (Nat.le_of_succ_le hk)) ≤ 1 / M := by
      rw [Subtype.dist_eq, Real.dist_eq, hdiff_val, abs_div, abs_of_pos hM_pos]
      exact div_le_div_of_nonneg_right hxy_abs hM_pos.le
    exact (hosc _ _ (hdist.trans hinv_le)).trans
      ((by simp : ε * idComparison _ = ε * dist _ _).trans_le
        ((mul_le_mul_of_nonneg_left hdist hε.le).trans_eq (mul_one_div ε M)))
  have hsum : ∀ (k : ℕ) (hk : k ≤ M), ‖f (pt k hk) - f (pt 0 (Nat.zero_le M))‖ ≤ k * (ε / M) := by
    intro k; induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      calc
        ‖f (pt (k + 1) hk) - f (pt 0 (Nat.zero_le M))‖
          = ‖(f (pt (k + 1) hk) - f (pt k (Nat.le_of_succ_le hk))) +
              (f (pt k (Nat.le_of_succ_le hk)) - f (pt 0 (Nat.zero_le M)))‖ := by abel_nf
        _ ≤ ‖f (pt (k + 1) hk) - f (pt k (Nat.le_of_succ_le hk))‖ +
            ‖f (pt k (Nat.le_of_succ_le hk)) - f (pt 0 (Nat.zero_le M))‖ := norm_add_le _ _
        _ ≤ ε / M + k * (ε / M) := add_le_add (hstep k hk) (ih (Nat.le_of_succ_le hk))
        _ = (k + 1 : ℕ) * (ε / M) := by push_cast; ring
  have hfinal := hsum M le_rfl
  rwa [hpt_M, hpt_zero, mul_div_cancel₀ _ hM_pos.ne'] at hfinal
/-- Every locally flat real-valued mapping `f : Set.Icc (0 : ℝ) 1 → ℝ` with respect to
`idComparison` is constant. -/
theorem isLocallyFlat_idComparison_Icc_const {f : Set.Icc (0 : ℝ) 1 → ℝ}
    (hf : IsLocallyFlat idComparison f) (x y : Set.Icc (0 : ℝ) 1) : f x = f y :=
  hf.apply_eq_of_Icc x y
/-- Every element of `LittleLipSpace idComparison (Set.Icc (0 : ℝ) 1) x₀ E` is constant. -/
theorem LittleLipSpace.apply_eq_of_Icc {x₀ : Set.Icc (0 : ℝ) 1} {E : Type*}
    [NormedAddCommGroup E] (f : LittleLipSpace idComparison (Set.Icc (0 : ℝ) 1) x₀ E)
    (x y : Set.Icc (0 : ℝ) 1) : f x = f y := f.isLocallyFlat.apply_eq_of_Icc x y
end LittleLipSpace

/-! ### Continuous diagonal extension of de Leeuw's map and compactness in $\mathrm{lip}_\varphi$ -/

section ExtendedDeLeeuwAndCompactness
section ExtendedDeLeeuw
variable {φ : ComparisonFunction} {X : Type*} [MetricSpace X] {x₀ : X}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Diagonal extension of de Leeuw's difference-quotient map to `X × X`, taking value `0` on the
diagonal `{p : X × X | p.1 = p.2}` and `(φ (nndist p.1 p.2))⁻¹ • (f p.1 - f p.2)` off the
diagonal. -/
noncomputable def extendedDeLeeuwFun (φ : ComparisonFunction) (f : X → E) (p : X × X) : E :=
  @ite E (p.1 = p.2) (Classical.propDecidable _) 0 ((φ (nndist p.1 p.2))⁻¹ • (f p.1 - f p.2))
@[simp, grind =] theorem extendedDeLeeuwFun_of_eq (φ : ComparisonFunction) (f : X → E) {p : X × X}
    (h : p.1 = p.2) : extendedDeLeeuwFun φ f p = 0 := by classical simp [extendedDeLeeuwFun, h]
@[simp, grind =] theorem extendedDeLeeuwFun_of_ne (φ : ComparisonFunction) (f : X → E) {p : X × X}
    (h : p.1 ≠ p.2) : extendedDeLeeuwFun φ f p = (φ (nndist p.1 p.2))⁻¹ • (f p.1 - f p.2) := by
  classical simp [extendedDeLeeuwFun, h]
@[grind =] theorem extendedDeLeeuwFun_diag (φ : ComparisonFunction) (f : X → E) (x : X) :
    extendedDeLeeuwFun φ f (x, x) = 0 := extendedDeLeeuwFun_of_eq φ f rfl

/-- Norm formula for `extendedDeLeeuwFun` off the diagonal. -/
theorem norm_extendedDeLeeuwFun_of_ne (φ : ComparisonFunction) (f : X → E) {p : X × X}
    (h : p.1 ≠ p.2) : ‖extendedDeLeeuwFun φ f p‖ = ‖f p.1 - f p.2‖ / φ (nndist p.1 p.2) := by
  have hnnd : 0 < nndist p.1 p.2 := by exact_mod_cast dist_pos.mpr h
  rw [extendedDeLeeuwFun_of_ne φ f h, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_pos (φ.apply_pos hnnd), inv_mul_eq_div]
/-- Pointwise bound `‖extendedDeLeeuwFun φ f p‖ ≤ lipSeminorm φ f` for any $\varphi$-Lipschitz map
`f : X → E`. -/
theorem IsPhiLipschitz.norm_extendedDeLeeuwFun_le {f : X → E} (hf : IsPhiLipschitz φ f)
    (p : X × X) : ‖extendedDeLeeuwFun φ f p‖ ≤ lipSeminorm φ f := by
  by_cases hp : p.1 = p.2
  · rw [extendedDeLeeuwFun_of_eq φ f hp, norm_zero]; exact lipSeminorm_nonneg φ f
  · rw [norm_extendedDeLeeuwFun_of_ne φ f hp]; exact hf.div_le_lipSeminorm hp

/-- If `f : X → E` is $\varphi$-Lipschitz and locally flat, then `extendedDeLeeuwFun φ f` is
continuous on the entire product `X × X`. -/
theorem continuous_extendedDeLeeuwFun_of_isLocallyFlat {f : X → E}
    (hf : IsPhiLipschitz φ f) (hflat : IsLocallyFlat φ f) :
    Continuous (extendedDeLeeuwFun φ f) := by
  rw [continuous_iff_continuousAt]
  intro q
  by_cases hq : q.1 = q.2
  · rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨δ, hδ, hosc⟩ := hflat (ε / 2) (half_pos hε)
    refine ⟨δ / 2, half_pos hδ, fun {p} hpq ↦ ?_⟩
    rw [extendedDeLeeuwFun_of_eq φ f hq, dist_zero_right]
    by_cases hp : p.1 = p.2
    · rw [extendedDeLeeuwFun_of_eq φ f hp, norm_zero]; exact hε
    · have hp_dist : dist p.1 p.2 ≤ δ := by
        have h1 : dist p.1 q.1 < δ / 2 := (le_max_left _ _).trans_lt hpq
        have h2 : dist p.2 q.1 < δ / 2 := hq ▸ (le_max_right _ _).trans_lt hpq
        exact (dist_triangle_right p.1 p.2 q.1).trans (by linarith)
      have hnnd : 0 < nndist p.1 p.2 := by exact_mod_cast dist_pos.mpr hp
      rw [norm_extendedDeLeeuwFun_of_ne φ f hp]
      exact ((div_le_iff₀ (φ.apply_pos hnnd)).mpr (hosc p.1 p.2 hp_dist)).trans_lt
        (half_lt_self hε)
  · let g : X × X → E := fun p ↦ (φ (nndist p.1 p.2))⁻¹ • (f p.1 - f p.2)
    have hq_nnd : 0 < nndist q.1 q.2 := by exact_mod_cast dist_pos.mpr hq
    have hg_cont : ContinuousAt g q := by
      have hφ_cont : ContinuousAt (fun p : X × X ↦ φ (nndist p.1 p.2)) q :=
        (φ.continuous.comp continuous_nndist).continuousAt
      exact (hφ_cont.inv₀ (φ.apply_pos hq_nnd).ne').smul
        ((hf.continuous.comp continuous_fst).sub (hf.continuous.comp continuous_snd)).continuousAt
    refine hg_cont.congr ?_
    filter_upwards [OffDiag.isOpen_setOf_ne.mem_nhds hq] with p hp
    exact (extendedDeLeeuwFun_of_ne φ f hp).symm

/-- For every `f : LittleLipSpace φ X x₀ E`, the extended de Leeuw map `extendedDeLeeuwFun φ f` is
continuous on `X × X`. -/
@[fun_prop] theorem continuous_extendedDeLeeuwFun (f : LittleLipSpace φ X x₀ E) :
    Continuous (extendedDeLeeuwFun φ f) :=
  continuous_extendedDeLeeuwFun_of_isLocallyFlat f.isPhiLipschitz f.isLocallyFlat
/-- Extended de Leeuw map of `f : LittleLipSpace φ X x₀ E`, bundled as a bounded continuous map on
`X × X`. -/
noncomputable def extendedDeLeeuwBCF (f : LittleLipSpace φ X x₀ E) : X × X →ᵇ E :=
  BoundedContinuousFunction.ofNormedAddCommGroup (extendedDeLeeuwFun φ f)
    (by exact continuous_extendedDeLeeuwFun f) (lipSeminorm φ f)
    (by exact f.isPhiLipschitz.norm_extendedDeLeeuwFun_le)
@[simp, grind =] theorem coe_extendedDeLeeuwBCF (f : LittleLipSpace φ X x₀ E) :
    ⇑(extendedDeLeeuwBCF f) = extendedDeLeeuwFun φ f := rfl

/-- Isometric seminorm identity `‖extendedDeLeeuwBCF f‖ = lipSeminorm φ f`. -/
@[simp, grind =] theorem norm_extendedDeLeeuwBCF (f : LittleLipSpace φ X x₀ E) :
    ‖extendedDeLeeuwBCF f‖ = lipSeminorm φ f := by
  refine le_antisymm
    (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (lipSeminorm_nonneg φ f) _) ?_
  rw [lipSeminorm_le_iff f.isPhiLipschitz (norm_nonneg _)]
  intro x y
  by_cases hxy : x = y
  · subst hxy; simp
  · have hnnd : 0 < nndist x y := by exact_mod_cast dist_pos.mpr hxy
    have h := BoundedContinuousFunction.norm_coe_le_norm (extendedDeLeeuwBCF f) (x, y)
    rw [coe_extendedDeLeeuwBCF, norm_extendedDeLeeuwFun_of_ne φ f hxy] at h
    exact (div_le_iff₀ (φ.apply_pos hnnd)).mp h
@[simp, grind =] theorem extendedDeLeeuwBCF_add (f g : LittleLipSpace φ X x₀ E) :
    extendedDeLeeuwBCF (f + g) = extendedDeLeeuwBCF f + extendedDeLeeuwBCF g := by
  ext p; by_cases hp : p.1 = p.2
  · simp [hp]
  · simp only [add_apply, coe_extendedDeLeeuwBCF, extendedDeLeeuwFun_of_ne _ _ hp,
      add_sub_add_comm, smul_add]
@[simp, grind =] theorem extendedDeLeeuwBCF_smul (c : ℝ) (f : LittleLipSpace φ X x₀ E) :
    extendedDeLeeuwBCF (c • f) = c • extendedDeLeeuwBCF f := by
  ext p; by_cases hp : p.1 = p.2
  · simp [hp]
  · simp only [smul_apply, coe_extendedDeLeeuwBCF, extendedDeLeeuwFun_of_ne _ _ hp]
    rw [← smul_sub, smul_comm]

/-- Isometric embedding `f ↦ (f x₀, extendedDeLeeuwBCF f)` of `LittleLipSpace φ X x₀ E` into
`WithLp 1 (E × (X × X →ᵇ E))`. -/
noncomputable def littleLipToProd (f : LittleLipSpace φ X x₀ E) :
    WithLp 1 (E × (X × X →ᵇ E)) := WithLp.toLp 1 (f x₀, extendedDeLeeuwBCF f)
@[simp, grind =] theorem littleLipToProd_fst (f : LittleLipSpace φ X x₀ E) :
    (littleLipToProd f).fst = f x₀ := rfl
@[simp, grind =] theorem littleLipToProd_snd (f : LittleLipSpace φ X x₀ E) :
    (littleLipToProd f).snd = extendedDeLeeuwBCF f := rfl
@[simp, grind =] theorem norm_littleLipToProd (f : LittleLipSpace φ X x₀ E) :
    ‖littleLipToProd f‖ = ‖f‖ := by
  rw [WithLp.prod_norm_eq_of_L1, littleLipToProd_fst, littleLipToProd_snd,
    norm_extendedDeLeeuwBCF, LittleLipSpace.norm_def]
/-- Linear isometric embedding version of `littleLipToProd`. -/
noncomputable def littleLipToProdLI :
    LittleLipSpace φ X x₀ E →ₗᵢ[ℝ] WithLp 1 (E × (X × X →ᵇ E)) where
  toFun := littleLipToProd
  map_add' := by
    intro f g; rw [littleLipToProd, littleLipToProd, littleLipToProd, ← WithLp.toLp_add]
    exact congrArg (WithLp.toLp 1) (Prod.ext rfl (extendedDeLeeuwBCF_add f g))
  map_smul' := by
    intro c f; rw [littleLipToProd, littleLipToProd, RingHom.id_apply, ← WithLp.toLp_smul]
    exact congrArg (WithLp.toLp 1) (Prod.ext rfl (extendedDeLeeuwBCF_smul c f))
  norm_map' := by exact norm_littleLipToProd
/-- The mapping `f ↦ WithLp.toLp 1 (f x₀, extendedDeLeeuwBCF f)` is an isometry on
`LittleLipSpace φ X x₀ E`. -/
theorem isometry_littleLipToProd :
    Isometry (fun f : LittleLipSpace φ X x₀ E ↦ WithLp.toLp 1 (f x₀, extendedDeLeeuwBCF f)) :=
  littleLipToProdLI.isometry
end ExtendedDeLeeuw

private theorem isBounded_toLipSpace_of_sections_and_uniformlyLocallyFlat
    {X : Type*} [MetricSpace X] [CompactSpace X] {x₀ : X} {E : Type*} [NormedAddCommGroup E]
    {φ : ComparisonFunction} {A : Set (LittleLipSpace φ X x₀ E)}
    (hsec : ∀ x : X, TotallyBounded (evalSection A x)) (hflat : IsUniformlyLocallyFlat φ A) :
    Bornology.IsBounded (LittleLipSpace.toLipSpace '' A) := by
  obtain ⟨δ, hδ, hosc⟩ := hflat 1 zero_lt_one
  obtain ⟨D, hD₀, hD⟩ := exists_compact_domain_phi_bound X φ
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun z : X ↦ Metric.ball z δ) (fun _ ↦ Metric.isOpen_ball)
    (fun z _ ↦ Set.mem_iUnion.mpr ⟨z, Metric.mem_ball_self hδ⟩)
  have hpt_bdd : ∀ z : X, ∃ R : ℝ, 0 ≤ R ∧ ∀ f ∈ A, ‖f z‖ ≤ R := fun z ↦ by
    obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E)).mp (hsec z).isBounded
    refine ⟨max R 0, le_max_right R 0, fun f hf ↦ ?_⟩
    have hfz := hR ⟨f, hf, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hfz; exact hfz.trans (le_max_left R 0)
  choose Rz hRz_nonneg hRz using hpt_bdd
  have hsne : s.Nonempty := by
    obtain ⟨z, hzs, _⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x₀)); exact ⟨z, hzs⟩
  let R₀ : ℝ := s.sup' hsne Rz
  have hR₀_nonneg : 0 ≤ R₀ :=
    (hRz_nonneg hsne.choose).trans (Finset.le_sup' Rz hsne.choose_spec)
  let M₀ : ℝ := R₀ + D
  have hM₀_nonneg : 0 ≤ M₀ := add_nonneg hR₀_nonneg hD₀
  have hfx_le : ∀ f ∈ A, ∀ x : X, ‖f x‖ ≤ M₀ := fun f hf x ↦ by
    obtain ⟨z, hzs, hxz⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
    rw [Metric.mem_ball] at hxz
    have hfz_le : ‖f z‖ ≤ R₀ := (hRz z f hf).trans (Finset.le_sup' Rz hzs)
    have hdiff_le : ‖f x - f z‖ ≤ D :=
      (hosc x z hxz.le f hf).trans (by simpa only [one_mul] using hD x z)
    calc
      ‖f x‖ = ‖f z + (f x - f z)‖ := by abel_nf
      _ ≤ ‖f z‖ + ‖f x - f z‖ := norm_add_le _ _
      _ ≤ R₀ + D := add_le_add hfz_le hdiff_le
  have hφδ_pos : 0 < φ (Real.toNNReal δ) := φ.apply_pos (Real.toNNReal_pos.mpr hδ)
  let L : ℝ := max 1 (2 * M₀ / φ (Real.toNNReal δ))
  have hL_nonneg : 0 ≤ L := zero_le_one.trans (le_max_left _ _)
  refine (Metric.isBounded_iff_subset_closedBall (0 : LipSpace φ X x₀ E)).mpr ⟨M₀ + L, ?_⟩
  rintro _ ⟨f, hfA, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right, LipSpace.norm_def]
  refine add_le_add (hfx_le f hfA x₀) ((lipSeminorm_le_iff f.isPhiLipschitz hL_nonneg).mpr ?_)
  intro x y
  by_cases hxy : dist x y ≤ δ
  · exact (hosc x y hxy f hfA).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (φ.apply_nonneg _))
  · push Not at hxy
    have hφ_le : φ (Real.toNNReal δ) ≤ φ (nndist x y) :=
      φ.monotone ((Real.toNNReal_le_iff_le_coe).mpr hxy.le)
    calc
      ‖f x - f y‖ ≤ ‖f x‖ + ‖f y‖ := norm_sub_le _ _
      _ ≤ 2 * M₀ := by linarith [hfx_le f hfA x, hfx_le f hfA y]
      _ = (2 * M₀ / φ (Real.toNNReal δ)) * φ (Real.toNNReal δ) :=
        (div_mul_cancel₀ _ hφδ_pos.ne').symm
      _ ≤ (2 * M₀ / φ (Real.toNNReal δ)) * φ (nndist x y) :=
        mul_le_mul_of_nonneg_left hφ_le (div_nonneg (by positivity) hφδ_pos.le)
      _ ≤ L * φ (nndist x y) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (φ.apply_nonneg _)

/-- Precompactness criterion in $\mathrm{lip}_\varphi(X, E)$ on a compact metric space `X`: a
nonempty subset `A ⊆ LittleLipSpace φ X x₀ E` is precompact if and only if every evaluation
section `A(x)` is precompact in `E` and `A` is uniformly locally flat. -/
theorem totallyBounded_littleLipSpace_iff
    {X : Type*} [MetricSpace X] [CompactSpace X] {x₀ : X}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : ComparisonFunction} {A : Set (LittleLipSpace φ X x₀ E)} (hA : A.Nonempty) :
    TotallyBounded A ↔
      (∀ x : X, TotallyBounded (evalSection A x)) ∧ IsUniformlyLocallyFlat φ A := by
  constructor
  · intro hAtb
    refine ⟨fun x ↦ ?_, fun ε hε ↦ ?_⟩
    · let C : ℝ≥0 := Real.toNNReal (1 + φ (nndist x x₀))
      have hlip : LipschitzWith C (fun f : LittleLipSpace φ X x₀ E ↦ f x) :=
        LipschitzWith.of_dist_le_mul fun f g ↦ by
          have hC : 0 ≤ 1 + φ (nndist x x₀) := by linarith [φ.apply_nonneg (nndist x x₀)]
          rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hC]
          exact LittleLipSpace.norm_apply_le_mul_norm (f - g) x
      rw [evalSection_def]; exact hAtb.image hlip.uniformContinuous
    · obtain ⟨t, _, htf, htsub⟩ :=
        Metric.finite_approx_of_totallyBounded hAtb (ε / 2) (half_pos hε)
      have htne : htf.toFinset.Nonempty := by
        obtain ⟨f₀, hf₀⟩ := hA
        obtain ⟨g, hgt, _⟩ := Set.mem_iUnion₂.mp (htsub hf₀)
        exact ⟨g, htf.mem_toFinset.mpr hgt⟩
      choose δg hδg_pos hδg_osc using fun g : LittleLipSpace φ X x₀ E ↦
        g.isLocallyFlat (ε / 2) (half_pos hε)
      let δ : ℝ := htf.toFinset.inf' htne δg
      have hδ_pos : 0 < δ := (Finset.lt_inf'_iff htne).mpr fun g _ ↦ hδg_pos g
      refine ⟨δ, hδ_pos, fun x y hxy f hfA ↦ ?_⟩
      obtain ⟨g, hgt, hfg⟩ := Set.mem_iUnion₂.mp (htsub hfA)
      rw [Metric.mem_ball, dist_eq_norm] at hfg
      have hsem : lipSeminorm φ (f - g) ≤ ε / 2 :=
        (LittleLipSpace.lipSeminorm_le_norm (f - g)).trans hfg.le
      have hdiff : ‖(f - g) x - (f - g) y‖ ≤ (ε / 2) * φ (nndist x y) :=
        ((f - g).isPhiLipschitz.norm_sub_le x y).trans
          (mul_le_mul_of_nonneg_right hsem (φ.apply_nonneg _))
      have hg_le : δ ≤ δg g := Finset.inf'_le δg (htf.mem_toFinset.mpr hgt)
      calc
        ‖f x - f y‖ = ‖((f - g) x - (f - g) y) + (g x - g y)‖ := by
          simp only [sub_apply]; abel_nf
        _ ≤ ‖(f - g) x - (f - g) y‖ + ‖g x - g y‖ := norm_add_le _ _
        _ ≤ (ε / 2) * φ (nndist x y) + (ε / 2) * φ (nndist x y) :=
          add_le_add hdiff (hδg_osc g x y (hxy.trans hg_le))
        _ = ε * φ (nndist x y) := by ring
  · rintro ⟨hsec, hflat⟩
    let B : Set (X × X →ᵇ E) := extendedDeLeeuwBCF '' A
    have hB_tb : TotallyBounded B := by
      rw [totallyBounded_cxe_compactSpace_iff (hA.image _)]
      refine ⟨(satisfiesConditionDS_iff_exists_cover B).mpr fun ε hε ↦ ?_, fun p ↦ ?_⟩
      · obtain ⟨η, hη, hη_osc⟩ := hflat (ε / 2) (half_pos hε)
        have hδ : 0 < η / 2 := half_pos hη
        have hsec_lip : ∀ x : X, TotallyBounded (evalSection (LittleLipSpace.toLipSpace '' A) x) :=
          fun x ↦ by
            have heq : evalSection (LittleLipSpace.toLipSpace '' A) x = evalSection A x := by
              ext e; simp only [mem_evalSection, Set.mem_image, exists_exists_and_eq_and]; rfl
            rw [heq]; exact hsec x
        obtain ⟨N, W, _, _, hWcov, hWosc⟩ := exists_open_cover_offDiagStrip
          (hA.image _) (isBounded_toLipSpace_of_sections_and_uniformlyLocallyFlat hsec hflat)
          hsec_lip hδ hε
        let U₀ : Set (X × X) := {p : X × X | dist p.1 p.2 ≤ η}
        let V : Fin (N + 1) → Set (X × X) := Fin.cases U₀ (fun i ↦ Subtype.val '' W i)
        refine ⟨N + 1, V, Set.eq_univ_iff_forall.mpr fun p ↦ ?_, ?_⟩
        · by_cases hp : p ∈ offDiagStripSet X (η / 2)
          · let p_strip : OffDiagStrip X (η / 2) := ⟨p, hp⟩
            obtain ⟨i, hpi⟩ := Set.mem_iUnion.mp (hWcov.symm ▸ Set.mem_univ p_strip)
            exact Set.mem_iUnion.mpr ⟨i.succ, ⟨p_strip, hpi, rfl⟩⟩
          · rw [mem_offDiagStripSet] at hp; push Not at hp
            obtain ⟨z, hp1, hp2⟩ := hp
            exact Set.mem_iUnion.mpr ⟨0, (dist_triangle_right p.1 p.2 z).trans (by linarith)⟩
        · intro k p hp q hq h hhB
          rcases hhB with ⟨f, hfA, rfl⟩
          change ‖extendedDeLeeuwBCF f p - extendedDeLeeuwBCF f q‖ ≤ ε
          refine Fin.cases ?_ ?_ k hp hq
          · intro hp₀ hq₀
            have hsmall : ∀ r : X × X, dist r.1 r.2 ≤ η → ‖extendedDeLeeuwBCF f r‖ ≤ ε / 2 := by
              intro r hr
              by_cases hreq : r.1 = r.2
              · simp [hreq, (half_pos hε).le]
              · have hnnd : 0 < nndist r.1 r.2 := by exact_mod_cast dist_pos.mpr hreq
                rw [coe_extendedDeLeeuwBCF, norm_extendedDeLeeuwFun_of_ne φ f hreq]
                exact (div_le_iff₀ (φ.apply_pos hnnd)).mpr (hη_osc r.1 r.2 hr f hfA)
            exact (norm_sub_le _ _).trans
              ((add_le_add (hsmall p hp₀) (hsmall q hq₀)).trans_eq (add_halves ε))
          · intro i hpi hqi
            rcases hpi with ⟨p', hp'W, rfl⟩
            rcases hqi with ⟨q', hq'W, rfl⟩
            have hp_eq : extendedDeLeeuwBCF f p'.1 = deLeeuwStripBCF φ hδ f.toLipSpace p' :=
              extendedDeLeeuwFun_of_ne φ f (OffDiagStrip.fst_ne_snd hδ p')
            have hq_eq : extendedDeLeeuwBCF f q'.1 = deLeeuwStripBCF φ hδ f.toLipSpace q' :=
              extendedDeLeeuwFun_of_ne φ f (OffDiagStrip.fst_ne_snd hδ q')
            rw [hp_eq, hq_eq]
            exact hWosc i p' hp'W q' hq'W f.toLipSpace ⟨f, hfA, rfl⟩
      · by_cases hp : p.1 = p.2
        · refine (Set.finite_singleton (0 : E)).totallyBounded.subset ?_
          rintro _ ⟨_, ⟨f, _, rfl⟩, rfl⟩
          change extendedDeLeeuwFun φ f p = 0; exact extendedDeLeeuwFun_of_eq φ f hp
        · refine (totallyBounded_smul_sub (hsec p.1) (hsec p.2) (φ (nndist p.1 p.2))⁻¹).subset ?_
          rintro _ ⟨_, ⟨f, hfA, rfl⟩, rfl⟩
          exact ⟨(f p.1, f p.2), ⟨⟨f, hfA, rfl⟩, ⟨f, hfA, rfl⟩⟩,
            (extendedDeLeeuwFun_of_ne φ f hp).symm⟩
    rw [← totallyBounded_image_iff isometry_littleLipToProd.isUniformInducing]
    have htoLp_lip : LipschitzWith 2
        (WithLp.toLp 1 : E × (X × X →ᵇ E) → WithLp 1 (E × (X × X →ᵇ E))) :=
      LipschitzWith.of_dist_le_mul fun u v ↦ by
        rw [dist_eq_norm, ← WithLp.toLp_sub, WithLp.prod_norm_eq_of_L1]
        have h1 : ‖u.1 - v.1‖ ≤ dist u v := by rw [← dist_eq_norm]; exact le_max_left _ _
        have h2 : ‖u.2 - v.2‖ ≤ dist u v := by rw [← dist_eq_norm]; exact le_max_right _ _
        change ‖u.1 - v.1‖ + ‖u.2 - v.2‖ ≤ (2 : ℝ) * dist u v; linarith
    refine ((totallyBounded_prod (hsec x₀) hB_tb).image htoLp_lip.uniformContinuous).subset ?_
    rintro _ ⟨f, hfA, rfl⟩
    exact ⟨(f x₀, extendedDeLeeuwBCF f), ⟨⟨f, hfA, rfl⟩, ⟨f, hfA, rfl⟩⟩, rfl⟩

/-- Relative compactness criterion in $\mathrm{lip}_\varphi(X, E)$ when `X` is compact and `E` is
a Banach space. -/
theorem isCompact_closure_littleLipSpace_iff
    {X : Type*} [MetricSpace X] [CompactSpace X] {x₀ : X}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {φ : ComparisonFunction} {A : Set (LittleLipSpace φ X x₀ E)} (hA : A.Nonempty) :
    IsCompact (closure A) ↔
      (∀ x : X, TotallyBounded (evalSection A x)) ∧ IsUniformlyLocallyFlat φ A := by
  rw [← totallyBounded_iff_isCompact_closure, totallyBounded_littleLipSpace_iff hA]

/-! ### Basepoint-vanishing little Lipschitz space $\mathrm{lip}_0(X, E)$ -/

/-- The basepoint-vanishing little Lipschitz space $\mathrm{lip}_{0,\varphi}(X, E)$ (denoting
$\mathrm{lip}_0(X, E)$ when $\varphi = \mathrm{id}$) consisting of locally flat $\varphi$-Lipschitz
mappings $f \colon X \to E$ vanishing at $x_0$, endowed with the norm $\|f\| = |f|_\varphi$. -/
@[ext] structure LittleLipZeroSpace (φ : ComparisonFunction) (X : Type*) [MetricSpace X] (x₀ : X)
    (E : Type*) [NormedAddCommGroup E] where
  /-- Underlying map `X → E` of an element of `LittleLipZeroSpace φ X x₀ E`. -/
  toFun : X → E
  /-- Proof that `toFun` has finite `φ`-Lipschitz seminorm. -/
  isPhiLipschitz' : IsPhiLipschitz φ toFun
  /-- Proof that `toFun` is locally flat with respect to `φ`. -/
  isLocallyFlat' : IsLocallyFlat φ toFun
  /-- Vanishing at the distinguished basepoint `x₀`. -/
  map_basepoint' : toFun x₀ = 0

namespace LittleLipZeroSpace
section MetricNormedGroup
variable {φ : ComparisonFunction} {X : Type*} [MetricSpace X] {x₀ : X}
  {E : Type*} [NormedAddCommGroup E]

instance instFunLike : FunLike (LittleLipZeroSpace φ X x₀ E) X E where
  coe := LittleLipZeroSpace.toFun
  coe_injective f g h := by cases f; cases g; congr
instance instContinuousMapClass : ContinuousMapClass (LittleLipZeroSpace φ X x₀ E) X E where
  map_continuous f := by exact f.isPhiLipschitz'.continuous
@[simp, grind =] theorem coe_mk (f : X → E) (hf : IsPhiLipschitz φ f) (hflat : IsLocallyFlat φ f)
    (h₀ : f x₀ = 0) : ⇑(mk f hf hflat h₀) = f := rfl
@[simp, grind =] theorem map_basepoint (f : LittleLipZeroSpace φ X x₀ E) : f x₀ = 0 :=
  f.map_basepoint'
/-- Every element of `LittleLipZeroSpace φ X x₀ E` is $\varphi$-Lipschitz. -/
theorem isPhiLipschitz (f : LittleLipZeroSpace φ X x₀ E) : IsPhiLipschitz φ f := f.isPhiLipschitz'
/-- Every element of `LittleLipZeroSpace φ X x₀ E` is locally flat with respect to $\varphi$. -/
theorem isLocallyFlat (f : LittleLipZeroSpace φ X x₀ E) : IsLocallyFlat φ f := f.isLocallyFlat'
/-- Canonical inclusion of `LittleLipZeroSpace φ X x₀ E` into `LittleLipSpace φ X x₀ E`. -/
def toLittleLipSpace (f : LittleLipZeroSpace φ X x₀ E) : LittleLipSpace φ X x₀ E :=
  ⟨f, by exact f.isPhiLipschitz, by exact f.isLocallyFlat⟩
@[simp, grind =] theorem coe_toLittleLipSpace (f : LittleLipZeroSpace φ X x₀ E) :
    ⇑f.toLittleLipSpace = ⇑f := rfl
@[simp, grind =] theorem toLittleLipSpace_apply (f : LittleLipZeroSpace φ X x₀ E) (x : X) :
    f.toLittleLipSpace x = f x := rfl
/-- Canonical inclusion of `LittleLipZeroSpace idComparison X x₀ E` ($\mathrm{lip}_0(X, E)$) into
`LipZeroSpace X x₀ E` ($\mathrm{Lip}_0(X, E)$). -/
def toLipZeroSpace (f : LittleLipZeroSpace idComparison X x₀ E) : LipZeroSpace X x₀ E :=
  ⟨f, by exact f.isPhiLipschitz, by exact f.map_basepoint⟩
@[simp, grind =] theorem coe_toLipZeroSpace (f : LittleLipZeroSpace idComparison X x₀ E) :
    ⇑f.toLipZeroSpace = ⇑f := rfl

instance instZero : Zero (LittleLipZeroSpace φ X x₀ E) :=
  ⟨⟨0, by exact IsPhiLipschitz.zero φ, by exact IsLocallyFlat.zero φ, by rfl⟩⟩
instance : IsZeroApply (LittleLipZeroSpace φ X x₀ E) where
instance instAdd : Add (LittleLipZeroSpace φ X x₀ E) :=
  ⟨fun f g ↦ ⟨⇑f + ⇑g, by exact f.isPhiLipschitz.add g.isPhiLipschitz,
    by exact f.isLocallyFlat.add g.isLocallyFlat, by simp⟩⟩
instance : IsAddApply (LittleLipZeroSpace φ X x₀ E) where
instance instNeg : Neg (LittleLipZeroSpace φ X x₀ E) :=
  ⟨fun f ↦ ⟨-⇑f, by exact f.isPhiLipschitz.neg, by exact f.isLocallyFlat.neg, by simp⟩⟩
instance : IsNegApply (LittleLipZeroSpace φ X x₀ E) where
instance instSub : Sub (LittleLipZeroSpace φ X x₀ E) :=
  ⟨fun f g ↦ ⟨⇑f - ⇑g, by exact f.isPhiLipschitz.sub g.isPhiLipschitz,
    by exact f.isLocallyFlat.sub g.isLocallyFlat, by simp⟩⟩
instance : IsSubApply (LittleLipZeroSpace φ X x₀ E) where
instance instSMulNat : SMul ℕ (LittleLipZeroSpace φ X x₀ E) :=
  ⟨fun n f ↦ ⟨n • ⇑f, by exact f.isPhiLipschitz.nsmul n,
    by exact f.isLocallyFlat.nsmul n, by simp⟩⟩
instance : IsSMulApply ℕ (LittleLipZeroSpace φ X x₀ E) where
instance instSMulInt : SMul ℤ (LittleLipZeroSpace φ X x₀ E) :=
  ⟨fun z f ↦ ⟨z • ⇑f, by exact f.isPhiLipschitz.zsmul z,
    by exact f.isLocallyFlat.zsmul z, by simp⟩⟩
instance : IsSMulApply ℤ (LittleLipZeroSpace φ X x₀ E) where
instance instAddCommGroup : AddCommGroup (LittleLipZeroSpace φ X x₀ E) :=
  fast_instance% FunLike.addCommGroup

/-- Additive group norm $\|f\| = |f|_\varphi$ on `LittleLipZeroSpace φ X x₀ E`. -/
noncomputable def addGroupNorm : AddGroupNorm (LittleLipZeroSpace φ X x₀ E) where
  toFun f := lipSeminorm φ f
  map_zero' := by simp
  add_le' := by intro f g; exact lipSeminorm_add_le f.isPhiLipschitz g.isPhiLipschitz
  neg' := by intro f; simp
  eq_zero_of_map_eq_zero' := by
    intro f hf
    have hnorm : ‖f.toLittleLipSpace‖ = 0 := by simp [LittleLipSpace.norm_def, hf]
    ext x; exact DFunLike.congr_fun (norm_eq_zero.mp hnorm) x
noncomputable instance instNormedAddCommGroup :
    NormedAddCommGroup (LittleLipZeroSpace φ X x₀ E) := addGroupNorm.toNormedAddCommGroup
/-- Explicit formula for the norm on `LittleLipZeroSpace φ X x₀ E`: `‖f‖ = lipSeminorm φ f`. -/
theorem norm_def (f : LittleLipZeroSpace φ X x₀ E) : ‖f‖ = lipSeminorm φ f := rfl
@[simp, grind =] theorem norm_toLittleLipSpace (f : LittleLipZeroSpace φ X x₀ E) :
    ‖f.toLittleLipSpace‖ = ‖f‖ := by simp [LittleLipSpace.norm_def, norm_def]
@[simp, grind =] theorem norm_toLipZeroSpace (f : LittleLipZeroSpace idComparison X x₀ E) :
    ‖f.toLipZeroSpace‖ = ‖f‖ := by simp [LipZeroSpace.norm_def, norm_def]
/-- `toLittleLipSpace` is an isometric embedding into `LittleLipSpace φ X x₀ E`. -/
theorem isometry_toLittleLipSpace :
    Isometry (toLittleLipSpace (φ := φ) (X := X) (x₀ := x₀) (E := E)) :=
  Isometry.of_dist_eq fun f g ↦ by
    have hsub : f.toLittleLipSpace - g.toLittleLipSpace = (f - g).toLittleLipSpace := by
      ext x; rfl
    rw [dist_eq_norm, dist_eq_norm, hsub, norm_toLittleLipSpace]
/-- The range of `toLittleLipSpace` is `{g : LittleLipSpace φ X x₀ E | g x₀ = 0}`. -/
theorem range_toLittleLipSpace :
    Set.range (toLittleLipSpace (φ := φ) (X := X) (x₀ := x₀) (E := E)) =
      {g : LittleLipSpace φ X x₀ E | g x₀ = 0} := by
  ext g; exact ⟨fun ⟨f, hf⟩ ↦ hf ▸ f.map_basepoint,
    fun hg ↦ ⟨⟨g, g.isPhiLipschitz, g.isLocallyFlat, hg⟩, rfl⟩⟩
/-- The range of `toLittleLipSpace` is closed in `LittleLipSpace φ X x₀ E`. -/
theorem isClosed_range_toLittleLipSpace :
    IsClosed (Set.range (toLittleLipSpace (φ := φ) (X := X) (x₀ := x₀) (E := E))) := by
  rw [range_toLittleLipSpace]
  refine isClosed_singleton.preimage (Metric.continuous_iff.mpr fun f ε hε ↦ ⟨ε, hε, fun {g} hgf ↦
    ?_⟩)
  rw [dist_eq_norm] at hgf ⊢; exact (LittleLipSpace.norm_apply_basepoint_le (g - f)).trans_lt hgf
/-- Completeness of `LittleLipZeroSpace φ X x₀ E` when `E` is complete. -/
instance instCompleteSpace [CompleteSpace E] : CompleteSpace (LittleLipZeroSpace φ X x₀ E) :=
  completeSpace_of_isometry_closedRange isometry_toLittleLipSpace isClosed_range_toLittleLipSpace
end MetricNormedGroup

section NormedSpace
variable {𝕜 : Type*} [NormedField 𝕜] {φ : ComparisonFunction} {X : Type*} [MetricSpace X]
  {x₀ : X} {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

instance instSMul : SMul 𝕜 (LittleLipZeroSpace φ X x₀ E) :=
  ⟨fun c f ↦ ⟨c • ⇑f, by exact f.isPhiLipschitz.smul c,
    by exact f.isLocallyFlat.smul c, by simp⟩⟩
instance : IsSMulApply 𝕜 (LittleLipZeroSpace φ X x₀ E) where
instance instModule : Module 𝕜 (LittleLipZeroSpace φ X x₀ E) := fast_instance% FunLike.module
instance instNormedSpace : NormedSpace 𝕜 (LittleLipZeroSpace φ X x₀ E) where
  norm_smul_le c f := by rw [norm_def, norm_def, FunLike.coe_smul, lipSeminorm_smul]
variable (𝕜 φ X x₀ E) in
/-- Linear isometric embedding of `LittleLipZeroSpace φ X x₀ E` into `LittleLipSpace φ X x₀ E`. -/
noncomputable def toLittleLipSpaceLI :
    LittleLipZeroSpace φ X x₀ E →ₗᵢ[𝕜] LittleLipSpace φ X x₀ E where
  toFun := toLittleLipSpace
  map_add' := by intro _ _; rfl
  map_smul' := by intro _ _; rfl
  norm_map' := by exact norm_toLittleLipSpace
@[simp, grind =] theorem toLittleLipSpaceLI_apply (f : LittleLipZeroSpace φ X x₀ E) (x : X) :
    toLittleLipSpaceLI 𝕜 φ X x₀ E f x = f x := rfl
end NormedSpace
end LittleLipZeroSpace

/-- Precompactness criterion in `LittleLipZeroSpace φ X x₀ E` (including $\mathrm{lip}_0(X, E)$ at
`φ = idComparison`) on a compact metric space `X`: a nonempty subset `A` is precompact if and only
if every evaluation section `A(x)` is precompact in `E` and `A` is uniformly locally flat. -/
theorem totallyBounded_littleLipZeroSpace_iff
    {X : Type*} [MetricSpace X] [CompactSpace X] {x₀ : X}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : ComparisonFunction} {A : Set (LittleLipZeroSpace φ X x₀ E)} (hA : A.Nonempty) :
    TotallyBounded A ↔
      (∀ x : X, TotallyBounded (evalSection A x)) ∧ IsUniformlyLocallyFlat φ A := by
  rw [← totallyBounded_image_iff LittleLipZeroSpace.isometry_toLittleLipSpace.isUniformInducing,
    totallyBounded_littleLipSpace_iff (hA.image _)]
  have hsec : (∀ x : X, TotallyBounded (evalSection (LittleLipZeroSpace.toLittleLipSpace '' A) x)) ↔
      ∀ x : X, TotallyBounded (evalSection A x) :=
    forall_congr' fun x ↦ by
      have heq : evalSection (LittleLipZeroSpace.toLittleLipSpace '' A) x = evalSection A x := by
        ext e; simp only [mem_evalSection, Set.mem_image, exists_exists_and_eq_and]; rfl
      rw [heq]
  have hflat : IsUniformlyLocallyFlat φ (LittleLipZeroSpace.toLittleLipSpace '' A) ↔
      IsUniformlyLocallyFlat φ A := by
    simp only [isUniformlyLocallyFlat_def, Set.mem_image, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]
    rfl
  rw [hsec, hflat]
end ExtendedDeLeeuwAndCompactness

/-! ### Non-vacuity benchmark: infinite non-constant family in $\mathrm{lip}_{t^{1/2}}([0, 1])$ -/

section Benchmark
/-- The square-root H\"older comparison function $\varphi(t) = t^{1/2}$. -/
noncomputable abbrev halfComparison : ComparisonFunction :=
  rpowComparison (1 / 2) (by norm_num) (by norm_num)

private theorem norm_mul_sub_eq_sqrt_halfComparison (c : ℝ) (x y : Set.Icc (0 : ℝ) 1) :
    ‖c * (x : ℝ) - c * (y : ℝ)‖ = |c| * (√(dist x y) * halfComparison (nndist x y)) := by
  have hdist : dist x y = √(dist x y) * halfComparison (nndist x y) := by
    rw [rpowComparison_apply, coe_nndist, ← Real.sqrt_eq_rpow]
    exact (Real.mul_self_sqrt dist_nonneg).symm
  rw [← mul_sub, Real.norm_eq_abs, abs_mul, ← Real.dist_eq, ← Subtype.dist_eq]
  exact congrArg (|c| * ·) hdist

/-- Scaled coordinate mapping `x ↦ c * (x : ℝ)` on `[0, 1]`, belonging to
`LittleLipSpace halfComparison (Set.Icc (0 : ℝ) 1) ⟨0, _⟩ ℝ` for every `c : ℝ`. -/
noncomputable def scaledCoordLittleLip (c : ℝ) :
    LittleLipSpace halfComparison (Set.Icc (0 : ℝ) 1) ⟨0, by norm_num⟩ ℝ where
  toFun x := c * (x : ℝ)
  isPhiLipschitz' := by
    refine isPhiLipschitz_of_le (C := |c|) fun x y ↦ ?_
    have hd1 : dist x y ≤ 1 := by
      rw [Subtype.dist_eq, Real.dist_eq, abs_le]
      exact ⟨by linarith [x.2.1, x.2.2, y.2.1, y.2.2], by linarith [x.2.1, x.2.2, y.2.1, y.2.2]⟩
    have hsqrt : √(dist x y) ≤ 1 := by simpa using Real.sqrt_le_sqrt hd1
    calc
      ‖c * (x : ℝ) - c * (y : ℝ)‖
        = |c| * (√(dist x y) * halfComparison (nndist x y)) :=
          norm_mul_sub_eq_sqrt_halfComparison c x y
      _ ≤ |c| * (1 * halfComparison (nndist x y)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hsqrt (halfComparison.apply_nonneg _)) (abs_nonneg c)
      _ = |c| * halfComparison (nndist x y) := by ring
  isLocallyFlat' := by
    intro ε hε
    let M : ℝ := |c| + 1
    have hM_pos : 0 < M := by positivity
    refine ⟨(ε / M) ^ 2, sq_pos_of_pos (div_pos hε hM_pos), fun x y hxy ↦ ?_⟩
    have hsqrt : √(dist x y) ≤ ε / M := by
      simpa [Real.sqrt_sq (div_pos hε hM_pos).le] using Real.sqrt_le_sqrt hxy
    calc
      ‖c * (x : ℝ) - c * (y : ℝ)‖
        = |c| * (√(dist x y) * halfComparison (nndist x y)) :=
          norm_mul_sub_eq_sqrt_halfComparison c x y
      _ ≤ M * ((ε / M) * halfComparison (nndist x y)) :=
        mul_le_mul (by linarith)
          (mul_le_mul_of_nonneg_right hsqrt (halfComparison.apply_nonneg _))
          (mul_nonneg (Real.sqrt_nonneg _) (halfComparison.apply_nonneg _)) hM_pos.le
      _ = ε * halfComparison (nndist x y) := by rw [← mul_assoc, mul_div_cancel₀ ε hM_pos.ne']
@[simp, grind =] theorem scaledCoordLittleLip_apply (c : ℝ) (x : Set.Icc (0 : ℝ) 1) :
    scaledCoordLittleLip c x = c * (x : ℝ) := rfl
/-- Infinite family `{x ↦ c * x | c ∈ [0, 1]}` inside
`LittleLipSpace halfComparison (Set.Icc (0 : ℝ) 1) ⟨0, _⟩ ℝ`. -/
noncomputable def unitSlopeHolderFamily :
    Set (LittleLipSpace halfComparison (Set.Icc (0 : ℝ) 1) ⟨0, by norm_num⟩ ℝ) :=
  scaledCoordLittleLip '' Set.Icc (0 : ℝ) 1
/-- `unitSlopeHolderFamily` is nonempty. -/
theorem unitSlopeHolderFamily_nonempty : unitSlopeHolderFamily.Nonempty :=
  ⟨scaledCoordLittleLip 1, 1, ⟨zero_le_one, le_rfl⟩, rfl⟩
/-- `unitSlopeHolderFamily` contains genuinely non-constant mappings. -/
theorem exists_nonconstant_mem_unitSlopeHolderFamily :
    ∃ f ∈ unitSlopeHolderFamily, f ⟨1, by norm_num⟩ ≠ f ⟨0, by norm_num⟩ :=
  ⟨scaledCoordLittleLip 1, ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩, by
    rw [scaledCoordLittleLip_apply, scaledCoordLittleLip_apply]; norm_num⟩
/-- `unitSlopeHolderFamily` is an infinite subset of
`LittleLipSpace halfComparison (Set.Icc (0 : ℝ) 1) ⟨0, _⟩ ℝ`. -/
theorem unitSlopeHolderFamily_infinite : unitSlopeHolderFamily.Infinite := by
  refine Set.infinite_of_injective_forall_mem
    (f := fun n : ℕ ↦ scaledCoordLittleLip (1 / (n + 1 : ℝ))) ?_ ?_
  · intro m n hmn
    have heval := DFunLike.congr_fun hmn ⟨1, by norm_num⟩
    simp only [scaledCoordLittleLip_apply, mul_one, one_div, inv_inj] at heval
    exact Nat.cast_injective (add_right_cancel heval)
  · intro n
    exact ⟨1 / (n + 1 : ℝ),
      ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩, rfl⟩
/-- Every evaluation section of `unitSlopeHolderFamily` is precompact in `ℝ`. -/
theorem totallyBounded_evalSection_unitSlopeHolderFamily (x : Set.Icc (0 : ℝ) 1) :
    TotallyBounded (evalSection unitSlopeHolderFamily x) := by
  refine isCompact_Icc (a := (0 : ℝ)) (b := 1) |>.totallyBounded.subset ?_
  rintro _ ⟨_, ⟨c, ⟨hc0, hc1⟩, rfl⟩, rfl⟩
  change c * (x : ℝ) ∈ Set.Icc 0 1; exact ⟨mul_nonneg hc0 x.2.1, by nlinarith [x.2.1, x.2.2]⟩
/-- `unitSlopeHolderFamily` is uniformly locally flat with respect to `halfComparison`. -/
theorem isUniformlyLocallyFlat_unitSlopeHolderFamily :
    IsUniformlyLocallyFlat halfComparison unitSlopeHolderFamily := by
  intro ε hε
  refine ⟨ε ^ 2, sq_pos_of_pos hε, fun x y hxy f hf ↦ ?_⟩
  rcases hf with ⟨c, ⟨hc0, hc1⟩, rfl⟩
  have hsqrt : √(dist x y) ≤ ε := by simpa [Real.sqrt_sq hε.le] using Real.sqrt_le_sqrt hxy
  have hc_abs : |c| ≤ 1 := by rw [abs_of_nonneg hc0]; exact hc1
  calc
    ‖scaledCoordLittleLip c x - scaledCoordLittleLip c y‖
      = |c| * (√(dist x y) * halfComparison (nndist x y)) :=
        norm_mul_sub_eq_sqrt_halfComparison c x y
    _ ≤ 1 * (ε * halfComparison (nndist x y)) :=
      mul_le_mul hc_abs (mul_le_mul_of_nonneg_right hsqrt (halfComparison.apply_nonneg _))
        (mul_nonneg (Real.sqrt_nonneg _) (halfComparison.apply_nonneg _)) zero_le_one
    _ = ε * halfComparison (nndist x y) := one_mul _
/-- Non-vacuity verification: the infinite non-constant family `unitSlopeHolderFamily` is
precompact in `LittleLipSpace halfComparison (Set.Icc (0 : ℝ) 1) ⟨0, _⟩ ℝ` by
`totallyBounded_littleLipSpace_iff`. -/
theorem totallyBounded_unitSlopeHolderFamily : TotallyBounded unitSlopeHolderFamily :=
  (totallyBounded_littleLipSpace_iff unitSlopeHolderFamily_nonempty).mpr
    ⟨totallyBounded_evalSection_unitSlopeHolderFamily,
      isUniformlyLocallyFlat_unitSlopeHolderFamily⟩
end Benchmark

end Papers.arxiv_2205_04543
