module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Maullin-Sapey, Armin Schwartzman,
   Thomas E. Nichols, "Spatial Confidence Regions for Combinations of Excursion Sets in Image
   Analysis", arXiv:2201.02743 (v1), https://arxiv.org/abs/2201.02743. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_02743.Corollaries

/-!
# Example 2.2, Corollary 2.2 (Disjunctions), Literal Printed Formulas, and Section 6 Bounds

This module formalizes Example 2.2, Corollary 2.2, the literal printed
confidence region definitions from lines 250 and 273, and the Section 6 naive-intersection coverage
bounds of Thomas Maullin-Sapey, Armin Schwartzman, and Thomas E. Nichols, *"Spatial Confidence
Regions for Combinations of Excursion Sets in Image Analysis"* (`arXiv:2201.02743v1`):

1. **Example 2.2 and Corollary 2.2**: signed disjunction excursion sets
   $\mathcal{G}_c(\delta) = \bigcup_{i \in \mathcal{M}} (\mathcal{A}_c^i)^{\delta_i}$
   (`signedDisjExcursionSet`), proof of the regular-closed De Morgan identity
   $\mathcal{G}_c(\delta) = (\mathcal{F}_c(-\delta))^{-1}$ and boundary segment identity
   $\partial^\alpha \mathcal{G}_c(\delta) = \partial^\alpha \mathcal{F}_c(-\delta)$ directly
   from the Section 2.2 assumptions, the disjunction confidence regions
   $$\hat{\mathcal{G}}_c^+(a, \delta) =
     \left(\bigcap_{i \in \mathcal{M}} \left\{s \in S : \tau_n^{-1} \hat{g}_n^i(s) \geq
       +\delta_i a\right\}^{-\delta_i}\right)^{-1}, \qquad
   \hat{\mathcal{G}}_c^-(a, \delta) =
     \left(\bigcap_{i \in \mathcal{M}} \left\{s \in S : \tau_n^{-1} \hat{g}_n^i(s) \geq
       -\delta_i a\right\}^{-\delta_i}\right)^{-1},$$
   and the asymptotic coverage convergence (`tendsto_prob_disjConfRegion_inclusion`) directly under
   Assumptions 2.2.1–2.2.3 with the boundary maximum statistic taken over
   $\partial^\alpha \mathcal{G}_c(\delta)$.
2. **Literal printed definitions** (`literalCorr1Lower`, `literalCorr1Upper`, `literalCorr2Lower`,
   `literalCorr2Upper`) for the typographical sign/exponent discrepancies in lines 250 and 273 of
   `JASA-template.tex` (with full standing-hypothesis counterexamples proved in `NonVacuity.lean`).
3. **Section 6 naive-intersection coverage bounds**: intersecting individual $(1 - \alpha)$-level
   confidence regions $\{\hat{\mathcal{A}}_c^{\pm, i}\}_{i \in \mathcal{M}}$ yields coverage lying
   in the Bonferroni interval $[1 - M\alpha, 1]$.

## Main declarations

* `Papers.arxiv_2201_02743.signedDisjExcursionSet`,
  `Papers.arxiv_2201_02743.disjBoundarySegment`,
  `Papers.arxiv_2201_02743.disjLowerConfRegion`,
  `Papers.arxiv_2201_02743.disjUpperConfRegion`,
  `Papers.arxiv_2201_02743.disjBoundaryMaxStat`: carriers for Corollary 2.2.
* De Morgan and boundary identifications reducing disjunctions to signed conjunctions:
  `Papers.arxiv_2201_02743.frontier_signedDisjExcursionSet_eq_conjLevelSet`,
  `Papers.arxiv_2201_02743.disjBoundarySegment_eq_boundarySegment_signedField_neg`,
  `Papers.arxiv_2201_02743.disjBoundaryMaxStat_eq_signedBoundaryMaxStat_neg`,
`Papers.arxiv_2201_02743.signedDisjExcursionSet_eq_signedSet_signedConjExcursionSet_of_regularity`
* `Papers.arxiv_2201_02743.prob_disj_lt_le_liminf_and_limsup_le_prob_le`,
  `Papers.arxiv_2201_02743.tendsto_prob_disjConfRegion_inclusion`: Corollary 2.2.
* `Papers.arxiv_2201_02743.literalCorr1Lower`, `Papers.arxiv_2201_02743.literalCorr1Upper`,
  `Papers.arxiv_2201_02743.literalCorr2Lower`, `Papers.arxiv_2201_02743.literalCorr2Upper`:
  literal printed formulas from lines 250 and 273 of `JASA-template.tex`.
* `Papers.arxiv_2201_02743.naiveIntersection_inclusion_of_forall`,
  `Papers.arxiv_2201_02743.naiveIntersection_coverage_mem_Icc`: Section 6 naive intersection
  coverage bounds in $[1 - M\alpha, 1]$.

## Source correspondence

* Example 2.2 & Corollary 2.2 (`JASA-template.tex:258-277`):
  `signedDisjExcursionSet`,
  `signedDisjExcursionSet_eq_signedSet_signedConjExcursionSet_of_regularity`,
  `disjBoundarySegment`, `disjLowerConfRegion`, `disjUpperConfRegion`, `disjBoundaryMaxStat`,
  `tendsto_prob_disjConfRegion_inclusion`.
* Section 6 Discussion (`JASA-template.tex:401`):
  `naiveIntersection_inclusion_of_forall`, `naiveIntersection_coverage_mem_Icc`.

## Formalization notes

* In **Corollary 2.1 (`JASA-template.tex:250`)** of `arXiv:2201.02743v1`, the printed formulas
  omit the factor $\delta_i$ on $\pm a$ inside the set comprehension (`literalCorr1Lower`,
  `literalCorr1Upper`); see `Papers.arxiv_2201_02743.Corollaries` for the sign-consistent
  regions and `Papers.arxiv_2201_02743.NonVacuity` for the standing-hypothesis counterexample.
* In **Corollary 2.2 (`JASA-template.tex:273`)** of `arXiv:2201.02743v1`, the printed formulas
  write the inner exponent as $\delta_i$ instead of $-\delta_i$ (`literalCorr2Lower`,
  `literalCorr2Upper`); `disjLowerConfRegion` and `disjUpperConfRegion` use the inner exponent
  $-\delta_i$ required by the De Morgan duality $\mathcal{G}_c(\delta) =
  (\mathcal{F}_c(-\delta))^{-1}$.
  See `Papers.arxiv_2201_02743.NonVacuity` for the standing-hypothesis counterexample.
* `Corollary2Proof` assumes `[CompactSpace S]` (`JASA-template.tex:97`) and
  `tendsto_prob_disjConfRegion_inclusion` makes explicit
  `hcont_a : P' {ω' | H_δ^disj(G ω') = a} = 0` (`JASA-template.tex:271-277`); the unconditional
  Portmanteau sandwich `prob_disj_lt_le_liminf_and_limsup_le_prob_le` is proved without `hcont_a`.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2201_02743

/-! ### Example 2.2 and Corollary 2.2 disjunctions -/

section DisjunctionCarriers

variable {ι S : Type*} [TopologicalSpace S]

/-- The signed disjunction excursion set
$\mathcal{G}_c(\delta) = \bigcup_{i \in \mathcal{M}} (\mathcal{A}_c^i)^{\delta_i}$ of
Example 2.2 and Corollary 2.2. -/
def signedDisjExcursionSet (μ : ι → S → ℝ) (c : ℝ) (δ : ι → ℤ) : Set S :=
  ⋃ i : ι, signedSet (excursionSet μ c i) (δ i)

/-- Definitional unfolding of `signedDisjExcursionSet`. -/
theorem signedDisjExcursionSet_def (μ : ι → S → ℝ) (c : ℝ) (δ : ι → ℤ) :
    signedDisjExcursionSet μ c δ = ⋃ i : ι, signedSet (excursionSet μ c i) (δ i) := by rfl

/-- The boundary segment $\partial^\alpha \mathcal{G}_c(\delta)$ of the disjunction excursion set
$\mathcal{G}_c(\delta)$ (Corollary 2.2, line 275):
$$\partial^\alpha \mathcal{G}_c(\delta) =
  \partial \mathcal{G}_c(\delta) \cap
    \left(\bigcap_{i \in \alpha} \partial \mathcal{A}_c^i\right) \cap
    \left(\bigcap_{j \notin \alpha} (\partial \mathcal{A}_c^j)^c\right).$$ -/
def disjBoundarySegment (μ : ι → S → ℝ) (c : ℝ) (δ : ι → ℤ) (α : Finset ι) : Set S :=
  frontier (signedDisjExcursionSet μ c δ) ∩
    (⋂ i ∈ α, excursionLevelSet μ c i) ∩
    (⋂ j ∉ α, (excursionLevelSet μ c j)ᶜ)

/-- Definitional unfolding of `disjBoundarySegment`. -/
theorem disjBoundarySegment_def (μ : ι → S → ℝ) (c : ℝ) (δ : ι → ℤ) (α : Finset ι) :
    disjBoundarySegment μ c δ α =
      frontier (signedDisjExcursionSet μ c δ) ∩
        (⋂ i ∈ α, excursionLevelSet μ c i) ∩
        (⋂ j ∉ α, (excursionLevelSet μ c j)ᶜ) := by rfl

/-- The repaired lower (inner) disjunction confidence region of Corollary 2.2:
$$\hat{\mathcal{G}}_c^+(a, \delta) = (\hat{\mathcal{F}}_c^-(a, -\delta))^{-1} =
  \left(\bigcap_{i \in \mathcal{M}} \left\{s \in S : \tau_n^{-1} \hat{g}_n^i(s) \geq
    +\delta_i a\right\}^{-\delta_i}\right)^{-1}.$$ -/
def disjLowerConfRegion (μHat σ : ι → S → ℝ) (c τ a : ℝ) (δ : ι → ℤ) : Set S :=
  signedSet (signedUpperConfRegion μHat σ c τ a (-δ)) (-1)

/-- Definitional unfolding of `disjLowerConfRegion`. -/
theorem disjLowerConfRegion_def (μHat σ : ι → S → ℝ) (c τ a : ℝ) (δ : ι → ℤ) :
    disjLowerConfRegion μHat σ c τ a δ =
      signedSet (signedUpperConfRegion μHat σ c τ a (-δ)) (-1) := by rfl

/-- The repaired upper (outer) disjunction confidence region of Corollary 2.2:
$$\hat{\mathcal{G}}_c^-(a, \delta) = (\hat{\mathcal{F}}_c^+(a, -\delta))^{-1} =
  \left(\bigcap_{i \in \mathcal{M}} \left\{s \in S : \tau_n^{-1} \hat{g}_n^i(s) \geq
    -\delta_i a\right\}^{-\delta_i}\right)^{-1}.$$ -/
def disjUpperConfRegion (μHat σ : ι → S → ℝ) (c τ a : ℝ) (δ : ι → ℤ) : Set S :=
  signedSet (signedLowerConfRegion μHat σ c τ a (-δ)) (-1)

/-- Definitional unfolding of `disjUpperConfRegion`. -/
theorem disjUpperConfRegion_def (μHat σ : ι → S → ℝ) (c τ a : ℝ) (δ : ι → ℤ) :
    disjUpperConfRegion μHat σ c τ a δ =
      signedSet (signedLowerConfRegion μHat σ c τ a (-δ)) (-1) := by rfl

/-- Error-field formulation of `disjLowerConfRegion`. -/
def disjFieldLowerConfRegion (μ σ : ι → S → ℝ) (c τ a : ℝ) (δ : ι → ℤ)
    (f : S → ι → ℝ) : Set S :=
  signedSet (signedFieldUpperConfRegion μ σ c τ a (-δ) f) (-1)

/-- Error-field formulation of `disjUpperConfRegion`. -/
def disjFieldUpperConfRegion (μ σ : ι → S → ℝ) (c τ a : ℝ) (δ : ι → ℤ)
    (f : S → ι → ℝ) : Set S :=
  signedSet (signedFieldLowerConfRegion μ σ c τ a (-δ) f) (-1)

/-- Inclusion event set in $C(S, \mathcal{M} \to \mathbb{R})$ for the disjunction confidence
regions of Corollary 2.2. -/
def disjConfInclusionSet (μ σ : ι → S → ℝ) (c τ a : ℝ) (δ : ι → ℤ) : Set C(S, ι → ℝ) :=
  {f : C(S, ι → ℝ) |
    disjFieldLowerConfRegion μ σ c τ a δ f ⊆ signedDisjExcursionSet μ c δ ∧
      signedDisjExcursionSet μ c δ ⊆ disjFieldUpperConfRegion μ σ c τ a δ f}

@[simp, grind =]
theorem mem_disjConfInclusionSet_iff {μ σ : ι → S → ℝ} {c τ a : ℝ} {δ : ι → ℤ}
    {f : C(S, ι → ℝ)} :
    f ∈ disjConfInclusionSet μ σ c τ a δ ↔
      disjFieldLowerConfRegion μ σ c τ a δ f ⊆ signedDisjExcursionSet μ c δ ∧
        signedDisjExcursionSet μ c δ ⊆ disjFieldUpperConfRegion μ σ c τ a δ f := Iff.rfl

/-- The disjunction boundary maximum statistic of Corollary 2.2 (`JASA-template.tex:275`):
$$H_\delta^{\mathrm{disj}}(G) = \max_{\alpha \in \mathcal{P}^+(\mathcal{M})}
  \left(\sup_{s \in \partial^\alpha \mathcal{G}_c(\delta)}
    \left|\min_{i \in \alpha} (-\delta_i G^i(s))\right|\right).$$ -/
noncomputable def disjBoundaryMaxStat [Fintype ι] [Nonempty ι] (μ : ι → S → ℝ) (c : ℝ)
    (δ : ι → ℤ) (f : C(S, ι → ℝ)) : ℝ :=
  (nonemptyPowerset ι).attach.sup' (nonemptyPowerset_nonempty.attach)
    (fun α ↦ sSup (minAbsOn α.1 (mem_nonemptyPowerset_iff.1 α.2) (signedCtsField (-δ) f) ''
      disjBoundarySegment μ c δ α.1))

/-- Definitional unfolding of `disjBoundaryMaxStat`. -/
theorem disjBoundaryMaxStat_def [Fintype ι] [Nonempty ι] (μ : ι → S → ℝ) (c : ℝ)
    (δ : ι → ℤ) (f : C(S, ι → ℝ)) :
    disjBoundaryMaxStat μ c δ f =
      (nonemptyPowerset ι).attach.sup' (nonemptyPowerset_nonempty.attach)
        (fun α ↦ sSup (minAbsOn α.1 (mem_nonemptyPowerset_iff.1 α.2) (signedCtsField (-δ) f) ''
          disjBoundarySegment μ c δ α.1)) := by rfl

end DisjunctionCarriers

section Corollary2Proof

variable {N : ℕ} {ι : Type*} {S : Set (EuclideanSpace ℝ (Fin N))}

private lemma neg_sign_dichotomy {δ : ι → ℤ} (hδ : ∀ i, δ i = 1 ∨ δ i = -1) :
    ∀ i, (-δ) i = 1 ∨ (-δ) i = -1 := fun i ↦ by
  rcases hδ i with h1 | hneg1
  · exact Or.inr (by simp [h1])
  · exact Or.inl (by simp [hneg1])

variable [Fintype ι]

/-- **Regular-closed De Morgan identity (Example 2.2, line 264).**
Under the Section 2.2 assumptions on the $(-\delta)$-reflected system, the signed disjunction
excursion set satisfies
$$\mathcal{G}_c(\delta) = \left(\mathcal{F}_c(-\delta)\right)^{-1}.$$ -/
theorem signedDisjExcursionSet_eq_signedSet_signedConjExcursionSet_of_regularity
    {Ω : ℕ → Type*} {μ σ : ι → S → ℝ} {μHat : (n : ℕ) → Ω n → ι → S → ℝ} {c : ℝ} {δ : ι → ℤ}
    (hδ : ∀ i, δ i = 1 ∨ δ i = -1) (hσ : ∀ i s, 0 < σ i s)
    (hcont : ExcursionContinuity S μ σ μHat c)
    (hreg : ExcursionBoundaryRegularity S (signedField μ c (-δ)) σ
      (fun n ω ↦ signedField (μHat n ω) c (-δ)) c) :
    signedDisjExcursionSet μ c δ = signedSet (signedConjExcursionSet μ c (-δ)) (-1) := by
  have hnegδ := neg_sign_dichotomy hδ
  have hF_eq := signedConjExcursionSet_eq_conjExcursionSet_signedField_of_regularity
    hnegδ hσ hcont hreg
  rw [hF_eq, signedSet_neg_one]
  set F := conjExcursionSet (signedField μ c (-δ)) c
  have hFc : Fᶜ = ⋃ i : ι, {s : S | signedField μ c (-δ) i s < c} := by
    ext s
    simp only [F, mem_compl_iff, mem_conjExcursionSet_iff, mem_iUnion, Set.mem_ofPred_eq,
      not_forall, not_le]
  refine Subset.antisymm ?_ ?_
  · intro s hs
    obtain ⟨i, hi⟩ := mem_iUnion.1 hs
    rcases hδ i with h1 | hneg1
    · rw [h1, signedSet_one, mem_excursionSet_iff] at hi
      by_cases hsF : s ∈ F
      · have hle : c ≤ signedField μ c (-δ) i s := (mem_conjExcursionSet_iff.1 hsF) i
        have hneg_eq : signedField μ c (-δ) i s = 2 * c - μ i s :=
          signedField_neg_one μ c (-δ) (i := i) (by simp [h1]) s
        have hμ_eq : μ i s = c := by linarith
        have hs_lvl : s ∈ conjLevelSet (signedField μ c (-δ)) c :=
          mem_conjLevelSet_iff.2 ⟨mem_conjExcursionSet_iff.1 hsF, ⟨i, by linarith⟩⟩
        refine Metric.mem_closure_iff.2 fun r hr ↦ ?_
        set α := activeIndices (signedField μ c (-δ)) c s
        obtain ⟨z, hz_ball, hz_ext⟩ := hreg.ball_inter_exteriorRegion_nonempty
          α (activeIndices_mem_nonemptyPowerset hs_lvl) s
          (mem_boundarySegment_activeIndices hs_lvl) r hr
        exact ⟨z, exteriorRegion_subset_compl_conjExcursionSet
          (mem_nonemptyPowerset_iff.1 (activeIndices_mem_nonemptyPowerset hs_lvl)) hz_ext,
          Metric.mem_ball'.1 hz_ball⟩
      · exact subset_closure hsF
    · rw [hneg1, signedSet_neg_one] at hi
      refine closure_mono ?_ hi
      rw [hFc]
      intro z hz
      refine mem_iUnion.2 ⟨i, ?_⟩
      change signedField μ c (-δ) i z < c
      rw [signedField_one μ c (-δ) (i := i) (by simp [hneg1])]
      simpa [mem_excursionSet_iff] using hz
  · rw [hFc, closure_iUnion_of_finite]
    refine iUnion_mono fun i ↦ ?_
    rcases hδ i with h1 | hneg1
    · rw [h1, signedSet_one]
      have hclosed := isClosed_excursionSet hσ hcont.continuous_stdTarget i
      refine hclosed.closure_subset_iff.2 fun z hz ↦ ?_
      have hz' : signedField μ c (-δ) i z < c := hz
      rw [signedField_neg_one μ c (-δ) (i := i) (by simp [h1])] at hz'
      rw [mem_excursionSet_iff]
      linarith
    · rw [hneg1, signedSet_neg_one]
      refine closure_mono fun z hz ↦ ?_
      have hz' : signedField μ c (-δ) i z < c := hz
      rw [signedField_one μ c (-δ) (i := i) (by simp [hneg1])] at hz'
      simpa [mem_excursionSet_iff] using hz'

/-- Under Assumptions 2.2.1–2.2.3 on the $(-\delta)$-reflected system, the topological boundary
$\partial(\mathcal{G}_c(\delta))$ coincides with $\partial \mathcal{F}_c(-\delta)$. -/
theorem frontier_signedDisjExcursionSet_eq_conjLevelSet
    {Ω : ℕ → Type*} {μ σ : ι → S → ℝ} {μHat : (n : ℕ) → Ω n → ι → S → ℝ} {c : ℝ} {δ : ι → ℤ}
    (hδ : ∀ i, δ i = 1 ∨ δ i = -1) (hσ : ∀ i s, 0 < σ i s)
    (hcont : ExcursionContinuity S μ σ μHat c)
    (hreg : ExcursionBoundaryRegularity S (signedField μ c (-δ)) σ
      (fun n ω ↦ signedField (μHat n ω) c (-δ)) c) :
    frontier (signedDisjExcursionSet μ c δ) = conjLevelSet (signedField μ c (-δ)) c := by
  have hnegδ := neg_sign_dichotomy hδ
  have hG_eq := signedDisjExcursionSet_eq_signedSet_signedConjExcursionSet_of_regularity
    hδ hσ hcont hreg
  have hF_eq := signedConjExcursionSet_eq_conjExcursionSet_signedField_of_regularity
    hnegδ hσ hcont hreg
  set F := conjExcursionSet (signedField μ c (-δ)) c
  have hF_closed : IsClosed F :=
    isClosed_conjExcursionSet hσ (hcont.signed (-δ)).continuous_stdTarget
  have hF_reg : closure (interior F) = F :=
    closure_interior_conjExcursionSet hσ (hcont.signed (-δ)) hreg
  have hG_cl : signedDisjExcursionSet μ c δ = closure Fᶜ := by
    rw [hG_eq, hF_eq, signedSet_neg_one]
  have hint : interior (closure Fᶜ) = Fᶜ := by
    rw [closure_compl, interior_compl, hF_reg]
  have hfr : frontier (closure Fᶜ) = frontier F := by
    rw [frontier, closure_closure, hint, hF_closed.frontier_eq, closure_compl]
    ext s
    simp [Set.mem_sdiff, and_comm]
  rw [hG_cl, hfr]
  exact frontier_conjExcursionSet_eq_conjLevelSet hσ (hcont.signed (-δ)) hreg

/-- Under Assumptions 2.2.1–2.2.3 on the $(-\delta)$-reflected system, every boundary segment
$\partial^\alpha \mathcal{G}_c(\delta)$ coincides with
$\partial^\alpha \mathcal{F}_c(-\delta)$. -/
theorem disjBoundarySegment_eq_boundarySegment_signedField_neg
    {Ω : ℕ → Type*} {μ σ : ι → S → ℝ} {μHat : (n : ℕ) → Ω n → ι → S → ℝ} {c : ℝ} {δ : ι → ℤ}
    (hδ : ∀ i, δ i = 1 ∨ δ i = -1) (hσ : ∀ i s, 0 < σ i s)
    (hcont : ExcursionContinuity S μ σ μHat c)
    (hreg : ExcursionBoundaryRegularity S (signedField μ c (-δ)) σ
      (fun n ω ↦ signedField (μHat n ω) c (-δ)) c) (α : Finset ι) :
    disjBoundarySegment μ c δ α = boundarySegment (signedField μ c (-δ)) c α := by
  have hnegδ := neg_sign_dichotomy hδ
  rw [disjBoundarySegment_def, boundarySegment_def,
    frontier_signedDisjExcursionSet_eq_conjLevelSet hδ hσ hcont hreg]
  have hlvl (i : ι) : excursionLevelSet (signedField μ c (-δ)) c i = excursionLevelSet μ c i :=
    excursionLevelSet_signedField μ c (-δ) (hnegδ i)
  simp only [hlvl]

/-- Under Assumptions 2.2.1–2.2.3 on the $(-\delta)$-reflected system, the disjunction boundary
maximum statistic $H_\delta^{\mathrm{disj}}(f)$ equals $H_{-\delta}(f)$. -/
theorem disjBoundaryMaxStat_eq_signedBoundaryMaxStat_neg [Nonempty ι]
    {Ω : ℕ → Type*} {μ σ : ι → S → ℝ} {μHat : (n : ℕ) → Ω n → ι → S → ℝ} {c : ℝ} {δ : ι → ℤ}
    (hδ : ∀ i, δ i = 1 ∨ δ i = -1) (hσ : ∀ i s, 0 < σ i s)
    (hcont : ExcursionContinuity S μ σ μHat c)
    (hreg : ExcursionBoundaryRegularity S (signedField μ c (-δ)) σ
      (fun n ω ↦ signedField (μHat n ω) c (-δ)) c) (f : C(S, ι → ℝ)) :
    disjBoundaryMaxStat μ c δ f = signedBoundaryMaxStat μ c (-δ) f := by
  rw [disjBoundaryMaxStat_def, signedBoundaryMaxStat_def, boundaryMaxStat_def]
  congr 1
  ext α
  rw [segmentSup_def, disjBoundarySegment_eq_boundarySegment_signedField_neg hδ hσ hcont hreg]

variable [CompactSpace S] [Nonempty ι]

private lemma eventually_ball_subset_disjConfInclusionSet_of_lt {Ω' : Type*} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] [MeasurableSpace Ω']
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {μ σ : ι → S → ℝ} {τ : ℕ → ℝ} {μHat : (n : ℕ) → Ω n → ι → S → ℝ}
    {𝒢 : (n : ℕ) → Ω n → C(S, ι → ℝ)} {G : Ω' → C(S, ι → ℝ)} {c a : ℝ} {δ : ι → ℤ}
    (hclt : ExcursionCLT S P P' μ σ τ μHat 𝒢 G)
    (hcont : ExcursionContinuity S μ σ μHat c)
    (hδ : ∀ i, δ i = 1 ∨ δ i = -1)
    (hreg : ExcursionBoundaryRegularity S (signedField μ c (-δ)) σ
      (fun n ω ↦ signedField (μHat n ω) c (-δ)) c)
    {f₀ : C(S, ι → ℝ)} (hf₀ : signedBoundaryMaxStat μ c (-δ) f₀ < a) :
    ∃ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀,
      Metric.ball f₀ ε ⊆ disjConfInclusionSet μ σ c (τ n) a δ := by
  obtain ⟨ε, hε, N₀, hN₀⟩ := eventually_ball_subset_signedConfInclusionSet_of_lt
    hclt hcont (neg_sign_dichotomy hδ) hreg hf₀
  have hG_eq := signedDisjExcursionSet_eq_signedSet_signedConjExcursionSet_of_regularity
    hδ hclt.sigma_pos hcont hreg
  refine ⟨ε, hε, N₀, fun n hn f hf ↦ ?_⟩
  have hinc := mem_signedConfInclusionSet_iff.1 (hN₀ n hn hf)
  rw [mem_disjConfInclusionSet_iff, hG_eq]
  exact ⟨signedSet_neg_one_anti hinc.2, signedSet_neg_one_anti hinc.1⟩

private lemma eventually_disjoint_ball_disjConfInclusionSet_of_gt {Ω' : Type*} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] [MeasurableSpace Ω']
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {μ σ : ι → S → ℝ} {τ : ℕ → ℝ} {μHat : (n : ℕ) → Ω n → ι → S → ℝ}
    {𝒢 : (n : ℕ) → Ω n → C(S, ι → ℝ)} {G : Ω' → C(S, ι → ℝ)} {c a : ℝ} {δ : ι → ℤ}
    (hclt : ExcursionCLT S P P' μ σ τ μHat 𝒢 G)
    (hcont : ExcursionContinuity S μ σ μHat c)
    (hδ : ∀ i, δ i = 1 ∨ δ i = -1)
    (hreg : ExcursionBoundaryRegularity S (signedField μ c (-δ)) σ
      (fun n ω ↦ signedField (μHat n ω) c (-δ)) c)
    (ha : 0 ≤ a) {f₀ : C(S, ι → ℝ)} (hf₀ : a < signedBoundaryMaxStat μ c (-δ) f₀) :
    ∃ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀,
      Disjoint (Metric.ball f₀ ε) (disjConfInclusionSet μ σ c (τ n) a δ) := by
  have hnegδ := neg_sign_dichotomy hδ
  set H := signedBoundaryMaxStat μ c (-δ) f₀
  set a₁ := (2 * a + H) / 3
  set a₂ := (a + 2 * H) / 3
  have ha_a₁ : a < a₁ := by dsimp [a₁]; linarith
  have ha₁_a₂ : a₁ < a₂ := by dsimp [a₁, a₂]; linarith
  have ha₂_H : a₂ < boundaryMaxStat (signedField μ c (-δ)) c (signedCtsField (-δ) f₀) := by
    rw [← signedBoundaryMaxStat_def]
    dsimp [a₂, H]
    linarith
  obtain ⟨ε, hε, N₀, hN₀⟩ := eventually_disjoint_ball_confInclusionSet_of_gt
    (hclt.signed c (-δ)) (hcont.signed (-δ)) hreg (by linarith) ha₂_H
  obtain ⟨ε', hε', hmap⟩ := Metric.continuous_iff.1
    (continuous_signedCtsField (S := S) (-δ)) f₀ ε hε
  have hF_eq := signedConjExcursionSet_eq_conjExcursionSet_signedField_of_regularity
    hnegδ hclt.sigma_pos hcont hreg
  have hG_eq := signedDisjExcursionSet_eq_signedSet_signedConjExcursionSet_of_regularity
    hδ hclt.sigma_pos hcont hreg
  have hF_reg := closure_interior_conjExcursionSet hclt.sigma_pos (hcont.signed (-δ)) hreg
  refine ⟨ε', hε', N₀, fun n hn ↦ Set.disjoint_left.2 fun f hf hinc ↦ ?_⟩
  rw [mem_disjConfInclusionSet_iff] at hinc
  set F := conjExcursionSet (signedField μ c (-δ)) c
  set U_plus := signedFieldLowerConfRegion μ σ c (τ n) a (-δ) f
  set U_minus := signedFieldUpperConfRegion μ σ c (τ n) a (-δ) f
  have hG_cl : signedDisjExcursionSet μ c δ = closure Fᶜ := by
    rw [hG_eq, hF_eq, signedSet_neg_one]
  have h1 : closure U_minusᶜ ⊆ closure Fᶜ := by
    simpa only [disjFieldLowerConfRegion, signedSet_neg_one, hG_cl] using hinc.1
  have h2 : closure Fᶜ ⊆ closure U_plusᶜ := by
    simpa only [disjFieldUpperConfRegion, signedSet_neg_one, hG_cl] using hinc.2
  refine Set.disjoint_left.1 (hN₀ n hn) (hmap f hf) (mem_confInclusionSet_iff.2 ⟨?_, ?_⟩)
  · -- Prove fieldConfRegion ... a₂ (signedCtsField (-δ) f) ⊆ F
    set W : Set S :=
      ⋂ i : ι, {z : S | a₁ < (τ n)⁻¹ * stdField (signedField μ c (-δ)) σ c i z +
        signedCtsField (-δ) f z i}
    have hW_open : IsOpen W := isOpen_iInter_of_finite fun i ↦
      isOpen_lt continuous_const
        ((continuous_const.mul ((hcont.signed (-δ)).continuous_stdTarget i)).add
          ((continuous_apply i).comp (signedCtsField (-δ) f).continuous))
    have hW_sub_U : W ⊆ U_plus := by
      intro z hz
      have hmem : z ∈ fieldConfRegion (signedField μ c (-δ)) σ c (τ n) a₁
          (signedCtsField (-δ) f) := mem_fieldConfRegion_iff.2 fun i ↦ (mem_iInter.1 hz i).le
      exact fieldConfRegion_subset_signedFieldLowerConfRegion hnegδ ha_a₁ f hmem
    have hW_disj : Disjoint W (closure U_plusᶜ) :=
      (Set.disjoint_compl_right_iff_subset.2 hW_sub_U).closure_right hW_open
    intro s hs
    have hsW : s ∈ W := mem_iInter.2 fun i ↦ ha₁_a₂.trans_le (mem_fieldConfRegion_iff.1 hs i)
    by_contra hsF
    exact Set.disjoint_left.1 hW_disj hsW (h2 (subset_closure hsF))
  · -- Prove F ⊆ fieldConfRegion ... (-a₂) (signedCtsField (-δ) f)
    have hint_sub : interior F ⊆ U_minus := by
      have hcompl : (closure Fᶜ)ᶜ ⊆ (closure U_minusᶜ)ᶜ := compl_subset_compl.2 h1
      rw [closure_compl, closure_compl, compl_compl, compl_compl] at hcompl
      exact hcompl.trans interior_subset
    have hU_sub : U_minus ⊆ fieldConfRegion (signedField μ c (-δ)) σ c (τ n) (-a₂)
        (signedCtsField (-δ) f) :=
      signedFieldUpperConfRegion_subset_fieldConfRegion hnegδ hcont.continuous_stdTarget
        (ha_a₁.trans ha₁_a₂).le f
    have hE_closed : IsClosed (fieldConfRegion (signedField μ c (-δ)) σ c (τ n) (-a₂)
        (signedCtsField (-δ) f)) := by
      have heq : fieldConfRegion (signedField μ c (-δ)) σ c (τ n) (-a₂) (signedCtsField (-δ) f) =
          ⋂ i : ι, {z : S | -a₂ ≤ (τ n)⁻¹ * stdField (signedField μ c (-δ)) σ c i z +
            signedCtsField (-δ) f z i} := by
        ext z; simp [mem_fieldConfRegion_iff]
      rw [heq]
      exact isClosed_iInter fun i ↦ isClosed_le continuous_const
        ((continuous_const.mul ((hcont.signed (-δ)).continuous_stdTarget i)).add
          ((continuous_apply i).comp (signedCtsField (-δ) f).continuous))
    change F ⊆ _
    rw [← hF_reg]
    exact hE_closed.closure_subset_iff.2 (hint_sub.trans hU_sub)

/-- **Unconditional Portmanteau sandwich bounds for Corollary 2.2.**
Directly under Assumptions 2.2.1–2.2.3 on the $(-\delta)$-reflected system, for every $a \geq 0$:
$$\mathbb{P}[H_\delta^{\mathrm{disj}} < a] \leq
  \liminf_{n \to \infty} \mathbb{P}[\hat{\mathcal{G}}_c^+(a, \delta) \subseteq
    \mathcal{G}_c(\delta) \subseteq \hat{\mathcal{G}}_c^-(a, \delta)]$$
and
$$\limsup_{n \to \infty} \mathbb{P}[\hat{\mathcal{G}}_c^+(a, \delta) \subseteq
    \mathcal{G}_c(\delta) \subseteq \hat{\mathcal{G}}_c^-(a, \delta)]
  \leq \mathbb{P}[H_\delta^{\mathrm{disj}} \leq a].$$ -/
theorem prob_disj_lt_le_liminf_and_limsup_le_prob_le {Ω' : Type*} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] [MeasurableSpace Ω']
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {μ σ : ι → S → ℝ} {τ : ℕ → ℝ} {μHat : (n : ℕ) → Ω n → ι → S → ℝ}
    {𝒢 : (n : ℕ) → Ω n → C(S, ι → ℝ)} {G : Ω' → C(S, ι → ℝ)} {c a : ℝ} {δ : ι → ℤ}
    (hclt : ExcursionCLT S P P' μ σ τ μHat 𝒢 G)
    (hcont : ExcursionContinuity S μ σ μHat c)
    (hδ : ∀ i, δ i = 1 ∨ δ i = -1)
    (hreg : ExcursionBoundaryRegularity S (signedField μ c (-δ)) σ
      (fun n ω ↦ signedField (μHat n ω) c (-δ)) c) (ha : 0 ≤ a) :
    P' {ω' | disjBoundaryMaxStat μ c δ (G ω') < a} ≤
      atTop.liminf (fun n ↦ P n {ω |
        disjLowerConfRegion (μHat n ω) σ c (τ n) a δ ⊆ signedDisjExcursionSet μ c δ ∧
          signedDisjExcursionSet μ c δ ⊆ disjUpperConfRegion (μHat n ω) σ c (τ n) a δ}) ∧
    atTop.limsup (fun n ↦ P n {ω |
        disjLowerConfRegion (μHat n ω) σ c (τ n) a δ ⊆ signedDisjExcursionSet μ c δ ∧
          signedDisjExcursionSet μ c δ ⊆ disjUpperConfRegion (μHat n ω) σ c (τ n) a δ}) ≤
      P' {ω' | disjBoundaryMaxStat μ c δ (G ω') ≤ a} := by
  let _ : MeasurableSpace C(S, ι → ℝ) := borel C(S, ι → ℝ)
  have _ : BorelSpace C(S, ι → ℝ) := ⟨rfl⟩
  have hstat (f : C(S, ι → ℝ)) :
      disjBoundaryMaxStat μ c δ f = signedBoundaryMaxStat μ c (-δ) f :=
    disjBoundaryMaxStat_eq_signedBoundaryMaxStat_neg hδ hclt.sigma_pos hcont hreg f
  simp_rw [hstat]
  set A_minus : Set C(S, ι → ℝ) := {f | signedBoundaryMaxStat μ c (-δ) f < a}
  set A_plus : Set C(S, ι → ℝ) := {f | signedBoundaryMaxStat μ c (-δ) f ≤ a}
  have hA_minus_open : IsOpen A_minus :=
    isOpen_lt (continuous_signedBoundaryMaxStat μ c (-δ)) continuous_const
  have hA_plus_closed : IsClosed A_plus :=
    isClosed_le (continuous_signedBoundaryMaxStat μ c (-δ)) continuous_const
  have hsand := portmanteau_sandwich_of_eventually_ball hclt.tendstoInDistribution
    (E := fun n ↦ disjConfInclusionSet μ σ c (τ n) a δ)
    (A_minus := A_minus) (A_plus := A_plus)
    (fun f hf ↦ eventually_ball_subset_disjConfInclusionSet_of_lt hclt hcont hδ hreg hf)
    (fun f hf ↦ eventually_disjoint_ball_disjConfInclusionSet_of_gt hclt hcont hδ hreg ha
      (not_le.1 hf))
  have h_prob_eq :
      (fun n ↦ P n (𝒢 n ⁻¹' disjConfInclusionSet μ σ c (τ n) a δ)) =ᶠ[atTop]
        (fun n ↦ P n {ω |
          disjLowerConfRegion (μHat n ω) σ c (τ n) a δ ⊆ signedDisjExcursionSet μ c δ ∧
            signedDisjExcursionSet μ c δ ⊆ disjUpperConfRegion (μHat n ω) σ c (τ n) a δ}) := by
    filter_upwards [hclt.stdError_eq] with n hn
    congr 1
    ext ω
    have hconf := signedConfRegion_eq_signedFieldConfRegion (μHat n ω) μ σ c (τ n) a (-δ)
      (𝒢 n ω) (hn ω)
    simp only [mem_preimage, mem_disjConfInclusionSet_iff, disjLowerConfRegion, disjUpperConfRegion,
      disjFieldLowerConfRegion, disjFieldUpperConfRegion, Set.mem_ofPred_eq, hconf.1, hconf.2]
  have h_minus_eq : (P'.map G) A_minus =
      P' {ω' | signedBoundaryMaxStat μ c (-δ) (G ω') < a} :=
    Measure.map_apply_of_aemeasurable hclt.tendstoInDistribution.aemeasurable_limit
      hA_minus_open.measurableSet
  have h_plus_eq : (P'.map G) A_plus =
      P' {ω' | signedBoundaryMaxStat μ c (-δ) (G ω') ≤ a} :=
    Measure.map_apply_of_aemeasurable hclt.tendstoInDistribution.aemeasurable_limit
      hA_plus_closed.measurableSet
  rw [h_minus_eq, h_plus_eq, Filter.liminf_congr h_prob_eq, Filter.limsup_congr h_prob_eq] at hsand
  exact hsand

/-- **Corollary 2.2 (`JASA-template.tex:271-277`, repaired inner exponent $-\delta_i$ and threshold
signs).**
Under Assumptions 2.2.1–2.2.3 on the $(-\delta)$-reflected system, for any threshold $a \geq 0$
with $\mathbb{P}[H_\delta^{\mathrm{disj}} = a] = 0$,
$$\lim_{n \to \infty}
  \mathbb{P}\left[\hat{\mathcal{G}}_c^+(a, \delta) \subseteq \mathcal{G}_c(\delta) \subseteq
    \hat{\mathcal{G}}_c^-(a, \delta)\right] = \mathbb{P}[H_\delta^{\mathrm{disj}} \leq a].$$ -/
theorem tendsto_prob_disjConfRegion_inclusion {Ω' : Type*} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] [MeasurableSpace Ω']
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {μ σ : ι → S → ℝ} {τ : ℕ → ℝ} {μHat : (n : ℕ) → Ω n → ι → S → ℝ}
    {𝒢 : (n : ℕ) → Ω n → C(S, ι → ℝ)} {G : Ω' → C(S, ι → ℝ)} {c a : ℝ} {δ : ι → ℤ}
    (hclt : ExcursionCLT S P P' μ σ τ μHat 𝒢 G)
    (hcont : ExcursionContinuity S μ σ μHat c)
    (hδ : ∀ i, δ i = 1 ∨ δ i = -1)
    (hreg : ExcursionBoundaryRegularity S (signedField μ c (-δ)) σ
      (fun n ω ↦ signedField (μHat n ω) c (-δ)) c) (ha : 0 ≤ a)
    (hcont_a : P' {ω' | disjBoundaryMaxStat μ c δ (G ω') = a} = 0) :
    Tendsto (fun n ↦ P n {ω |
        disjLowerConfRegion (μHat n ω) σ c (τ n) a δ ⊆ signedDisjExcursionSet μ c δ ∧
          signedDisjExcursionSet μ c δ ⊆ disjUpperConfRegion (μHat n ω) σ c (τ n) a δ})
      atTop (𝓝 (P' {ω' | disjBoundaryMaxStat μ c δ (G ω') ≤ a})) := by
  obtain ⟨h_lower, h_upper⟩ :=
    prob_disj_lt_le_liminf_and_limsup_le_prob_le hclt hcont hδ hreg ha
  have heq : P' {ω' | disjBoundaryMaxStat μ c δ (G ω') ≤ a} =
      P' {ω' | disjBoundaryMaxStat μ c δ (G ω') < a} := by
    have hunion : {ω' | disjBoundaryMaxStat μ c δ (G ω') ≤ a} =
        {ω' | disjBoundaryMaxStat μ c δ (G ω') < a} ∪
          {ω' | disjBoundaryMaxStat μ c δ (G ω') = a} := by
      ext ω'
      simp [le_iff_lt_or_eq]
    rw [hunion]
    exact le_antisymm ((measure_union_le _ _).trans (by simp [hcont_a]))
      (measure_mono subset_union_left)
  exact tendsto_of_le_liminf_of_limsup_le (heq ▸ h_lower) h_upper

end Corollary2Proof

/-! ### Literal printed confidence regions from lines 250 and 273 (for counterexamples) -/

section LiteralPrintedDefinitions

variable {ι S : Type*} [TopologicalSpace S]

/-- The literal printed lower signed confidence region
$\hat{\mathcal{F}}_c^{+, \mathrm{lit}} = \bigcap_{i \in \mathcal{M}}
  \{s \in S : \tau_n^{-1} \hat{g}_n^i(s) \geq +a\}^{\delta_i}$
from line 250 of `JASA-template.tex` (missing the factor $\delta_i$ on $+a$). -/
def literalCorr1Lower (μHat σ : ι → S → ℝ) (c τ a : ℝ) (δ : ι → ℤ) : Set S :=
  ⋂ i : ι, signedSet {s : S | a ≤ τ⁻¹ * stdField μHat σ c i s} (δ i)

/-- Definitional unfolding of `literalCorr1Lower`. -/
theorem literalCorr1Lower_def (μHat σ : ι → S → ℝ) (c τ a : ℝ) (δ : ι → ℤ) :
    literalCorr1Lower μHat σ c τ a δ =
      ⋂ i : ι, signedSet {s : S | a ≤ τ⁻¹ * stdField μHat σ c i s} (δ i) := by rfl

/-- The literal printed upper signed confidence region
$\hat{\mathcal{F}}_c^{-, \mathrm{lit}} = \bigcap_{i \in \mathcal{M}}
  \{s \in S : \tau_n^{-1} \hat{g}_n^i(s) \geq -a\}^{\delta_i}$
from line 250 of `JASA-template.tex` (missing the factor $\delta_i$ on $-a$). -/
def literalCorr1Upper (μHat σ : ι → S → ℝ) (c τ a : ℝ) (δ : ι → ℤ) : Set S :=
  ⋂ i : ι, signedSet {s : S | -a ≤ τ⁻¹ * stdField μHat σ c i s} (δ i)

/-- Definitional unfolding of `literalCorr1Upper`. -/
theorem literalCorr1Upper_def (μHat σ : ι → S → ℝ) (c τ a : ℝ) (δ : ι → ℤ) :
    literalCorr1Upper μHat σ c τ a δ =
      ⋂ i : ι, signedSet {s : S | -a ≤ τ⁻¹ * stdField μHat σ c i s} (δ i) := by rfl

/-- The literal printed lower disjunction set
$\hat{\mathcal{G}}_c^{+, \mathrm{lit}} = \left(\bigcap_{i \in \mathcal{M}}
  \{s \in S : \tau_n^{-1} \hat{g}_n^i(s) \geq -a\}^{\delta_i}\right)^{-1}$
from line 273 of `JASA-template.tex` (with inner exponent $\delta_i$ instead of $-\delta_i$). -/
def literalCorr2Lower (μHat σ : ι → S → ℝ) (c τ a : ℝ) (δ : ι → ℤ) : Set S :=
  signedSet (⋂ i : ι, signedSet {s : S | -a ≤ τ⁻¹ * stdField μHat σ c i s} (δ i)) (-1)

/-- Definitional unfolding of `literalCorr2Lower`. -/
theorem literalCorr2Lower_def (μHat σ : ι → S → ℝ) (c τ a : ℝ) (δ : ι → ℤ) :
    literalCorr2Lower μHat σ c τ a δ =
      signedSet (⋂ i : ι, signedSet {s : S | -a ≤ τ⁻¹ * stdField μHat σ c i s} (δ i)) (-1) := by rfl

/-- The literal printed upper disjunction set
$\hat{\mathcal{G}}_c^{-, \mathrm{lit}} = \left(\bigcap_{i \in \mathcal{M}}
  \{s \in S : \tau_n^{-1} \hat{g}_n^i(s) \geq +a\}^{\delta_i}\right)^{-1}$
from line 273 of `JASA-template.tex` (with inner exponent $\delta_i$ instead of $-\delta_i$). -/
def literalCorr2Upper (μHat σ : ι → S → ℝ) (c τ a : ℝ) (δ : ι → ℤ) : Set S :=
  signedSet (⋂ i : ι, signedSet {s : S | a ≤ τ⁻¹ * stdField μHat σ c i s} (δ i)) (-1)

/-- Definitional unfolding of `literalCorr2Upper`. -/
theorem literalCorr2Upper_def (μHat σ : ι → S → ℝ) (c τ a : ℝ) (δ : ι → ℤ) :
    literalCorr2Upper μHat σ c τ a δ =
      signedSet (⋂ i : ι, signedSet {s : S | a ≤ τ⁻¹ * stdField μHat σ c i s} (δ i)) (-1) := by rfl

end LiteralPrintedDefinitions

/-! ### Section 6 naive intersection coverage bounds $[1 - M\alpha, 1]$ -/

section NaiveIntersectionCoverage

variable {ι S Ω : Type*}

/-- If the single-condition confidence regions $(\hat{\mathcal{A}}_c^{+, i},
\hat{\mathcal{A}}_c^{-, i})$ enclose $\mathcal{A}_c^i$ for every study condition
$i \in \mathcal{M}$, then their intersections enclose the conjunction excursion set
$\mathcal{F}_c = \bigcap_{i \in \mathcal{M}} \mathcal{A}_c^i$. -/
theorem naiveIntersection_inclusion_of_forall (A A_plus A_minus : ι → Set S)
    (h : ∀ i : ι, A_plus i ⊆ A i ∧ A i ⊆ A_minus i) :
    (⋂ i : ι, A_plus i) ⊆ (⋂ i : ι, A i) ∧ (⋂ i : ι, A i) ⊆ (⋂ i : ι, A_minus i) :=
  ⟨iInter_mono fun i ↦ (h i).1, iInter_mono fun i ↦ (h i).2⟩

/-- **Section 6 Naive Intersection Coverage Range (`[1 - M\alpha, 1]`, line 401).**
If for each study condition $i \in \mathcal{M}$ ($|\mathcal{M}| = M$), the single-condition
confidence regions $(\hat{\mathcal{A}}_c^{+, i}, \hat{\mathcal{A}}_c^{-, i})$ have coverage at
least $1 - \alpha$, then the naive intersection confidence regions
$\left(\bigcap_{i \in \mathcal{M}} \hat{\mathcal{A}}_c^{+, i},
\bigcap_{i \in \mathcal{M}} \hat{\mathcal{A}}_c^{-, i}\right)$ enclose
$\mathcal{F}_c = \bigcap_{i \in \mathcal{M}} \mathcal{A}_c^i$ with probability in the interval
$[1 - M\alpha, 1]$. -/
theorem naiveIntersection_coverage_mem_Icc [Fintype ι] [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (A : ι → Set S) (A_plus A_minus : ι → Ω → Set S) (α : ℝ)
    (hmeas : ∀ i : ι, MeasurableSet {ω | A_plus i ω ⊆ A i ∧ A i ⊆ A_minus i ω})
    (hcov : ∀ i : ι, 1 - α ≤ P.real {ω | A_plus i ω ⊆ A i ∧ A i ⊆ A_minus i ω}) :
    1 - (Fintype.card ι : ℝ) * α ≤
      P.real {ω | (⋂ i : ι, A_plus i ω) ⊆ (⋂ i : ι, A i) ∧
        (⋂ i : ι, A i) ⊆ (⋂ i : ι, A_minus i ω)} ∧
    P.real {ω | (⋂ i : ι, A_plus i ω) ⊆ (⋂ i : ι, A i) ∧
        (⋂ i : ι, A i) ⊆ (⋂ i : ι, A_minus i ω)} ≤ 1 := by
  refine ⟨?_, measureReal_le_one⟩
  set E : ι → Set Ω := fun i ↦ {ω | A_plus i ω ⊆ A i ∧ A i ⊆ A_minus i ω}
  set E_naive : Set Ω :=
    {ω | (⋂ i : ι, A_plus i ω) ⊆ (⋂ i : ι, A i) ∧
      (⋂ i : ι, A i) ⊆ (⋂ i : ι, A_minus i ω)}
  have hsub : (⋂ i : ι, E i) ⊆ E_naive := fun ω hω ↦
    naiveIntersection_inclusion_of_forall A (fun i ↦ A_plus i ω) (fun i ↦ A_minus i ω)
      (mem_iInter.1 hω)
  have h_fail (i : ι) : P.real ((E i)ᶜ) ≤ α := by
    rw [measureReal_compl (hmeas i), probReal_univ]
    linarith [hcov i]
  have h_union : P.real (⋃ i : ι, (E i)ᶜ) ≤ (Fintype.card ι : ℝ) * α := by
    calc P.real (⋃ i : ι, (E i)ᶜ)
        ≤ ∑ i : ι, P.real ((E i)ᶜ) := measureReal_iUnion_fintype_le (fun i ↦ (E i)ᶜ)
      _ ≤ ∑ _i : ι, α := Finset.sum_le_sum fun i _ ↦ h_fail i
      _ = (Fintype.card ι : ℝ) * α := by simp
  have h_inter : 1 - (Fintype.card ι : ℝ) * α ≤ P.real (⋂ i : ι, E i) := by
    have hcompl : P.real ((⋂ i : ι, E i)ᶜ) = 1 - P.real (⋂ i : ι, E i) := by
      rw [measureReal_compl (MeasurableSet.iInter hmeas), probReal_univ]
    rw [compl_iInter] at hcompl
    linarith
  exact h_inter.trans (measureReal_mono hsub)

end NaiveIntersectionCoverage

end Papers.arxiv_2201_02743
