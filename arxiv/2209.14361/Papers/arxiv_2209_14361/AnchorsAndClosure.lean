module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vašek Chvátal, Ida Kantor, "Metric spaces
   in which many triangles are degenerate", arXiv:2209.14361, https://arxiv.org/abs/2209.14361.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.WeakSaturation
public import PaperLib.Geometry.Metric.MetricBetweenness

/-!
# Metric Anchors, Six-Point Triangle Closure, and Weak $K^3_6$-Saturation

Formalization of Sections 1–2 (through ) of Vašek Chvátal and Ida Kantor,
*Metric spaces in which many triangles are degenerate* (`arXiv:2209.14361`):

1. **Richmond and Richmond's theorem and metric anchors**: converse compatibility observation,
   linear-order and real-isometry forms of Richmond and Richmond's theorem for $|V| \ge 5$,
   set-family anchors (`IsAnchor`) and `3`-uniform hypergraph anchors (`IsMetricAnchor`),
   bijection invariance, set/hypergraph bridge, anchor restatements for $|V| \ge 5$, and
   four-point sharpness on `Fin 4`.
2. **Six-point closure algorithm and saturation-to-anchor**: `19`-of-`20` step characterization,
   termination and confluence of maximal six-point closure sequences, the six-point `19`-of-`20`
   degenerate-triangle theorem, degeneracy propagation across `Set.weakCliqueClosure 3 6` (on
   arbitrary metric spaces) and `weakSatClosure 6`, the $|V| = 4$ counterexample, and the exact
   $|V| \ne 4$ characterization of weak $K^3_6$-saturation-to-anchor.

## Main declarations

* `Papers.arxiv_2209_14361.forall_isDegenerateTriangle_of_exists_linearOrder`,
  `Papers.arxiv_2209_14361.exists_linearOrder_of_all_triangles_degenerate`,
  `Papers.arxiv_2209_14361.exists_linearOrder_of_all_triangles_degenerate_fintype`,
  `Papers.arxiv_2209_14361.exists_isometry_real_of_all_triangles_degenerate`,
  `Papers.arxiv_2209_14361.exists_linearOrder_iff_exists_isometry_real`.
* `Papers.arxiv_2209_14361.IsAnchor`,
  `Papers.arxiv_2209_14361.IsAnchor.exists_isometry_real`,
  `Papers.arxiv_2209_14361.isAnchor_all_triangles_of_five_le`,
  `Papers.arxiv_2209_14361.not_isAnchor_all_triangles_fin4`,
  `Papers.arxiv_2209_14361.exists_metricSpace_fin4_all_triangles_degenerate`,
  `Papers.arxiv_2209_14361.fourCycleMetricSpace_counterexample`.
* `Papers.arxiv_2209_14361.IsMetricAnchor`,
  `Papers.arxiv_2209_14361.IsMetricAnchor.exists_isometry_real`,
  `Papers.arxiv_2209_14361.isMetricAnchor_iff_isAnchor`,
  `Papers.arxiv_2209_14361.isMetricAnchor_complete_of_five_le`,
  `Papers.arxiv_2209_14361.not_isMetricAnchor_complete_fin4`.
* `Papers.arxiv_2209_14361.nineteen_of_twenty_step_iff`,
  `Papers.arxiv_2209_14361.exists_isMaximalWeakSatSeq_six`,
  `Papers.arxiv_2209_14361.isMaximalWeakSatSeq_six_range_eq`,
  `Papers.arxiv_2209_14361.isMaximalWeakSatSeq_six_union_eq`,
  `Papers.arxiv_2209_14361.isMaximalWeakSatSeq_six_range_eq_range`,
  `Papers.arxiv_2209_14361.isMaximalWeakSatSeq_six_length_eq`,
  `Papers.arxiv_2209_14361.all_triangles_degenerate_of_nineteen_of_card_eq_six`,
  `Papers.arxiv_2209_14361.forall_isDegenerateFor_weakCliqueClosure`,
  `Papers.arxiv_2209_14361.forall_isDegenerateTriangle_weakCliqueClosure`,
  `Papers.arxiv_2209_14361.forall_isDegenerateTriangle_weakSatClosure_six`,
  `Papers.arxiv_2209_14361.forall_isDegenerateTriangle_of_isWeakSatSeq_six`.
* `Papers.arxiv_2209_14361.isAnchor_of_weakCliqueClosure_eq_all_triangles`,
  `Papers.arxiv_2209_14361.isAnchor_of_weakCliqueClosure_eq_all_triangles_of_card_ne_four`,
  `Papers.arxiv_2209_14361.set_kal_counterexample_fin4`,
  `Papers.arxiv_2209_14361.not_forall_weakCliqueClosure_eq_imp_isAnchor`,
  `Papers.arxiv_2209_14361.lemma_kal_counterexample_fin4`,
  `Papers.arxiv_2209_14361.not_forall_isWeaklyCliqueSaturated_imp_isMetricAnchor`,
  `Papers.arxiv_2209_14361.isMetricAnchor_of_isWeaklyCliqueSaturated_of_five_le`,
  `Papers.arxiv_2209_14361.isMetricAnchor_of_isWeaklyCliqueSaturated_of_card_ne_four`,
  `Papers.arxiv_2209_14361.forall_isWeaklyCliqueSaturated_imp_isMetricAnchor_iff`.

## Source correspondence

`main.tex` (`arXiv:2209.14361`):
* Abstract (`lines 106–108`) &  (`lines 117–125`):
  `forall_isDegenerateTriangle_of_exists_linearOrder`,
  `exists_linearOrder_of_all_triangles_degenerate`,
  `exists_linearOrder_of_all_triangles_degenerate_fintype`,
  `exists_isometry_real_of_all_triangles_degenerate`,
  `exists_linearOrder_iff_exists_isometry_real`, `IsAnchor`, `IsAnchor.exists_isometry_real`,
  `IsMetricAnchor`, `IsMetricAnchor.exists_isometry_real`, `isAnchor_all_triangles_of_five_le`,
  `isMetricAnchor_complete_of_five_le`, `not_isMetricAnchor_complete_fin4`,
  `not_isAnchor_all_triangles_fin4`, `exists_metricSpace_fin4_all_triangles_degenerate`,
  `fourCycleMetricSpace_counterexample`.
* Closure algorithm (`lines 138–143`) &  (`lines 144–146`, `196–198`):
  `nineteen_of_twenty_step_iff`, `exists_isMaximalWeakSatSeq_six`,
  `isMaximalWeakSatSeq_six_range_eq`, `isMaximalWeakSatSeq_six_union_eq`,
  `isMaximalWeakSatSeq_six_range_eq_range`, `isMaximalWeakSatSeq_six_length_eq`,
  `forall_isDegenerateTriangle_weakCliqueClosure`,
  `forall_isDegenerateTriangle_weakSatClosure_six`,
  `forall_isDegenerateTriangle_of_isWeakSatSeq_six`.
*  (`lines 149–195`):
  `all_triangles_degenerate_of_nineteen_of_card_eq_six`,
  `forall_isDegenerateTriangle_of_card_eq_six_of_nineteen`,
  `forall_isDegenerateTriangle_of_card_eq_six_of_nineteen_le`.
*  (`lines 203–208`):
  `isAnchor_of_weakCliqueClosure_eq_all_triangles`,
  `isAnchor_of_weakCliqueClosure_eq_all_triangles_of_card_ne_four`,
  `set_kal_counterexample_fin4`, `not_forall_weakCliqueClosure_eq_imp_isAnchor`,
  `lemma_kal_counterexample_fin4`, `not_forall_isWeaklyCliqueSaturated_imp_isMetricAnchor`,
  `isMetricAnchor_of_isWeaklyCliqueSaturated_of_five_le`,
  `isMetricAnchor_of_isWeaklyCliqueSaturated_of_card_ne_four`,
  `forall_isWeaklyCliqueSaturated_imp_isMetricAnchor_iff`.

## Formalization notes

*  (`main.tex:203–208`, `arXiv:2209.14361`) states without a cardinality bound that all
  weakly $K^3_6$-saturated $3$-uniform hypergraphs are anchors, proving it by concatenating
   with  ($|V| \ge 5$). At $|V| = 4$,
  `TauCeti.UniformHypergraph.complete 3 (Fin 4)` is vacuously weakly $K^3_6$-saturated yet not an
  anchor (`lemma_kal_counterexample_fin4`, `not_forall_isWeaklyCliqueSaturated_imp_isMetricAnchor`;
  and in set-family form `set_kal_counterexample_fin4`,
  `not_forall_weakCliqueClosure_eq_imp_isAnchor`). The claim holds for all $|V| \ne 4$
  (`isAnchor_of_weakCliqueClosure_eq_all_triangles_of_card_ne_four`,
  `isMetricAnchor_of_isWeaklyCliqueSaturated_of_card_ne_four`).
-/

public section

namespace Papers.arxiv_2209_14361

open Finset
open Metric
open TauCeti
open TauCeti.UniformHypergraph

/-! ### 1. Compatible Linear Orders, Richmond–Richmond's Theorem, and Metric Anchors -/

section MetricSpace

variable {V : Type*} [MetricSpace V]

/-- Under any linear order compatible with `Metric.StrictBetween`, every three-point subset is a
degenerate triangle. -/
theorem isDegenerateTriangle_of_isBetweennessLinearOrder {l : LinearOrder V}
    (hl : IsBetweennessLinearOrder (StrictBetween (V := V)) l) {T : Set V} (hT : T.ncard = 3) :
    IsDegenerateTriangle T :=
  isDegenerateTriangle_iff.mpr (hl.isDegenerateFor hT)

/-- Converse to Richmond and Richmond's theorem: a linear order compatible with
`Metric.StrictBetween` forces every three-point subset of `V` to be a degenerate triangle. -/
theorem forall_isDegenerateTriangle_of_exists_linearOrder
    (hl : ∃ l : LinearOrder V, ∀ r s t : V, l.lt r s → l.lt s t → StrictBetween r s t)
    {T : Set V} (hT : T.ncard = 3) : IsDegenerateTriangle T := by
  rcases hl with ⟨l, hl⟩
  have hcompat : IsBetweennessLinearOrder (StrictBetween (V := V)) l :=
    (isBetweennessLinearOrder_def (StrictBetween (V := V)) l).mpr
      fun r s t hrs hst ↦ hl r s t hrs hst
  exact isDegenerateTriangle_of_isBetweennessLinearOrder hcompat hT

/-- **Richmond and Richmond's Theorem (1997)**: in any metric space `V` with `5 ≤ ENat.card V`, if
all three-point subsets are degenerate triangles, there exists a linear order `l` on `V` such that
`l.lt r s → l.lt s t → Metric.StrictBetween r s t`. -/
theorem exists_linearOrder_of_all_triangles_degenerate (hV : 5 ≤ ENat.card V)
    (hdeg : ∀ T : Set V, T.ncard = 3 → IsDegenerateTriangle T) :
    ∃ l : LinearOrder V, ∀ r s t : V, l.lt r s → l.lt s t → StrictBetween r s t := by
  obtain ⟨l, hl⟩ := exists_linearOrder_strictBetween_of_forall_isDegenerateTriangle hV hdeg
  rw [isBetweennessLinearOrder_def] at hl
  exact ⟨l, fun r s t hrs hst ↦ hl hrs hst⟩

/-- Finite-type specialization of `exists_linearOrder_of_all_triangles_degenerate`. -/
theorem exists_linearOrder_of_all_triangles_degenerate_fintype [Fintype V] (hV : 5 ≤ Fintype.card V)
    (hdeg : ∀ T : Set V, T.ncard = 3 → IsDegenerateTriangle T) :
    ∃ l : LinearOrder V, ∀ r s t : V, l.lt r s → l.lt s t → StrictBetween r s t := by
  obtain ⟨l, hl⟩ := exists_linearOrder_strictBetween_of_fintype hV hdeg
  rw [isBetweennessLinearOrder_def] at hl
  exact ⟨l, fun r s t hrs hst ↦ hl hrs hst⟩

/-- Real-line isometry formulation of Richmond and Richmond's theorem (`5 ≤ ENat.card V`). -/
theorem exists_isometry_real_of_all_triangles_degenerate (hV : 5 ≤ ENat.card V)
    (hdeg : ∀ T : Set V, T.ncard = 3 → IsDegenerateTriangle T) : ∃ f : V → ℝ, Isometry f :=
  exists_isometry_real_of_forall_isDegenerateTriangle hV hdeg

/-- Equivalence between a `Metric.StrictBetween`-compatible linear order on `V` and an isometric
embedding of `V` into `ℝ`. -/
theorem exists_linearOrder_iff_exists_isometry_real :
    (∃ l : LinearOrder V, ∀ r s t : V, l.lt r s → l.lt s t → StrictBetween r s t) ↔
      ∃ f : V → ℝ, Isometry f := by
  rw [← exists_isBetweennessLinearOrder_strictBetween_iff_exists_isometry_real]
  exact ⟨fun ⟨l, hl⟩ ↦ ⟨l, (isBetweennessLinearOrder_def _ l).mpr fun r s t hrs hst ↦
    hl r s t hrs hst⟩, fun ⟨l, hl⟩ ↦ ⟨l, fun r s t hrs hst ↦
      (isBetweennessLinearOrder_def _ l).mp hl hrs hst⟩⟩

end MetricSpace

section SetAnchors

variable {V : Type*}

/-- A family `E : Set (Set V)` is an **anchor in `V`** if `E` consists of finite three-point subsets
of `V` and, in every metric space on `V` where all members of `E` are degenerate triangles, `V`
admits a linear order compatible with `Metric.StrictBetween`. -/
def IsAnchor (E : Set (Set V)) : Prop :=
  (∀ T ∈ E, T.Finite ∧ T.ncard = 3) ∧
    ∀ (_ : MetricSpace V), (∀ T ∈ E, IsDegenerateTriangle T) →
      ∃ l : LinearOrder V, ∀ r s t : V, l.lt r s → l.lt s t → StrictBetween r s t

/-- Unfolding characterization of `IsAnchor`. -/
theorem isAnchor_def (E : Set (Set V)) :
    IsAnchor E ↔ (∀ T ∈ E, T.Finite ∧ T.ncard = 3) ∧
      ∀ (_ : MetricSpace V), (∀ T ∈ E, IsDegenerateTriangle T) →
        ∃ l : LinearOrder V, ∀ r s t : V, l.lt r s → l.lt s t → StrictBetween r s t := Iff.rfl

theorem isAnchor_iff {E : Set (Set V)} :
    IsAnchor E ↔ (∀ T ∈ E, T.Finite ∧ T.ncard = 3) ∧
      ∀ (_ : MetricSpace V), (∀ T ∈ E, IsDegenerateTriangle T) →
        ∃ l : LinearOrder V, ∀ r s t : V, l.lt r s → l.lt s t → StrictBetween r s t := Iff.rfl

/-- Upward monotonicity of `IsAnchor` among families of finite three-point subsets. -/
theorem IsAnchor.mono {E₁ E₂ : Set (Set V)} (h₁ : IsAnchor E₁) (hsub : E₁ ⊆ E₂)
    (hE₂ : ∀ T ∈ E₂, T.Finite ∧ T.ncard = 3) : IsAnchor E₂ :=
  ⟨hE₂, fun m hdeg ↦ h₁.2 m fun T hT ↦ hdeg T (hsub hT)⟩

/-- Isometric embedding into `ℝ` from a set-family anchor whenever all member triangles are
degenerate. -/
theorem IsAnchor.exists_isometry_real {E : Set (Set V)} (hE : IsAnchor E) (m : MetricSpace V)
    (hdeg : ∀ T ∈ E, @IsDegenerateTriangle V m.toDist T) :
    ∃ f : V → ℝ, @Isometry V ℝ m.toPseudoEMetricSpace inferInstance f :=
  (@exists_linearOrder_iff_exists_isometry_real V m).mp (hE.2 m hdeg)

/-- Anchor restatement of Richmond and Richmond's theorem: for `5 ≤ ENat.card V`, the family of all
three-point subsets of `V` is an anchor in `V`. -/
theorem isAnchor_all_triangles_of_five_le (hV : 5 ≤ ENat.card V) :
    IsAnchor {T : Set V | T.Finite ∧ T.ncard = 3} :=
  ⟨fun _ hT ↦ hT, fun m hdeg ↦ @exists_linearOrder_of_all_triangles_degenerate V m hV fun T hT3 ↦
    hdeg T ⟨Set.finite_of_ncard_ne_zero (by omega), hT3⟩⟩

/-- Sharpness at `|V| = 4`: the family of all three-point subsets of `Fin 4` is **not** an
anchor. -/
theorem not_isAnchor_all_triangles_fin4 :
    ¬ IsAnchor {T : Set (Fin 4) | T.Finite ∧ T.ncard = 3} := by
  rintro ⟨-, hanc⟩
  obtain ⟨l, hl⟩ := hanc fourCycleMetricSpace fun T hT ↦
    forall_isDegenerateTriangle_fourCycleMetricSpace T hT.2
  exact not_exists_isBetweennessLinearOrder_fourCycleMetricSpace
    ⟨l, (isBetweennessLinearOrder_def _ l).mpr fun r s t hrs hst ↦ hl r s t hrs hst⟩

/-- Explicit four-point counterexample metric space (`Fin 4` with `fourCycleMetricSpace`): every
three-point subset is a degenerate triangle, yet `Fin 4` admits neither a
`Metric.StrictBetween`-compatible linear order nor an isometric embedding into `ℝ`. -/
theorem exists_metricSpace_fin4_all_triangles_degenerate :
    ∃ m : MetricSpace (Fin 4),
      (∀ T : Set (Fin 4), T.ncard = 3 → @IsDegenerateTriangle (Fin 4) m.toDist T) ∧
      (¬ ∃ l : LinearOrder (Fin 4),
        ∀ r s t : Fin 4, l.lt r s → l.lt s t → @StrictBetween (Fin 4) m.toDist r s t) ∧
      (¬ ∃ f : Fin 4 → ℝ, @Isometry (Fin 4) ℝ m.toPseudoEMetricSpace inferInstance f) :=
  ⟨fourCycleMetricSpace, forall_isDegenerateTriangle_fourCycleMetricSpace,
    fun ⟨l, hl⟩ ↦ not_exists_isBetweennessLinearOrder_fourCycleMetricSpace
      ⟨l, (isBetweennessLinearOrder_def _ l).mpr fun r s t hrs hst ↦ hl r s t hrs hst⟩,
    not_exists_isometry_real_fourCycleMetricSpace⟩

/-- Explicit distance-table and non-embeddability properties of `fourCycleMetricSpace` on `Fin 4`:
unit-square `C₄` metric where all triangles are degenerate yet no compatible linear order or
isometric embedding into `ℝ` exists. -/
theorem fourCycleMetricSpace_counterexample :
    (@dist (Fin 4) fourCycleMetricSpace.toDist 0 1 = 1 ∧
      @dist (Fin 4) fourCycleMetricSpace.toDist 1 2 = 1 ∧
      @dist (Fin 4) fourCycleMetricSpace.toDist 2 3 = 1 ∧
      @dist (Fin 4) fourCycleMetricSpace.toDist 3 0 = 1 ∧
      @dist (Fin 4) fourCycleMetricSpace.toDist 0 2 = 2 ∧
      @dist (Fin 4) fourCycleMetricSpace.toDist 1 3 = 2) ∧
    (∀ T : Set (Fin 4), T.ncard = 3 →
      @IsDegenerateTriangle (Fin 4) fourCycleMetricSpace.toDist T) ∧
    (¬ ∃ l : LinearOrder (Fin 4), ∀ r s t : Fin 4,
      l.lt r s → l.lt s t → @StrictBetween (Fin 4) fourCycleMetricSpace.toDist r s t) ∧
    (¬ ∃ f : Fin 4 → ℝ,
      @Isometry (Fin 4) ℝ fourCycleMetricSpace.toPseudoEMetricSpace inferInstance f) :=
  ⟨⟨fourCycleMetricSpace_dist_0_1, fourCycleMetricSpace_dist_1_2, fourCycleMetricSpace_dist_2_3,
    fourCycleMetricSpace_dist_3_0, fourCycleMetricSpace_dist_0_2, fourCycleMetricSpace_dist_1_3⟩,
    forall_isDegenerateTriangle_fourCycleMetricSpace,
    fun ⟨l, hl⟩ ↦ not_exists_isBetweennessLinearOrder_fourCycleMetricSpace
      ⟨l, (isBetweennessLinearOrder_def _ l).mpr fun r s t hrs hst ↦ hl r s t hrs hst⟩,
    not_exists_isometry_real_fourCycleMetricSpace⟩

end SetAnchors

@[instance_reducible]
private def pullbackLinearOrderEquiv {V W : Type*} (e : W ≃ V) (l : LinearOrder V) :
    LinearOrder W where
  le x y := l.le (e x) (e y)
  lt x y := l.lt (e x) (e y)
  le_refl x := l.le_refl (e x)
  le_trans x y z := l.le_trans (e x) (e y) (e z)
  le_antisymm x y hxy hyx := e.injective (l.le_antisymm (e x) (e y) hxy hyx)
  lt_iff_le_not_ge x y := l.lt_iff_le_not_ge (e x) (e y)
  le_total x y := l.le_total (e x) (e y)
  toDecidableLE x y := l.toDecidableLE (e x) (e y)
  toDecidableLT x y := l.toDecidableLT (e x) (e y)
  toDecidableEq x y := decidable_of_iff (e x = e y) e.injective.eq_iff
  min a b := @ite _ (l.le (e a) (e b)) (l.toDecidableLE (e a) (e b)) a b
  max a b := @ite _ (l.le (e a) (e b)) (l.toDecidableLE (e a) (e b)) b a
  min_def _ _ := rfl
  max_def _ _ := rfl
  compare a b := @compareOfLessAndEq W a b ⟨fun x y ↦ l.lt (e x) (e y)⟩
    (l.toDecidableLT (e a) (e b)) (fun x y ↦ decidable_of_iff (e x = e y) e.injective.eq_iff)
  compare_eq_compareOfLessAndEq _ _ := rfl

section HypergraphAnchors

variable {V W : Type*}

/-- A `3`-uniform hypergraph `H` on `V` is a **metric anchor** if, in every metric space on `V`
where every `T ∈ H.edges` is a degenerate triangle, `V` admits a `Metric.StrictBetween`-compatible
linear order. -/
def IsMetricAnchor (H : UniformHypergraph 3 V) : Prop :=
  ∀ (_ : MetricSpace V), (∀ T ∈ H.edges, IsDegenerateTriangle (T : Set V)) →
    ∃ l : LinearOrder V, ∀ r s t : V, l.lt r s → l.lt s t → StrictBetween r s t

/-- Unfolding characterization of `IsMetricAnchor`. -/
theorem isMetricAnchor_def (H : UniformHypergraph 3 V) :
    IsMetricAnchor H ↔ ∀ (_ : MetricSpace V),
      (∀ T ∈ H.edges, IsDegenerateTriangle (T : Set V)) →
        ∃ l : LinearOrder V, ∀ r s t : V, l.lt r s → l.lt s t → StrictBetween r s t :=
  Iff.rfl

theorem isMetricAnchor_iff {H : UniformHypergraph 3 V} :
    IsMetricAnchor H ↔ ∀ (_ : MetricSpace V),
      (∀ T ∈ H.edges, IsDegenerateTriangle (T : Set V)) →
        ∃ l : LinearOrder V, ∀ r s t : V, l.lt r s → l.lt s t → StrictBetween r s t :=
  Iff.rfl

/-- Upward monotonicity of `IsMetricAnchor` with respect to edge inclusion. -/
theorem IsMetricAnchor.mono {H₁ H₂ : UniformHypergraph 3 V} (h₁ : IsMetricAnchor H₁)
    (hsub : H₁.edges ⊆ H₂.edges) : IsMetricAnchor H₂ :=
  fun m hdeg ↦ h₁ m fun T hT ↦ hdeg T (hsub hT)

/-- Isometric embedding into `ℝ` from a `3`-uniform hypergraph metric anchor whenever all
hyperedges are degenerate triangles. -/
theorem IsMetricAnchor.exists_isometry_real {H : UniformHypergraph 3 V} (hH : IsMetricAnchor H)
    (m : MetricSpace V) (hdeg : ∀ T ∈ H.edges, @IsDegenerateTriangle V m.toDist (T : Set V)) :
    ∃ f : V → ℝ, @Isometry V ℝ m.toPseudoEMetricSpace inferInstance f :=
  (@exists_linearOrder_iff_exists_isometry_real V m).mp (hH m hdeg)

/-- Pushforward of `IsMetricAnchor` along a vertex equivalence `e : V ≃ W`. -/
theorem IsMetricAnchor.map_equiv (e : V ≃ W) {H : UniformHypergraph 3 V} (hH : IsMetricAnchor H) :
    IsMetricAnchor (H.map e.toEmbedding) := by
  rw [isMetricAnchor_iff] at hH ⊢
  intro mW hdegW
  let mV : MetricSpace V := MetricSpace.induced e e.injective mW
  have hsb_iff : ∀ r s t : V, @StrictBetween V mV.toDist r s t ↔
      @StrictBetween W mW.toDist (e r) (e s) (e t) := by
    intro r s t
    rw [@strictBetween_iff V mV.toDist, @strictBetween_iff W mW.toDist,
      e.injective.ne_iff, e.injective.ne_iff, e.injective.ne_iff]; rfl
  obtain ⟨lV, hlV⟩ := hH mV fun s hs ↦ by
    have hdeg_sW := hdegW (s.map e.toEmbedding) (map_mem_edges_map_iff.2 hs)
    rw [@isDegenerateTriangle_iff W mW.toDist, isDegenerateFor_def] at hdeg_sW
    rcases hdeg_sW with ⟨a, b, c, habc_eq, habc⟩
    rw [@isDegenerateTriangle_iff V mV.toDist, isDegenerateFor_def]
    refine ⟨e.symm a, e.symm b, e.symm c, ?_, ?_⟩
    · ext x
      have hx : e x ∈ ((s.map e.toEmbedding : Finset W) : Set W) ↔ x ∈ (s : Set V) := by
        rw [Finset.mem_coe, Finset.mem_coe]
        exact Finset.mem_map' e.toEmbedding
      rw [← hx, habc_eq]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨fun h ↦ h.imp (fun h1 ↦ by simpa using congrArg e.symm h1)
        (fun h2 ↦ h2.imp (fun h1 ↦ by simpa using congrArg e.symm h1)
          (fun h1 ↦ by simpa using congrArg e.symm h1)),
        fun h ↦ h.imp (fun h1 ↦ by simpa using congrArg e h1)
          (fun h2 ↦ h2.imp (fun h1 ↦ by simpa using congrArg e h1)
            (fun h1 ↦ by simpa using congrArg e h1))⟩
    · rw [hsb_iff, e.apply_symm_apply, e.apply_symm_apply, e.apply_symm_apply]; exact habc
  refine ⟨pullbackLinearOrderEquiv e.symm lV, fun r s t hrs hst ↦ ?_⟩
  have hV_rst := hlV (e.symm r) (e.symm s) (e.symm t) hrs hst
  rwa [hsb_iff, e.apply_symm_apply, e.apply_symm_apply, e.apply_symm_apply] at hV_rst

/-- Invariance of `IsMetricAnchor` along a vertex equivalence `e : V ≃ W`. -/
@[simp]
theorem isMetricAnchor_map_equiv_iff (e : V ≃ W) {H : UniformHypergraph 3 V} :
    IsMetricAnchor (H.map e.toEmbedding) ↔ IsMetricAnchor H := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_equiv e⟩
  have h' := h.map_equiv e.symm
  have hleft : (H.map e.toEmbedding).map e.symm.toEmbedding = H := by
    simpa only [equivCongr_symm, equivCongr_apply] using (equivCongr e).symm_apply_apply H
  rwa [hleft] at h'

/-- Invariance of `IsMetricAnchor` under `TauCeti.UniformHypergraph.equivCongr`. -/
theorem isMetricAnchor_equivCongr_iff (e : V ≃ W) {H : UniformHypergraph 3 V} :
    IsMetricAnchor (equivCongr e H) ↔ IsMetricAnchor H := by
  rw [equivCongr_apply, isMetricAnchor_map_equiv_iff]

/-- Bridge between `IsMetricAnchor` and `IsAnchor` on coerced hyperedge sets. -/
theorem isMetricAnchor_iff_isAnchor {H : UniformHypergraph 3 V} :
    IsMetricAnchor H ↔
      IsAnchor ((fun T : Finset V ↦ (T : Set V)) '' (H.edges : Set (Finset V))) := by
  rw [isMetricAnchor_iff, isAnchor_iff]
  refine ⟨fun h ↦ ⟨?_, fun m hdeg ↦ h m fun T hT ↦ hdeg (T : Set V) ⟨T, hT, rfl⟩⟩,
    fun ⟨_, h⟩ m hdeg ↦ h m ?_⟩
  · rintro _ ⟨T, hT, rfl⟩
    exact ⟨Finset.finite_toSet T, by rw [Set.ncard_coe_finset, H.edge_card T hT]⟩
  · rintro _ ⟨T, hT, rfl⟩; exact hdeg T hT

@[simp]
theorem isAnchor_image_coe_edges_iff {H : UniformHypergraph 3 V} :
    IsAnchor ((fun T : Finset V ↦ (T : Set V)) '' (H.edges : Set (Finset V))) ↔
      IsMetricAnchor H :=
  isMetricAnchor_iff_isAnchor.symm

/-- Hypergraph anchor restatement of Richmond and Richmond's theorem (`5 ≤ Fintype.card V`). -/
theorem isMetricAnchor_complete_of_five_le [Fintype V] (hV : 5 ≤ Fintype.card V) :
    IsMetricAnchor (complete 3 V) := by
  rw [isMetricAnchor_iff]; intro m hdeg
  refine @exists_linearOrder_of_all_triangles_degenerate_fintype V m _ hV fun T hT ↦ ?_
  have hfin : T.Finite := Set.toFinite T
  have hcard : #hfin.toFinset = 3 := by rw [← Set.ncard_coe_finset, hfin.coe_toFinset, hT]
  simpa [hfin.coe_toFinset] using hdeg hfin.toFinset (mem_edges_complete.2 hcard)

/-- Four-point sharpness: `complete 3 (Fin 4)` is **not** a metric anchor. -/
theorem not_isMetricAnchor_complete_fin4 : ¬ IsMetricAnchor (complete 3 (Fin 4)) := by
  rw [isMetricAnchor_iff]; intro hanc
  obtain ⟨l, hl⟩ := hanc fourCycleMetricSpace fun T hT ↦
    forall_isDegenerateTriangle_fourCycleMetricSpace (T : Set (Fin 4))
      (by rw [Set.ncard_coe_finset, mem_edges_complete.1 hT])
  exact not_exists_isBetweennessLinearOrder_fourCycleMetricSpace
    ⟨l, (isBetweennessLinearOrder_def _ l).mpr fun r s t hrs hst ↦ hl r s t hrs hst⟩

/-- On any `4`-element finite vertex type `V`, `complete 3 V` is not a metric anchor. -/
theorem not_isMetricAnchor_complete_of_card_eq_four [Fintype V] (hV : Fintype.card V = 4) :
    ¬ IsMetricAnchor (complete 3 V) := by
  classical
  obtain ⟨e⟩ := Fintype.truncEquivFinOfCardEq hV
  rw [← isMetricAnchor_map_equiv_iff e, map_equiv_complete]
  exact not_isMetricAnchor_complete_fin4

end HypergraphAnchors

/-! ### 2. Greedy Six-Point Closure, Six-Point 19-of-20 Theorem, and Saturation-to-Anchor -/

section GreedyClosure

variable {V : Type*}

/-- Equivalence between the single-missing-triangle condition in `IsWeakSatSeq 6` and the paper's
`19`-of-`20` rule on a six-element vertex set `S`. -/
theorem nineteen_of_twenty_step_iff {S T : Finset V} (hS : #S = 6) (hT : #T = 3) (hTS : T ⊆ S)
    (F : Set (Finset V)) :
    (∀ T' : Finset V, #T' = 3 → T' ⊆ S → (T' ∈ F ↔ T' ≠ T)) ↔
      T ∉ F ∧ {T' : Finset V | T' ⊆ S ∧ #T' = 3 ∧ T' ∈ F}.ncard = 19 := by
  classical
  let P : Finset (Finset V) := (S.powersetCard 3).filter (· ∈ F)
  have hP_coe : (P : Set (Finset V)) = {T' : Finset V | T' ⊆ S ∧ #T' = 3 ∧ T' ∈ F} := by
    ext T'; simp only [P, Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard, and_assoc]
    rfl
  have hT_pow : T ∈ S.powersetCard 3 := Finset.mem_powersetCard.2 ⟨hTS, hT⟩
  have hcard_pow : #(S.powersetCard 3) = 20 := by rw [Finset.card_powersetCard, hS]; decide
  rw [← hP_coe, Set.ncard_coe_finset]
  refine ⟨fun hall ↦ ⟨fun hTF ↦ (hall T hT hTS).1 hTF rfl, ?_⟩,
    fun ⟨hTnotF, hcardP⟩ T' hT' hT'S ↦ ?_⟩
  · have hEq : P = (S.powersetCard 3).erase T := by
      ext T'; simp only [P, Finset.mem_filter, Finset.mem_erase, Finset.mem_powersetCard]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨(hall T' h2 h1).1 h3, h1, h2⟩,
        fun ⟨hne, h1, h2⟩ ↦ ⟨⟨h1, h2⟩, (hall T' h2 h1).2 hne⟩⟩
    rw [hEq, Finset.card_erase_of_mem hT_pow, hcard_pow]
  · have hsub : P ⊆ (S.powersetCard 3).erase T := fun U hU ↦ by
      rcases Finset.mem_filter.1 hU with ⟨hUpow, hUF⟩
      exact Finset.mem_erase.2 ⟨fun hEq ↦ hTnotF (hEq ▸ hUF), hUpow⟩
    have hEq : P = (S.powersetCard 3).erase T := Finset.eq_of_subset_of_card_le hsub
      (by rw [Finset.card_erase_of_mem hT_pow, hcard_pow, hcardP])
    have hT'_pow : T' ∈ S.powersetCard 3 := Finset.mem_powersetCard.2 ⟨hT'S, hT'⟩
    have hmem : T' ∈ P ↔ T' ∈ (S.powersetCard 3).erase T := by rw [hEq]
    simpa [P, hT'_pow] using hmem

/-- Termination of the six-point `19`-of-`20` triangle closure algorithm on `[Finite V]`. -/
theorem exists_isMaximalWeakSatSeq_six [Finite V] (H : UniformHypergraph 3 V) :
    ∃ (m : ℕ) (T : Fin m → Finset V), H.IsMaximalWeakSatSeq 6 T :=
  exists_isMaximalWeakSatSeq 6 H

/-- Uniqueness of the set `Set.range T` of triangles added by any maximal six-point closure run. -/
theorem isMaximalWeakSatSeq_six_range_eq [Fintype V] {m : ℕ} {H : UniformHypergraph 3 V}
    {T : Fin m → Finset V} (hmax : H.IsMaximalWeakSatSeq 6 T) :
    Set.range T = ((H.weakSatClosure 6).edges : Set (Finset V)) \ (H.edges : Set (Finset V)) :=
  hmax.range_eq_sdiff

/-- The union of `H.edges` with `Set.range T` equals `(H.weakSatClosure 6).edges`. -/
theorem isMaximalWeakSatSeq_six_union_eq [Fintype V] {m : ℕ} {H : UniformHypergraph 3 V}
    {T : Fin m → Finset V} (hmax : H.IsMaximalWeakSatSeq 6 T) :
    (H.edges : Set (Finset V)) ∪ Set.range T = ((H.weakSatClosure 6).edges : Set (Finset V)) := by
  ext e
  simp only [Set.mem_union, Finset.mem_coe, hmax.mem_edges_weakSatClosure_iff]

/-- Any two maximal six-point closure sequences on `H` add the exact same set of triangles. -/
theorem isMaximalWeakSatSeq_six_range_eq_range [Finite V] {m₁ m₂ : ℕ} {H : UniformHypergraph 3 V}
    {T₁ : Fin m₁ → Finset V} {T₂ : Fin m₂ → Finset V}
    (h₁ : H.IsMaximalWeakSatSeq 6 T₁) (h₂ : H.IsMaximalWeakSatSeq 6 T₂) :
    Set.range T₁ = Set.range T₂ :=
  h₁.range_eq_range h₂

/-- Any two maximal six-point closure sequences on `H` have the exact same length. -/
theorem isMaximalWeakSatSeq_six_length_eq [Finite V] {m₁ m₂ : ℕ} {H : UniformHypergraph 3 V}
    {T₁ : Fin m₁ → Finset V} {T₂ : Fin m₂ → Finset V}
    (h₁ : H.IsMaximalWeakSatSeq 6 T₁) (h₂ : H.IsMaximalWeakSatSeq 6 T₂) :
    m₁ = m₂ := by
  have : Fintype V := Fintype.ofFinite V
  rw [h₁.length_eq, h₂.length_eq]

end GreedyClosure

private lemma isPseudometricBetweenness_subtype {V : Type*} {B : V → V → V → Prop}
    [IsPseudometricBetweenness B] (S : Set V) :
    IsPseudometricBetweenness (fun a b c : S ↦ B a.1 b.1 c.1) where
  ne_of_rel h := by
    obtain ⟨h1, h2, h3⟩ := IsPseudometricBetweenness.ne_of_rel h
    exact ⟨Subtype.coe_ne_coe.mp h1, Subtype.coe_ne_coe.mp h2, Subtype.coe_ne_coe.mp h3⟩
  symm h := IsPseudometricBetweenness.symm h
  not_swap_left h := IsPseudometricBetweenness.not_swap_left h
  menger h1 h2 := IsPseudometricBetweenness.menger h1 h2

/-- **Six-Point 19-of-20 Degenerate-Triangle Theorem**: in a six-point metric space `V`, if `19`
three-point finsets are degenerate triangles, then all three-point subsets of `V` are degenerate. -/
theorem all_triangles_degenerate_of_nineteen_of_card_eq_six {V : Type*} [MetricSpace V]
    [Fintype V] (hV : Fintype.card V = 6) {E : Finset (Finset V)} (hE_card : ∀ T ∈ E, #T = 3)
    (hE_nineteen : #E = 19) (hE_deg : ∀ T ∈ E, IsDegenerateTriangle (T : Set V)) :
    ∀ T : Set V, T.ncard = 3 → IsDegenerateTriangle T :=
  forall_isDegenerateTriangle_of_card_eq_six hV hE_card (by omega) hE_deg

/-- **Pseudometric Weak-Clique-Closure Propagation**: on any ground type `V` equipped with a
pseudometric betweenness `B`, degeneracy for `B` propagates from `E` to
`Set.weakCliqueClosure 3 6 E`. -/
theorem forall_isDegenerateFor_weakCliqueClosure {V : Type*} {B : V → V → V → Prop}
    [IsPseudometricBetweenness B] {E : Set (Set V)} (hdeg : ∀ T ∈ E, IsDegenerateFor B T) :
    ∀ T ∈ Set.weakCliqueClosure 3 6 E, IsDegenerateFor B T := by
  intro T₀ hT₀
  refine Set.weakCliqueClosure_induction (fun _ hT ↦ hdeg _ hT) ?_ hT₀
  intro S T hS_fin hS_card _ hT_card hTS ih
  classical
  let ftS : Fintype S := hS_fin.fintype
  let BS : S → S → S → Prop := fun a b c ↦ B a.1 b.1 c.1
  have hBS : IsPseudometricBetweenness BS := isPseudometricBetweenness_subtype S
  have hcardS : Fintype.card S = 6 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hS_card]
  let U₀ : Set S := Subtype.val ⁻¹' T
  have himgU₀ : Subtype.val '' U₀ = T := by
    rw [Set.image_preimage_eq_iff, Subtype.range_coe]; exact hTS
  have hU₀_card : U₀.ncard = 3 := by
    rw [← Set.ncard_image_of_injective U₀ Subtype.val_injective, himgU₀, hT_card]
  let F₀ : Finset S := U₀.toFinset
  have hF₀_card : #F₀ = 3 := by rw [← Set.ncard_eq_toFinset_card' U₀, hU₀_card]
  let ES : Finset (Finset S) := (Finset.univ.powersetCard 3).erase F₀
  have hF₀_mem : F₀ ∈ (Finset.univ : Finset S).powersetCard 3 :=
    Finset.mem_powersetCard.2 ⟨Finset.subset_univ F₀, hF₀_card⟩
  have hES_nineteen : 19 ≤ #ES := by
    rw [Finset.card_erase_of_mem hF₀_mem, Finset.card_powersetCard, Finset.card_univ, hcardS]
    decide
  have hES_card : ∀ F ∈ ES, #F = 3 := fun F hF ↦
    (Finset.mem_powersetCard.1 (Finset.mem_of_mem_erase hF)).2
  have hES_deg : ∀ F ∈ ES, IsDegenerateFor BS (F : Set S) := by
    intro F hF
    have hFne : F ≠ F₀ := (Finset.mem_erase.1 hF).1
    let T' : Set V := Subtype.val '' (F : Set S)
    have hT'S : T' ⊆ S := by rintro _ ⟨x, -, rfl⟩; exact x.2
    have hT'card : T'.ncard = 3 := by
      rw [Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset,
        hES_card F hF]
    have hT'ne : T' ≠ T := by
      intro hEq; rw [← himgU₀] at hEq
      have hSetEq : (F : Set S) = U₀ := Subtype.val_injective.image_injective hEq
      apply hFne; ext x; simpa [F₀] using Set.ext_iff.1 hSetEq x
    obtain ⟨r, s, t, hrst_eq, hrst⟩ := (isDegenerateFor_def B T').1 (ih T' hT'S hT'card hT'ne)
    have hrS : r ∈ S := hT'S (hrst_eq ▸ by simp)
    have hsS : s ∈ S := hT'S (hrst_eq ▸ by simp)
    have htS : t ∈ S := hT'S (hrst_eq ▸ by simp)
    refine (isDegenerateFor_def BS (F : Set S)).2 ⟨⟨r, hrS⟩, ⟨s, hsS⟩, ⟨t, htS⟩, ?_, hrst⟩
    apply Subtype.val_injective.image_injective
    change T' = _
    rw [hrst_eq]; ext v; simp
  have hU₀_deg : IsDegenerateFor BS U₀ :=
    forall_isDegenerateFor_of_card_eq_six hcardS hES_card hES_nineteen hES_deg U₀ hU₀_card
  obtain ⟨a, b, c, habc_eq, habc⟩ := (isDegenerateFor_def BS U₀).1 hU₀_deg
  refine (isDegenerateFor_def B T).2 ⟨a.1, b.1, c.1, ?_, habc⟩
  rw [← himgU₀, habc_eq]; ext v; simp

/-- **Metric Closure Degeneracy Propagation**: in any metric space `V` (finite or infinite), if all
triangles in `E : Set (Set V)` are degenerate, then all triangles in `Set.weakCliqueClosure 3 6 E`
are degenerate. -/
theorem forall_isDegenerateTriangle_weakCliqueClosure {V : Type*} [MetricSpace V] {E : Set (Set V)}
    (hdeg : ∀ T ∈ E, IsDegenerateTriangle T) :
    ∀ T ∈ Set.weakCliqueClosure 3 6 E, IsDegenerateTriangle T := fun T hT ↦
  isDegenerateTriangle_iff.mpr <| forall_isDegenerateFor_weakCliqueClosure
    (fun U hU ↦ isDegenerateTriangle_iff.mp (hdeg U hU)) T hT

/-- **Arbitrary-Ground-Set Form of Lemma  (Finite or Infinite `V`)**: if
`5 ≤ ENat.card V` and the six-point weak clique closure `Set.weakCliqueClosure 3 6 E` of a family
`E` of three-point subsets equals the set of all three-point subsets of `V`, then `E` is an
anchor in `V`. -/
theorem isAnchor_of_weakCliqueClosure_eq_all_triangles {V : Type*} (hV : 5 ≤ ENat.card V)
    {E : Set (Set V)} (hE : ∀ T ∈ E, T.Finite ∧ T.ncard = 3)
    (hclosed : Set.weakCliqueClosure 3 6 E = {T : Set V | T.Finite ∧ T.ncard = 3}) :
    IsAnchor E := by
  refine ⟨hE, fun m hdeg ↦ (isAnchor_all_triangles_of_five_le hV).2 m fun T hT ↦ ?_⟩
  rw [← hclosed] at hT
  exact @forall_isDegenerateTriangle_weakCliqueClosure V m E hdeg T hT

/-- **Arbitrary-Ground-Set Form of Lemma  for All `ENat.card V ≠ 4`**: if
`ENat.card V ≠ 4` and `Set.weakCliqueClosure 3 6 E` equals the family of all three-point subsets
of `V`, then `E` is an anchor in `V`. -/
theorem isAnchor_of_weakCliqueClosure_eq_all_triangles_of_card_ne_four {V : Type*}
    (hV : ENat.card V ≠ 4) {E : Set (Set V)} (hE : ∀ T ∈ E, T.Finite ∧ T.ncard = 3)
    (hclosed : Set.weakCliqueClosure 3 6 E = {T : Set V | T.Finite ∧ T.ncard = 3}) :
    IsAnchor E := by
  rcases lt_or_gt_of_ne hV with hlt | hgt
  · have hfin : Finite V := ENat.card_lt_top.mp (lt_trans hlt (WithTop.coe_lt_top 4))
    have : Fintype V := Fintype.ofFinite V
    have hcard : Fintype.card V ≤ 3 := by
      rw [ENat.card_eq_coe_fintype_card] at hlt
      exact Nat.lt_succ_iff.mp (WithTop.coe_lt_coe.mp hlt)
    have hself : Set.weakCliqueClosure 3 6 E = E := by
      refine Set.weakCliqueClosure_eq_self_iff.mpr fun S _ hS_fin hS_card _ _ _ ↦ ?_
      have hle : S.ncard ≤ Set.univ.ncard := Set.ncard_le_ncard (Set.subset_univ S)
      rw [Set.ncard_univ, Nat.card_eq_fintype_card] at hle
      omega
    have hE_all : E = {T : Set V | T.Finite ∧ T.ncard = 3} := hself.symm.trans hclosed
    refine ⟨hE, fun m hdeg ↦ ?_⟩
    obtain ⟨l, hl⟩ := @exists_isBetweennessLinearOrder_of_card_le_three V _
      (@StrictBetween V m.toDist) (@instIsPseudometricBetweennessStrictBetween V m) hcard
      fun T hT ↦ by
        have hmem : T ∈ E := by
          rw [hE_all]
          exact ⟨Set.finite_of_ncard_ne_zero (by omega), hT⟩
        exact (@isDegenerateTriangle_iff V m.toDist T).mp (hdeg T hmem)
    rw [isBetweennessLinearOrder_def] at hl
    exact ⟨l, fun r s t hrs hst ↦ hl hrs hst⟩
  · have h5 : 5 ≤ ENat.card V := Order.add_one_le_of_lt hgt
    exact isAnchor_of_weakCliqueClosure_eq_all_triangles h5 hE hclosed

/-- Four-vertex set-family counterexample witnessing the `|V| = 4` statement discrepancy: the
family of all three-point subsets of `Fin 4` is `Set.weakCliqueClosure 3 6`-closed yet not an
anchor. -/
theorem set_kal_counterexample_fin4 :
    Set.weakCliqueClosure 3 6 {T : Set (Fin 4) | T.Finite ∧ T.ncard = 3} =
      {T : Set (Fin 4) | T.Finite ∧ T.ncard = 3} ∧
      ¬ IsAnchor {T : Set (Fin 4) | T.Finite ∧ T.ncard = 3} := by
  refine ⟨Set.weakCliqueClosure_eq_self_iff.mpr fun S _ hS_fin hS_card _ _ _ ↦ ?_,
    not_isAnchor_all_triangles_fin4⟩
  have hle : S.ncard ≤ Set.univ.ncard := Set.ncard_le_ncard (Set.subset_univ S)
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at hle
  omega

/-- Refutation of the unrestricted set-family form of  across all ground types `V`:
`Set.weakCliqueClosure 3 6 E = {T | T.Finite ∧ T.ncard = 3}` does **not** imply `IsAnchor E`
without `|V| ≠ 4`. -/
theorem not_forall_weakCliqueClosure_eq_imp_isAnchor :
    ¬ ∀ (V : Type*) (E : Set (Set V)),
      (∀ T ∈ E, T.Finite ∧ T.ncard = 3) →
      Set.weakCliqueClosure 3 6 E = {T : Set V | T.Finite ∧ T.ncard = 3} →
      IsAnchor E := by
  intro hall
  let E : Set (Set (ULift (Fin 4))) := {T : Set (ULift (Fin 4)) | T.Finite ∧ T.ncard = 3}
  have hclosed : Set.weakCliqueClosure 3 6 E = E := by
    refine Set.weakCliqueClosure_eq_self_iff.mpr fun S _ hS_fin hS_card _ _ _ ↦ ?_
    have hle : S.ncard ≤ Set.univ.ncard := Set.ncard_le_ncard (Set.subset_univ S)
    rw [Set.ncard_univ, Nat.card_ulift, Nat.card_eq_fintype_card, Fintype.card_fin] at hle
    omega
  have hanc : IsAnchor E := hall (ULift (Fin 4)) E (fun _ hT ↦ hT) hclosed
  let m : MetricSpace (ULift (Fin 4)) :=
    MetricSpace.induced Equiv.ulift Equiv.ulift.injective fourCycleMetricSpace
  have hsb_iff : ∀ r s t : ULift (Fin 4),
      @StrictBetween (ULift (Fin 4)) m.toDist r s t ↔
        @StrictBetween (Fin 4) fourCycleMetricSpace.toDist (Equiv.ulift r) (Equiv.ulift s)
          (Equiv.ulift t) := by
    intro r s t
    rw [@strictBetween_iff (ULift (Fin 4)) m.toDist,
      @strictBetween_iff (Fin 4) fourCycleMetricSpace.toDist,
      Equiv.ulift.injective.ne_iff, Equiv.ulift.injective.ne_iff, Equiv.ulift.injective.ne_iff]
    rfl
  have hdeg : ∀ T ∈ E, @IsDegenerateTriangle (ULift (Fin 4)) m.toDist T := by
    intro T hT
    have himg : (Equiv.ulift '' T).ncard = 3 := by
      rw [Set.ncard_image_of_injective T Equiv.ulift.injective, hT.2]
    have hdeg' := forall_isDegenerateTriangle_fourCycleMetricSpace (Equiv.ulift '' T) himg
    rw [@isDegenerateTriangle_iff (Fin 4) fourCycleMetricSpace.toDist, isDegenerateFor_def] at hdeg'
    rcases hdeg' with ⟨a, b, c, habc_eq, habc⟩
    rw [@isDegenerateTriangle_iff (ULift (Fin 4)) m.toDist, isDegenerateFor_def]
    refine ⟨Equiv.ulift.symm a, Equiv.ulift.symm b, Equiv.ulift.symm c, ?_, ?_⟩
    · apply Equiv.ulift.injective.image_injective
      rw [habc_eq]
      ext x
      simp
    · rw [hsb_iff, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact habc
  obtain ⟨l, hl⟩ := hanc.2 m hdeg
  refine not_exists_isBetweennessLinearOrder_fourCycleMetricSpace
    ⟨pullbackLinearOrderEquiv Equiv.ulift.symm l, ?_⟩
  rw [isBetweennessLinearOrder_def]
  intro r s t hrs hst
  have hsb := hl (Equiv.ulift.symm r) (Equiv.ulift.symm s) (Equiv.ulift.symm t) hrs hst
  rwa [hsb_iff, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hsb

section FiniteClosureAndKal

variable {V : Type*} [Fintype V]

/-- Hypergraph `19`-of-`20` theorem (`19 ≤ #H.edges`) concluding all `20` triangles of
`complete 3 V` are degenerate. -/
theorem forall_isDegenerateTriangle_of_card_eq_six_of_nineteen_le [MetricSpace V]
    (hV : Fintype.card V = 6) {H : UniformHypergraph 3 V} (hH : 19 ≤ #H.edges)
    (hdeg : ∀ T ∈ H.edges, IsDegenerateTriangle (T : Set V)) :
    #(complete 3 V).edges = 20 ∧
      ∀ T ∈ (complete 3 V).edges, IsDegenerateTriangle (T : Set V) :=
  ⟨by rw [card_edges_complete, hV]; decide, fun T hT ↦
    forall_isDegenerateTriangle_of_card_eq_six hV H.edge_card hH hdeg (T : Set V)
      (by rw [Set.ncard_coe_finset, mem_edges_complete.1 hT])⟩

/-- Hypergraph `19`-of-`20` theorem (`#H.edges = 19`) concluding all `20` triangles of
`complete 3 V` are degenerate. -/
theorem forall_isDegenerateTriangle_of_card_eq_six_of_nineteen [MetricSpace V]
    (hV : Fintype.card V = 6) {H : UniformHypergraph 3 V} (hH : #H.edges = 19)
    (hdeg : ∀ T ∈ H.edges, IsDegenerateTriangle (T : Set V)) :
    #(complete 3 V).edges = 20 ∧
      ∀ T ∈ (complete 3 V).edges, IsDegenerateTriangle (T : Set V) :=
  forall_isDegenerateTriangle_of_card_eq_six_of_nineteen_le hV (by omega) hdeg

/-- Finite `3`-uniform hypergraph formulation of closure degeneracy propagation. -/
theorem forall_isDegenerateTriangle_weakSatClosure_six [MetricSpace V] {H : UniformHypergraph 3 V}
    (hdeg : ∀ T ∈ H.edges, IsDegenerateTriangle (T : Set V)) :
    ∀ T ∈ (H.weakSatClosure 6).edges, IsDegenerateTriangle (T : Set V) := fun T hT ↦ by
  rw [mem_edges_weakSatClosure_iff_coe_mem_weakCliqueClosure] at hT
  exact forall_isDegenerateTriangle_weakCliqueClosure
    (by rintro _ ⟨e, he, rfl⟩; exact hdeg e he) (T : Set V) hT

omit [Fintype V] in
/-- Every triangle added along any valid six-point weak-saturation sequence is degenerate when all
initial hyperedges are degenerate triangles. -/
theorem forall_isDegenerateTriangle_of_isWeakSatSeq_six [MetricSpace V] {H : UniformHypergraph 3 V}
    {m : ℕ} {T : Fin m → Finset V} (hseq : H.IsWeakSatSeq 6 T)
    (hdeg : ∀ e ∈ H.edges, IsDegenerateTriangle (e : Set V)) :
    ∀ i : Fin m, IsDegenerateTriangle (T i : Set V) := fun i ↦
  forall_isDegenerateTriangle_weakCliqueClosure
    (by rintro _ ⟨e, he, rfl⟩; exact hdeg e he) (T i : Set V)
    (inWeakSatClosure_iff_coe_mem_weakCliqueClosure.mp (hseq.inWeakSatClosure i))

/-- Four-vertex counterexample witnessing the $|V| = 4$ statement discrepancy: `complete 3 (Fin 4)`
is weakly $K^3_6$-saturated, yet it is **not** a metric anchor. -/
theorem lemma_kal_counterexample_fin4 :
    (complete 3 (Fin 4)).IsWeaklyCliqueSaturated 6 ∧ ¬ IsMetricAnchor (complete 3 (Fin 4)) :=
  ⟨isWeaklyCliqueSaturated_complete 3 6, not_isMetricAnchor_complete_fin4⟩

/-- Refutation of the unrestricted hypergraph form of  across all finite vertex types
`V`: `H.IsWeaklyCliqueSaturated 6` does **not** imply `IsMetricAnchor H` without `|V| ≠ 4`. -/
theorem not_forall_isWeaklyCliqueSaturated_imp_isMetricAnchor :
    ¬ ∀ (V : Type*) [Fintype V] (H : UniformHypergraph 3 V),
      H.IsWeaklyCliqueSaturated 6 → IsMetricAnchor H := by
  intro hall
  let H : UniformHypergraph 3 (ULift (Fin 4)) :=
    (complete 3 (Fin 4)).map Equiv.ulift.symm.toEmbedding
  have hsat : H.IsWeaklyCliqueSaturated 6 :=
    (isWeaklyCliqueSaturated_map_equiv_iff Equiv.ulift.symm).mpr
      (isWeaklyCliqueSaturated_complete 3 6)
  have hanc : IsMetricAnchor (complete 3 (Fin 4)) :=
    (isMetricAnchor_map_equiv_iff Equiv.ulift.symm).mp (hall (ULift (Fin 4)) H hsat)
  exact not_isMetricAnchor_complete_fin4 hanc

/-- **Weak $K^3_6$-Saturation Implies Metric Anchor for $|V| \ge 5$**. -/
theorem isMetricAnchor_of_isWeaklyCliqueSaturated_of_five_le {H : UniformHypergraph 3 V}
    (hV : 5 ≤ Fintype.card V) (hsat : H.IsWeaklyCliqueSaturated 6) : IsMetricAnchor H := by
  rw [isMetricAnchor_iff]; intro m hdeg
  have hcl : ∀ T ∈ (complete 3 V).edges, @IsDegenerateTriangle V m.toDist (T : Set V) := by
    rw [← (isWeaklyCliqueSaturated_def 6 H).mp hsat]
    exact @forall_isDegenerateTriangle_weakSatClosure_six V _ m H hdeg
  exact isMetricAnchor_iff.mp (isMetricAnchor_complete_of_five_le hV) m hcl

/-- **Weak $K^3_6$-Saturation Implies Metric Anchor for All $|V| \ne 4$**. -/
theorem isMetricAnchor_of_isWeaklyCliqueSaturated_of_card_ne_four {H : UniformHypergraph 3 V}
    (hV : Fintype.card V ≠ 4) (hsat : H.IsWeaklyCliqueSaturated 6) : IsMetricAnchor H := by
  rcases (by omega : Fintype.card V ≤ 3 ∨ 5 ≤ Fintype.card V) with hle3 | hge5
  · rw [(isWeaklyCliqueSaturated_of_card_lt_iff (by omega : Fintype.card V < 6)).mp hsat,
      isMetricAnchor_iff]
    intro m hdeg
    obtain ⟨l, hl⟩ := @exists_isBetweennessLinearOrder_of_card_le_three V _
      (@StrictBetween V m.toDist) (@instIsPseudometricBetweennessStrictBetween V m)
      hle3 fun T hT ↦ by
        have hfin : T.Finite := Set.toFinite T
        have hcard : #hfin.toFinset = 3 := by rw [← Set.ncard_coe_finset, hfin.coe_toFinset, hT]
        have hdegT := hdeg hfin.toFinset (mem_edges_complete.2 hcard)
        rwa [hfin.coe_toFinset, @isDegenerateTriangle_iff V m.toDist] at hdegT
    rw [isBetweennessLinearOrder_def] at hl
    exact ⟨l, fun r s t hrs hst ↦ hl hrs hst⟩
  · exact isMetricAnchor_of_isWeaklyCliqueSaturated_of_five_le hge5 hsat

/-- Exact finite-cardinality characterization: every weakly $K^3_6$-saturated `3`-uniform
hypergraph on `V` is a metric anchor if and only if `Fintype.card V ≠ 4`. -/
theorem forall_isWeaklyCliqueSaturated_imp_isMetricAnchor_iff :
    (∀ H : UniformHypergraph 3 V, H.IsWeaklyCliqueSaturated 6 → IsMetricAnchor H) ↔
      Fintype.card V ≠ 4 :=
  ⟨fun hall h4 ↦ not_isMetricAnchor_complete_of_card_eq_four h4
    (hall (complete 3 V) (isWeaklyCliqueSaturated_complete 3 6)),
   fun hne4 _ hsat ↦ isMetricAnchor_of_isWeaklyCliqueSaturated_of_card_ne_four hne4 hsat⟩

end FiniteClosureAndKal

end Papers.arxiv_2209_14361
