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

public import Papers.arxiv_2209_14361.SharpnessGraph

/-!
# Extremal Anchor Bounds and Concluding Remarks

Formalization of Theorems  and , Lemmas  and
, and Section 3 Concluding Remarks 1–3 of Vašek Chvátal and Ida Kantor,
*Metric spaces in which many triangles are degenerate* (`arXiv:2209.14361`):

1. **Arbitrary-placement anchor threshold**: every `3`-uniform
   hypergraph (or family of three-point subsets) on `n` vertices with at least
   $\binom{n}{3} - n + 5$ triangles is weakly $K^3_6$-saturated and is an anchor.
2. **Suitably-placed anchor construction**: for every $n \ge 5$,
   the transversal star on a three-element core yields a weakly $K^3_6$-saturated anchor of size
   $3\binom{n-2}{2} + 1$.
3. **Concluding Remarks 1–3 (`lines 242–246`)**:
   - *Remark 1*: pseudometric betweenness extensions (`IsPseudometricAnchor`) of ,
     , and , together with the non-metric witness on `Fin 6`.
   - *Remark 2*: general $r$-uniform weak $K^r_k$-saturation threshold $\binom{n}{r} - n + k - 1$.
   - *Remark 3*: metric and minimal non-metric `3`-uniform hypergraphs (`IsMetricHypergraph`,
     `IsMinimalNonMetricHypergraph`), showing that every `6`-vertex `19`-edge `3`-uniform
     hypergraph is minimal non-metric.

## Main declarations

* `Papers.arxiv_2209_14361.isWeaklyCliqueSaturated_six_of_card_eq`,
  `Papers.arxiv_2209_14361.isMetricAnchor_of_card_edges_ge`,
  `Papers.arxiv_2209_14361.isMetricAnchor_of_card_edges_eq`,
  `Papers.arxiv_2209_14361.isAnchor_of_ncard_ge`,
  `Papers.arxiv_2209_14361.isAnchor_of_ncard_eq`,
  `Papers.arxiv_2209_14361.isAnchor_of_ncard_eq_nat`,
  `Papers.arxiv_2209_14361.weakCliqueClosure_six_eq_all_triangles_of_ncard_ge`,
  `Papers.arxiv_2209_14361.exists_isometry_real_of_card_degenerate_ge`.
* `Papers.arxiv_2209_14361.isWeaklyCliqueSaturated_transversalStar_six`,
  `Papers.arxiv_2209_14361.card_edges_transversalStar_three`,
  `Papers.arxiv_2209_14361.isMetricAnchor_transversalStar_six`,
  `Papers.arxiv_2209_14361.exists_isWeaklyCliqueSaturated_six_of_four_lt`,
  `Papers.arxiv_2209_14361.exists_isWeaklyCliqueSaturated_six_of_five_le`,
  `Papers.arxiv_2209_14361.exists_isMetricAnchor_of_five_le`,
  `Papers.arxiv_2209_14361.exists_isAnchor_ncard_eq_of_five_le`,
  `Papers.arxiv_2209_14361.exists_isometry_real_anchor_of_five_le`.
* `Papers.arxiv_2209_14361.IsPseudometricAnchor`,
  `Papers.arxiv_2209_14361.IsPseudometricSetAnchor`,
  `Papers.arxiv_2209_14361.isPseudometricAnchor_of_card_edges_ge`,
  `Papers.arxiv_2209_14361.exists_isPseudometricAnchor_of_five_le`,
  `Papers.arxiv_2209_14361.isPseudometricSetAnchor_of_ncard_ge`,
  `Papers.arxiv_2209_14361.exists_isPseudometricSetAnchor_ncard_eq_of_five_le`,
  `Papers.arxiv_2209_14361.isWeaklyCliqueSaturated_of_card_eq`,
  `Papers.arxiv_2209_14361.weakCliqueClosure_eq_all_r_subsets_of_ncard_ge`.
* `Papers.arxiv_2209_14361.IsMetricHypergraph`,
  `Papers.arxiv_2209_14361.IsMinimalNonMetricHypergraph`,
  `Papers.arxiv_2209_14361.IsMinimalNonMetricHypergraph.deleteVertex_isMetric`,
  `Papers.arxiv_2209_14361.not_isMetricHypergraph_of_card_eq_six_of_nineteen`,
  `Papers.arxiv_2209_14361.card_edges_deleteVertex_of_card_eq_six_of_nineteen`,
  `Papers.arxiv_2209_14361.isMinimalNonMetricHypergraph_of_card_eq_six_of_nineteen`.

## Source correspondence

`main.tex` (`arXiv:2209.14361`):
* Abstract (`lines 109–113`),  (`lines 126–128`, `210–212`), &
  (`lines 214–223`): `isWeaklyCliqueSaturated_six_of_card_eq`,
  `isWeaklyCliqueSaturated_six_of_card_eq_nat`, `isMetricAnchor_of_card_edges_ge`,
  `isMetricAnchor_of_card_edges_eq`, `isMetricAnchor_of_card_edges_eq_nat`, `isAnchor_of_ncard_ge`,
  `isAnchor_of_ncard_eq`, `isAnchor_of_ncard_eq_nat`,
  `weakCliqueClosure_six_eq_all_triangles_of_ncard_ge`,
  `exists_isometry_real_of_card_degenerate_ge`.
* Abstract (`lines 114–115`),  (`lines 131–133`, `226–228`), &
  (`lines 230–236`): `isWeaklyCliqueSaturated_transversalStar_six`,
  `card_edges_transversalStar_three`, `isMetricAnchor_transversalStar_six`,
  `exists_isWeaklyCliqueSaturated_six_of_four_lt`,
  `exists_isWeaklyCliqueSaturated_six_of_five_le`, `exists_isMetricAnchor_of_five_le`,
  `exists_isAnchor_ncard_eq_of_five_le`, `exists_isometry_real_anchor_of_five_le`.
* Section 3, Remark 1 (`line 242`): `IsPseudometricAnchor`, `IsPseudometricSetAnchor`,
  `IsPseudometricAnchor.isMetricAnchor`, `IsPseudometricSetAnchor.isAnchor`,
  `isPseudometricAnchor_iff_isPseudometricSetAnchor`, `exists_nonmetric_isPseudometricBetweenness`,
  `exists_linearOrder_of_all_triangles_degenerate_pseudometric`,
  `exists_linearOrder_of_all_triangles_degenerate_pseudometric_fintype`,
  `isPseudometricAnchor_complete_of_five_le`,
  `isPseudometricAnchor_of_isWeaklyCliqueSaturated_of_card_ne_four`,
  `isPseudometricAnchor_of_card_edges_ge`, `exists_isPseudometricAnchor_of_five_le`,
  `isPseudometricSetAnchor_of_ncard_ge`, `isPseudometricSetAnchor_of_ncard_eq`,
  `exists_isPseudometricSetAnchor_ncard_eq_of_five_le`.
* Section 3, Remark 2 (`line 244`): `isWeaklyCliqueSaturated_of_card_eq`,
  `weakCliqueClosure_eq_all_r_subsets_of_ncard_ge`.
* Section 3, Remark 3 (`line 246`): `deleteVertex`, `IsMetricHypergraph`,
  `isMetricHypergraph_iff_set`, `isMetricHypergraph_congr_fintype`,
  `IsMinimalNonMetricHypergraph`, `IsMinimalNonMetricHypergraph.deleteVertex_isMetric`,
  `not_isMetricHypergraph_of_card_eq_six_of_nineteen`,
  `card_edges_deleteVertex_of_card_eq_six_of_nineteen`,
  `isMinimalNonMetricHypergraph_of_card_eq_six_of_nineteen`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2209_14361

open Finset
open Metric
open TauCeti
open TauCeti.UniformHypergraph

/-! ### 1. Arbitrary-Placement Anchor Threshold -/

private lemma exists_hypergraph_coe_edges_eq {r : ℕ} {V : Type*} [Finite V] {E : Set (Set V)}
    (hE : ∀ T ∈ E, T.ncard = r) :
    ∃ H : UniformHypergraph r V,
      ((fun F : Finset V ↦ (F : Set V)) '' (H.edges : Set (Finset V))) = E ∧
        #H.edges = E.ncard := by
  classical
  let _ := Fintype.ofFinite V
  let H : UniformHypergraph r V :=
    { edges := (Finset.univ.powersetCard r).filter fun F ↦ (F : Set V) ∈ E
      edge_card := fun _ he ↦ (Finset.mem_powersetCard.1 (Finset.mem_filter.1 he).1).2 }
  have himg : ((fun F : Finset V ↦ (F : Set V)) '' (H.edges : Set (Finset V))) = E := by
    ext T
    simp only [H, Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard,
      Finset.subset_univ, true_and]
    refine ⟨fun ⟨F, ⟨_, hFE⟩, hFT⟩ ↦ hFT ▸ hFE, fun hTE ↦ ?_⟩
    have hfin : T.Finite := Set.toFinite T
    exact ⟨hfin.toFinset, ⟨by rw [← Set.ncard_coe_finset, hfin.coe_toFinset, hE T hTE],
      by rwa [hfin.coe_toFinset]⟩, hfin.coe_toFinset⟩
  refine ⟨H, himg, ?_⟩
  rw [← himg, Set.ncard_image_of_injective _ Finset.coe_injective, Set.ncard_coe_finset]

section ArbitraryPlacement

variable {V : Type*} [Fintype V]

/-- **High-Edge-Count Weak $K^3_6$-Saturation (`ℤ` form)**. -/
theorem isWeaklyCliqueSaturated_six_of_card_eq {n : ℕ} (hn : Fintype.card V = n)
    (H : UniformHypergraph 3 V) (hedges : (n.choose 3 : ℤ) - n + 5 ≤ #H.edges) :
    H.IsWeaklyCliqueSaturated 6 := by
  subst hn; exact isWeaklyCliqueSaturated_of_card_edges_ge (by decide) (by omega)

/-- **High-Edge-Count Weak $K^3_6$-Saturation (`ℕ` form)**. -/
theorem isWeaklyCliqueSaturated_six_of_card_eq_nat {n : ℕ} (hn : Fintype.card V = n)
    (H : UniformHypergraph 3 V) (hedges : n.choose 3 + 5 - n ≤ #H.edges) :
    H.IsWeaklyCliqueSaturated 6 := by
  subst hn; exact isWeaklyCliqueSaturated_six_of_card_edges_ge hedges

/-- **Arbitrary-Placement Anchor Sufficiency (`≥` form)**: `#H.edges ≤ n.choose 3` together with
`(n.choose 3 : ℤ) - n + 5 ≤ #H.edges` automatically forces `5 ≤ n`. -/
theorem isMetricAnchor_of_card_edges_ge {n : ℕ} (hn : Fintype.card V = n)
    (H : UniformHypergraph 3 V) (hedges : (n.choose 3 : ℤ) - n + 5 ≤ #H.edges) :
    IsMetricAnchor H := by
  have hmax : #H.edges ≤ n.choose 3 := hn ▸ H.card_edges_le
  exact isMetricAnchor_of_isWeaklyCliqueSaturated_of_five_le (by omega)
    (isWeaklyCliqueSaturated_six_of_card_eq hn H hedges)

/-- **Arbitrary-Placement Anchor Theorem (`=` `ℤ` form)**. -/
theorem isMetricAnchor_of_card_edges_eq {n : ℕ} (hn : Fintype.card V = n)
    (H : UniformHypergraph 3 V) (hedges : (#H.edges : ℤ) = (n.choose 3 : ℤ) - n + 5) :
    IsMetricAnchor H :=
  isMetricAnchor_of_card_edges_ge hn H (by omega)

/-- **Arbitrary-Placement Anchor Theorem (`ℕ` form)**. -/
theorem isMetricAnchor_of_card_edges_eq_nat {n : ℕ} (hn : Fintype.card V = n)
    (H : UniformHypergraph 3 V) (hedges : #H.edges = n.choose 3 + 5 - n) :
    IsMetricAnchor H := by
  have hbound := le_choose_three_add_five n
  exact isMetricAnchor_of_card_edges_eq hn H (by omega)

/-- Set-family arbitrary-placement anchor sufficiency (`≥` form). -/
theorem isAnchor_of_ncard_ge {n : ℕ} (hn : Fintype.card V = n) {E : Set (Set V)}
    (hE : ∀ T ∈ E, T.ncard = 3) (hedges : (n.choose 3 : ℤ) - n + 5 ≤ E.ncard) : IsAnchor E := by
  obtain ⟨H, rfl, hcard⟩ := exists_hypergraph_coe_edges_eq hE
  rw [isAnchor_image_coe_edges_iff]
  exact isMetricAnchor_of_card_edges_ge hn H (by omega)

/-- Set-family arbitrary-placement anchor theorem (`=` form). -/
theorem isAnchor_of_ncard_eq {n : ℕ} (hn : Fintype.card V = n) {E : Set (Set V)}
    (hE : ∀ T ∈ E, T.ncard = 3) (hedges : (E.ncard : ℤ) = (n.choose 3 : ℤ) - n + 5) :
    IsAnchor E :=
  isAnchor_of_ncard_ge hn hE (by omega)

/-- Set-family arbitrary-placement anchor theorem (`ℕ` form). -/
theorem isAnchor_of_ncard_eq_nat {n : ℕ} (hn : Fintype.card V = n) {E : Set (Set V)}
    (hE : ∀ T ∈ E, T.ncard = 3) (hedges : E.ncard = n.choose 3 + 5 - n) : IsAnchor E := by
  have hbound := le_choose_three_add_five n
  exact isAnchor_of_ncard_eq hn hE (by omega)

/-- Set-family counterpart of Lemma : every family of at least $\binom{n}{3} - n + 5$
three-point subsets has six-point weak clique closure equal to all three-point subsets. -/
theorem weakCliqueClosure_six_eq_all_triangles_of_ncard_ge {n : ℕ} (hn : Fintype.card V = n)
    {E : Set (Set V)} (hE : ∀ T ∈ E, T.ncard = 3)
    (hedges : (n.choose 3 : ℤ) - n + 5 ≤ E.ncard) :
    Set.weakCliqueClosure 3 6 E = {T : Set V | T.Finite ∧ T.ncard = 3} := by
  obtain ⟨H, rfl, hcard⟩ := exists_hypergraph_coe_edges_eq hE
  have hsat : H.IsWeaklyCliqueSaturated 6 :=
    isWeaklyCliqueSaturated_six_of_card_eq hn H (by omega)
  ext T
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun hT ↦ Set.finite_and_ncard_of_mem_weakCliqueClosure
    (by rintro _ ⟨e, he, rfl⟩; exact ⟨Finset.finite_toSet e,
      by rw [Set.ncard_coe_finset, H.edge_card e he]⟩) hT, fun ⟨hfin, hT3⟩ ↦ ?_⟩
  have hcard_f : #hfin.toFinset = 3 := by rw [← Set.ncard_coe_finset, hfin.coe_toFinset, hT3]
  have hmem_cl : hfin.toFinset ∈ (H.weakSatClosure 6).edges := by
    rw [(isWeaklyCliqueSaturated_def 6 H).mp hsat, mem_edges_complete]
    exact hcard_f
  rw [mem_edges_weakSatClosure_iff_coe_mem_weakCliqueClosure, hfin.coe_toFinset] at hmem_cl
  exact hmem_cl

/-- Isometric-to-`ℝ` form of Theorem  (Abstract): if an `n`-point metric space has at
least $\binom{n}{3} - n + 5$ degenerate triangles, it embeds isometrically into `ℝ`. -/
theorem exists_isometry_real_of_card_degenerate_ge {n : ℕ} (hn : Fintype.card V = n)
    (m : MetricSpace V) {E : Set (Set V)} (hE : ∀ T ∈ E, T.ncard = 3)
    (hedges : (n.choose 3 : ℤ) - n + 5 ≤ E.ncard)
    (hdeg : ∀ T ∈ E, @IsDegenerateTriangle V m.toDist T) :
    ∃ f : V → ℝ, @Isometry V ℝ m.toPseudoEMetricSpace inferInstance f :=
  (isAnchor_of_ncard_ge hn hE hedges).exists_isometry_real m hdeg

end ArbitraryPlacement

/-! ### 2. Suitably-Placed Anchor Construction -/

section SuitablyPlaced

variable {V : Type*} [Fintype V]

/-- Weak $K^3_6$-saturation of the three-element transversal star `transversalStar 3 S`
(Lemma ). -/
theorem isWeaklyCliqueSaturated_transversalStar_six {S : Finset V} (hS : #S = 3) :
    (transversalStar 3 S).IsWeaklyCliqueSaturated 6 :=
  isWeaklyCliqueSaturated_transversalStar (by decide) hS

/-- Exact edge count $3\binom{n-2}{2} + 1$ of `transversalStar 3 S` when `#S = 3` and `3 ≤ n`. -/
theorem card_edges_transversalStar_three {n : ℕ} (hn : Fintype.card V = n) (hge : 3 ≤ n)
    {S : Finset V} (hS : #S = 3) :
    #(transversalStar 3 S).edges = 3 * (n - 2).choose 2 + 1 := by
  rw [card_edges_transversalStar, hn, hS, choose_three_sub_choose_sub_three hge]

/-- For `5 ≤ Fintype.card V` and `#S = 3`, `transversalStar 3 S` is a metric anchor. -/
theorem isMetricAnchor_transversalStar_six (hV : 5 ≤ Fintype.card V) {S : Finset V} (hS : #S = 3) :
    IsMetricAnchor (transversalStar 3 S) :=
  isMetricAnchor_of_isWeaklyCliqueSaturated_of_five_le hV
    (isWeaklyCliqueSaturated_transversalStar_six hS)

/-- **Weakly $K^3_6$-Saturated Hypergraph of Size $3\binom{n-2}{2} + 1$** (`4 < n`). -/
theorem exists_isWeaklyCliqueSaturated_six_of_four_lt {n : ℕ} (hn : Fintype.card V = n)
    (hgt : 4 < n) : ∃ H : UniformHypergraph 3 V,
      H.IsWeaklyCliqueSaturated 6 ∧ #H.edges = 3 * (n - 2).choose 2 + 1 := by
  subst hn; exact exists_isWeaklyCliqueSaturated_six_card_edges_eq (by omega)

/-- **Weakly $K^3_6$-Saturated Hypergraph of Size $3\binom{n-2}{2} + 1$** (`5 ≤ n`). -/
theorem exists_isWeaklyCliqueSaturated_six_of_five_le {n : ℕ} (hn : Fintype.card V = n)
    (hge : 5 ≤ n) : ∃ H : UniformHypergraph 3 V,
      H.IsWeaklyCliqueSaturated 6 ∧ #H.edges = 3 * (n - 2).choose 2 + 1 :=
  exists_isWeaklyCliqueSaturated_six_of_four_lt hn (by omega)

/-- **Suitably-Placed Anchor of Size $3\binom{n-2}{2} + 1$** (`5 ≤ n`). -/
theorem exists_isMetricAnchor_of_five_le {n : ℕ} (hn : Fintype.card V = n) (hge : 5 ≤ n) :
    ∃ H : UniformHypergraph 3 V, IsMetricAnchor H ∧ #H.edges = 3 * (n - 2).choose 2 + 1 := by
  obtain ⟨H, hsat, hcard⟩ := exists_isWeaklyCliqueSaturated_six_of_four_lt hn (by omega)
  exact ⟨H, isMetricAnchor_of_isWeaklyCliqueSaturated_of_five_le (hn ▸ hge) hsat, hcard⟩

/-- Set-family suitably-placed anchor theorem (`5 ≤ n`). -/
theorem exists_isAnchor_ncard_eq_of_five_le {n : ℕ} (hn : Fintype.card V = n) (hge : 5 ≤ n) :
    ∃ E : Set (Set V), IsAnchor E ∧ E.ncard = 3 * (n - 2).choose 2 + 1 := by
  obtain ⟨H, hanc, hcard⟩ := exists_isMetricAnchor_of_five_le hn hge
  refine ⟨(fun T : Finset V ↦ (T : Set V)) '' (H.edges : Set (Finset V)),
    isMetricAnchor_iff_isAnchor.mp hanc, ?_⟩
  rw [Set.ncard_image_of_injective _ Finset.coe_injective, Set.ncard_coe_finset, hcard]

/-- Isometric-to-`ℝ` form of Theorem  (Abstract): for every `n ≥ 5`, there is a
family of $3\binom{n-2}{2} + 1$ triangles whose degeneracy in any metric space forces an isometry
into `ℝ`. -/
theorem exists_isometry_real_anchor_of_five_le {n : ℕ} (hn : Fintype.card V = n) (hge : 5 ≤ n) :
    ∃ E : Set (Set V), (∀ T ∈ E, T.ncard = 3) ∧ E.ncard = 3 * (n - 2).choose 2 + 1 ∧
      ∀ (m : MetricSpace V), (∀ T ∈ E, @IsDegenerateTriangle V m.toDist T) →
        ∃ f : V → ℝ, @Isometry V ℝ m.toPseudoEMetricSpace inferInstance f := by
  obtain ⟨E, hanc, hcard⟩ := exists_isAnchor_ncard_eq_of_five_le hn hge
  exact ⟨E, fun T hT ↦ ((isAnchor_iff.mp hanc).1 T hT).2, hcard,
    fun m hdeg ↦ hanc.exists_isometry_real m hdeg⟩

end SuitablyPlaced

/-! ### 3. Concluding Remarks 1–3 and Joint Non-Vacuity Witness -/

section PseudometricAnchors

variable {V : Type*}

/-- A `3`-uniform hypergraph `H` on `V` is a **pseudometric anchor** if, for every axiomatic
pseudometric betweenness `B` on `V` in which all hyperedges of `H` are degenerate for `B`, there
exists a `B`-compatible linear order on `V`. -/
def IsPseudometricAnchor (H : UniformHypergraph 3 V) : Prop :=
  ∀ (B : V → V → V → Prop), IsPseudometricBetweenness B →
    (∀ T ∈ H.edges, IsDegenerateFor B (T : Set V)) →
      ∃ l : LinearOrder V, IsBetweennessLinearOrder B l

/-- Unfolding characterization of `IsPseudometricAnchor`. -/
theorem isPseudometricAnchor_def (H : UniformHypergraph 3 V) :
    IsPseudometricAnchor H ↔ ∀ (B : V → V → V → Prop), IsPseudometricBetweenness B →
      (∀ T ∈ H.edges, IsDegenerateFor B (T : Set V)) →
        ∃ l : LinearOrder V, IsBetweennessLinearOrder B l := Iff.rfl

/-- Explicit rewrite characterization of `IsPseudometricAnchor`. -/
theorem isPseudometricAnchor_iff {H : UniformHypergraph 3 V} :
    IsPseudometricAnchor H ↔ ∀ (B : V → V → V → Prop), IsPseudometricBetweenness B →
      (∀ T ∈ H.edges, IsDegenerateFor B (T : Set V)) →
        ∃ l : LinearOrder V, IsBetweennessLinearOrder B l := Iff.rfl

/-- Upward monotonicity of `IsPseudometricAnchor` with respect to edge inclusion. -/
theorem IsPseudometricAnchor.mono {H₁ H₂ : UniformHypergraph 3 V} (h₁ : IsPseudometricAnchor H₁)
    (hsub : H₁.edges ⊆ H₂.edges) : IsPseudometricAnchor H₂ :=
  fun B hB hdeg ↦ h₁ B hB fun T hT ↦ hdeg T (hsub hT)

/-- Every pseudometric anchor is a metric anchor. -/
theorem IsPseudometricAnchor.isMetricAnchor {H : UniformHypergraph 3 V}
    (h : IsPseudometricAnchor H) : IsMetricAnchor H := by
  rw [isPseudometricAnchor_iff] at h; rw [isMetricAnchor_iff]; intro m hdeg
  obtain ⟨l, hl⟩ := h (@StrictBetween V m.toDist)
    (@instIsPseudometricBetweennessStrictBetween V m)
    (fun T hT ↦ (@isDegenerateTriangle_iff V m.toDist).mp (hdeg T hT))
  rw [isBetweennessLinearOrder_def] at hl
  exact ⟨l, fun r s t hrs hst ↦ hl hrs hst⟩

/-- A family `E : Set (Set V)` is a **pseudometric anchor in `V`** if `E` consists of finite
three-point subsets of `V` and, for every axiomatic pseudometric betweenness `B` on `V` in which all
members of `E` are degenerate for `B`, there exists a `B`-compatible linear order on `V`. -/
def IsPseudometricSetAnchor (E : Set (Set V)) : Prop :=
  (∀ T ∈ E, T.Finite ∧ T.ncard = 3) ∧
    ∀ (B : V → V → V → Prop), IsPseudometricBetweenness B →
      (∀ T ∈ E, IsDegenerateFor B T) →
        ∃ l : LinearOrder V, IsBetweennessLinearOrder B l

/-- Unfolding characterization of `IsPseudometricSetAnchor`. -/
theorem isPseudometricSetAnchor_def (E : Set (Set V)) :
    IsPseudometricSetAnchor E ↔
      (∀ T ∈ E, T.Finite ∧ T.ncard = 3) ∧
        ∀ (B : V → V → V → Prop), IsPseudometricBetweenness B →
          (∀ T ∈ E, IsDegenerateFor B T) →
            ∃ l : LinearOrder V, IsBetweennessLinearOrder B l := Iff.rfl

/-- Explicit rewrite characterization of `IsPseudometricSetAnchor`. -/
theorem isPseudometricSetAnchor_iff {E : Set (Set V)} :
    IsPseudometricSetAnchor E ↔
      (∀ T ∈ E, T.Finite ∧ T.ncard = 3) ∧
        ∀ (B : V → V → V → Prop), IsPseudometricBetweenness B →
          (∀ T ∈ E, IsDegenerateFor B T) →
            ∃ l : LinearOrder V, IsBetweennessLinearOrder B l := Iff.rfl

/-- Upward monotonicity of `IsPseudometricSetAnchor` among families of finite three-point
subsets. -/
theorem IsPseudometricSetAnchor.mono {E₁ E₂ : Set (Set V)} (h₁ : IsPseudometricSetAnchor E₁)
    (hsub : E₁ ⊆ E₂) (hE₂ : ∀ T ∈ E₂, T.Finite ∧ T.ncard = 3) : IsPseudometricSetAnchor E₂ :=
  ⟨hE₂, fun B hB hdeg ↦ h₁.2 B hB fun T hT ↦ hdeg T (hsub hT)⟩

/-- Every pseudometric set-family anchor is a metric set-family anchor. -/
theorem IsPseudometricSetAnchor.isAnchor {E : Set (Set V)} (h : IsPseudometricSetAnchor E) :
    IsAnchor E := by
  rw [isAnchor_iff]
  refine ⟨h.1, fun m hdeg ↦ ?_⟩
  obtain ⟨l, hl⟩ := h.2 (@StrictBetween V m.toDist)
    (@instIsPseudometricBetweennessStrictBetween V m)
    (fun T hT ↦ (@isDegenerateTriangle_iff V m.toDist).mp (hdeg T hT))
  rw [isBetweennessLinearOrder_def] at hl
  exact ⟨l, fun r s t hrs hst ↦ hl hrs hst⟩

/-- Bridge between `IsPseudometricAnchor` and `IsPseudometricSetAnchor` on coerced hyperedge
sets. -/
theorem isPseudometricAnchor_iff_isPseudometricSetAnchor {H : UniformHypergraph 3 V} :
    IsPseudometricAnchor H ↔
      IsPseudometricSetAnchor ((fun T : Finset V ↦ (T : Set V)) '' (H.edges : Set (Finset V))) := by
  rw [isPseudometricAnchor_iff, isPseudometricSetAnchor_iff]
  refine ⟨fun h ↦ ⟨?_, fun B hB hdeg ↦ h B hB fun T hT ↦ hdeg (T : Set V) ⟨T, hT, rfl⟩⟩,
    fun ⟨_, h⟩ B hB hdeg ↦ h B hB ?_⟩
  · rintro _ ⟨T, hT, rfl⟩
    exact ⟨Finset.finite_toSet T, by rw [Set.ncard_coe_finset, H.edge_card T hT]⟩
  · rintro _ ⟨T, hT, rfl⟩; exact hdeg T hT

end PseudometricAnchors

/-- Strict generality of axiomatic pseudometric betweenness over metric spaces, witnessed on
`Fin 6` by `Metric.ptolemyCrossingBetweenness`. -/
theorem exists_nonmetric_isPseudometricBetweenness :
    ∃ B : Fin 6 → Fin 6 → Fin 6 → Prop, IsPseudometricBetweenness B ∧
      ¬ ∃ m : MetricSpace (Fin 6),
          ∀ a b c : Fin 6, @StrictBetween (Fin 6) m.toDist a b c ↔ B a b c :=
  ⟨ptolemyCrossingBetweenness, instIsPseudometricBetweennessPtolemyCrossing,
    not_exists_metricSpace_strictBetween_iff_ptolemyCrossingBetweenness⟩

/-- Pseudometric betweenness extension of Richmond and Richmond's theorem (`5 ≤ ENat.card V`). -/
theorem exists_linearOrder_of_all_triangles_degenerate_pseudometric {V : Type*}
    (B : V → V → V → Prop) [IsPseudometricBetweenness B] (hV : 5 ≤ ENat.card V)
    (hdeg : ∀ T : Set V, T.ncard = 3 → IsDegenerateFor B T) :
    ∃ l : LinearOrder V, IsBetweennessLinearOrder B l :=
  exists_isBetweennessLinearOrder_of_forall_isDegenerateFor hV hdeg

/-- Finite-type specialization of `exists_linearOrder_of_all_triangles_degenerate_pseudometric`. -/
theorem exists_linearOrder_of_all_triangles_degenerate_pseudometric_fintype {V : Type*} [Fintype V]
    (B : V → V → V → Prop) [IsPseudometricBetweenness B] (hV : 5 ≤ Fintype.card V)
    (hdeg : ∀ T : Set V, T.ncard = 3 → IsDegenerateFor B T) :
    ∃ l : LinearOrder V, IsBetweennessLinearOrder B l :=
  exists_isBetweennessLinearOrder_of_fintype hV hdeg

section FinitePseudometricAndRemark2

variable {V : Type*} [Fintype V]

/-- Pseudometric extension of finite closure degeneracy propagation. -/
theorem forall_isDegenerateFor_weakSatClosure_six {B : V → V → V → Prop}
    [IsPseudometricBetweenness B] {H : UniformHypergraph 3 V}
    (hdeg : ∀ T ∈ H.edges, IsDegenerateFor B (T : Set V)) :
    ∀ T ∈ (H.weakSatClosure 6).edges, IsDegenerateFor B (T : Set V) := fun T hT ↦ by
  rw [mem_edges_weakSatClosure_iff_coe_mem_weakCliqueClosure] at hT
  exact forall_isDegenerateFor_weakCliqueClosure
    (by rintro _ ⟨e, he, rfl⟩; exact hdeg e he) (T : Set V) hT

/-- Pseudometric extension of Richmond and Richmond's anchor theorem (`5 ≤ Fintype.card V`). -/
theorem isPseudometricAnchor_complete_of_five_le (hV : 5 ≤ Fintype.card V) :
    IsPseudometricAnchor (complete 3 V) := by
  rw [isPseudometricAnchor_iff]; intro B hB hdeg
  refine exists_isBetweennessLinearOrder_of_fintype hV fun T hT ↦ ?_
  have hfin : T.Finite := Set.toFinite T
  have hcard : #hfin.toFinset = 3 := by rw [← Set.ncard_coe_finset, hfin.coe_toFinset, hT]
  simpa [hfin.coe_toFinset] using hdeg hfin.toFinset (mem_edges_complete.2 hcard)

/-- Pseudometric extension of weak $K^3_6$-saturation-to-anchor for `5 ≤ Fintype.card V`. -/
theorem isPseudometricAnchor_of_isWeaklyCliqueSaturated_of_five_le {H : UniformHypergraph 3 V}
    (hV : 5 ≤ Fintype.card V) (hsat : H.IsWeaklyCliqueSaturated 6) : IsPseudometricAnchor H := by
  rw [isPseudometricAnchor_iff]; intro B hB hdeg
  have hcl : ∀ T ∈ (complete 3 V).edges, IsDegenerateFor B (T : Set V) := by
    rw [← (isWeaklyCliqueSaturated_def 6 H).mp hsat]
    exact forall_isDegenerateFor_weakSatClosure_six hdeg
  exact isPseudometricAnchor_iff.mp (isPseudometricAnchor_complete_of_five_le hV) B hB hcl

/-- Pseudometric extension of weak $K^3_6$-saturation-to-anchor for `Fintype.card V ≠ 4`. -/
theorem isPseudometricAnchor_of_isWeaklyCliqueSaturated_of_card_ne_four {H : UniformHypergraph 3 V}
    (hV : Fintype.card V ≠ 4) (hsat : H.IsWeaklyCliqueSaturated 6) : IsPseudometricAnchor H := by
  rcases (by omega : Fintype.card V ≤ 3 ∨ 5 ≤ Fintype.card V) with hle3 | hge5
  · rw [(isWeaklyCliqueSaturated_of_card_lt_iff (by omega : Fintype.card V < 6)).mp hsat,
      isPseudometricAnchor_iff]
    intro B hB hdeg
    refine exists_isBetweennessLinearOrder_of_card_le_three hle3 fun T hT ↦ ?_
    have hfin : T.Finite := Set.toFinite T
    have hcard : #hfin.toFinset = 3 := by rw [← Set.ncard_coe_finset, hfin.coe_toFinset, hT]
    simpa [hfin.coe_toFinset] using hdeg hfin.toFinset (mem_edges_complete.2 hcard)
  · exact isPseudometricAnchor_of_isWeaklyCliqueSaturated_of_five_le hge5 hsat

/-- Pseudometric extension of the arbitrary-placement anchor theorem (`≥` form). -/
theorem isPseudometricAnchor_of_card_edges_ge {n : ℕ} (hn : Fintype.card V = n)
    (H : UniformHypergraph 3 V) (hedges : (n.choose 3 : ℤ) - n + 5 ≤ #H.edges) :
    IsPseudometricAnchor H := by
  have hmax : #H.edges ≤ n.choose 3 := hn ▸ H.card_edges_le
  exact isPseudometricAnchor_of_isWeaklyCliqueSaturated_of_five_le (by omega)
    (isWeaklyCliqueSaturated_six_of_card_eq hn H hedges)

/-- Pseudometric extension of the arbitrary-placement anchor theorem (`=` form). -/
theorem isPseudometricAnchor_of_card_edges_eq {n : ℕ} (hn : Fintype.card V = n)
    (H : UniformHypergraph 3 V) (hedges : (#H.edges : ℤ) = (n.choose 3 : ℤ) - n + 5) :
    IsPseudometricAnchor H :=
  isPseudometricAnchor_of_card_edges_ge hn H (by omega)

/-- Set-family pseudometric arbitrary-placement anchor sufficiency (`≥` form). -/
theorem isPseudometricSetAnchor_of_ncard_ge {n : ℕ} (hn : Fintype.card V = n) {E : Set (Set V)}
    (hE : ∀ T ∈ E, T.ncard = 3) (hedges : (n.choose 3 : ℤ) - n + 5 ≤ E.ncard) :
    IsPseudometricSetAnchor E := by
  obtain ⟨H, rfl, hcard⟩ := exists_hypergraph_coe_edges_eq hE
  rw [← isPseudometricAnchor_iff_isPseudometricSetAnchor]
  exact isPseudometricAnchor_of_card_edges_ge hn H (by omega)

/-- Set-family pseudometric arbitrary-placement anchor theorem (`=` form). -/
theorem isPseudometricSetAnchor_of_ncard_eq {n : ℕ} (hn : Fintype.card V = n) {E : Set (Set V)}
    (hE : ∀ T ∈ E, T.ncard = 3) (hedges : (E.ncard : ℤ) = (n.choose 3 : ℤ) - n + 5) :
    IsPseudometricSetAnchor E :=
  isPseudometricSetAnchor_of_ncard_ge hn hE (by omega)

/-- Pseudometric extension of the suitably-placed anchor theorem (`5 ≤ n`). -/
theorem exists_isPseudometricAnchor_of_five_le {n : ℕ} (hn : Fintype.card V = n) (hge : 5 ≤ n) :
    ∃ H : UniformHypergraph 3 V,
      IsPseudometricAnchor H ∧ #H.edges = 3 * (n - 2).choose 2 + 1 := by
  obtain ⟨H, hsat, hcard⟩ := exists_isWeaklyCliqueSaturated_six_of_four_lt hn (by omega)
  exact ⟨H, isPseudometricAnchor_of_isWeaklyCliqueSaturated_of_five_le (hn ▸ hge) hsat, hcard⟩

/-- Set-family pseudometric suitably-placed anchor theorem (`5 ≤ n`). -/
theorem exists_isPseudometricSetAnchor_ncard_eq_of_five_le {n : ℕ} (hn : Fintype.card V = n)
    (hge : 5 ≤ n) :
    ∃ E : Set (Set V), IsPseudometricSetAnchor E ∧ E.ncard = 3 * (n - 2).choose 2 + 1 := by
  obtain ⟨H, hanc, hcard⟩ := exists_isPseudometricAnchor_of_five_le hn hge
  refine ⟨(fun T : Finset V ↦ (T : Set V)) '' (H.edges : Set (Finset V)),
    isPseudometricAnchor_iff_isPseudometricSetAnchor.mp hanc, ?_⟩
  rw [Set.ncard_image_of_injective _ Finset.coe_injective, Set.ncard_coe_finset, hcard]

/-- **General $r$-Uniform High-Edge-Count Weak $K^r_k$-Saturation** (`r ≤ k`, Remark 2). -/
theorem isWeaklyCliqueSaturated_of_card_eq {r k n : ℕ} (hn : Fintype.card V = n) (hrk : r ≤ k)
    (H : UniformHypergraph r V) (hedges : (n.choose r : ℤ) - n + k - 1 ≤ #H.edges) :
    H.IsWeaklyCliqueSaturated k := by
  subst hn; exact isWeaklyCliqueSaturated_of_card_edges_ge hrk hedges

/-- Set-family counterpart of Remark 2: every family of `r`-element subsets of an `n`-element type
with at least $\binom{n}{r} - n + k - 1$ members (`r ≤ k`) has `k`-clique weak closure equal to all
`r`-element subsets. -/
theorem weakCliqueClosure_eq_all_r_subsets_of_ncard_ge {r k n : ℕ} (hn : Fintype.card V = n)
    (hrk : r ≤ k) {E : Set (Set V)} (hE : ∀ T ∈ E, T.ncard = r)
    (hedges : (n.choose r : ℤ) - n + k - 1 ≤ E.ncard) :
    Set.weakCliqueClosure r k E = {T : Set V | T.Finite ∧ T.ncard = r} := by
  obtain ⟨H, rfl, hcard⟩ := exists_hypergraph_coe_edges_eq hE
  have hsat : H.IsWeaklyCliqueSaturated k :=
    isWeaklyCliqueSaturated_of_card_eq hn hrk H (by omega)
  ext T
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun hT ↦ Set.finite_and_ncard_of_mem_weakCliqueClosure
    (by rintro _ ⟨e, he, rfl⟩; exact ⟨Finset.finite_toSet e,
      by rw [Set.ncard_coe_finset, H.edge_card e he]⟩) hT, fun ⟨hfin, hTr⟩ ↦ ?_⟩
  have hcard_f : #hfin.toFinset = r := by rw [← Set.ncard_coe_finset, hfin.coe_toFinset, hTr]
  have hmem_cl : hfin.toFinset ∈ (H.weakSatClosure k).edges := by
    rw [(isWeaklyCliqueSaturated_def k H).mp hsat, mem_edges_complete]
    exact hcard_f
  rw [mem_edges_weakSatClosure_iff_coe_mem_weakCliqueClosure, hfin.coe_toFinset] at hmem_cl
  exact hmem_cl

end FinitePseudometricAndRemark2

section MetricHypergraphsRemark3

/-- Vertex deletion `H - v` of an `r`-uniform hypergraph `H` on `V`, restricting to
`{x : V // x ≠ v}`. -/
noncomputable def deleteVertex {r : ℕ} {V : Type*} (H : UniformHypergraph r V) (v : V) :
    UniformHypergraph r {x : V // x ≠ v} where
  edges := @Finset.filter (Finset {x : V // x ≠ v})
    (fun e ↦ e.map ⟨Subtype.val, Subtype.val_injective⟩ ∈ H.edges)
    (Classical.decPred _)
    (@Finset.image (Finset V) (Finset {x : V // x ≠ v}) (Classical.decEq _)
      (fun f ↦ @Finset.subtype V (fun x ↦ x ≠ v) (Classical.decPred _) f) H.edges)
  edge_card _ he := by
    have hmem := ((@mem_filter _ _ (Classical.decPred _) _ _).1 he).2
    simpa using H.edge_card _ hmem

@[simp, grind =]
theorem mem_edges_deleteVertex_iff {r : ℕ} {V : Type*} {H : UniformHypergraph r V} {v : V}
    {e : Finset {x : V // x ≠ v}} :
    e ∈ (deleteVertex H v).edges ↔ e.map ⟨Subtype.val, Subtype.val_injective⟩ ∈ H.edges := by
  refine ⟨fun h ↦ ((@mem_filter _ _ (Classical.decPred _) _ _).1 h).2, fun h ↦ ?_⟩
  refine (@mem_filter _ _ (Classical.decPred _) _ _).2 ⟨?_, h⟩
  refine (@mem_image _ _ (Classical.decEq _) _ _ _).2
    ⟨e.map ⟨Subtype.val, Subtype.val_injective⟩, h, ?_⟩
  ext ⟨x, hxv⟩
  simp only [mem_subtype, mem_map, Function.Embedding.coeFn_mk]
  exact ⟨fun ⟨⟨y, hyv⟩, hy, hyx⟩ ↦
    (Subtype.ext hyx : (⟨y, hyv⟩ : {z : V // z ≠ v}) = ⟨x, hxv⟩) ▸ hy,
    fun hx ↦ ⟨⟨x, hxv⟩, hx, rfl⟩⟩

/-- A `3`-uniform hypergraph `H` on a finite vertex type `V` is **metric** (Beaudou et al. 2013;
Remark 3) if there exists a metric space on `V` whose degenerate triangles are precisely the
hyperedges of `H`. -/
def IsMetricHypergraph {V : Type*} [Fintype V] (H : UniformHypergraph 3 V) : Prop :=
  ∃ m : MetricSpace V, ∀ T ∈ (complete 3 V).edges,
    (@IsDegenerateTriangle V m.toDist (T : Set V) ↔ T ∈ H.edges)

/-- Set-level characterization of `IsMetricHypergraph`. -/
theorem isMetricHypergraph_iff_set {V : Type*} [Fintype V] (H : UniformHypergraph 3 V) :
    IsMetricHypergraph H ↔
      ∃ m : MetricSpace V, ∀ T : Set V, T.ncard = 3 →
        (@IsDegenerateTriangle V m.toDist T ↔ ∃ e ∈ H.edges, (e : Set V) = T) := by
  refine ⟨fun ⟨m, hm⟩ ↦ ⟨m, fun T hT ↦ ?_⟩, fun ⟨m, hm⟩ ↦ ⟨m, fun T hT ↦ ?_⟩⟩
  · have hfin : T.Finite := Set.toFinite T
    have hcard : #hfin.toFinset = 3 := by rw [← Set.ncard_coe_finset, hfin.coe_toFinset, hT]
    have hdeg := hm hfin.toFinset (mem_edges_complete.2 hcard)
    rw [hfin.coe_toFinset] at hdeg
    rw [hdeg]
    exact ⟨fun h ↦ ⟨hfin.toFinset, h, hfin.coe_toFinset⟩,
      fun ⟨e, he, heT⟩ ↦ (Finset.coe_injective (heT.trans hfin.coe_toFinset.symm)) ▸ he⟩
  · have hT3 : (T : Set V).ncard = 3 := by rw [Set.ncard_coe_finset, mem_edges_complete.1 hT]
    rw [hm (T : Set V) hT3]
    exact ⟨fun ⟨e, he, heT⟩ ↦ Finset.coe_injective heT ▸ he, fun h ↦ ⟨T, h, rfl⟩⟩

/-- Independence of `IsMetricHypergraph` from the choice of `[Fintype V]` instance. -/
theorem isMetricHypergraph_congr_fintype {V : Type*} (H : UniformHypergraph 3 V)
    (inst₁ inst₂ : Fintype V) :
    @IsMetricHypergraph V inst₁ H ↔ @IsMetricHypergraph V inst₂ H := by
  rw [@isMetricHypergraph_iff_set V inst₁ H, @isMetricHypergraph_iff_set V inst₂ H]

/-- A `3`-uniform hypergraph `H` on `V` is **minimal non-metric** (Remark 3) if `H` is not metric
and deleting any single vertex yields a metric `3`-uniform hypergraph. -/
def IsMinimalNonMetricHypergraph {V : Type*} [Fintype V] (H : UniformHypergraph 3 V) : Prop :=
  ¬ IsMetricHypergraph H ∧
    ∀ v : V, @IsMetricHypergraph {x : V // x ≠ v}
      (let _ := Classical.decEq V; inferInstance) (deleteVertex H v)

/-- Deleting any vertex from a minimal non-metric `3`-uniform hypergraph yields a metric
`3`-uniform hypergraph, regardless of the `[Fintype {x : V // x ≠ v}]` instance. -/
theorem IsMinimalNonMetricHypergraph.deleteVertex_isMetric {V : Type*} [Fintype V]
    {H : UniformHypergraph 3 V} (h : IsMinimalNonMetricHypergraph H) (v : V)
    [Fintype {x : V // x ≠ v}] : IsMetricHypergraph (deleteVertex H v) :=
  (isMetricHypergraph_congr_fintype (deleteVertex H v) _ _).mp (h.2 v)

/-- **Reformulation of Lemma  (Remark 3)**: every `3`-uniform hypergraph on `6`
vertices with `19` hyperedges is non-metric. -/
theorem not_isMetricHypergraph_of_card_eq_six_of_nineteen {V : Type*} [Fintype V]
    (hV : Fintype.card V = 6) {H : UniformHypergraph 3 V} (hH : #H.edges = 19) :
    ¬ IsMetricHypergraph H := by
  rintro ⟨m, hm⟩
  obtain ⟨_, hall⟩ := @forall_isDegenerateTriangle_of_card_eq_six_of_nineteen V _ m hV H hH
    fun T hT ↦ (hm T (mem_edges_complete.2
      (mem_powersetCard.1 (H.edges_subset_powersetCard hT)).2)).2 hT
  have hle : #(complete 3 V).edges ≤ #H.edges :=
    card_le_card fun T hT ↦ (hm T hT).1 (hall T hT)
  omega

private lemma isMetricHypergraph_complete_of_five {W : Type*} [Fintype W]
    (hW : Fintype.card W = 5) : IsMetricHypergraph (complete 3 W) := by
  classical
  let e : W ≃ Fin 5 := Fintype.equivFinOfCardEq hW
  let mW : MetricSpace W := MetricSpace.induced (fun x : W ↦ ((e x).val : ℝ))
    (fun _ _ h ↦ e.injective (Fin.ext (Nat.cast_injective h))) inferInstance
  refine ⟨mW, fun T hT ↦ ⟨fun _ ↦ hT, fun _ ↦ ?_⟩⟩
  let S : Finset ℕ := T.image fun x : W ↦ (e x).val
  have hS3 : #S = 3 := by
    rw [card_image_of_injective _ fun _ _ h ↦ e.injective (Fin.ext h), mem_edges_complete.1 hT]
  let emb := S.orderEmbOfFin hS3
  have hlt01 : emb 0 < emb 1 := emb.strictMono (by decide)
  have hlt12 : emb 1 < emb 2 := emb.strictMono (by decide)
  have hlt02 : emb 0 < emb 2 := lt_trans hlt01 hlt12
  obtain ⟨p, hpT, hp⟩ := mem_image.1 (S.orderEmbOfFin_mem hS3 0)
  obtain ⟨q, hqT, hq⟩ := mem_image.1 (S.orderEmbOfFin_mem hS3 1)
  obtain ⟨r, hrT, hr⟩ := mem_image.1 (S.orderEmbOfFin_mem hS3 2)
  have hpq : (e p).val < (e q).val := hp.symm ▸ hq.symm ▸ hlt01
  have hqr : (e q).val < (e r).val := hq.symm ▸ hr.symm ▸ hlt12
  have hpq_ne : p ≠ q := fun h ↦ by simp [h] at hpq
  have hqr_ne : q ≠ r := fun h ↦ by simp [h] at hqr
  have hpr_ne : p ≠ r := fun h ↦ by simp [h] at hpq; omega
  have hTset : (T : Set W) = {p, q, r} := by
    have hTfin : T = {p, q, r} := by
      refine (Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_).symm
      · simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      · rw [mem_edges_complete.1 hT, card_insert_of_notMem (by simp [hpq_ne, hpr_ne]),
          card_insert_of_notMem (by simp [hqr_ne]), card_singleton]
    rw [hTfin]
    simp
  rw [hTset, @isDegenerateTriangle_triple_iff W mW p q r hpq_ne hqr_ne hpr_ne]
  left
  rw [@strictBetween_iff W mW.toDist]
  refine ⟨hpq_ne, hqr_ne, hpr_ne, ?_⟩
  change dist ((e p).val : ℝ) ((e q).val : ℝ) + dist ((e q).val : ℝ) ((e r).val : ℝ) =
    dist ((e p).val : ℝ) ((e r).val : ℝ)
  have hpqR : ((e p).val : ℝ) < ((e q).val : ℝ) := Nat.cast_lt.mpr hpq
  have hqrR : ((e q).val : ℝ) < ((e r).val : ℝ) := Nat.cast_lt.mpr hqr
  have hprR : ((e p).val : ℝ) < ((e r).val : ℝ) := lt_trans hpqR hqrR
  rw [Real.dist_eq, Real.dist_eq, Real.dist_eq, abs_of_neg (sub_neg.mpr hpqR),
    abs_of_neg (sub_neg.mpr hqrR), abs_of_neg (sub_neg.mpr hprR)]
  ring

private lemma isMetricHypergraph_erase_of_five {W : Type*} [Fintype W] [DecidableEq W]
    (hW : Fintype.card W = 5) {T₀ : Finset W} (hT₀ : #T₀ = 3) :
    IsMetricHypergraph
      ({ edges := (complete 3 W).edges.erase T₀
         edge_card := fun _ he ↦ (complete 3 W).edge_card _ (mem_of_mem_erase he) } :
        UniformHypergraph 3 W) := by
  classical
  obtain ⟨a, b, c, hab, hac, hbc, hT₀abc⟩ := Finset.card_eq_three.mp hT₀
  have hcompl_card : #(univ \ T₀) = 2 := by
    rw [card_sdiff_of_subset (subset_univ T₀), card_univ, hW, hT₀]
  obtain ⟨d, e, hde, hcompl_de⟩ := Finset.card_eq_two.mp hcompl_card
  have hd_not : d ∉ T₀ := (mem_sdiff.1 (hcompl_de ▸ (by simp : d ∈ ({d, e} : Finset W)))).2
  have he_not : e ∉ T₀ := (mem_sdiff.1 (hcompl_de ▸ (by simp : e ∈ ({d, e} : Finset W)))).2
  have ha_mem : a ∈ T₀ := hT₀abc ▸ by simp
  have hb_mem : b ∈ T₀ := hT₀abc ▸ by simp
  have hc_mem : c ∈ T₀ := hT₀abc ▸ by simp
  let f : Fin 5 → W | 0 => a | 1 => b | 2 => d | 3 => e | 4 => c
  have hf_inj : Function.Injective f := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [f]
  let φ : Fin 5 ≃ W := Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).2 ⟨hf_inj, by rw [Fintype.card_fin, hW]⟩)
  let mW : MetricSpace W := MetricSpace.induced φ.symm φ.symm.injective
    (sharpnessGraphMetricSpace 5 (by decide))
  refine ⟨mW, fun T hT ↦ ?_⟩
  let S : Finset (Fin 5) := T.map φ.symm.toEmbedding
  have hS3 : #S = 3 := by rw [Finset.card_map, mem_edges_complete.1 hT]
  have hdeg_iff : @IsDegenerateTriangle W mW.toDist (T : Set W) ↔
      @IsDegenerateTriangle (Fin 5) (sharpnessGraphMetricSpace 5 (by decide)).toDist
        (S : Set (Fin 5)) := by
    have hsb : ∀ x y z : W, @StrictBetween W mW.toDist x y z ↔
        @StrictBetween (Fin 5) (sharpnessGraphMetricSpace 5 (by decide)).toDist
          (φ.symm x) (φ.symm y) (φ.symm z) := fun x y z ↦ by
      rw [@strictBetween_iff W mW.toDist,
        @strictBetween_iff (Fin 5) (sharpnessGraphMetricSpace 5 (by decide)).toDist,
        φ.symm.injective.ne_iff, φ.symm.injective.ne_iff, φ.symm.injective.ne_iff]; rfl
    have himgS : (S : Set (Fin 5)) = φ.symm '' (T : Set W) := by ext u; simp [S]
    rw [@isDegenerateTriangle_iff W mW.toDist, isDegenerateFor_def,
      @isDegenerateTriangle_iff (Fin 5) (sharpnessGraphMetricSpace 5 (by decide)).toDist,
      isDegenerateFor_def, himgS]
    refine ⟨fun ⟨x, y, z, hxyz, hrel⟩ ↦ ⟨φ.symm x, φ.symm y, φ.symm z, ?_, (hsb x y z).1 hrel⟩,
      fun ⟨u, v, w, huvw, hrel⟩ ↦
        ⟨φ u, φ v, φ w, ?_, (hsb (φ u) (φ v) (φ w)).2 (by simpa using hrel)⟩⟩
    · rw [hxyz]; ext u; simp
    · apply φ.symm.injective.image_injective; rw [huvw]; ext u; simp
  rw [hdeg_iff, mem_erase, and_iff_left hT, ← not_iff_not,
    not_isDegenerateTriangle_sharpnessGraph_iff (by decide) hS3, not_ne_iff]
  have hT₀_img : T₀ = ({0, 1, 4} : Finset (Fin 5)).map φ.toEmbedding := by
    rw [hT₀abc]; ext x; simp only [mem_map, mem_insert, mem_singleton, Function.Embedding.coeFn_mk]
    change (x = a ∨ x = b ∨ x = c) ↔ ∃ y : Fin 5, (y = 0 ∨ y = 1 ∨ y = 4) ∧ f y = x
    refine ⟨?_, ?_⟩
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, Or.inl rfl, rfl⟩
      · exact ⟨1, Or.inr (Or.inl rfl), rfl⟩
      · exact ⟨4, Or.inr (Or.inr rfl), rfl⟩
    · rintro ⟨y, rfl | rfl | rfl, rfl⟩ <;> simp [f]
  refine ⟨fun ⟨i, hi4, hSi⟩ ↦ ?_, fun hTT₀ ↦ ⟨4, by decide, ?_⟩⟩
  · have hi_eq : i = 4 := Fin.ext (by omega)
    subst hi_eq; rw [hT₀_img]; ext x
    have hxS : x ∈ T ↔ φ.symm x ∈ S := by simp [S]
    rw [hxS, hSi]
    simp [φ.symm_apply_eq]
  · ext y; simp [S, hTT₀, hT₀_img]

private lemma deleteVertex_cases_of_card_eq_six_of_nineteen {V : Type*} [Fintype V] [DecidableEq V]
    (hV : Fintype.card V = 6) {H : UniformHypergraph 3 V} (hH : #H.edges = 19) (v : V) :
    deleteVertex H v = complete 3 {x : V // x ≠ v} ∨
      ∃ T₀' : Finset {x : V // x ≠ v}, #T₀' = 3 ∧
        deleteVertex H v =
          { edges := (complete 3 {x : V // x ≠ v}).edges.erase T₀'
            edge_card := fun _ he ↦
              (complete 3 {x : V // x ≠ v}).edge_card _ (mem_of_mem_erase he) } := by
  classical
  have hsdiff : #((complete 3 V).edges \ H.edges) = 1 := by
    have hcomplete_eq : (complete 3 V).edges = univ.powersetCard 3 := by
      ext e; simp [mem_edges_complete]
    rw [hcomplete_eq, card_sdiff_of_subset H.edges_subset_powersetCard,
      card_powersetCard, card_univ, hV, hH]; decide
  obtain ⟨T₀, hT₀_eq⟩ := Finset.card_eq_one.mp hsdiff
  have hT₀_mem : T₀ ∈ (complete 3 V).edges \ H.edges := hT₀_eq ▸ mem_singleton_self T₀
  have hT₀_card : #T₀ = 3 := mem_edges_complete.1 (mem_sdiff.1 hT₀_mem).1
  have hmem_H : ∀ T : Finset V, #T = 3 → (T ∈ H.edges ↔ T ≠ T₀) := by
    intro T hT
    refine ⟨fun hTH hEq ↦ (mem_sdiff.1 hT₀_mem).2 (hEq ▸ hTH), fun hne ↦ ?_⟩
    by_contra hnotH
    have hmem : T ∈ (complete 3 V).edges \ H.edges :=
      mem_sdiff.2 ⟨mem_edges_complete.2 hT, hnotH⟩
    rw [hT₀_eq, mem_singleton] at hmem; exact hne hmem
  by_cases hv : v ∈ T₀
  · left; ext e
    rw [mem_edges_deleteVertex_iff, mem_edges_complete]
    refine ⟨fun h ↦ by simpa using H.edge_card _ h, fun he ↦ ?_⟩
    rw [hmem_H _ (by simpa using he)]
    intro hmap
    rcases mem_map.1 (hmap ▸ hv) with ⟨⟨x, hxv⟩, _, hxeq⟩
    exact hxv hxeq
  · right
    have hsubT₀ : ∀ x ∈ T₀, x ≠ v := fun x hx hxv ↦ hv (hxv ▸ hx)
    let emb : {y : V // y ∈ T₀} ↪ {z : V // z ≠ v} :=
      ⟨fun x ↦ ⟨x.1, hsubT₀ x.1 x.2⟩,
        fun a b h ↦ Subtype.ext (congrArg (Subtype.val : {z : V // z ≠ v} → V) h)⟩
    let T₀' : Finset {x : V // x ≠ v} := T₀.attach.map emb
    have hT₀'map : T₀'.map ⟨Subtype.val, Subtype.val_injective⟩ = T₀ := by
      ext x
      simp only [T₀', emb, mem_map, mem_attach, true_and, Subtype.exists,
        Function.Embedding.coeFn_mk]
      refine ⟨?_, fun hxT₀ ↦ ⟨x, hsubT₀ x hxT₀, ⟨x, hxT₀, rfl⟩, rfl⟩⟩
      rintro ⟨y, hyv, ⟨a, haT₀, ha_eq⟩, hyx⟩
      have hay : a = y := congrArg Subtype.val ha_eq
      subst hay hyx; exact haT₀
    refine ⟨T₀', by rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩,
      hT₀'map, hT₀_card], ?_⟩
    ext e
    rw [mem_edges_deleteVertex_iff, mem_erase, mem_edges_complete]
    refine ⟨fun heH ↦ ⟨fun heT₀' ↦ ((hmem_H _ (by simpa using H.edge_card _ heH)).1 heH)
      (heT₀' ▸ hT₀'map), by simpa using H.edge_card _ heH⟩, fun ⟨hne, he3⟩ ↦ ?_⟩
    rw [hmem_H _ (by simpa using he3)]
    intro hmap_eq
    exact hne (Finset.map_injective ⟨Subtype.val,
      Subtype.val_injective⟩ (hmap_eq.trans hT₀'map.symm))

/-- When `Fintype.card V = 6` and `#H.edges = 19`, deleting any vertex `v : V` produces a
`5`-vertex `3`-uniform hypergraph with `10` or `9` hyperedges (Remark 3). -/
theorem card_edges_deleteVertex_of_card_eq_six_of_nineteen {V : Type*} [Fintype V]
    (hV : Fintype.card V = 6) {H : UniformHypergraph 3 V} (hH : #H.edges = 19) (v : V) :
    #(deleteVertex H v).edges = 10 ∨ #(deleteVertex H v).edges = 9 := by
  classical
  have hV' : Fintype.card {x : V // x ≠ v} = 5 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq v, hV]
  rcases deleteVertex_cases_of_card_eq_six_of_nineteen hV hH v with hEq | ⟨T₀', hT₀', hEq⟩
  · left; rw [hEq, card_edges_complete, hV']; decide
  · right; rw [hEq]
    have hmem : T₀' ∈ (complete 3 {x : V // x ≠ v}).edges := mem_edges_complete.2 hT₀'
    change #((complete 3 {x : V // x ≠ v}).edges.erase T₀') = 9
    rw [card_erase_of_mem hmem, card_edges_complete, hV']; decide

/-- **Minimal Non-Metricity of the `6`-Vertex `19`-Edge Hypergraph (Remark 3)**: every `3`-uniform
hypergraph on `6` vertices with `19` hyperedges is non-metric, while deleting any vertex leaves a
`5`-vertex hypergraph with `10` or `9` hyperedges, both of which are metric. -/
theorem isMinimalNonMetricHypergraph_of_card_eq_six_of_nineteen {V : Type*} [Fintype V]
    (hV : Fintype.card V = 6) {H : UniformHypergraph 3 V} (hH : #H.edges = 19) :
    IsMinimalNonMetricHypergraph H := by
  classical
  refine ⟨not_isMetricHypergraph_of_card_eq_six_of_nineteen hV hH, fun v ↦ ?_⟩
  rw [isMetricHypergraph_congr_fintype (deleteVertex H v) _ (Subtype.fintype (fun x ↦ x ≠ v))]
  have hV' : Fintype.card {x : V // x ≠ v} = 5 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq v, hV]
  rcases deleteVertex_cases_of_card_eq_six_of_nineteen hV hH v with hEq | ⟨T₀', hT₀', hEq⟩
  · rw [hEq]; exact isMetricHypergraph_complete_of_five hV'
  · rw [hEq]; exact isMetricHypergraph_erase_of_five hV' hT₀'

end MetricHypergraphsRemark3

/-! #### Joint intended-domain non-vacuity sanity check on `Fin 7` (`31 < 33 < 35`) -/

section NonVacuityWitness

/-- Explicit `3`-uniform transversal-star hypergraph on `Fin 7` with core `{0, 1, 2}` and `31`
hyperedges (`31 < 33 = 7.choose 3 - 7 + 5 < 35 = 7.choose 3`). -/
noncomputable def fin7StarAnchor : UniformHypergraph 3 (Fin 7) :=
  transversalStar 3 ({0, 1, 2} : Finset (Fin 7))

/-- `fin7StarAnchor` has `31` hyperedges. -/
theorem card_edges_fin7StarAnchor : #fin7StarAnchor.edges = 31 := by
  have hcore : #({0, 1, 2} : Finset (Fin 7)) = 3 := by decide
  rw [fin7StarAnchor, card_edges_transversalStar, Fintype.card_fin, hcore]; decide

/-- `fin7StarAnchor` is both a pseudometric anchor and a metric anchor on `Fin 7`. -/
theorem isPseudometricAnchor_fin7StarAnchor :
    IsPseudometricAnchor fin7StarAnchor ∧ IsMetricAnchor fin7StarAnchor := by
  have hsat : fin7StarAnchor.IsWeaklyCliqueSaturated 6 :=
    isWeaklyCliqueSaturated_transversalStar_six (by decide)
  have hpseudo : IsPseudometricAnchor fin7StarAnchor :=
    isPseudometricAnchor_of_isWeaklyCliqueSaturated_of_five_le
      (by rw [Fintype.card_fin]; decide) hsat
  exact ⟨hpseudo, hpseudo.isMetricAnchor⟩

/-- Concrete `6`-vertex `19`-edge witness: `fin6CompleteEraseOne` is minimal non-metric. -/
theorem isMinimalNonMetricHypergraph_fin6CompleteEraseOne :
    IsMinimalNonMetricHypergraph fin6CompleteEraseOne :=
  isMinimalNonMetricHypergraph_of_card_eq_six_of_nineteen (Fintype.card_fin 6)
    card_edges_fin6CompleteEraseOne

/-- Concrete line metric space on `Fin 7` induced by `i ↦ (i : ℝ)`. -/
@[instance_reducible]
def fin7LineMetricSpace : MetricSpace (Fin 7) :=
  MetricSpace.induced (fun i : Fin 7 ↦ (i.val : ℝ))
    (fun _ _ h ↦ Fin.ext (Nat.cast_injective h)) inferInstance

/-- Joint intended-domain non-vacuity witness on `Fin 7` (`31 < 33 < 35`): `fin7StarAnchor` is a
`31`-edge pseudometric and metric anchor realized in `fin7LineMetricSpace` with the canonical
linear order on `Fin 7`. -/
theorem fin7StarAnchor_nonvacuity :
    #fin7StarAnchor.edges = 31 ∧ 31 < Nat.choose 7 3 - 7 + 5 ∧
      Nat.choose 7 3 - 7 + 5 < Nat.choose 7 3 ∧ IsPseudometricAnchor fin7StarAnchor ∧
      IsMetricAnchor fin7StarAnchor ∧
      (∀ T ∈ fin7StarAnchor.edges,
        @IsDegenerateTriangle (Fin 7) fin7LineMetricSpace.toDist (T : Set (Fin 7))) ∧
      ∀ r s t : Fin 7, r < s → s < t →
        @StrictBetween (Fin 7) fin7LineMetricSpace.toDist r s t := by
  have hcompat : ∀ r s t : Fin 7, r < s → s < t →
      @StrictBetween (Fin 7) fin7LineMetricSpace.toDist r s t := by
    intro r s t hrs hst
    have hrsR : (r.val : ℝ) < (s.val : ℝ) := Nat.cast_lt.mpr hrs
    have hstR : (s.val : ℝ) < (t.val : ℝ) := Nat.cast_lt.mpr hst
    have hrtR : (r.val : ℝ) < (t.val : ℝ) := lt_trans hrsR hstR
    rw [@strictBetween_iff (Fin 7) fin7LineMetricSpace.toDist]
    refine ⟨ne_of_lt hrs, ne_of_lt hst, ne_of_lt (lt_trans hrs hst), ?_⟩
    change dist (r.val : ℝ) (s.val : ℝ) + dist (s.val : ℝ) (t.val : ℝ) =
      dist (r.val : ℝ) (t.val : ℝ)
    rw [Real.dist_eq, Real.dist_eq, Real.dist_eq, abs_of_neg (sub_neg.mpr hrsR),
      abs_of_neg (sub_neg.mpr hstR), abs_of_neg (sub_neg.mpr hrtR)]
    ring
  have hdeg : ∀ T ∈ fin7StarAnchor.edges,
      @IsDegenerateTriangle (Fin 7) fin7LineMetricSpace.toDist (T : Set (Fin 7)) :=
    fun T hT ↦ @forall_isDegenerateTriangle_of_exists_linearOrder (Fin 7) fin7LineMetricSpace
      ⟨inferInstance, hcompat⟩ (T : Set (Fin 7))
      (by rw [Set.ncard_coe_finset, fin7StarAnchor.edge_card T hT])
  exact ⟨card_edges_fin7StarAnchor, by decide, by decide, isPseudometricAnchor_fin7StarAnchor.1,
    isPseudometricAnchor_fin7StarAnchor.2, hdeg, hcompat⟩

end NonVacuityWitness

end Papers.arxiv_2209_14361
