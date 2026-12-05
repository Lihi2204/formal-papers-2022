module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donald Saari, "Inherent Symmetries of
   graphs, paths, and Traveling Salesperson Problems", arXiv:2204.11987 (v1),
   https://arxiv.org/abs/2204.11987. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_11987.AsymmetricExcess

/-!
# Orthogonal Decomposition of $\mathbb{G}_A^n$, Borda Scores, and Closed-Path Equivalence

This module formalizes the orthogonal projection decomposition
$\mathbb{G}_A^n = \mathbb{ST}_A^n \oplus \mathbb{C}_A^n$, walk-length splitting, Borda-score
formulas, and closed-path equivalence from Sections 2.1–2.2 of Donald Saari, *Inherent Symmetries
of graphs, paths, and Traveling Salesperson Problems* (`arXiv:2204.11987v1`, under standard Lean
axioms).

## Main declarations

- **Orthogonal projections and walk splitting**: `cpiPartA`, `cyclicPartA`,
  `stronglyTransitiveSubmodule_inf_cyclicSubmoduleA`,
  `stronglyTransitiveSubmodule_sup_cyclicSubmoduleA`, `cpiPartA_add_cyclicPartA`,
  `skewEdge_decomposition_unique`, `walkLength_eq_cyclicPartA_add_cpiPartA`,
  `walkLength_closed_eq_cyclicPartA`, `walkLength_reverse_cyclicPartA`.
- **Borda scores and projection formulas**: `bordaScoreA`, `sum_bordaScoreA_eq_zero`,
  `cpiPartA_eq_edgeVec_bordaScoreA`, `cpiPartA_apply`, `cyclicPartA_eq_sub`,
  `bordaScoreA_cyclicPartA_eq_zero`, `mem_cyclicSubmoduleA_iff_bordaScoreA_eq_zero`.
- **Closed-path equivalence**: `ClosedPathEquivA`, `equivalence_closedPathEquivA`,
  `closedPathEquivA_iff_sub_mem`, `closedPathEquivA_class_eq`,
  `literal_defAEquivalence_counterexample_fin3`.

## Source correspondence

Corresponding results in `main.tex` (`arXiv:2204.11987v1`):
-  (L343–347): `stronglyTransitiveSubmodule_inf_cyclicSubmoduleA`,
  `stronglyTransitiveSubmodule_sup_cyclicSubmoduleA`, `cpiPartA_add_cyclicPartA`,
  `skewEdge_decomposition_unique`, `walkLength_closed_eq_cyclicPartA`.
-  (L451) and reversal corollary (L470):
  `walkLength_eq_cyclicPartA_add_cpiPartA`, `walkLength_reverse_cyclicPartA`.
-  (L489–493) and  (L498–503): `bordaScoreA`,
  `sum_bordaScoreA_eq_zero`, `cpiPartA_apply`, `cyclicPartA_eq_sub`,
  `bordaScoreA_cyclicPartA_eq_zero`, `mem_cyclicSubmoduleA_iff_bordaScoreA_eq_zero`.
-  (L820) and  (L822–823): `ClosedPathEquivA`,
  `equivalence_closedPathEquivA`, `closedPathEquivA_iff_sub_mem`, `closedPathEquivA_class_eq`.

## Formalization Notes

 (L820) writes $\mathcal{G}^n_{A,1,\mathrm{cpi}} =
\mathcal{G}^n_{A,2,\mathrm{cpi}}$ instead of $\mathcal{G}^n_{A,1,\mathrm{cyclic}} =
\mathcal{G}^n_{A,2,\mathrm{cyclic}}$, which would disagree with  (L822–823) and
its proof (L2580). Formalized via `ClosedPathEquivA` using `cyclicPartA`, with counterexample
`literal_defAEquivalence_counterexample_fin3`.
-/

public section

namespace Papers.arxiv_2204_11987

open WeightedGraph
open scoped InnerProductSpace

/-! ### Orthogonal Decomposition and Walk Lengths -/

section Decomposition

/-- Orthogonal projection onto `stronglyTransitiveSubmodule V` ($\mathcal{G}^n_{A, \mathrm{cpi}}$).
-/
noncomputable def cpiPartA (V : Type*) [Fintype V] :
    EuclideanSpace ℝ (V × V) →L[ℝ] stronglyTransitiveSubmodule V :=
  (stronglyTransitiveSubmodule V).starProjection.codRestrict
    (stronglyTransitiveSubmodule V) (Submodule.starProjection_apply_mem _)

/-- Orthogonal projection onto `cyclicSubmoduleA V` ($\mathcal{G}^n_{A, \mathrm{cyclic}}$). -/
noncomputable def cyclicPartA (V : Type*) [Fintype V] :
    EuclideanSpace ℝ (V × V) →L[ℝ] cyclicSubmoduleA V :=
  (cyclicSubmoduleA V).starProjection.codRestrict _ (Submodule.starProjection_apply_mem _)

variable {V : Type*} [Fintype V]

/-- Direct-sum intersection: $\mathbb{ST}_A^n \cap \mathbb{C}_A^n = \{0\}$. -/
theorem stronglyTransitiveSubmodule_inf_cyclicSubmoduleA :
    stronglyTransitiveSubmodule V ⊓ cyclicSubmoduleA V = ⊥ := by
  rw [cyclicSubmoduleA_def, ← inf_assoc,
    (Submodule.orthogonal_disjoint (stronglyTransitiveSubmodule V)).eq_bot, bot_inf_eq]

/-- Direct-sum span: $\mathbb{ST}_A^n + \mathbb{C}_A^n = \mathbb{G}_A^n$. -/
theorem stronglyTransitiveSubmodule_sup_cyclicSubmoduleA :
    stronglyTransitiveSubmodule V ⊔ cyclicSubmoduleA V = skewEdgeSubmodule V :=
  Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection
    (stronglyTransitiveSubmodule_le_skewEdgeSubmodule (V := V))

lemma coe_cpiPartA_eq_starProjection (p : EuclideanSpace ℝ (V × V)) :
    (cpiPartA V p : EuclideanSpace ℝ (V × V)) =
      (stronglyTransitiveSubmodule V).starProjection p := by dsimp [cpiPartA]
lemma coe_cyclicPartA_eq_starProjection (p : EuclideanSpace ℝ (V × V)) :
    (cyclicPartA V p : EuclideanSpace ℝ (V × V)) = (cyclicSubmoduleA V).starProjection p := by
  dsimp [cyclicPartA]
lemma cpiPartA_of_mem_stronglyTransitive {s : EuclideanSpace ℝ (V × V)}
    (hs : s ∈ stronglyTransitiveSubmodule V) : (cpiPartA V s : EuclideanSpace ℝ (V × V)) = s :=
  (coe_cpiPartA_eq_starProjection s).trans (Submodule.starProjection_eq_self_iff.mpr hs)
lemma cyclicPartA_of_mem_stronglyTransitive {s : EuclideanSpace ℝ (V × V)}
    (hs : s ∈ stronglyTransitiveSubmodule V) :
    (cyclicPartA V s : EuclideanSpace ℝ (V × V)) = 0 := by
  rw [coe_cyclicPartA_eq_starProjection, Submodule.starProjection_apply_eq_zero_iff]
  exact fun _ hw ↦ (real_inner_comm _ _).trans (hw.1 s hs)
lemma cpiPartA_of_mem_cyclic {c : EuclideanSpace ℝ (V × V)} (hc : c ∈ cyclicSubmoduleA V) :
    (cpiPartA V c : EuclideanSpace ℝ (V × V)) = 0 := by
  rw [coe_cpiPartA_eq_starProjection, Submodule.starProjection_apply_eq_zero_iff]; exact hc.1
lemma cyclicPartA_of_mem_cyclic {c : EuclideanSpace ℝ (V × V)} (hc : c ∈ cyclicSubmoduleA V) :
    (cyclicPartA V c : EuclideanSpace ℝ (V × V)) = c :=
  (coe_cyclicPartA_eq_starProjection c).trans (Submodule.starProjection_eq_self_iff.mpr hc)

/-- Orthogonal decomposition $\mathcal{G}_A^n = \mathcal{G}_{A, \mathrm{cpi}}^n +
\mathcal{G}_{A, \mathrm{cyclic}}^n$ for $p \in \mathbb{G}_A^n$. -/
theorem cpiPartA_add_cyclicPartA {p : EuclideanSpace ℝ (V × V)} (hp : p ∈ skewEdgeSubmodule V) :
    (cpiPartA V p : EuclideanSpace ℝ (V × V)) +
      (cyclicPartA V p : EuclideanSpace ℝ (V × V)) = p := by
  have hcyc : (cyclicPartA V p : EuclideanSpace ℝ (V × V)) =
      p - (cpiPartA V p : EuclideanSpace ℝ (V × V)) :=
    (coe_cyclicPartA_eq_starProjection p).trans <|
      Submodule.eq_starProjection_of_mem_of_inner_eq_zero
        ⟨(stronglyTransitiveSubmodule V).sub_starProjection_mem_orthogonal p,
          Submodule.sub_mem _ hp (cpiPartA V p).2.1⟩
        fun _ hw ↦ by rw [sub_sub_cancel]; exact hw.1 _ (cpiPartA V p).2
  rw [hcyc, add_sub_cancel]

/-- Uniqueness of the decomposition into strongly transitive and cyclic parts. -/
theorem skewEdge_decomposition_unique {p s c : EuclideanSpace ℝ (V × V)}
    (hs : s ∈ stronglyTransitiveSubmodule V) (hc : c ∈ cyclicSubmoduleA V) (hsum : s + c = p) :
    s = (cpiPartA V p : EuclideanSpace ℝ (V × V)) ∧
      c = (cyclicPartA V p : EuclideanSpace ℝ (V × V)) := by
  have hp := hsum ▸ Submodule.add_mem _ (stronglyTransitiveSubmodule_le_skewEdgeSubmodule hs) hc.2
  have hdiff : s - (cpiPartA V p : EuclideanSpace ℝ (V × V)) =
      (cyclicPartA V p : EuclideanSpace ℝ (V × V)) - c := by
    rw [sub_eq_sub_iff_add_eq_add, hsum, add_comm, cpiPartA_add_cyclicPartA hp]
  have hbot : s - (cpiPartA V p : EuclideanSpace ℝ (V × V)) ∈
      stronglyTransitiveSubmodule V ⊓ cyclicSubmoduleA V :=
    ⟨Submodule.sub_mem _ hs (cpiPartA V p).2, hdiff ▸ Submodule.sub_mem _ (cyclicPartA V p).2 hc⟩
  rw [stronglyTransitiveSubmodule_inf_cyclicSubmoduleA, Submodule.mem_bot] at hbot
  exact ⟨sub_eq_zero.mp hbot, (sub_eq_zero.mp (hdiff.symm.trans hbot)).symm⟩

/-- Every walk in $p \in \mathbb{G}_A^n$ has weighted length equal to its cyclic walk length plus
the direct strongly transitive arc `(cpiPartA V p) (j, k)`. -/
theorem walkLength_eq_cyclicPartA_add_cpiPartA {p : EuclideanSpace ℝ (V × V)}
    (hp : p ∈ skewEdgeSubmodule V) {j k : V} (q : (⊤ : SimpleGraph V).Walk j k) :
    walkLength (fun a b ↦ p (a, b)) q =
      walkLength (fun a b ↦ (cyclicPartA V p : EuclideanSpace ℝ (V × V)) (a, b)) q +
        (cpiPartA V p : EuclideanSpace ℝ (V × V)) (j, k) := by
  have hfn : (fun a b ↦ p (a, b)) = (fun a b ↦ (cpiPartA V p : EuclideanSpace ℝ (V × V)) (a, b)) +
      fun a b ↦ (cyclicPartA V p : EuclideanSpace ℝ (V × V)) (a, b) := by
    ext a b; exact congrArg (· (a, b)) (cpiPartA_add_cyclicPartA hp).symm
  rw [hfn, walkLength_add, walkLength_eq_of_mem_stronglyTransitive (cpiPartA V p).2 q, add_comm]

/-- Every closed walk in $p \in \mathbb{G}_A^n$ has the same length in `cyclicPartA V p`. -/
theorem walkLength_closed_eq_cyclicPartA {p : EuclideanSpace ℝ (V × V)}
    (hp : p ∈ skewEdgeSubmodule V) {u : V} (c : (⊤ : SimpleGraph V).Walk u u) :
    walkLength (fun i j ↦ p (i, j)) c =
      walkLength (fun i j ↦ (cyclicPartA V p : EuclideanSpace ℝ (V × V)) (i, j)) c := by
  rw [walkLength_eq_cyclicPartA_add_cpiPartA hp c,
    mem_skewEdgeSubmodule_diag_eq_zero (cpiPartA V p).2.1 u, add_zero]

/-- Reversing a walk negates its weighted length in `cyclicPartA V p`. -/
theorem walkLength_reverse_cyclicPartA (p : EuclideanSpace ℝ (V × V)) {G : SimpleGraph V}
    {j k : V} (q : G.Walk j k) :
    walkLength (fun a b ↦ (cyclicPartA V p : EuclideanSpace ℝ (V × V)) (a, b)) q.reverse =
      -walkLength (fun a b ↦ (cyclicPartA V p : EuclideanSpace ℝ (V × V)) (a, b)) q :=
  walkLength_reverse_of_isSkew (isSkewEdgeField_curry_of_mem (cyclicPartA V p).2.2) q

end Decomposition

/-! ### Borda Scores and Explicit Projection Formulas -/

section BordaComputation
variable {V : Type*} [Fintype V]

/-- Asymmetric Borda score $\mathcal{S}_A(j) = \frac{1}{|V|} \sum_{k \in V} w(j, k)$. -/
@[expose] noncomputable def bordaScoreA (w : V → V → ℝ) (j : V) : ℝ :=
  (1 / (Fintype.card V : ℝ)) * ∑ k : V, w j k
lemma bordaScoreA_def (w : V → V → ℝ) (j : V) :
    bordaScoreA w j = (1 / (Fintype.card V : ℝ)) * ∑ k : V, w j k := rfl

/-- For every skew-symmetric edge field, the Borda scores sum to zero. -/
theorem sum_bordaScoreA_eq_zero {w : V → V → ℝ} (hw : IsSkewEdgeField w) :
    ∑ j : V, bordaScoreA w j = 0 := by
  have hsum : ∑ j : V, ∑ k : V, w j k = -∑ j : V, ∑ k : V, w j k := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ ↦ hw j k
  simp only [bordaScoreA_def, ← Finset.mul_sum, show ∑ j : V, ∑ k : V, w j k = 0 by linarith,
    mul_zero]

private lemma sum_mul_diff_of_row_col (w : V → V → ℝ) (s α : V → ℝ) (n : ℝ)
    (hrow : ∀ i, ∑ j, w i j = n * s i) (hcol : ∀ j, ∑ i, w i j = -(n * s j)) :
    ∑ i : V, ∑ j : V, w i j * (α i - α j) = 2 * (n * ∑ i : V, α i * s i) := by
  have h1 : ∑ i : V, ∑ j : V, w i j * α i = n * ∑ i : V, α i * s i := by
    simp_rw [← Finset.sum_mul, hrow, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 : ∑ i : V, ∑ j : V, w i j * α j = -(n * ∑ j : V, α j * s j) := by
    rw [Finset.sum_comm]; simp_rw [← Finset.sum_mul, hcol, Finset.mul_sum]
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hs : ∑ i : V, ∑ j : V, w i j * (α i - α j) =
      (∑ i : V, ∑ j : V, w i j * α i) - ∑ i : V, ∑ j : V, w i j * α j := by
    simp_rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hs, h1, h2]; ring

/-- Formula for `cpiPartA V p` as pairwise differences of Borda scores. -/
theorem cpiPartA_eq_edgeVec_bordaScoreA {p : EuclideanSpace ℝ (V × V)}
    (hp : p ∈ skewEdgeSubmodule V) : (cpiPartA V p : EuclideanSpace ℝ (V × V)) =
      edgeVec (fun i j ↦ bordaScoreA (fun a b ↦ p (a, b)) i -
        bordaScoreA (fun a b ↦ p (a, b)) j) := by
  by_cases hV : Nonempty V
  · obtain ⟨v₀⟩ := hV
    let s := bordaScoreA (fun a b ↦ p (a, b))
    let v : EuclideanSpace ℝ (V × V) := edgeVec (fun i j ↦ s i - s j)
    have hv : v ∈ stronglyTransitiveSubmodule V :=
      ⟨edgeVec_mem_skewEdgeSubmodule fun _ _ ↦ by ring,
        fun _ _ _ ↦ by dsimp only [v]; simp only [edgeVec_apply]; ring⟩
    have hs : ∑ i : V, s i = 0 := sum_bordaScoreA_eq_zero (isSkewEdgeField_curry_of_mem hp)
    have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (@Fintype.card_ne_zero V _ ⟨v₀⟩)
    have hns : ∀ i, ∑ j, p (i, j) = (Fintype.card V : ℝ) * s i := fun i ↦ by
      change ∑ j, p (i, j) = (Fintype.card V : ℝ) * ((1 / (Fintype.card V : ℝ)) * _)
      rw [← mul_assoc, mul_one_div_cancel hn, one_mul]
    rw [coe_cpiPartA_eq_starProjection]
    refine (starProjection_eq_iff_edgeInnerE (stronglyTransitiveSubmodule V)).mpr
      ⟨hv, fun q hq ↦ ?_⟩
    rw [edgeInnerE_eq_edgeInner, edgeInner_def]
    let α : V → ℝ := fun i ↦ q (i, v₀)
    have hq_diff : ∀ i j, q (i, j) = α i - α j := fun i j ↦ by
      dsimp only [α]; linarith [mem_skewEdgeSubmodule_iff.mp hq.1 j v₀, hq.2 i v₀ j]
    have hp_col : ∀ j, ∑ i, p (i, j) = -((Fintype.card V : ℝ) * s j) := fun j ↦ by
      rw [show ∑ i, p (i, j) = -∑ i, p (j, i) from by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ ↦
          mem_skewEdgeSubmodule_iff.mp hp i j, hns j]
    have hdiff : ∑ i, ∑ j, (p - v) (i, j) * q (i, j) = (∑ i, ∑ j, p (i, j) * (α i - α j)) -
        ∑ i, ∑ j, (s i - s j) * (α i - α j) := by
      simp_rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        simp only [PiLp.sub_apply, hq_diff i j]; dsimp only [v]; rw [edgeVec_apply]; ring
    rw [hdiff, sum_mul_diff_of_row_col _ s α (Fintype.card V : ℝ) hns hp_col,
      sum_mul_diff_of_row_col _ s α (Fintype.card V : ℝ)
        (fun _ ↦ by simp [Finset.sum_sub_distrib, hs, nsmul_eq_mul])
        (fun _ ↦ by simp [Finset.sum_sub_distrib, hs, nsmul_eq_mul]), sub_self, mul_zero]
  · have : IsEmpty V := not_nonempty_iff.mp hV; ext ⟨i, _⟩; exact isEmptyElim i

/-- Coordinate formula: `(cpiPartA V p) (i, j) = bordaScoreA p i - bordaScoreA p j`. -/
theorem cpiPartA_apply {p : EuclideanSpace ℝ (V × V)} (hp : p ∈ skewEdgeSubmodule V) (i j : V) :
    (cpiPartA V p : EuclideanSpace ℝ (V × V)) (i, j) =
      bordaScoreA (fun a b ↦ p (a, b)) i - bordaScoreA (fun a b ↦ p (a, b)) j := by
  rw [cpiPartA_eq_edgeVec_bordaScoreA hp, edgeVec_apply]

/-- The Borda scores of `cpiPartA V p` coincide with those of `p`. -/
theorem bordaScoreA_cpiPartA {p : EuclideanSpace ℝ (V × V)} (hp : p ∈ skewEdgeSubmodule V)
    (j : V) : bordaScoreA (fun a b ↦ (cpiPartA V p : EuclideanSpace ℝ (V × V)) (a, b)) j =
      bordaScoreA (fun a b ↦ p (a, b)) j := by
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (@Fintype.card_ne_zero V _ ⟨j⟩)
  have hsum : ∑ k : V, (cpiPartA V p : EuclideanSpace ℝ (V × V)) (j, k) =
      (Fintype.card V : ℝ) * bordaScoreA (fun a b ↦ p (a, b)) j := by
    simp_rw [cpiPartA_apply hp j, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, sum_bordaScoreA_eq_zero (isSkewEdgeField_curry_of_mem hp), sub_zero]
  rw [bordaScoreA_def, hsum, ← mul_assoc, one_div_mul_cancel hn, one_mul]

/-- The Borda scores of `cpiPartA V p` sum to zero. -/
theorem sum_bordaScoreA_cpiPartA_eq_zero (p : EuclideanSpace ℝ (V × V)) :
    ∑ j : V, bordaScoreA (fun a b ↦ (cpiPartA V p : EuclideanSpace ℝ (V × V)) (a, b)) j = 0 :=
  sum_bordaScoreA_eq_zero (isSkewEdgeField_curry_of_mem (cpiPartA V p).2.1)

/-- For $p \in \mathbb{G}_A^n$, `cyclicPartA V p = p - cpiPartA V p`. -/
theorem cyclicPartA_eq_sub {p : EuclideanSpace ℝ (V × V)} (hp : p ∈ skewEdgeSubmodule V) :
    (cyclicPartA V p : EuclideanSpace ℝ (V × V)) =
      p - (cpiPartA V p : EuclideanSpace ℝ (V × V)) :=
  eq_sub_of_add_eq' (cpiPartA_add_cyclicPartA hp)

/-- Every vertex of a cyclic skew-symmetric edge field has zero Borda score. -/
theorem bordaScoreA_eq_zero_of_mem_cyclicSubmoduleA {c : EuclideanSpace ℝ (V × V)}
    (hc : c ∈ cyclicSubmoduleA V) (j : V) : bordaScoreA (fun a b ↦ c (a, b)) j = 0 := by
  rw [← bordaScoreA_cpiPartA hc.2 j, cpiPartA_of_mem_cyclic hc]; simp [bordaScoreA_def]

/-- Every vertex of `cyclicPartA V p` has zero Borda score. -/
theorem bordaScoreA_cyclicPartA_eq_zero (p : EuclideanSpace ℝ (V × V)) (j : V) :
    bordaScoreA (fun a b ↦ (cyclicPartA V p : EuclideanSpace ℝ (V × V)) (a, b)) j = 0 :=
  bordaScoreA_eq_zero_of_mem_cyclicSubmoduleA (cyclicPartA V p).2 j

/-- Vanishing Borda scores on a skew-symmetric edge field imply membership in `cyclicSubmoduleA V`.
-/
theorem mem_cyclicSubmoduleA_of_bordaScoreA_eq_zero {p : EuclideanSpace ℝ (V × V)}
    (hp : p ∈ skewEdgeSubmodule V) (hb : ∀ j : V, bordaScoreA (fun a b ↦ p (a, b)) j = 0) :
    p ∈ cyclicSubmoduleA V := by
  have hcpi : (cpiPartA V p : EuclideanSpace ℝ (V × V)) = 0 := by
    ext ⟨i, j⟩; rw [cpiPartA_apply hp i j, hb i, hb j, sub_zero, PiLp.zero_apply]
  have hmem := cpiPartA_add_cyclicPartA hp; rw [hcpi, zero_add] at hmem
  exact hmem ▸ (cyclicPartA V p).2

/-- Characterization of `cyclicSubmoduleA V` in `skewEdgeSubmodule V` by zero Borda scores. -/
theorem mem_cyclicSubmoduleA_iff_bordaScoreA_eq_zero {p : EuclideanSpace ℝ (V × V)}
    (hp : p ∈ skewEdgeSubmodule V) :
    p ∈ cyclicSubmoduleA V ↔ ∀ j : V, bordaScoreA (fun a b ↦ p (a, b)) j = 0 :=
  ⟨bordaScoreA_eq_zero_of_mem_cyclicSubmoduleA, mem_cyclicSubmoduleA_of_bordaScoreA_eq_zero hp⟩

end BordaComputation

/-! ### Closed-Path Equivalence -/

section Equivalence
variable {V : Type*} [Fintype V]

/-- Closed-path equivalence on `skewEdgeSubmodule V`: two skew-symmetric edge fields are equivalent
if and only if their cyclic components coincide. -/
@[expose] def ClosedPathEquivA (p q : skewEdgeSubmodule V) : Prop :=
  cyclicPartA V p = cyclicPartA V q
lemma closedPathEquivA_def (p q : skewEdgeSubmodule V) :
    ClosedPathEquivA p q = (cyclicPartA V p = cyclicPartA V q) := rfl
@[simp] lemma closedPathEquivA_iff (p q : skewEdgeSubmodule V) :
    ClosedPathEquivA p q ↔ cyclicPartA V p = cyclicPartA V q := Iff.rfl

/-- Closed-path equivalence is an equivalence relation on `skewEdgeSubmodule V`. -/
theorem equivalence_closedPathEquivA : Equivalence (@ClosedPathEquivA V _) :=
  ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Two skew-symmetric edge fields are closed-path equivalent if and only if their difference lies
in `stronglyTransitiveSubmodule V`. -/
theorem closedPathEquivA_iff_sub_mem (p q : skewEdgeSubmodule V) : ClosedPathEquivA p q ↔
    (p : EuclideanSpace ℝ (V × V)) - q ∈ stronglyTransitiveSubmodule V := by
  refine ⟨fun h ↦ ?_, fun h ↦ Subtype.ext ?_⟩
  · have hdiff : (p : EuclideanSpace ℝ (V × V)) - q = (cpiPartA V p : EuclideanSpace ℝ (V × V)) -
        (cpiPartA V q : EuclideanSpace ℝ (V × V)) := by
      conv_lhs => rw [← cpiPartA_add_cyclicPartA p.2, ← cpiPartA_add_cyclicPartA q.2]
      rw [congrArg Subtype.val h]; abel
    exact hdiff ▸ Submodule.sub_mem _ (cpiPartA V p).2 (cpiPartA V q).2
  · have h0 := cyclicPartA_of_mem_stronglyTransitive h
    rwa [map_sub, Submodule.coe_sub, sub_eq_zero] at h0

/-- Equivalence class of `ClosedPathEquivA` as the affine coset `cyclicPartA V p +
stronglyTransitiveSubmodule V`. -/
theorem closedPathEquivA_class_eq (p : skewEdgeSubmodule V) :
    Subtype.val '' {r : skewEdgeSubmodule V | ClosedPathEquivA p r} =
      (fun s : EuclideanSpace ℝ (V × V) ↦ (cyclicPartA V p : EuclideanSpace ℝ (V × V)) + s) ''
        (stronglyTransitiveSubmodule V : Set (EuclideanSpace ℝ (V × V))) := by
  ext x; refine ⟨fun ⟨r, hr, hrx⟩ ↦ ⟨(cpiPartA V r : EuclideanSpace ℝ (V × V)), (cpiPartA V r).2,
      by dsimp only; rw [← hrx, ← congrArg Subtype.val hr.symm, add_comm,
        cpiPartA_add_cyclicPartA r.2]⟩, fun ⟨s, hs, hsx⟩ ↦ ?_⟩
  refine ⟨⟨_, Submodule.add_mem _ (cyclicPartA V p).2.2
    (stronglyTransitiveSubmodule_le_skewEdgeSubmodule hs)⟩, Subtype.ext ?_, hsx⟩
  change (cyclicPartA V p : EuclideanSpace ℝ (V × V)) =
    (cyclicPartA V ((cyclicPartA V p : EuclideanSpace ℝ (V × V)) + s) : _)
  rw [map_add, Submodule.coe_add, cyclicPartA_of_mem_cyclic (cyclicPartA V p).2,
    cyclicPartA_of_mem_stronglyTransitive hs, add_zero]

/-- Concrete witness on `Fin 3` exhibiting two skew-symmetric edge fields with identical
`cpiPartA` components whose difference does not lie in `stronglyTransitiveSubmodule (Fin 3)`. -/
theorem literal_defAEquivalence_counterexample_fin3 :
    ∃ p₁ p₂ : skewEdgeSubmodule (Fin 3), cpiPartA (Fin 3) p₁ = cpiPartA (Fin 3) p₂ ∧
      (p₁ : EuclideanSpace ℝ (Fin 3 × Fin 3)) - p₂ ∉ stronglyTransitiveSubmodule (Fin 3) ∧
      cyclicPartA (Fin 3) p₁ ≠ cyclicPartA (Fin 3) p₂ := by
  let c : cyclicSubmoduleA (Fin 3) := threeCycleVecA 0 1 2
  have hne : c ≠ 0 := threeCycleVecA_ne_zero (i := (0 : Fin 3)) (j := 1) (k := 2)
    (by decide) (by decide) (by decide)
  refine ⟨0, ⟨c, c.2.2⟩, Subtype.ext (by simp [cpiPartA_of_mem_cyclic c.2]), fun hst ↦ ?_,
    fun hcyc ↦ ?_⟩
  · have hmem : (c : EuclideanSpace ℝ (Fin 3 × Fin 3)) ∈
        stronglyTransitiveSubmodule (Fin 3) ⊓ cyclicSubmoduleA (Fin 3) :=
      ⟨by simpa using Submodule.neg_mem _ hst, c.2⟩
    rw [stronglyTransitiveSubmodule_inf_cyclicSubmoduleA, Submodule.mem_bot] at hmem
    exact hne (Subtype.ext hmem)
  · have hval := congrArg Subtype.val hcyc
    simp [cyclicPartA_of_mem_cyclic c.2] at hval; exact hne (Subtype.ext hval.symm)

end Equivalence

end Papers.arxiv_2204_11987
