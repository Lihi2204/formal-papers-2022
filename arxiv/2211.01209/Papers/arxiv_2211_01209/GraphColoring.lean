module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mason R. Calbert, Ryan E. Dougherty, "Upper
   Bounds for Covering Arrays of Higher Index", arXiv:2211.01209 (v2),
   https://arxiv.org/abs/2211.01209v2. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Fin.Tuple.Basic
public import Papers.arxiv_2211_01209.Basic

/-!
# Second-Stage Graph Coloring Bounds for Covering Arrays

This module formalizes under standard Lean axioms the second-stage incompatibility graph coloring
construction and chromatic upper bounds on higher-index covering array numbers
$\mathsf{CAN}_\lambda(t, k, v)$ from Section 6.2 of Mason R. Calbert and Ryan E. Dougherty, *Upper
Bounds for Covering Arrays of Higher Index* (`arXiv:2211.01209v2`), together with Diestel's
chromatic edge inequality, the probabilistic expected-edge upper bound, and a compiling
counterexample for the expected-edge formula printed in Section 6.2.

## Main declarations

- `Papers.arxiv_2211_01209.AreCompatible`, `Papers.arxiv_2211_01209.IncompatibilityVertex`,
  `Papers.arxiv_2211_01209.incompatibilityVertexEquivIcc`,
  `Papers.arxiv_2211_01209.incompatibilityGraph`: compatibility of $t$-way interactions,
  deficit-copy vertices $(I, r)$ (bijective with pairs satisfying $d(I) + 1 \le r \le \lambda$),
  and the second-stage incompatibility graph.
- `Papers.arxiv_2211_01209.colorable_incompatibilityGraph_iff`,
  `Papers.arxiv_2211_01209.chromaticNumber_incompatibilityGraph_eq_natCast`,
  `Papers.arxiv_2211_01209.chromaticNumber_incompatibilityGraph_eq_minExtension`,
  `Papers.arxiv_2211_01209.coveringArrayNumber_le_add_chromaticNumber`: exact characterization of
  $\chi(G)$ as the minimum number of second-stage extension rows completing any partial array `A`
  to a $\mathsf{CA}_\lambda$.
- `Papers.arxiv_2211_01209.choose_two_chromaticNumber_toNat_le_card_edgeFinset`,
  `Papers.arxiv_2211_01209.chromaticNumber_toNat_le_half_add_sqrt_edges`,
  `Papers.arxiv_2211_01209.coveringArrayNumber_le_add_half_add_sqrt_expected_edges`: Diestel's
  chromatic edge bound $\chi(G) \le \frac{1}{2} + \sqrt{2|E(G)| + \frac{1}{4}}$ and the resulting
  probabilistic upper bound on $\mathsf{CAN}_\lambda(t, k, v)$ in terms of
  $\mathbb{E}[|E(\mathrm{incompatibilityGraph}\;\lambda\;t\;A)|]$.
- `Papers.arxiv_2211_01209.proseColoringEdgeFormula`,
  `Papers.arxiv_2211_01209.card_edgeFinset_incompatibilityGraph_two_two_two`,
  `Papers.arxiv_2211_01209.expected_edges_incompatibilityGraph_two_two_two`,
  `Papers.arxiv_2211_01209.proseColoringEdgeFormula_two_two_two`,
  `Papers.arxiv_2211_01209.expected_edges_ne_proseColoringEdgeFormula`,
  `Papers.arxiv_2211_01209.proseColoringBound_lt_coveringArrayNumber_two_two_two`,
  `Papers.arxiv_2211_01209.intended_domain_graphColoring_witness`.

## Source correspondence

Source: `ex_article.tex` (`arXiv:2211.01209v2`), Section 6.2
(`\subsection{Graph Coloring}`, lines 739–782):
- Compatibility and incompatibility graph construction (lines 744–750): `AreCompatible`,
  `IncompatibilityVertex`, `incompatibilityVertexEquivIcc`, `incompatibilityGraph`,
  `colorable_incompatibilityGraph_iff`, `chromaticNumber_incompatibilityGraph_eq_natCast`,
  `chromaticNumber_incompatibilityGraph_eq_minExtension`,
  `coveringArrayNumber_le_add_chromaticNumber`.
- Chromatic edge inequality and two-stage coloring bound (lines 752–762):
  `choose_two_chromaticNumber_toNat_le_card_edgeFinset`,
  `chromaticNumber_toNat_le_half_add_sqrt_edges`,
  `coveringArrayNumber_le_add_half_add_sqrt_expected_edges`, `proseColoringEdgeFormula`.

## Formalization Notes

- **Expected edge formula $r$ in Section 6.2 (lines 754–762)**:
  Lines 756–760 state `proseColoringEdgeFormula` ($r$) for $\mathbb{E}[|E(G)|]$, omitting
  intra-interaction clique edges between distinct copies $(I, r_1)$ and $(I, r_2)$ of the same
  interaction, deficit-copy multiplicity factors $(\lambda - d(I_1))(\lambda - d(I_2))$, and the
  true joint failure probability $\Pr(d(I_1) < \lambda, d(I_2) < \lambda)$. At
  $(N, t, k, v, \lambda) = (2, 2, 2, 2, 2)$,
  every $2 \times 2$ binary array has a $6$-vertex complete incompatibility graph with $|E(G)| = 15$
  edges (`card_edgeFinset_incompatibilityGraph_two_two_two`,
  `expected_edges_incompatibilityGraph_two_two_two`), whereas $r = 5$
  (`proseColoringEdgeFormula_two_two_two`, `expected_edges_ne_proseColoringEdgeFormula`), and
  substituting $r = 5$ into $N + \frac{1}{2} + \sqrt{2r + \frac{1}{4}}$ gives
  $2 + \frac{1}{2} + \sqrt{10.25} < 6 < 8 = \mathsf{CAN}_2(2, 2, 2)$
  (`proseColoringBound_lt_coveringArrayNumber_two_two_two`). Using the true expected edge count
  $\mathbb{E}[|E(G)|]$ yields the valid bound
  `coveringArrayNumber_le_add_half_add_sqrt_expected_edges`.
-/

public section

open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2211_01209

section GraphColoring

/-- Two $t$-way interactions `I₁` and `I₂` are compatible if they assign equal symbols to every
column lying in the intersection of their column supports. -/
def AreCompatible {t k v : ℕ} (I₁ I₂ : Interaction t k v) : Prop :=
  ∀ ⦃c : Fin k⦄ (hc₁ : c ∈ I₁.1.1) (hc₂ : c ∈ I₂.1.1), I₁.2 ⟨c, hc₁⟩ = I₂.2 ⟨c, hc₂⟩

/-- Definitional unfolding of `AreCompatible`. -/
lemma areCompatible_def {t k v : ℕ} (I₁ I₂ : Interaction t k v) :
    AreCompatible I₁ I₂ =
      (∀ ⦃c : Fin k⦄ (hc₁ : c ∈ I₁.1.1) (hc₂ : c ∈ I₂.1.1), I₁.2 ⟨c, hc₁⟩ = I₂.2 ⟨c, hc₂⟩) := by
  rfl

@[grind =]
theorem areCompatible_iff {t k v : ℕ} {I₁ I₂ : Interaction t k v} :
    AreCompatible I₁ I₂ ↔
      ∀ ⦃c : Fin k⦄ (hc₁ : c ∈ I₁.1.1) (hc₂ : c ∈ I₂.1.1), I₁.2 ⟨c, hc₁⟩ = I₂.2 ⟨c, hc₂⟩ := by
  rfl

/-- Reflexivity of `AreCompatible`. -/
theorem AreCompatible.refl {t k v : ℕ} (I : Interaction t k v) : AreCompatible I I := by
  exact fun _ _ _ ↦ rfl

/-- Symmetry of `AreCompatible`. -/
theorem AreCompatible.symm {t k v : ℕ} {I₁ I₂ : Interaction t k v} (h : AreCompatible I₁ I₂) :
    AreCompatible I₂ I₁ := by exact fun _ hc₂ hc₁ ↦ (h hc₁ hc₂).symm

/-- Decidability of `AreCompatible`. -/
instance instDecidableAreCompatible {t k v : ℕ} (I₁ I₂ : Interaction t k v) :
    Decidable (AreCompatible I₁ I₂) :=
  decidable_of_iff (∀ c : I₁.1.1, ∀ hc₂ : c.1 ∈ I₂.1.1, I₁.2 c = I₂.2 ⟨c.1, hc₂⟩)
    ⟨fun h ↦ areCompatible_iff.mpr fun _ hc₁ hc₂ ↦ h ⟨_, hc₁⟩ hc₂,
     fun h c hc₂ ↦ areCompatible_iff.mp h c.2 hc₂⟩

/-- Vertex type of the second-stage incompatibility graph for an $N \times k$ partial array `A` at
index `lam` and strength `t`, indexing the `lam - coverageCount A I` missing copies of each
interaction `I` (empty when `IsCovered lam A I` holds). -/
abbrev IncompatibilityVertex {N k v : ℕ} (lam t : ℕ) (A : Fin N → Fin k → Fin v) : Type :=
  Σ I : Interaction t k v, Fin (lam - coverageCount A I)

/-- Total vertex count of `IncompatibilityVertex lam t A` equals the sum of coverage deficits. -/
theorem card_incompatibilityVertex {N k v : ℕ} (lam t : ℕ) (A : Fin N → Fin k → Fin v) :
    Fintype.card (IncompatibilityVertex lam t A) =
      ∑ I : Interaction t k v, (lam - coverageCount A I) := by
  change Fintype.card (Σ I : Interaction t k v, Fin (lam - coverageCount A I)) = _
  simp [Fintype.card_sigma]

/-- Canonical bijection between `IncompatibilityVertex lam t A` and pairs `(I, r)` consisting of a
non-$\lambda$-covered interaction `I` and an integer copy index `r` satisfying
`coverageCount A I + 1 ≤ r ≤ lam`. -/
def incompatibilityVertexEquivIcc {N k v : ℕ} (lam t : ℕ) (A : Fin N → Fin k → Fin v) :
    IncompatibilityVertex lam t A ≃
      {p : Interaction t k v × ℕ //
        ¬ IsCovered lam A p.1 ∧ coverageCount A p.1 + 1 ≤ p.2 ∧ p.2 ≤ lam} where
  toFun u := ⟨(u.1, coverageCount A u.1 + 1 + u.2.1), by
    have hu := u.2.2
    dsimp only
    rw [isCovered_iff]
    omega⟩
  invFun p := ⟨p.1.1, ⟨p.1.2 - (coverageCount A p.1.1 + 1), by
    have hp := p.2
    rw [isCovered_iff] at hp
    omega⟩⟩
  left_inv := fun ⟨I, ⟨j, hj⟩⟩ ↦
    Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp; omega)))
  right_inv := fun ⟨⟨I, r⟩, hp⟩ ↦
    Subtype.ext (Prod.ext rfl (by
      dsimp only at hp ⊢
      rw [isCovered_iff] at hp
      omega))

/-- Second-stage incompatibility graph on `IncompatibilityVertex lam t A`, joining distinct vertices
`u` and `w` whenever `u.1 = w.1` or `¬ AreCompatible u.1 w.1`. -/
def incompatibilityGraph {N k v : ℕ} (lam t : ℕ) (A : Fin N → Fin k → Fin v) :
    SimpleGraph (IncompatibilityVertex lam t A) where
  Adj u w := u ≠ w ∧ (u.1 = w.1 ∨ ¬ AreCompatible u.1 w.1)
  symm := by exact ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp Eq.symm fun hnc hc ↦ hnc hc.symm⟩⟩
  loopless := by exact ⟨fun _ h ↦ h.1 rfl⟩

@[grind =]
theorem incompatibilityGraph_adj {N k v : ℕ} {lam t : ℕ} {A : Fin N → Fin k → Fin v}
    {u w : IncompatibilityVertex lam t A} :
    (incompatibilityGraph lam t A).Adj u w ↔ u ≠ w ∧ (u.1 = w.1 ∨ ¬ AreCompatible u.1 w.1) := by
  rfl

/-- Decidability of adjacency in `incompatibilityGraph lam t A`. -/
instance instDecidableRelIncompatibilityGraphAdj {N k v : ℕ} (lam t : ℕ)
    (A : Fin N → Fin k → Fin v) :
    DecidableRel (incompatibilityGraph lam t A).Adj :=
  fun u w ↦ decidable_of_iff (u ≠ w ∧ (u.1 = w.1 ∨ ¬ AreCompatible u.1 w.1))
    incompatibilityGraph_adj.symm

private lemma coverageCount_append {N M t k v : ℕ} (A : Fin N → Fin k → Fin v)
    (B : Fin M → Fin k → Fin v) (I : Interaction t k v) :
    coverageCount (Fin.append A B) I = coverageCount A I + coverageCount B I := by
  simp only [coverageCount_def]
  let leftEmb : Fin N ↪ Fin (N + M) := ⟨Fin.castAdd M, Fin.castAdd_injective N M⟩
  let rightEmb : Fin M ↪ Fin (N + M) := ⟨Fin.natAdd N, Fin.natAdd_injective M N⟩
  let S₁ := (Finset.univ.filter fun r : Fin N ↦ RowCovers A r I).map leftEmb
  let S₂ := (Finset.univ.filter fun j : Fin M ↦ RowCovers B j I).map rightEmb
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]; intro r hr₁ hr₂
    obtain ⟨r₀, _, rfl⟩ := Finset.mem_map.mp hr₁; obtain ⟨j₀, _, heq⟩ := Finset.mem_map.mp hr₂
    have hval := congrArg Fin.val heq
    simp only [leftEmb, rightEmb, Function.Embedding.coeFn_mk, Fin.val_castAdd,
      Fin.val_natAdd] at hval
    have := r₀.2; omega
  have hunion :
      (Finset.univ.filter fun r : Fin (N + M) ↦ RowCovers (Fin.append A B) r I) = S₁ ∪ S₂ := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, S₁, S₂,
      Finset.mem_map]
    refine Fin.addCases (fun r₀ ↦ ?_) (fun j₀ ↦ ?_) r
    · simp only [rowCovers_iff, Fin.append_left]
      refine ⟨fun h ↦ Or.inl ⟨r₀, h, rfl⟩, ?_⟩
      rintro (⟨r₁, hr₁, heq⟩ | ⟨j₁, _, heq⟩)
      · exact Fin.castAdd_injective N M heq ▸ hr₁
      · have hval := congrArg Fin.val heq
        simp only [rightEmb, Function.Embedding.coeFn_mk, Fin.val_castAdd, Fin.val_natAdd] at hval
        have := r₀.2; omega
    · simp only [rowCovers_iff, Fin.append_right]
      refine ⟨fun h ↦ Or.inr ⟨j₀, h, rfl⟩, ?_⟩
      rintro (⟨r₁, _, heq⟩ | ⟨j₁, hj₁, heq⟩)
      · have hval := congrArg Fin.val heq
        simp only [leftEmb, Function.Embedding.coeFn_mk, Fin.val_castAdd, Fin.val_natAdd] at hval
        have := r₁.2; omega
      · exact Fin.natAdd_injective M N heq ▸ hj₁
  rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]

/-- An $M$-coloring of `incompatibilityGraph lam t A` exists iff `A` extends by $M$ rows `B` to a
covering array of index `lam` and strength `t` ($1 \le v$). -/
theorem colorable_incompatibilityGraph_iff {N lam t k v : ℕ} (hv : 1 ≤ v)
    (A : Fin N → Fin k → Fin v) (M : ℕ) :
    (incompatibilityGraph lam t A).Colorable M ↔
      ∃ B : Fin M → Fin k → Fin v, IsCoveringArray lam t (Fin.append A B) := by
  classical
  constructor
  · rintro ⟨C⟩
    let v₀ : Fin v := ⟨0, by omega⟩
    let B : Fin M → Fin k → Fin v := fun j c ↦
      if h : ∃ u : IncompatibilityVertex lam t A, C u = j ∧ c ∈ u.1.1.1 then
        (Classical.choose h).1.2 ⟨c, (Classical.choose_spec h).2⟩
      else v₀
    have hcov_vert : ∀ u₀ : IncompatibilityVertex lam t A, RowCovers B (C u₀) u₀.1 := by
      intro u₀
      rw [rowCovers_iff]
      intro c
      have hex : ∃ u : IncompatibilityVertex lam t A, C u = C u₀ ∧ c.1 ∈ u.1.1.1 :=
        ⟨u₀, rfl, c.2⟩
      simp only [B, dite_eq_left hex]
      let u := Classical.choose hex
      have hu_spec : C u = C u₀ ∧ c.1 ∈ u.1.1.1 := Classical.choose_spec hex
      by_cases hne : u = u₀
      · have hsame : ∀ (w : IncompatibilityVertex lam t A) (hw : c.1 ∈ w.1.1.1),
            w = u₀ → w.1.2 ⟨c.1, hw⟩ = u₀.1.2 c := by rintro _ hw rfl; rfl
        exact hsame u hu_spec.2 hne
      · have hnadj : ¬ (incompatibilityGraph lam t A).Adj u u₀ := fun hadj ↦ C.valid hadj hu_spec.1
        rw [incompatibilityGraph_adj] at hnadj
        have hcomp : AreCompatible u.1 u₀.1 := by_contra fun hnc ↦ hnadj ⟨hne, Or.inr hnc⟩
        exact hcomp hu_spec.2 c.2
    refine ⟨B, isCoveringArray_iff_forall_interaction.mpr fun I ↦ ?_⟩
    rw [isCovered_iff, coverageCount_append]
    have hinj : Function.Injective (fun r : Fin (lam - coverageCount A I) ↦ C ⟨I, r⟩) := by
      intro r₁ r₂ heq; by_contra hne
      have hadj : (incompatibilityGraph lam t A).Adj ⟨I, r₁⟩ ⟨I, r₂⟩ :=
        ⟨fun h ↦ hne (eq_of_heq (Sigma.ext_iff.mp h).2), Or.inl rfl⟩
      exact C.valid hadj heq
    have hdef_le : lam - coverageCount A I ≤ coverageCount B I := by
      rw [coverageCount_def B I]
      calc lam - coverageCount A I
          = (Finset.univ : Finset (Fin (lam - coverageCount A I))).card := by simp
        _ ≤ (Finset.univ.filter fun j : Fin M ↦ RowCovers B j I).card := by
            refine Finset.card_le_card_of_injOn (fun r ↦ C ⟨I, r⟩) (fun r _ ↦ ?_)
              fun _ _ _ _ h ↦ hinj h
            simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
            exact hcov_vert ⟨I, r⟩
    omega
  · rintro ⟨B, hAB⟩
    have hex_emb : ∀ I : Interaction t k v,
        Nonempty (Fin (lam - coverageCount A I) ↪ {j : Fin M // RowCovers B j I}) := by
      intro I
      have hI := isCoveringArray_iff_forall_interaction.mp hAB I
      rw [isCovered_iff, coverageCount_append] at hI
      apply Function.Embedding.nonempty_of_card_le
      rw [Fintype.card_fin, Fintype.card_subtype, ← coverageCount_def]; omega
    let emb := fun I : Interaction t k v ↦ (hex_emb I).some
    refine ⟨SimpleGraph.Coloring.mk (fun u ↦ (emb u.1 u.2).1) ?_⟩
    intro u w hadj heq
    rw [incompatibilityGraph_adj] at hadj
    rcases hadj with ⟨hne, hsame | hnc⟩
    · rcases u with ⟨I₁, r₁⟩; rcases w with ⟨I₂, r₂⟩
      dsimp only at hsame; subst hsame
      exact hne (congrArg (Sigma.mk I₁) ((emb I₁).injective (Subtype.ext heq)))
    · have hcov₁ : RowCovers B (emb u.1 u.2).1 u.1 := (emb u.1 u.2).2
      have hcov₂ : RowCovers B (emb w.1 w.2).1 w.1 := (emb w.1 w.2).2
      rw [← heq] at hcov₂
      rw [rowCovers_iff] at hcov₁ hcov₂
      exact hnc fun _ hc₁ hc₂ ↦ (hcov₁ ⟨_, hc₁⟩).symm.trans (hcov₂ ⟨_, hc₂⟩)

/-- **Exact `ℕ∞` chromatic extension identity**: for $1 \le v$, the chromatic number of
`incompatibilityGraph lam t A` in `ℕ∞` is finite and equals the cast of the minimum number of
extension rows completing `A` to a covering array of index `lam` and strength `t`. -/
theorem chromaticNumber_incompatibilityGraph_eq_natCast {N lam t k v : ℕ} (hv : 1 ≤ v)
    (A : Fin N → Fin k → Fin v) :
    (incompatibilityGraph lam t A).chromaticNumber =
      ((sInf {M : ℕ | ∃ B : Fin M → Fin k → Fin v,
        IsCoveringArray lam t (Fin.append A B)} : ℕ) : ℕ∞) := by
  let G := incompatibilityGraph lam t A
  have hsInf := G.colorable_of_fintype.chromaticNumber_eq_sInf
  have hset : {M : ℕ | G.Colorable M} =
      {M : ℕ | ∃ B : Fin M → Fin k → Fin v, IsCoveringArray lam t (Fin.append A B)} :=
    Set.ext fun M ↦ colorable_incompatibilityGraph_iff hv A M
  rw [hsInf, hset]

/-- **Exact `ℕ` chromatic extension theorem**: for $1 \le v$, the natural-number chromatic number of
`incompatibilityGraph lam t A` equals the minimum number of extension rows completing `A` to a
covering array of index `lam` and strength `t`. -/
theorem chromaticNumber_incompatibilityGraph_eq_minExtension {N lam t k v : ℕ} (hv : 1 ≤ v)
    (A : Fin N → Fin k → Fin v) :
    (incompatibilityGraph lam t A).chromaticNumber.toNat =
      sInf {M : ℕ | ∃ B : Fin M → Fin k → Fin v, IsCoveringArray lam t (Fin.append A B)} := by
  rw [chromaticNumber_incompatibilityGraph_eq_natCast hv A, ENat.toNat_natCast]

/-- Deterministic two-stage graph-coloring bound:
$\mathsf{CAN}_\lambda(t, k, v) \le N + \chi(\mathrm{incompatibilityGraph}\;\lambda\;t\;A)$. -/
theorem coveringArrayNumber_le_add_chromaticNumber {N lam t k v : ℕ} (hv : 1 ≤ v)
    (A : Fin N → Fin k → Fin v) :
    coveringArrayNumber lam t k v ≤ N + (incompatibilityGraph lam t A).chromaticNumber.toNat := by
  obtain ⟨B, hAB⟩ := (colorable_incompatibilityGraph_iff hv A _).mp
    (incompatibilityGraph lam t A).colorable_chromaticNumber_of_fintype
  exact coveringArrayNumber_le_of_isCoveringArray hAB

/-- Every optimal proper coloring of a finite simple graph $G$ has at least one edge between each
of the $\binom{\chi(G)}{2}$ pairs of distinct color classes. -/
theorem choose_two_chromaticNumber_toNat_le_card_edgeFinset {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.chromaticNumber.toNat).choose 2 ≤ G.edgeFinset.card := by
  classical
  let k := G.chromaticNumber.toNat
  have hchi_eq : G.chromaticNumber = (k : ℕ∞) := by
    dsimp [k]; rw [G.colorable_of_fintype.chromaticNumber_eq_sInf, ENat.toNat_natCast]
  obtain ⟨C⟩ : G.Colorable k := G.colorable_chromaticNumber_of_fintype
  have hsurj : Set.SurjOn (Sym2.map C) G.edgeFinset (⊤ : SimpleGraph (Fin k)).edgeFinset := by
    intro e' he'; induction e' using Sym2.ind with
    | _ c₁ c₂ =>
      simp only [Finset.mem_coe, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
        SimpleGraph.top_adj] at he'
      have hex_edge : ∃ u w : V, G.Adj u w ∧ C u = c₁ ∧ C w = c₂ := by
        by_contra hno; push Not at hno
        let S : Finset (Fin k) := Finset.univ.erase c₂
        have hc₁S : c₁ ∈ S := Finset.mem_erase.mpr ⟨he', Finset.mem_univ _⟩
        let C' : G.Coloring S := SimpleGraph.Coloring.mk
          (fun v ↦
            if hv : C v = c₂ then ⟨c₁, hc₁S⟩
            else ⟨C v, Finset.mem_erase.mpr ⟨hv, Finset.mem_univ _⟩⟩)
          (fun {u w} hadj hsame ↦ by
            have hval := congrArg Subtype.val hsame
            by_cases hu : C u = c₂ <;> by_cases hw : C w = c₂
            · exact C.valid hadj (hu.trans hw.symm)
            · simp only [dite_eq_left hu, dite_eq_right hw] at hval
              exact hno w u hadj.symm hval.symm hu
            · simp only [dite_eq_right hu, dite_eq_left hw] at hval; exact hno u w hadj hval hw
            · simp only [dite_eq_right hu, dite_eq_right hw] at hval; exact C.valid hadj hval)
        have hcard : Fintype.card S = k - 1 := by
          rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ c₂), Finset.card_univ,
            Fintype.card_fin]
        have hle := (hcard ▸ C'.colorable).chromaticNumber_le
        have := c₁.2; have := c₂.2; have : c₁.val ≠ c₂.val := fun h ↦ he' (Fin.ext h)
        rw [hchi_eq, Nat.cast_le] at hle; omega
      obtain ⟨u, w, hadj, hCu, hCw⟩ := hex_edge
      exact ⟨s(u, w), by simpa using hadj, by simp [hCu, hCw]⟩
  have hcard := Finset.card_le_card_of_surjOn (Sym2.map C) hsurj
  rwa [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin] at hcard

private lemma two_mul_choose_two_cast (n : ℕ) :
    2 * (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [show (m + 1).choose 2 = m.choose 1 + m.choose 2 from Nat.choose_succ_succ m 1,
      Nat.choose_one_right]; push_cast; linarith

/-- **Diestel's chromatic edge bound**: $\chi(G) \le \frac{1}{2} + \sqrt{2|E(G)| + \frac{1}{4}}$. -/
theorem chromaticNumber_toNat_le_half_add_sqrt_edges {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ((G.chromaticNumber.toNat : ℕ) : ℝ) ≤
      1 / 2 + Real.sqrt (2 * (G.edgeFinset.card : ℝ) + 1 / 4) := by
  let k := G.chromaticNumber.toNat
  have hch : (k.choose 2 : ℝ) ≤ (G.edgeFinset.card : ℝ) := by
    exact_mod_cast choose_two_chromaticNumber_toNat_le_card_edgeFinset G
  have hsq : ((k : ℝ) - 1 / 2) ^ 2 ≤ 2 * (G.edgeFinset.card : ℝ) + 1 / 4 := by
    linarith [two_mul_choose_two_cast k]
  linarith [(le_abs_self ((k : ℝ) - 1 / 2)).trans
    ((Real.sqrt_sq_eq_abs _).symm.trans_le (Real.sqrt_le_sqrt hsq))]

/-- **Probabilistic two-stage graph-coloring bound**: for any $N, \lambda \in \mathbb{N}$ and
$1 \le v$, $\mathsf{CAN}_\lambda(t, k, v) \le N + \frac{1}{2} +
\sqrt{2\,\mathbb{E}[|E(\mathrm{incompatibilityGraph}\;\lambda\;t\;A)|] + \frac{1}{4}}$. -/
theorem coveringArrayNumber_le_add_half_add_sqrt_expected_edges (N lam : ℕ) {t k v : ℕ}
    (hv : 1 ≤ v) :
    (coveringArrayNumber lam t k v : ℝ) ≤ (N : ℝ) + 1 / 2 +
      Real.sqrt (2 * (∫ A, ((incompatibilityGraph lam t A).edgeFinset.card : ℝ)
        ∂uniformArrayMeasure N k v) + 1 / 4) := by
  let f : (Fin N → Fin k → Fin v) → ℝ :=
    fun A ↦ ((incompatibilityGraph lam t A).edgeFinset.card : ℝ)
  have hne : (Finset.univ : Finset (Fin N → Fin k → Fin v)).Nonempty :=
    ⟨fun _ _ ↦ ⟨0, by omega⟩, Finset.mem_univ _⟩
  have hv_pos : (0 : ℝ) < (v : ℝ) ^ (N * k) :=
    pow_pos (by exact_mod_cast (by omega : 0 < v)) (N * k)
  have hex_le : ∃ A : Fin N → Fin k → Fin v, f A ≤ ∫ B, f B ∂uniformArrayMeasure N k v := by
    by_contra hall; push Not at hall
    have hsum_gt := Finset.sum_lt_sum_of_nonempty hne fun A _ ↦ hall A
    have hcard : ((Finset.univ : Finset (Fin N → Fin k → Fin v)).card : ℝ) = (v : ℝ) ^ (N * k) := by
      simp [← pow_mul, mul_comm]
    rw [Finset.sum_const, nsmul_eq_mul, hcard] at hsum_gt
    linarith [show ((v : ℝ) ^ (N * k)) * (∫ B, f B ∂uniformArrayMeasure N k v) =
      ∑ B : Fin N → Fin k → Fin v, f B by
        rw [integral_uniformArrayMeasure hv f, ← mul_assoc, mul_inv_cancel₀ hv_pos.ne', one_mul]]
  obtain ⟨A₀, hA₀⟩ := hex_le
  have hcan : (coveringArrayNumber lam t k v : ℝ) ≤
      (N : ℝ) + ((incompatibilityGraph lam t A₀).chromaticNumber.toNat : ℝ) := by
    exact_mod_cast coveringArrayNumber_le_add_chromaticNumber hv A₀
  have hdiestel := chromaticNumber_toNat_le_half_add_sqrt_edges (incompatibilityGraph lam t A₀)
  have hsqrt_mono := Real.sqrt_le_sqrt
    (show 2 * f A₀ + 1 / 4 ≤ 2 * (∫ B, f B ∂uniformArrayMeasure N k v) + 1 / 4 by linarith)
  dsimp [f] at hA₀ hsqrt_mono; linarith

/-- Prose expression $r$ proposed for the expected edge count of the incompatibility graph. -/
noncomputable def proseColoringEdgeFormula (N t k v lam : ℕ) : ℝ :=
  let f := fun x : ℝ ↦
    ∑ j ∈ Finset.range lam, (N.choose j : ℝ) * (1 / x) ^ j * (1 - 1 / x) ^ (N - j)
  (1 / 2) * (k.choose t : ℝ) * (v : ℝ) ^ t * ∑ i ∈ Finset.Icc 1 t,
    ((t.choose i : ℝ) * ((k - t).choose (t - i) : ℝ) * ((v : ℝ) ^ t - (v : ℝ) ^ (t - i)) *
      f ((v : ℝ) ^ t) * f ((v : ℝ) ^ t - (v : ℝ) ^ (t - i)))

/-- Definitional unfolding of `proseColoringEdgeFormula`. -/
theorem proseColoringEdgeFormula_def (N t k v lam : ℕ) :
    proseColoringEdgeFormula N t k v lam =
      let f := fun x : ℝ ↦
        ∑ j ∈ Finset.range lam, (N.choose j : ℝ) * (1 / x) ^ j * (1 - 1 / x) ^ (N - j)
      (1 / 2) * (k.choose t : ℝ) * (v : ℝ) ^ t * ∑ i ∈ Finset.Icc 1 t,
        ((t.choose i : ℝ) * ((k - t).choose (t - i) : ℝ) * ((v : ℝ) ^ t - (v : ℝ) ^ (t - i)) *
          f ((v : ℝ) ^ t) * f ((v : ℝ) ^ t - (v : ℝ) ^ (t - i))) := by rfl

/-- At $(N, t, k, v, \lambda) = (2, 2, 2, 2, 2)$, every $2 \times 2$ binary array $A$ has a
complete $6$-vertex incompatibility graph with $15$ edges. -/
theorem card_edgeFinset_incompatibilityGraph_two_two_two (A : Fin 2 → Fin 2 → Fin 2) :
    (incompatibilityGraph 2 2 A).edgeFinset.card = 15 := by
  have hedges : (incompatibilityGraph 2 2 A).edgeFinset =
      (⊤ : SimpleGraph (IncompatibilityVertex 2 2 A)).edgeFinset := by
    ext e; induction e using Sym2.ind with
    | _ u w =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, incompatibilityGraph_adj,
        SimpleGraph.top_adj]
      refine ⟨fun h ↦ h.1, fun hne ↦ ⟨hne, ?_⟩⟩
      rcases u with ⟨I₁, r₁⟩; rcases w with ⟨I₂, r₂⟩
      by_cases h1 : I₁ = I₂
      · exact Or.inl h1
      · refine Or.inr fun hcomp ↦ h1 ?_
        rcases I₁ with ⟨⟨S₁, hS₁⟩, x₁⟩; rcases I₂ with ⟨⟨S₂, hS₂⟩, x₂⟩
        have hSU₁ := Finset.eq_univ_of_card S₁ (by simpa using hS₁)
        have hSU₂ := Finset.eq_univ_of_card S₂ (by simpa using hS₂)
        subst hSU₁; subst hSU₂
        exact Sigma.ext rfl (heq_of_eq (funext fun c ↦ areCompatible_iff.mp hcomp c.2 c.2))
  have hcard_verts : Fintype.card (IncompatibilityVertex 2 2 A) = 6 := by
    rw [card_incompatibilityVertex]
    let U : {S : Finset (Fin 2) // S.card = 2} := ⟨Finset.univ, by simp⟩
    have hsub : ∀ S : {S : Finset (Fin 2) // S.card = 2}, S = U :=
      fun S ↦ Subtype.ext (Finset.eq_univ_of_card S.1 (by simpa using S.2))
    have hsum_cov : ∑ I : Interaction 2 2 2, coverageCount A I = 2 := by
      let heqv : Interaction 2 2 2 ≃ (U.1 → Fin 2) :=
        { toFun := fun I c ↦ I.2 ⟨c.1, by rw [congrArg Subtype.val (hsub I.1)]; exact c.2⟩
          invFun := fun x ↦ ⟨U, x⟩
          left_inv := fun ⟨S, _⟩ ↦ by cases hsub S; rfl, right_inv := fun _ ↦ rfl }
      rw [← Equiv.sum_comp heqv.symm]; exact sum_coverageCount_eq_rows A U
    have hadd_sum : (∑ I : Interaction 2 2 2, (2 - coverageCount A I)) +
        (∑ I : Interaction 2 2 2, coverageCount A I) = 8 := by
      rw [← Finset.sum_add_distrib]
      simp_rw [show ∀ I : Interaction 2 2 2, (2 - coverageCount A I) + coverageCount A I = 2 from
        fun I ↦ by have := coverageCount_le_rows A I; omega]
      rw [Finset.sum_const, Finset.card_univ, card_interaction, smul_eq_mul]; norm_num
    omega
  rw [hedges, SimpleGraph.card_edgeFinset_top_eq_card_choose_two, hcard_verts]; decide

/-- Expected edge count of `incompatibilityGraph 2 2 A` at $(2, 2, 2, 2, 2)$ equals $15$. -/
theorem expected_edges_incompatibilityGraph_two_two_two :
    (∫ A, ((incompatibilityGraph 2 2 A).edgeFinset.card : ℝ) ∂uniformArrayMeasure 2 2 2) = 15 := by
  let _ : IsProbabilityMeasure (uniformArrayMeasure 2 2 2) :=
    isProbabilityMeasure_uniformArrayMeasure (by norm_num)
  simp_rw [card_edgeFinset_incompatibilityGraph_two_two_two]; simp

/-- At $(N, t, k, v, \lambda) = (2, 2, 2, 2, 2)$, `proseColoringEdgeFormula` evaluates to $5$. -/
theorem proseColoringEdgeFormula_two_two_two : proseColoringEdgeFormula 2 2 2 2 2 = 5 := by
  rw [proseColoringEdgeFormula_def]; dsimp only
  rw [show Finset.Icc (1 : ℕ) 2 = {1, 2} by decide, Finset.sum_pair (by norm_num)]
  simp only [Finset.sum_range_succ]; norm_num

/-- Counterexample showing `proseColoringEdgeFormula` disagrees with the true expected edge count at
$(N, t, k, v, \lambda) = (2, 2, 2, 2, 2)$. -/
theorem expected_edges_ne_proseColoringEdgeFormula :
    (∫ A, ((incompatibilityGraph 2 2 A).edgeFinset.card : ℝ) ∂uniformArrayMeasure 2 2 2) ≠
      proseColoringEdgeFormula 2 2 2 2 2 := by
  rw [expected_edges_incompatibilityGraph_two_two_two, proseColoringEdgeFormula_two_two_two]
  norm_num

/-- Substituting `proseColoringEdgeFormula 2 2 2 2 2 = 5` into Diestel's bound yields a value $< 6$,
strictly below $\mathsf{CAN}_2(2, 2, 2) = 8$. -/
theorem proseColoringBound_lt_coveringArrayNumber_two_two_two :
    (2 : ℝ) + 1 / 2 + Real.sqrt (2 * proseColoringEdgeFormula 2 2 2 2 2 + 1 / 4) <
      (coveringArrayNumber 2 2 2 2 : ℝ) := by
  rw [proseColoringEdgeFormula_two_two_two, coveringArrayNumber_self 2 2 (by norm_num)]; push_cast
  have hsqrt_lt : Real.sqrt (2 * 5 + 1 / 4) < 7 / 2 :=
    (Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (2 * 5 + 1 / 4 : ℝ) < (7 / 2) ^ 2)).trans_eq
      (Real.sqrt_sq (by norm_num))
  linarith

/-- Concrete intended-domain witness at $(N, t, k, v, \lambda) = (20, 3, 10, 3, 4)$ verifying joint
satisfiability of the deterministic and probabilistic second-stage graph-coloring bounds alongside
the $\lambda v^t = 108$ counting lower bound. -/
theorem intended_domain_graphColoring_witness :
    let A₀ : Fin 20 → Fin 10 → Fin 3 := fun _ _ ↦ 0
    4 * 3 ^ 3 ≤ coveringArrayNumber 4 3 10 3 ∧
      coveringArrayNumber 4 3 10 3 ≤ 20 + (incompatibilityGraph 4 3 A₀).chromaticNumber.toNat ∧
      (coveringArrayNumber 4 3 10 3 : ℝ) ≤ (20 : ℝ) + 1 / 2 +
        Real.sqrt (2 * (∫ A, ((incompatibilityGraph 4 3 A).edgeFinset.card : ℝ)
          ∂uniformArrayMeasure 20 10 3) + 1 / 4) :=
  ⟨mul_pow_le_coveringArrayNumber 4 (by norm_num) (by norm_num),
   coveringArrayNumber_le_add_chromaticNumber (by norm_num) _,
   coveringArrayNumber_le_add_half_add_sqrt_expected_edges 20 4 (by norm_num)⟩

end GraphColoring

end Papers.arxiv_2211_01209
