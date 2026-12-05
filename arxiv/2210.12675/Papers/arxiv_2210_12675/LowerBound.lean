module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Manuel, Sandi Klavzar, R. Prabha,
   Andrew Arokiaraj, "The geodesic cover problem for butterfly networks", arXiv:2210.12675v3,
   https://arxiv.org/abs/2210.12675, DOI: https://doi.org/10.46298/fi.10201. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2210_12675.BoundaryReduction
public import Papers.arxiv_2210_12675.UpperBound

import PaperLib.Combinatorics.VertexSpan.Metric

/-!
# Lower Bound and Exact Geodesic Cover Number of Butterfly Networks

Formalization of the second half of Section 3.1.2 and the main
vertex geodesic cover theorem in Section 3.2 of Paul Manuel, Sandi
Klavžar, R. Prabha, and Andrew Arokiaraj, *The geodesic cover problem for butterfly networks*
(`geodesic_cover_problem.tex`, arXiv:2210.12675v3, CC0 1.0):

1. **Bipartite equivalence and lower bound**: `geodesicCoverNumOn_gPrime_eq_gDoublePrime`,
   `ceil_two_thirds_le_geodesicCoverNumOn_reducedBoundary`,
   `ceil_two_thirds_le_geodesicCoverNum_butterflyGraph_of_one_le`, and
   `ceil_two_thirds_le_geodesicCoverNum_butterflyGraph`.
2. **Main vertex geodesic cover theorem and small-dimension results**:
   `geodesicCoverNum_butterflyGraph_eq_of_four_le` (`4 ≤ r`), `geodesicCoverNum_butterflyGraph_eq`
   (`5 ≤ r`), `butterflyGraph_five_geodesicCoverNum_witness`,
   `butterflyGraph_one_geodesicCoverNum_witness` (`r = 1`),
   `butterflyGraph_two_geodesicCoverNum_witness` and `butterflyGraph_two_geodesicCoverNum_ne_four`
   (`r = 2`, refuting the line-747 claim `gcover(BF(2)) = 4`),
   `butterflyGraph_three_geodesicCoverNum_witness` (`r = 3`),
   `butterflyGraph_four_geodesicCoverNum_witness` and
   `butterflyGraph_four_geodesicCoverNum_ne_twelve` (`r = 4`, refuting the line-747 claim
   `gcover(BF(4)) = 12`), and the unified exact formula
   `geodesicCoverNum_butterflyGraph_eq_of_one_le` (`1 ≤ r`).

## Main declarations

* `geodesicCoverNumOn_gPrime_eq_gDoublePrime`,
  `ceil_two_thirds_le_geodesicCoverNumOn_reducedBoundary`,
  `ceil_two_thirds_le_geodesicCoverNum_butterflyGraph_of_one_le`,
  `ceil_two_thirds_le_geodesicCoverNum_butterflyGraph`.
* `geodesicCoverNum_butterflyGraph_eq_of_four_le`, `geodesicCoverNum_butterflyGraph_eq`,
  `butterflyGraph_five_geodesicCoverNum_witness`, `butterflyGraph_one_geodesicCoverNum_witness`,
  `butterflyGraph_two_geodesicCoverNum_witness`, `butterflyGraph_two_geodesicCoverNum_ne_four`,
  `butterflyGraph_three_geodesicCoverNum_witness`, `butterflyGraph_four_geodesicCoverNum_witness`,
  `butterflyGraph_four_geodesicCoverNum_ne_twelve`, `geodesicCoverNum_butterflyGraph_eq_of_one_le`.

## Source correspondence

* Second half of : `geodesicCoverNumOn_gPrime_eq_gDoublePrime`,
  `ceil_two_thirds_le_geodesicCoverNumOn_reducedBoundary`.
* : `ceil_two_thirds_le_geodesicCoverNum_butterflyGraph`,
  `ceil_two_thirds_le_geodesicCoverNum_butterflyGraph_of_one_le`.
* : `geodesicCoverNum_butterflyGraph_eq_of_four_le`,
  `geodesicCoverNum_butterflyGraph_eq`, `butterflyGraph_five_geodesicCoverNum_witness`.
* Prose remark after  (`geodesic_cover_problem.tex:747`):
  `butterflyGraph_one_geodesicCoverNum_witness` (`r = 1`),
  `butterflyGraph_two_geodesicCoverNum_witness` and `butterflyGraph_two_geodesicCoverNum_ne_four`
  (`r = 2`), `butterflyGraph_three_geodesicCoverNum_witness` (`r = 3`),
  `butterflyGraph_four_geodesicCoverNum_witness` and
  `butterflyGraph_four_geodesicCoverNum_ne_twelve` (`r = 4`), and
  `geodesicCoverNum_butterflyGraph_eq_of_one_le` (`1 ≤ r`).

## Formalization notes

* At `geodesic_cover_problem.tex:747` (`arXiv:2210.12675v3`), the remark following Theorem
   states that $\mathrm{gcover}(\mathrm{BF}(2)) = 4$ and
  $\mathrm{gcover}(\mathrm{BF}(4)) = 12$. In fact, the closed-form formula
  $\mathrm{gcover}(\mathrm{BF}(r)) = \lceil (2 / 3) \cdot 2^r \rceil$ holds for every $r \ge 1$
  (`geodesicCoverNum_butterflyGraph_eq_of_one_le`):
  - For $r = 2$: `(butterflyGraph 2).geodesicCoverNum = 3 = ⌈(2 : ℚ) / 3 * 2 ^ 2⌉₊`
    (`butterflyGraph_two_geodesicCoverNum_witness`) and `(butterflyGraph 2).geodesicCoverNum ≠ 4`
    (`butterflyGraph_two_geodesicCoverNum_ne_four`).
  - For $r = 4$: `(butterflyGraph 4).geodesicCoverNum = 11 = ⌈(2 : ℚ) / 3 * 2 ^ 4⌉₊`
    (`butterflyGraph_four_geodesicCoverNum_witness`) and `(butterflyGraph 4).geodesicCoverNum ≠ 12`
    (`butterflyGraph_four_geodesicCoverNum_ne_twelve`).
-/

public section

namespace Papers.arxiv_2210_12675

open SimpleGraph

/-! ### 1. Equivalence of `gPrime` and `gDoublePrime` and Lower Bound -/

section LowerBoundComparison

private def gDoublePrimeEmbed (r : ℕ) : gPrime r ↪g gDoublePrime r where
  toFun := Sum.map some some
  inj' := Sum.map_injective.mpr ⟨Option.some_injective _, Option.some_injective _⟩
  map_rel_iff' := by rintro (a | b) (a' | b') <;> simp

private def projectOptionPair {r : ℕ} (hr : 1 ≤ r) (a₁ a₂ : Option (Fin (2 ^ r))) :
    Fin (2 ^ r) × Fin (2 ^ r) :=
  let z : Fin (2 ^ r) := ⟨0, Nat.pow_pos two_pos⟩
  let o : Fin (2 ^ r) := ⟨1, Nat.one_lt_two_pow (by omega)⟩
  match a₁, a₂ with
  | some k₁, some k₂ => (k₁, k₂) | some k₁, none => (k₁, if k₁ = z then o else z)
  | none, some k₂ => (if k₂ = z then o else z, k₂) | none, none => (z, o)

private lemma projectOptionPair_ne {r : ℕ} (hr : 1 ≤ r) {a₁ a₂ : Option (Fin (2 ^ r))}
    (hne : a₁ ≠ a₂) : (projectOptionPair hr a₁ a₂).1 ≠ (projectOptionPair hr a₁ a₂).2 := by
  have hzo : (⟨0, Nat.pow_pos two_pos⟩ : Fin (2 ^ r)) ≠
      ⟨1, Nat.one_lt_two_pow (by omega)⟩ := by simp [Fin.ext_iff]
  cases a₁ with
  | none => cases a₂ with
    | none => exact False.elim (hne rfl)
    | some k₂ =>
      dsimp only [projectOptionPair]; split_ifs with hk <;> [exact hk ▸ hzo.symm; exact Ne.symm hk]
  | some k₁ => cases a₂ with
    | none => dsimp only [projectOptionPair]; split_ifs with hk <;> [exact hk ▸ hzo; exact hk]
    | some k₂ => exact fun h ↦ hne (congrArg some h)

private def gDoublePrimeToGPrime (r : ℕ) (hr : 1 ≤ r)
    (p : Σ x y : Option (Fin (2 ^ r)) ⊕ Option (Fin (2 ^ r)), (gDoublePrime r).Walk x y) :
    Σ u v : Fin (2 ^ r) ⊕ Fin (2 ^ r), (gPrime r).Walk u v :=
  let z : Fin (2 ^ r) := ⟨0, Nat.pow_pos two_pos⟩
  let o : Fin (2 ^ r) := ⟨1, Nat.one_lt_two_pow (by omega)⟩
  match p.1, p.2.1, p.2.2.getVert 1 with
  | .inl a₁, .inl a₂, .inr b =>
    let pair := projectOptionPair hr a₁ a₂; bipLRLWalk pair.1 pair.2 (b.getD z)
  | .inr b₁, .inr b₂, .inl a =>
    let pair := projectOptionPair hr b₁ b₂; bipRLRWalk pair.1 pair.2 (a.getD z)
  | _, _, _ => bipLRLWalk z o z

private lemma gDoublePrimeToGPrime_spec {r : ℕ} (hr : 1 ≤ r)
    (h2opt : 2 ≤ Fintype.card (Option (Fin (2 ^ r))))
    {p : Σ x y : Option (Fin (2 ^ r)) ⊕ Option (Fin (2 ^ r)), (gDoublePrime r).Walk x y}
    (hp : p ∈ (gDoublePrime r).maximalGeodesicWalks) :
    (gDoublePrimeToGPrime r hr p ∈ (gPrime r).maximalGeodesicWalks ∧
      (gDoublePrimeToGPrime r hr p).2.2.IsGeodesic) ∧
      ∀ v : Fin (2 ^ r) ⊕ Fin (2 ^ r), gDoublePrimeEmbed r v ∈ p.2.2.support →
        v ∈ (gDoublePrimeToGPrime r hr p).2.2.support := by
  have hp_len := completeBipartiteGraph_isMaximalGeodesic_length_eq_two h2opt h2opt hp
  have hp_path := hp.isPath; rcases p with ⟨x, y, pw⟩
  cases pw with | nil => simp at hp_len | @cons _ m _ h₁ pw' => cases pw' with
    | nil => simp at hp_len | @cons _ y' _ h₂ pw'' => cases pw'' with
      | cons _ _ => simp at hp_len
      | nil =>
        have hne_xy : x ≠ y := by
          have hnd := hp_path.support_nodup
          simp only [Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons,
            List.not_mem_nil, or_false, not_or] at hnd
          exact hnd.1.2
        have hl : ∀ {k : Fin (2 ^ r)} {a₂}, (projectOptionPair hr (some k) a₂).1 = k :=
          fun {k a₂} ↦ by cases a₂ <;> rfl
        have hri : ∀ {a₁} {k : Fin (2 ^ r)}, (projectOptionPair hr a₁ (some k)).2 = k :=
          fun {a₁ k} ↦ by cases a₁ <;> rfl
        cases x with
        | inl a₁ => cases m with | inl _ => simp at h₁ | inr b => cases y with
          | inr _ => simp at h₂
          | inl a₂ =>
            have hm := bipLRLWalk_isMaximalGeodesic (β := Fin (2 ^ r)) (projectOptionPair_ne hr
              fun h ↦ hne_xy (congrArg Sum.inl h)) (b.getD ⟨0, Nat.pow_pos two_pos⟩)
            have heq : gDoublePrimeToGPrime r hr ⟨.inl a₁, .inl a₂, Walk.cons h₁ (.cons h₂ .nil)⟩
              = bipLRLWalk (projectOptionPair hr a₁ a₂).1 (projectOptionPair hr a₁ a₂).2
                (b.getD ⟨0, Nat.pow_pos two_pos⟩) := rfl
            rw [heq]; refine ⟨⟨hm, hm.isGeodesic⟩, fun v hv ↦ ?_⟩
            simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
              or_false, gDoublePrimeEmbed, RelEmbedding.coe_mk, Function.Embedding.coeFn_mk] at hv
            rw [bipLRLWalk_def]; dsimp only
            cases v with
            | inl k => rcases hv with hk | hk | hk <;>
                [ (obtain rfl : a₁ = some k := Sum.inl.inj hk.symm; rw [hl]; simp);
                  cases hk;
                  (obtain rfl : a₂ = some k := Sum.inl.inj hk.symm; rw [hri]; simp) ]
            | inr k => rcases hv with hk | hk | hk <;>
                [ cases hk; (obtain rfl : b = some k := Sum.inr.inj hk.symm; simp); cases hk ]
        | inr b₁ => cases m with | inr _ => simp at h₁ | inl a => cases y with
          | inl _ => simp at h₂
          | inr b₂ =>
            have hm := bipRLRWalk_isMaximalGeodesic (α := Fin (2 ^ r)) (projectOptionPair_ne hr
              fun h ↦ hne_xy (congrArg Sum.inr h)) (a.getD ⟨0, Nat.pow_pos two_pos⟩)
            have heq : gDoublePrimeToGPrime r hr ⟨.inr b₁, .inr b₂, Walk.cons h₁ (.cons h₂ .nil)⟩
              = bipRLRWalk (projectOptionPair hr b₁ b₂).1 (projectOptionPair hr b₁ b₂).2
                (a.getD ⟨0, Nat.pow_pos two_pos⟩) := rfl
            rw [heq]; refine ⟨⟨hm, hm.isGeodesic⟩, fun v hv ↦ ?_⟩
            simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
              or_false, gDoublePrimeEmbed, RelEmbedding.coe_mk, Function.Embedding.coeFn_mk] at hv
            rw [bipRLRWalk_def]; dsimp only
            cases v with
            | inl k => rcases hv with hk | hk | hk <;>
                [ cases hk; (obtain rfl : a = some k := Sum.inl.inj hk.symm; simp); cases hk ]
            | inr k => rcases hv with hk | hk | hk <;>
                [ (obtain rfl : b₁ = some k := Sum.inr.inj hk.symm; rw [hl]; simp);
                  cases hk;
                  (obtain rfl : b₂ = some k := Sum.inr.inj hk.symm; rw [hri]; simp) ]

/-- Equivalence of cover numbers on `G' = K_{2^r, 2^r}` and `G'' = K_{2^r+1, 2^r+1}` restricted
to `X ∪ Y`. -/
theorem geodesicCoverNumOn_gPrime_eq_gDoublePrime (r : ℕ) (hr : 1 ≤ r) :
    (gDoublePrime r).geodesicCoverNumOn (gDoublePrime r).maximalGeodesicWalks
        (gDoublePrimeX r ∪ gDoublePrimeY r) = (gPrime r).geodesicCoverNum := by
  have h2r : 2 ≤ Fintype.card (Fin (2 ^ r)) := by
    rw [Fintype.card_fin]; exact Nat.le_self_pow (by omega) 2
  have h2opt : 2 ≤ Fintype.card (Option (Fin (2 ^ r))) := by
    have : 2 ≤ 2 ^ r := Nat.le_self_pow (by omega) 2
    rw [Fintype.card_option, Fintype.card_fin]; omega
  let embWalk : (Σ u v : Fin (2 ^ r) ⊕ Fin (2 ^ r), (gPrime r).Walk u v) →
      Σ x y : Option (Fin (2 ^ r)) ⊕ Option (Fin (2 ^ r)), (gDoublePrime r).Walk x y :=
    fun q ↦ ⟨gDoublePrimeEmbed r q.1, gDoublePrimeEmbed r q.2.1,
      q.2.2.map (gDoublePrimeEmbed r).toHom⟩
  have hemb : ∀ q ∈ (gPrime r).maximalGeodesicWalks,
      embWalk q ∈ (gDoublePrime r).maximalGeodesicWalks ∧ (embWalk q).2.2.IsGeodesic := by
    intro q hq; have hq_len := completeBipartiteGraph_isMaximalGeodesic_length_eq_two h2r h2r hq
    have hdist_q := (Walk.isGeodesic_iff.mp hq.isGeodesic).symm.trans hq_len
    have hdist_emb : (gDoublePrime r).dist
        (gDoublePrimeEmbed r q.1) (gDoublePrimeEmbed r q.2.1) = 2 := by
      rcases q with ⟨u₁, u₂, qw⟩; rcases u₁ with a₁ | b₁ <;> rcases u₂ with a₂ | b₂
      · by_cases ha : a₁ = a₂
        · subst ha; simp at hdist_q
        · exact dist_completeBipartiteGraph_inl_inl_of_ne (fun h ↦ ha (Option.some.inj h))
      · simp at hdist_q
      · simp at hdist_q
      · by_cases hb : b₁ = b₂
        · subst hb; simp at hdist_q
        · exact dist_completeBipartiteGraph_inr_inr_of_ne (fun h ↦ hb (Option.some.inj h))
    have hgeo : (embWalk q).2.2.IsGeodesic := by
      rw [Walk.isGeodesic_iff]; dsimp only [embWalk]; rw [Walk.length_map, hq_len, hdist_emb]
    exact ⟨isMaximalGeodesic_completeBipartiteGraph_of_length_eq_two hgeo
      (by dsimp [embWalk]; rw [Walk.length_map, hq_len]), hgeo⟩
  have hle1 : (gDoublePrime r).eGeodesicCoverNumOn (gDoublePrime r).maximalGeodesicWalks
      (gDoublePrimeX r ∪ gDoublePrimeY r) ≤
      (gPrime r).eGeodesicCoverNumOn (gPrime r).maximalGeodesicWalks Set.univ :=
    eGeodesicCoverNumOn_le_of_map embWalk (fun q hq _ ↦ hemb q hq) fun v hv ↦ by
      rcases hv with hvX | hvY
      · obtain ⟨k, rfl⟩ := mem_gDoublePrimeX_iff.mp hvX
        exact ⟨.inl k, Set.mem_univ _, fun q _ _ hm ↦ by
          dsimp [embWalk]; rw [Walk.support_map, List.mem_map]; exact ⟨.inl k, hm, rfl⟩⟩
      · obtain ⟨k, rfl⟩ := mem_gDoublePrimeY_iff.mp hvY
        exact ⟨.inr k, Set.mem_univ _, fun q _ _ hm ↦ by
          dsimp [embWalk]; rw [Walk.support_map, List.mem_map]; exact ⟨.inr k, hm, rfl⟩⟩
  have hle2 : (gPrime r).eGeodesicCoverNumOn (gPrime r).maximalGeodesicWalks Set.univ ≤
      (gDoublePrime r).eGeodesicCoverNumOn (gDoublePrime r).maximalGeodesicWalks
        (gDoublePrimeX r ∪ gDoublePrimeY r) :=
    eGeodesicCoverNumOn_le_of_map (gDoublePrimeToGPrime r hr)
      (fun _ hp _ ↦ (gDoublePrimeToGPrime_spec hr h2opt hp).1) (fun v _ ↦ ⟨gDoublePrimeEmbed r v,
        (by cases v with
          | inl k => exact Or.inl (mem_gDoublePrimeX_iff.mpr ⟨k, rfl⟩)
          | inr k => exact Or.inr (mem_gDoublePrimeY_iff.mpr ⟨k, rfl⟩)),
        fun _ hp _ hm ↦ (gDoublePrimeToGPrime_spec hr h2opt hp).2 v hm⟩)
  rw [geodesicCoverNum_eq_on_maximalGeodesicWalks]
  exact congrArg ENat.toNat (le_antisymm hle1 hle2)

/-- Lower bound on the reduced boundary geodesic cover number:
for `1 ≤ r`, `⌈(2 : ℚ) / 3 * 2 ^ r⌉₊ ≤ geodesicCoverNumOn (reducedBoundaryGeodesics r hr) (U ∪ W)`.
-/
theorem ceil_two_thirds_le_geodesicCoverNumOn_reducedBoundary (r : ℕ) (hr : 1 ≤ r) :
    ⌈(2 : ℚ) / 3 * 2 ^ r⌉₊ ≤ (butterflyGraph r).geodesicCoverNumOn
        (reducedBoundaryGeodesics r hr) (levelZeroSet r ∪ levelLastSet r) := by
  have h2 : 2 ≤ 2 ^ r := Nat.le_self_pow (by omega) 2
  have hcast : (2 : ℚ) / 3 * (2 : ℚ) ^ r = (2 : ℚ) / 3 * ((2 ^ r : ℕ) : ℚ) := by push_cast; rfl
  calc ⌈(2 : ℚ) / 3 * 2 ^ r⌉₊
      = ⌈(2 : ℚ) / 3 * ((2 ^ r : ℕ) : ℚ)⌉₊ := by rw [hcast]
    _ = (gPrime r).geodesicCoverNum := (geodesicCoverNum_completeBipartiteGraph_eq (2 ^ r) h2).symm
    _ = (gDoublePrime r).geodesicCoverNumOn (gDoublePrime r).maximalGeodesicWalks
          (gDoublePrimeX r ∪ gDoublePrimeY r) :=
        (geodesicCoverNumOn_gPrime_eq_gDoublePrime r hr).symm
    _ ≤ (butterflyGraph r).geodesicCoverNumOn (reducedBoundaryGeodesics r hr)
          (levelZeroSet r ∪ levelLastSet r) :=
        geodesicCoverNumOn_gDoublePrime_le_reducedBoundary r hr

/-- Lower bound for `1 ≤ r` ( strengthened):
`⌈(2 : ℚ) / 3 * 2 ^ r⌉₊ ≤ (butterflyGraph r).geodesicCoverNum`. -/
theorem ceil_two_thirds_le_geodesicCoverNum_butterflyGraph_of_one_le (r : ℕ) (hr : 1 ≤ r) :
    ⌈(2 : ℚ) / 3 * 2 ^ r⌉₊ ≤ (butterflyGraph r).geodesicCoverNum :=
  (ceil_two_thirds_le_geodesicCoverNumOn_reducedBoundary r hr).trans
    (geodesicCoverNumOn_reducedBoundary_le_geodesicCoverNum r hr)

/-- Lower bound on the vertex geodesic cover number of `butterflyGraph r`: for `2 ≤ r`,
`⌈(2 : ℚ) / 3 * 2 ^ r⌉₊ ≤ (butterflyGraph r).geodesicCoverNum`. -/
theorem ceil_two_thirds_le_geodesicCoverNum_butterflyGraph (r : ℕ) (hr : 2 ≤ r) :
    ⌈(2 : ℚ) / 3 * 2 ^ r⌉₊ ≤ (butterflyGraph r).geodesicCoverNum :=
  ceil_two_thirds_le_geodesicCoverNum_butterflyGraph_of_one_le r (by omega)

end LowerBoundComparison

/-! ### 2. Main Theorem and Witnesses -/

section MainTheorem

/-- **Exact vertex geodesic cover number of butterfly networks for `4 ≤ r`**: for every
`4 ≤ r`, `(butterflyGraph r).geodesicCoverNum = ⌈(2 : ℚ) / 3 * 2 ^ r⌉₊`. -/
theorem geodesicCoverNum_butterflyGraph_eq_of_four_le (r : ℕ) (hr : 4 ≤ r) :
    (butterflyGraph r).geodesicCoverNum = ⌈(2 : ℚ) / 3 * 2 ^ r⌉₊ :=
  le_antisymm (geodesicCoverNum_butterflyGraph_le_of_four_le r hr)
    (ceil_two_thirds_le_geodesicCoverNum_butterflyGraph r (by omega))

/-- **Exact vertex geodesic cover number of butterfly networks**: for
every `5 ≤ r`, `(butterflyGraph r).geodesicCoverNum = ⌈(2 : ℚ) / 3 * 2 ^ r⌉₊`. -/
theorem geodesicCoverNum_butterflyGraph_eq (r : ℕ) (hr : 5 ≤ r) :
    (butterflyGraph r).geodesicCoverNum = ⌈(2 : ℚ) / 3 * 2 ^ r⌉₊ :=
  geodesicCoverNum_butterflyGraph_eq_of_four_le r (by omega)

/-- Concrete witness on `butterflyGraph 5`: `(butterflyGraph 5).geodesicCoverNum = 22`. -/
theorem butterflyGraph_five_geodesicCoverNum_witness :
    (butterflyGraph 5).geodesicCoverNum = 22 := by
  rw [geodesicCoverNum_butterflyGraph_eq 5 (by decide)]
  have hcast : (2 : ℚ) / 3 * (2 : ℚ) ^ 5 = (2 : ℚ) / 3 * ((2 ^ 5 : ℕ) : ℚ) := by push_cast; rfl
  rw [hcast, ceil_two_thirds_mul_eq]; norm_num

/-- Concrete witness on `butterflyGraph 1`: `(butterflyGraph 1).geodesicCoverNum = 2` and
`⌈(2 : ℚ) / 3 * 2 ^ 1⌉₊ = 2`. -/
theorem butterflyGraph_one_geodesicCoverNum_witness :
    (butterflyGraph 1).geodesicCoverNum = 2 ∧ ⌈(2 : ℚ) / 3 * 2 ^ 1⌉₊ = 2 ∧
      (butterflyGraph 1).geodesicCoverNum = ⌈(2 : ℚ) / 3 * 2 ^ 1⌉₊ := by
  classical
  let s0 : Fin 1 → Bool := fun _ ↦ false
  let s1 : Fin 1 → Bool := fun _ ↦ true
  let p1 : Σ u v : Fin 2 × (Fin 1 → Bool), (butterflyGraph 1).Walk u v :=
    ⟨(0, s0), (0, s1), diametralWalkThroughW 1 (Fin.last 1, s0) (0, s0) (0, s1) rfl rfl rfl⟩
  let p2 : Σ u v : Fin 2 × (Fin 1 → Bool), (butterflyGraph 1).Walk u v :=
    ⟨(0, s0), (0, s1), diametralWalkThroughW 1 (Fin.last 1, s1) (0, s0) (0, s1) rfl rfl rfl⟩
  have hs_cases : ∀ s : Fin 1 → Bool, s = s0 ∨ s = s1 := fun s ↦ by
    cases h0 : s 0
    · left; funext i; fin_cases i; simp [s0, h0]
    · right; funext i; fin_cases i; simp [s1, h0]
  have hcov : (butterflyGraph 1).IsGeodesicCover (({p1, p2} : Finset _) : Set _) := by
    refine (isGeodesicCover_iff _ _).mpr ⟨fun q hq ↦ ?_, fun ⟨j, s⟩ ↦ ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl
      · exact isGeodesic_diametralWalkThroughW (r := 1) le_rfl rfl rfl rfl
          (by simp only [levelZeroColor_def]; decide)
      · exact isGeodesic_diametralWalkThroughW (r := 1) le_rfl rfl rfl rfl
          (by simp only [levelZeroColor_def]; decide)
    · have hp1 : p1 ∈ (({p1, p2} : Finset _) : Set _) := by simp
      have hp2 : p2 ∈ (({p1, p2} : Finset _) : Set _) := by simp
      fin_cases j <;> dsimp
      · rcases hs_cases s with rfl | rfl
        · exact ⟨p1, hp1, Walk.start_mem_support _⟩
        · exact ⟨p1, hp1, Walk.end_mem_support _⟩
      · rcases hs_cases s with rfl | rfl
        · exact ⟨p1, hp1, mem_support_diametralWalkThroughW_mid 1 _ _ _ rfl rfl rfl⟩
        · exact ⟨p2, hp2, mem_support_diametralWalkThroughW_mid 1 _ _ _ rfl rfl rfl⟩
  have hle : (butterflyGraph 1).geodesicCoverNum ≤ 2 :=
    (geodesicCoverNum_le_of_isGeodesicCover hcov).trans
      ((Finset.card_insert_le _ _).trans (by simp))
  have hceil : ⌈(2 : ℚ) / 3 * 2 ^ 1⌉₊ = 2 := by
    have hcast : (2 : ℚ) / 3 * (2 : ℚ) ^ 1 = (2 : ℚ) / 3 * ((2 ^ 1 : ℕ) : ℚ) := by push_cast; rfl
    rw [hcast, ceil_two_thirds_mul_eq]; norm_num
  have hge : 2 ≤ (butterflyGraph 1).geodesicCoverNum :=
    hceil ▸ ceil_two_thirds_le_geodesicCoverNum_butterflyGraph_of_one_le 1 le_rfl
  exact ⟨le_antisymm hle hge, hceil, (le_antisymm hle hge).trans hceil.symm⟩

/-- Concrete witness on `butterflyGraph 2`: `(butterflyGraph 2).geodesicCoverNum = 3` and
`⌈(2 : ℚ) / 3 * 2 ^ 2⌉₊ = 3`, showing that the closed-form formula also holds at `r = 2`
contrary to the claim `gcover(BF(2)) = 4` at `geodesic_cover_problem.tex:747`
(`arXiv:2210.12675v3`). -/
theorem butterflyGraph_two_geodesicCoverNum_witness :
    (butterflyGraph 2).geodesicCoverNum = 3 ∧ ⌈(2 : ℚ) / 3 * 2 ^ 2⌉₊ = 3 ∧
      (butterflyGraph 2).geodesicCoverNum = ⌈(2 : ℚ) / 3 * 2 ^ 2⌉₊ := by
  classical
  let s00 : Fin 2 → Bool := fun _ ↦ false
  let s01 : Fin 2 → Bool := fun i ↦ decide (i.1 = 1)
  let s10 : Fin 2 → Bool := fun i ↦ decide (i.1 = 0)
  let s11 : Fin 2 → Bool := fun _ ↦ true
  let p1 : Σ u v : Fin 3 × (Fin 2 → Bool), (butterflyGraph 2).Walk u v :=
    ⟨(0, s10), (0, s11), diametralWalkThroughW 2 (Fin.last 2, s11) (0, s10) (0, s11) rfl rfl rfl⟩
  let p2 : Σ u v : Fin 3 × (Fin 2 → Bool), (butterflyGraph 2).Walk u v :=
    ⟨(Fin.last 2, s00), (Fin.last 2, s10),
      diametralWalkThroughU 2 (0, s01) (Fin.last 2, s00) (Fin.last 2, s10) rfl rfl rfl⟩
  let p3 : Σ u v : Fin 3 × (Fin 2 → Bool), (butterflyGraph 2).Walk u v :=
    ⟨(0, s00), (0, s11), diametralWalkThroughW 2 (Fin.last 2, s01) (0, s00) (0, s11) rfl rfl rfl⟩
  have hs_cases : ∀ s : Fin 2 → Bool, s = s00 ∨ s = s01 ∨ s = s10 ∨ s = s11 := fun s ↦ by
    cases h0 : s 0 <;> cases h1 : s 1 <;> [left; (right; left); (right; right; left);
      (right; right; right)] <;> funext i <;> fin_cases i <;> simp [s00, s01, s10, s11, h0, h1]
  have hcov : (butterflyGraph 2).IsGeodesicCover (({p1, p2, p3} : Finset _) : Set _) := by
    refine (isGeodesicCover_iff _ _).mpr ⟨fun q hq ↦ ?_, fun ⟨j, s⟩ ↦ ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl
      · exact isGeodesic_diametralWalkThroughW (r := 2) (by decide) rfl rfl rfl
          (by simp only [levelZeroColor_def]; decide)
      · exact isGeodesic_diametralWalkThroughU (r := 2) (by decide) rfl rfl rfl
          (by simp only [levelLastColor_def]; decide)
      · exact isGeodesic_diametralWalkThroughW (r := 2) (by decide) rfl rfl rfl
          (by simp only [levelZeroColor_def]; decide)
    · have hp1 : p1 ∈ (({p1, p2, p3} : Finset _) : Set _) := by simp
      have hp2 : p2 ∈ (({p1, p2, p3} : Finset _) : Set _) := by simp
      have hp3 : p3 ∈ (({p1, p2, p3} : Finset _) : Set _) := by simp
      have hm : ∀ s a b : Fin 2 → Bool, (fun i : Fin 2 ↦ if i.1 < 1 then a i else b i) = s →
          ((1 : Fin 3), s) = ((⟨1, by decide⟩ : Fin 3),
            fun i : Fin 2 ↦ if i.1 < 1 then a i else b i) := fun _ _ _ h ↦ Prod.ext rfl h.symm
      fin_cases j <;> dsimp <;> rcases hs_cases s with rfl | rfl | rfl | rfl <;> first
        | exact ⟨p1, hp1, Walk.start_mem_support _⟩ | exact ⟨p1, hp1, Walk.end_mem_support _⟩
        | exact ⟨p2, hp2, Walk.start_mem_support _⟩ | exact ⟨p2, hp2, Walk.end_mem_support _⟩
        | exact ⟨p3, hp3, Walk.start_mem_support _⟩
        | exact ⟨p2, hp2, mem_support_diametralWalkThroughU_mid 2 _ _ _ rfl rfl rfl⟩
        | exact ⟨p3, hp3, mem_support_diametralWalkThroughW_mid 2 _ _ _ rfl rfl rfl⟩
        | exact ⟨p1, hp1, mem_support_diametralWalkThroughW_mid 2 _ _ _ rfl rfl rfl⟩
        | exact ⟨p3, hp3, hm s00 s01 s00 (by funext i; fin_cases i <;> rfl) ▸
            getVert_left_mem_support_diametralWalkThroughW (r := 2) _ _ _ rfl rfl rfl (by decide)⟩
        | exact ⟨p2, hp2, hm s01 s00 s01 (by funext i; fin_cases i <;> rfl) ▸
            getVert_left_mem_support_diametralWalkThroughU (r := 2) _ _ _ rfl rfl rfl (by decide)⟩
        | exact ⟨p1, hp1, hm s10 s11 s10 (by funext i; fin_cases i <;> rfl) ▸
            getVert_left_mem_support_diametralWalkThroughW (r := 2) _ _ _ rfl rfl rfl (by decide)⟩
        | exact ⟨p1, hp1, hm s11 s11 s11 (by funext i; fin_cases i <;> rfl) ▸
            getVert_right_mem_support_diametralWalkThroughW (r := 2) _ _ _ rfl rfl rfl (by decide)⟩
  have hle : (butterflyGraph 2).geodesicCoverNum ≤ 3 :=
    (geodesicCoverNum_le_of_isGeodesicCover hcov).trans ((Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp))))
  have hceil : ⌈(2 : ℚ) / 3 * 2 ^ 2⌉₊ = 3 := by
    have hcast : (2 : ℚ) / 3 * (2 : ℚ) ^ 2 = (2 : ℚ) / 3 * ((2 ^ 2 : ℕ) : ℚ) := by push_cast; rfl
    rw [hcast, ceil_two_thirds_mul_eq]; norm_num
  have hge : 3 ≤ (butterflyGraph 2).geodesicCoverNum :=
    hceil ▸ ceil_two_thirds_le_geodesicCoverNum_butterflyGraph 2 (by decide)
  exact ⟨le_antisymm hle hge, hceil, (le_antisymm hle hge).trans hceil.symm⟩

/-- Direct refutation of the `arXiv:2210.12675v3` line-747 (`geodesic_cover_problem.tex:747`)
claim that `gcover(BF(2)) = 4`: `(butterflyGraph 2).geodesicCoverNum ≠ 4`. -/
theorem butterflyGraph_two_geodesicCoverNum_ne_four :
    (butterflyGraph 2).geodesicCoverNum ≠ 4 := by
  rw [butterflyGraph_two_geodesicCoverNum_witness.1]
  decide

private lemma mem_support_walkThroughU_left_three {v k₁ k₂ k : Fin 8} {j : Fin 4}
    (h0 : (if 0 < j.1 then k₁.1.testBit 2 else v.1.testBit 2) = k.1.testBit 2)
    (h1 : (if 1 < j.1 then k₁.1.testBit 1 else v.1.testBit 1) = k.1.testBit 1)
    (h2 : (if 2 < j.1 then k₁.1.testBit 0 else v.1.testBit 0) = k.1.testBit 0) :
    (j, butterflyFinEquiv 3 k) ∈ (walkThroughU 3 v k₁ k₂).2.2.support := by
  have hj_le : j.1 ≤ 3 := Nat.le_of_lt_succ j.isLt
  have hj_eq : (⟨j.1, Nat.lt_succ_of_le hj_le⟩ : Fin 4) = j := Fin.ext rfl
  have hfun : (fun i : Fin 3 ↦ if i.1 < j.1 then (normalW 3 k₁).2 i else (normalU 3 v).2 i) =
      butterflyFinEquiv 3 k := by
    funext i
    simp only [normalW_snd, normalU_snd, butterflyFinEquiv_apply]
    fin_cases i <;> dsimp only
    · exact h0
    · exact h1
    · exact h2
  have hmem := getVert_left_mem_support_walkThroughU (r := 3) v k₁ k₂ hj_le
  rwa [hj_eq, hfun] at hmem

private lemma mem_support_walkThroughU_right_three {v k₁ k₂ k : Fin 8} {j : Fin 4}
    (h0 : (if 0 < j.1 then k₂.1.testBit 2 else v.1.testBit 2) = k.1.testBit 2)
    (h1 : (if 1 < j.1 then k₂.1.testBit 1 else v.1.testBit 1) = k.1.testBit 1)
    (h2 : (if 2 < j.1 then k₂.1.testBit 0 else v.1.testBit 0) = k.1.testBit 0) :
    (j, butterflyFinEquiv 3 k) ∈ (walkThroughU 3 v k₁ k₂).2.2.support := by
  have hj_le : j.1 ≤ 3 := Nat.le_of_lt_succ j.isLt
  have hj_eq : (⟨j.1, Nat.lt_succ_of_le hj_le⟩ : Fin 4) = j := Fin.ext rfl
  have hfun : (fun i : Fin 3 ↦ if i.1 < j.1 then (normalW 3 k₂).2 i else (normalU 3 v).2 i) =
      butterflyFinEquiv 3 k := by
    funext i
    simp only [normalW_snd, normalU_snd, butterflyFinEquiv_apply]
    fin_cases i <;> dsimp only
    · exact h0
    · exact h1
    · exact h2
  have hmem := getVert_right_mem_support_walkThroughU (r := 3) v k₁ k₂ hj_le
  rwa [hj_eq, hfun] at hmem

private lemma mem_support_walkThroughW_left_three {v k₁ k₂ k : Fin 8} {j : Fin 4}
    (h0 : (if 0 < j.1 then v.1.testBit 2 else k₁.1.testBit 2) = k.1.testBit 2)
    (h1 : (if 1 < j.1 then v.1.testBit 1 else k₁.1.testBit 1) = k.1.testBit 1)
    (h2 : (if 2 < j.1 then v.1.testBit 0 else k₁.1.testBit 0) = k.1.testBit 0) :
    (j, butterflyFinEquiv 3 k) ∈ (walkThroughW 3 v k₁ k₂).2.2.support := by
  have hj_le : j.1 ≤ 3 := Nat.le_of_lt_succ j.isLt
  have hj_eq : (⟨j.1, Nat.lt_succ_of_le hj_le⟩ : Fin 4) = j := Fin.ext rfl
  have hfun : (fun i : Fin 3 ↦ if i.1 < j.1 then (normalW 3 v).2 i else (normalU 3 k₁).2 i) =
      butterflyFinEquiv 3 k := by
    funext i
    simp only [normalW_snd, normalU_snd, butterflyFinEquiv_apply]
    fin_cases i <;> dsimp only
    · exact h0
    · exact h1
    · exact h2
  have hmem := getVert_left_mem_support_walkThroughW (r := 3) v k₁ k₂ hj_le
  rwa [hj_eq, hfun] at hmem

private lemma mem_support_walkThroughW_right_three {v k₁ k₂ k : Fin 8} {j : Fin 4}
    (h0 : (if 0 < j.1 then v.1.testBit 2 else k₂.1.testBit 2) = k.1.testBit 2)
    (h1 : (if 1 < j.1 then v.1.testBit 1 else k₂.1.testBit 1) = k.1.testBit 1)
    (h2 : (if 2 < j.1 then v.1.testBit 0 else k₂.1.testBit 0) = k.1.testBit 0) :
    (j, butterflyFinEquiv 3 k) ∈ (walkThroughW 3 v k₁ k₂).2.2.support := by
  have hj_le : j.1 ≤ 3 := Nat.le_of_lt_succ j.isLt
  have hj_eq : (⟨j.1, Nat.lt_succ_of_le hj_le⟩ : Fin 4) = j := Fin.ext rfl
  have hfun : (fun i : Fin 3 ↦ if i.1 < j.1 then (normalW 3 v).2 i else (normalU 3 k₂).2 i) =
      butterflyFinEquiv 3 k := by
    funext i
    simp only [normalW_snd, normalU_snd, butterflyFinEquiv_apply]
    fin_cases i <;> dsimp only
    · exact h0
    · exact h1
    · exact h2
  have hmem := getVert_right_mem_support_walkThroughW (r := 3) v k₁ k₂ hj_le
  rwa [hj_eq, hfun] at hmem

private lemma exists_mem_coverThree_of_mem (j : Fin 4) (k : Fin 8) :
    (j, butterflyFinEquiv 3 k) ∈ (walkThroughU 3 0 0 4).2.2.support ∨
    (j, butterflyFinEquiv 3 k) ∈ (walkThroughU 3 1 1 5).2.2.support ∨
    (j, butterflyFinEquiv 3 k) ∈ (walkThroughU 3 7 2 6).2.2.support ∨
    (j, butterflyFinEquiv 3 k) ∈ (walkThroughU 3 4 3 7).2.2.support ∨
    (j, butterflyFinEquiv 3 k) ∈ (walkThroughW 3 0 2 3).2.2.support ∨
    (j, butterflyFinEquiv 3 k) ∈ (walkThroughW 3 4 6 5).2.2.support := by
  fin_cases j <;> fin_cases k
  · left; refine mem_support_walkThroughU_left_three ?_ ?_ ?_ <;> decide
  · right; left; refine mem_support_walkThroughU_left_three ?_ ?_ ?_ <;> decide
  · right; right; right; right; left
    refine mem_support_walkThroughW_left_three ?_ ?_ ?_ <;> decide
  · right; right; right; right; left
    refine mem_support_walkThroughW_right_three ?_ ?_ ?_ <;> decide
  · right; right; right; left; refine mem_support_walkThroughU_left_three ?_ ?_ ?_ <;> decide
  · right; right; right; right; right
    refine mem_support_walkThroughW_right_three ?_ ?_ ?_ <;> decide
  · right; right; right; right; right
    refine mem_support_walkThroughW_left_three ?_ ?_ ?_ <;> decide
  · right; right; left; refine mem_support_walkThroughU_left_three ?_ ?_ ?_ <;> decide
  · left; refine mem_support_walkThroughU_left_three ?_ ?_ ?_ <;> decide
  · right; left; refine mem_support_walkThroughU_left_three ?_ ?_ ?_ <;> decide
  · right; right; right; right; left
    refine mem_support_walkThroughW_left_three ?_ ?_ ?_ <;> decide
  · right; right; left; refine mem_support_walkThroughU_left_three ?_ ?_ ?_ <;> decide
  · left; refine mem_support_walkThroughU_right_three ?_ ?_ ?_ <;> decide
  · right; left; refine mem_support_walkThroughU_right_three ?_ ?_ ?_ <;> decide
  · right; right; right; right; right
    refine mem_support_walkThroughW_left_three ?_ ?_ ?_ <;> decide
  · right; right; left; refine mem_support_walkThroughU_right_three ?_ ?_ ?_ <;> decide
  · left; refine mem_support_walkThroughU_left_three ?_ ?_ ?_ <;> decide
  · right; left; refine mem_support_walkThroughU_left_three ?_ ?_ ?_ <;> decide
  · right; right; right; left; refine mem_support_walkThroughU_left_three ?_ ?_ ?_ <;> decide
  · right; right; left; refine mem_support_walkThroughU_left_three ?_ ?_ ?_ <;> decide
  · left; refine mem_support_walkThroughU_right_three ?_ ?_ ?_ <;> decide
  · right; left; refine mem_support_walkThroughU_right_three ?_ ?_ ?_ <;> decide
  · right; right; right; left; refine mem_support_walkThroughU_right_three ?_ ?_ ?_ <;> decide
  · right; right; left; refine mem_support_walkThroughU_right_three ?_ ?_ ?_ <;> decide
  · left; refine mem_support_walkThroughU_left_three ?_ ?_ ?_ <;> decide
  · right; left; refine mem_support_walkThroughU_left_three ?_ ?_ ?_ <;> decide
  · right; right; left; refine mem_support_walkThroughU_left_three ?_ ?_ ?_ <;> decide
  · right; right; right; left; refine mem_support_walkThroughU_left_three ?_ ?_ ?_ <;> decide
  · left; refine mem_support_walkThroughU_right_three ?_ ?_ ?_ <;> decide
  · right; left; refine mem_support_walkThroughU_right_three ?_ ?_ ?_ <;> decide
  · right; right; left; refine mem_support_walkThroughU_right_three ?_ ?_ ?_ <;> decide
  · right; right; right; left; refine mem_support_walkThroughU_right_three ?_ ?_ ?_ <;> decide

/-- Concrete witness on `butterflyGraph 3`: `(butterflyGraph 3).geodesicCoverNum = 6` and
`⌈(2 : ℚ) / 3 * 2 ^ 3⌉₊ = 6`. -/
theorem butterflyGraph_three_geodesicCoverNum_witness :
    (butterflyGraph 3).geodesicCoverNum = 6 ∧ ⌈(2 : ℚ) / 3 * 2 ^ 3⌉₊ = 6 ∧
      (butterflyGraph 3).geodesicCoverNum = ⌈(2 : ℚ) / 3 * 2 ^ 3⌉₊ := by
  classical
  let q1 : Σ u v : Fin 4 × (Fin 3 → Bool), (butterflyGraph 3).Walk u v := walkThroughU 3 0 0 4
  let q2 : Σ u v : Fin 4 × (Fin 3 → Bool), (butterflyGraph 3).Walk u v := walkThroughU 3 1 1 5
  let q3 : Σ u v : Fin 4 × (Fin 3 → Bool), (butterflyGraph 3).Walk u v := walkThroughU 3 7 2 6
  let q4 : Σ u v : Fin 4 × (Fin 3 → Bool), (butterflyGraph 3).Walk u v := walkThroughU 3 4 3 7
  let q5 : Σ u v : Fin 4 × (Fin 3 → Bool), (butterflyGraph 3).Walk u v := walkThroughW 3 0 2 3
  let q6 : Σ u v : Fin 4 × (Fin 3 → Bool), (butterflyGraph 3).Walk u v := walkThroughW 3 4 6 5
  have hcov :
      (butterflyGraph 3).IsGeodesicCover (({q1, q2, q3, q4, q5, q6} : Finset _) : Set _) := by
    refine (isGeodesicCover_iff _ _).mpr ⟨fun q hq ↦ ?_, fun ⟨j, s⟩ ↦ ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      · exact isGeodesic_walkThroughU (r := 3) (by decide) (by simp only [wColor_def]; decide)
      · exact isGeodesic_walkThroughU (r := 3) (by decide) (by simp only [wColor_def]; decide)
      · exact isGeodesic_walkThroughU (r := 3) (by decide) (by simp only [wColor_def]; decide)
      · exact isGeodesic_walkThroughU (r := 3) (by decide) (by simp only [wColor_def]; decide)
      · exact isGeodesic_walkThroughW (r := 3) (by decide)
          (by simp only [uColor_def, Nat.odd_iff]; decide)
      · exact isGeodesic_walkThroughW (r := 3) (by decide)
          (by simp only [uColor_def, Nat.odd_iff]; decide)
    · have hq1 : q1 ∈ (({q1, q2, q3, q4, q5, q6} : Finset _) : Set _) := by simp
      have hq2 : q2 ∈ (({q1, q2, q3, q4, q5, q6} : Finset _) : Set _) := by simp
      have hq3 : q3 ∈ (({q1, q2, q3, q4, q5, q6} : Finset _) : Set _) := by simp
      have hq4 : q4 ∈ (({q1, q2, q3, q4, q5, q6} : Finset _) : Set _) := by simp
      have hq5 : q5 ∈ (({q1, q2, q3, q4, q5, q6} : Finset _) : Set _) := by simp
      have hq6 : q6 ∈ (({q1, q2, q3, q4, q5, q6} : Finset _) : Set _) := by simp
      obtain ⟨k, rfl⟩ := (show ∃ k : Fin 8, butterflyFinEquiv 3 k = s from
        (butterflyFinEquiv 3).surjective s)
      rcases exists_mem_coverThree_of_mem j k with h | h | h | h | h | h
      · exact ⟨q1, hq1, h⟩
      · exact ⟨q2, hq2, h⟩
      · exact ⟨q3, hq3, h⟩
      · exact ⟨q4, hq4, h⟩
      · exact ⟨q5, hq5, h⟩
      · exact ⟨q6, hq6, h⟩
  have hle : (butterflyGraph 3).geodesicCoverNum ≤ 6 :=
    (geodesicCoverNum_le_of_isGeodesicCover hcov).trans
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
        (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
          ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
            ((Finset.card_insert_le _ _).trans (by simp))))))))))
  have hceil : ⌈(2 : ℚ) / 3 * 2 ^ 3⌉₊ = 6 := by
    have hcast : (2 : ℚ) / 3 * (2 : ℚ) ^ 3 = (2 : ℚ) / 3 * ((2 ^ 3 : ℕ) : ℚ) := by push_cast; rfl
    rw [hcast, ceil_two_thirds_mul_eq]; norm_num
  have hge : 6 ≤ (butterflyGraph 3).geodesicCoverNum :=
    hceil ▸ ceil_two_thirds_le_geodesicCoverNum_butterflyGraph 3 (by decide)
  exact ⟨le_antisymm hle hge, hceil, (le_antisymm hle hge).trans hceil.symm⟩

/-- Concrete witness on `butterflyGraph 4`: `(butterflyGraph 4).geodesicCoverNum = 11` and
`⌈(2 : ℚ) / 3 * 2 ^ 4⌉₊ = 11`, showing that the closed-form formula also holds at `r = 4`
contrary to the claim `gcover(BF(4)) = 12` at `geodesic_cover_problem.tex:747`
(`arXiv:2210.12675v3`). -/
theorem butterflyGraph_four_geodesicCoverNum_witness :
    (butterflyGraph 4).geodesicCoverNum = 11 ∧ ⌈(2 : ℚ) / 3 * 2 ^ 4⌉₊ = 11 ∧
      (butterflyGraph 4).geodesicCoverNum = ⌈(2 : ℚ) / 3 * 2 ^ 4⌉₊ := by
  have heq := geodesicCoverNum_butterflyGraph_eq_of_four_le 4 le_rfl
  have hceil : ⌈(2 : ℚ) / 3 * 2 ^ 4⌉₊ = 11 := by
    have hcast : (2 : ℚ) / 3 * (2 : ℚ) ^ 4 = (2 : ℚ) / 3 * ((2 ^ 4 : ℕ) : ℚ) := by push_cast; rfl
    rw [hcast, ceil_two_thirds_mul_eq]; norm_num
  exact ⟨heq.trans hceil, hceil, heq⟩

/-- Direct refutation of the `arXiv:2210.12675v3` line-747 (`geodesic_cover_problem.tex:747`)
claim that `gcover(BF(4)) = 12`: `(butterflyGraph 4).geodesicCoverNum ≠ 12`. -/
theorem butterflyGraph_four_geodesicCoverNum_ne_twelve :
    (butterflyGraph 4).geodesicCoverNum ≠ 12 := by
  rw [butterflyGraph_four_geodesicCoverNum_witness.1]
  decide

/-- **Complete exact vertex geodesic cover number of butterfly networks (`1 ≤ r`)**: for every
`1 ≤ r`, `(butterflyGraph r).geodesicCoverNum = ⌈(2 : ℚ) / 3 * 2 ^ r⌉₊`. -/
theorem geodesicCoverNum_butterflyGraph_eq_of_one_le (r : ℕ) (hr : 1 ≤ r) :
    (butterflyGraph r).geodesicCoverNum = ⌈(2 : ℚ) / 3 * 2 ^ r⌉₊ := by
  match r with
  | 0 => omega
  | 1 => exact butterflyGraph_one_geodesicCoverNum_witness.2.2
  | 2 => exact butterflyGraph_two_geodesicCoverNum_witness.2.2
  | 3 => exact butterflyGraph_three_geodesicCoverNum_witness.2.2
  | n + 4 => exact geodesicCoverNum_butterflyGraph_eq_of_four_le (n + 4) (by omega)

end MainTheorem

end Papers.arxiv_2210_12675
