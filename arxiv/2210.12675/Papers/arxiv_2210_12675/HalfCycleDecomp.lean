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

public import Papers.arxiv_2210_12675.TwoFourEdges

/-!
# Half-Cycle Decomposition Base Case and Bridge-Walk Machinery

This module isolates the inductive predicate `HasHalfCycleDecomp r`, the explicit `r = 2`
base-case isometric cycle decomposition (`hasHalfCycleDecomp_two`), and the bit-prepending
bridge-walk machinery (`prependBit`, `bridgeWalk`, `bridgeCycle_isCycle`) used to build the
inductive isometric cycle partition of `butterflyGraph r` in Section 4 of Paul Manuel, Sandi
Klavžar, R. Prabha, and Andrew Arokiaraj,
*The geodesic cover problem for butterfly networks*
(`geodesic_cover_problem.tex`, arXiv:2210.12675v3, CC0 1.0).

## Main declarations

* `HasHalfCycleDecomp`, `hasHalfCycleDecomp_iff`, `hasHalfCycleDecomp_two`.
* `prependBit`, `prependBit_succ`, `prependBit_inj`, `eq_prependBit_tail`,
  `adj_prependBit_subEmbed`, `bridgeWalk`, `length_bridgeWalk`, `getVert_bridgeWalk_succ`,
  `mem_edgeSet_bridgeWalk_iff`, `subEmbed_ne_level_zero`, `bridgeWalk_isPath`,
  `bridgeCycle_isCycle`.

## Source correspondence

Supports  in  of
`geodesic_cover_problem.tex`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2210_12675

open SimpleGraph

/-! ### 1. Inductive Half-Cycle Decomposition Predicate and `r = 2` Base Case -/

section BaseCase

/-- Edge membership characterization for `(p.append q.reverse).edgeSet`. -/
theorem mem_edgeSet_append_reverse_iff {V : Type*} {G : SimpleGraph V} {u v : V}
    (p q : G.Walk u v) (e : Sym2 V) :
    e ∈ (p.append q.reverse).edgeSet ↔ e ∈ p.edges ∨ e ∈ q.edges := by
  simp [Walk.mem_edgeSet, Walk.edges_append, Walk.edges_reverse]

/-- Inductive hypothesis asserting that `butterflyGraph r` admits `2 ^ (r - 1)` pairwise
edge-disjoint isometric cycles formed by pairs of `2 * r`-walks `(P i, Q i)` between antipodal
level-`0` vertices `(0, s i)` and `(0, t i)` differing in bit `r - 1`. -/
def HasHalfCycleDecomp (r : ℕ) : Prop :=
  ∃ (s t : Fin (2 ^ (r - 1)) → (Fin r → Bool))
    (P Q : ∀ i : Fin (2 ^ (r - 1)), (butterflyGraph r).Walk (0, s i) (0, t i)),
    (∀ i, ∃ h : r - 1 < r, s i ⟨r - 1, h⟩ ≠ t i ⟨r - 1, h⟩) ∧
    (∀ i, (P i).length = 2 * r ∧ (Q i).length = 2 * r) ∧
    (∀ i, ((P i).append (Q i).reverse).IsIsometricCycle) ∧
    (∀ σ : Fin r → Bool, ∃ i : Fin (2 ^ (r - 1)), σ = s i ∨ σ = t i) ∧
    (Pairwise fun i j ↦
      Disjoint ((P i).append (Q i).reverse).edgeSet ((P j).append (Q j).reverse).edgeSet) ∧
    (∀ e ∈ (butterflyGraph r).edgeSet,
      ∃ i : Fin (2 ^ (r - 1)), e ∈ ((P i).append (Q i).reverse).edgeSet)

/-- Unfolding characterization of `HasHalfCycleDecomp r`. -/
theorem hasHalfCycleDecomp_iff (r : ℕ) : HasHalfCycleDecomp r ↔
    ∃ (s t : Fin (2 ^ (r - 1)) → (Fin r → Bool))
      (P Q : ∀ i : Fin (2 ^ (r - 1)), (butterflyGraph r).Walk (0, s i) (0, t i)),
      (∀ i, ∃ h : r - 1 < r, s i ⟨r - 1, h⟩ ≠ t i ⟨r - 1, h⟩) ∧
      (∀ i, (P i).length = 2 * r ∧ (Q i).length = 2 * r) ∧
      (∀ i, ((P i).append (Q i).reverse).IsIsometricCycle) ∧
      (∀ σ : Fin r → Bool, ∃ i : Fin (2 ^ (r - 1)), σ = s i ∨ σ = t i) ∧
      (Pairwise fun i j ↦
        Disjoint ((P i).append (Q i).reverse).edgeSet ((P j).append (Q j).reverse).edgeSet) ∧
      (∀ e ∈ (butterflyGraph r).edgeSet,
        ∃ i : Fin (2 ^ (r - 1)), e ∈ ((P i).append (Q i).reverse).edgeSet) := Iff.rfl

private def bf2Bits (b₀ b₁ : Bool) : Fin 2 → Bool | ⟨0, _⟩ => b₀ | ⟨1, _⟩ => b₁

private lemma adj_bf2 (j₁ j₂ : Fin 3) (a₀ a₁ b₀ b₁ : Bool)
    (hj : j₂.1 = j₁.1 + 1 ∨ j₁.1 = j₂.1 + 1)
    (hbit : (j₁.1 = 0 ∧ j₂.1 = 1 → a₁ = b₁) ∧ (j₂.1 = 0 ∧ j₁.1 = 1 → a₁ = b₁) ∧
      (j₁.1 = 1 ∧ j₂.1 = 2 → a₀ = b₀) ∧ (j₂.1 = 1 ∧ j₁.1 = 2 → a₀ = b₀)) :
    (butterflyGraph 2).Adj (j₁, bf2Bits a₀ a₁) (j₂, bf2Bits b₀ b₁) := by
  rw [butterflyGraph_adj_iff]; rcases hj with h | h
  · left; refine ⟨h, fun i hi ↦ ?_⟩; fin_cases i <;> simp at hi
    · exact (hbit.2.2.1 ⟨by omega, by omega⟩).symm
    · exact (hbit.1 ⟨by omega, by omega⟩).symm
  · right; refine ⟨h, fun i hi ↦ ?_⟩; fin_cases i <;> simp at hi
    · exact hbit.2.2.2 ⟨by omega, by omega⟩
    · exact hbit.2.1 ⟨by omega, by omega⟩

private def bf2Walk (a₀ a₁ b₀ b₁ c₀ c₁ d₀ d₁ e₀ e₁ : Bool)
    (h1 : (butterflyGraph 2).Adj (0, bf2Bits a₀ a₁) (1, bf2Bits b₀ b₁))
    (h2 : (butterflyGraph 2).Adj (1, bf2Bits b₀ b₁) (2, bf2Bits c₀ c₁))
    (h3 : (butterflyGraph 2).Adj (2, bf2Bits c₀ c₁) (1, bf2Bits d₀ d₁))
    (h4 : (butterflyGraph 2).Adj (1, bf2Bits d₀ d₁) (0, bf2Bits e₀ e₁)) :
    (butterflyGraph 2).Walk (0, bf2Bits a₀ a₁) (0, bf2Bits e₀ e₁) :=
  Walk.cons h1 (Walk.cons h2 (Walk.cons h3 (Walk.cons h4 Walk.nil)))

private def bf2P0 := bf2Walk false false false false false false false true false true
  (adj_bf2 0 1 _ _ _ _ (Or.inl rfl) (by simp)) (adj_bf2 1 2 _ _ _ _ (Or.inl rfl) (by simp))
  (adj_bf2 2 1 _ _ _ _ (Or.inr rfl) (by simp)) (adj_bf2 1 0 _ _ _ _ (Or.inr rfl) (by simp))

private def bf2Q0 := bf2Walk false false true false true true true true false true
  (adj_bf2 0 1 _ _ _ _ (Or.inl rfl) (by simp)) (adj_bf2 1 2 _ _ _ _ (Or.inl rfl) (by simp))
  (adj_bf2 2 1 _ _ _ _ (Or.inr rfl) (by simp)) (adj_bf2 1 0 _ _ _ _ (Or.inr rfl) (by simp))

private def bf2P1 := bf2Walk true false true false true false true true true true
  (adj_bf2 0 1 _ _ _ _ (Or.inl rfl) (by simp)) (adj_bf2 1 2 _ _ _ _ (Or.inl rfl) (by simp))
  (adj_bf2 2 1 _ _ _ _ (Or.inr rfl) (by simp)) (adj_bf2 1 0 _ _ _ _ (Or.inr rfl) (by simp))

private def bf2Q1 := bf2Walk true false false false false true false true true true
  (adj_bf2 0 1 _ _ _ _ (Or.inl rfl) (by simp)) (adj_bf2 1 2 _ _ _ _ (Or.inl rfl) (by simp))
  (adj_bf2 2 1 _ _ _ _ (Or.inr rfl) (by simp)) (adj_bf2 1 0 _ _ _ _ (Or.inr rfl) (by simp))

private lemma four_le_dist_bf2_level_one {u v : Fin 3 × (Fin 2 → Bool)}
    (hu : u.1.1 = 1) (hv : v.1.1 = 1) (hb0 : u.2 ⟨0, by decide⟩ ≠ v.2 ⟨0, by decide⟩)
    (hb1 : u.2 ⟨1, by decide⟩ ≠ v.2 ⟨1, by decide⟩) : 4 ≤ (butterflyGraph 2).dist u v := by
  obtain ⟨p, hp⟩ := (connected_butterflyGraph 2).exists_walk_length_eq_dist u v; rw [← hp]
  obtain ⟨z0, hz0, hz0_lev⟩ := exists_level_zero_of_bit_zero_ne (r := 2) (by decide) hb0 p
  obtain ⟨z2, hz2, hz2_lev⟩ := exists_level_last_of_bit_last_ne (r := 2) (by decide) hb1 p
  obtain ⟨q₁, q₂, rfl⟩ := Walk.mem_support_iff_exists_append.mp hz0; rw [Walk.length_append]
  rcases (Walk.mem_support_append_iff _ _).mp hz2 with hz2_1 | hz2_2
  · obtain ⟨r₁, r₂, rfl⟩ := Walk.mem_support_iff_exists_append.mp hz2_1
    have h1 := natAbs_level_sub_le_length_walk r₁; have h2 := natAbs_level_sub_le_length_walk r₂
    have h3 := natAbs_level_sub_le_length_walk q₂; rw [Walk.length_append]; omega
  · obtain ⟨r₁, r₂, rfl⟩ := Walk.mem_support_iff_exists_append.mp hz2_2
    have h1 := natAbs_level_sub_le_length_walk q₁; have h2 := natAbs_level_sub_le_length_walk r₁
    have h3 := natAbs_level_sub_le_length_walk r₂; rw [Walk.length_append]; omega

/-- Explicit `2`-cycle isometric edge partition of `butterflyGraph 2`. -/
theorem hasHalfCycleDecomp_two : HasHalfCycleDecomp 2 := by
  let s : Fin 2 → (Fin 2 → Bool) :=
    fun i ↦ if i.1 = 0 then bf2Bits false false else bf2Bits true false
  let t : Fin 2 → (Fin 2 → Bool) :=
    fun i ↦ if i.1 = 0 then bf2Bits false true else bf2Bits true true
  let P : ∀ i : Fin 2, (butterflyGraph 2).Walk (0, s i) (0, t i) := fun i ↦
    match i with | ⟨0, _⟩ => bf2P0 | ⟨1, _⟩ => bf2P1
  let Q : ∀ i : Fin 2, (butterflyGraph 2).Walk (0, s i) (0, t i) := fun i ↦
    match i with | ⟨0, _⟩ => bf2Q0 | ⟨1, _⟩ => bf2Q1
  have hdisj2 : Disjoint (bf2P0.append bf2Q0.reverse).edges.toFinset
      (bf2P1.append bf2Q1.reverse).edges.toFinset := by
    rw [Finset.disjoint_iff_inter_eq_empty]; decide
  have hcov2 : (butterflyGraph 2).edgeFinset ⊆
      (bf2P0.append bf2Q0.reverse).edges.toFinset ∪
        (bf2P1.append bf2Q1.reverse).edges.toFinset := by decide
  refine (hasHalfCycleDecomp_iff 2).mpr ⟨s, t, P, Q,
    fun i ↦ by fin_cases i <;> exact ⟨by decide, by decide⟩,
    fun i ↦ by fin_cases i <;> exact ⟨rfl, rfl⟩, fun i ↦ ?_, fun σ ↦ ?_, fun i j hij ↦ ?_,
    fun e he ↦ ?_⟩
  · have hc : ∀ {u : Fin 3 × (Fin 2 → Bool)} {c : (butterflyGraph 2).Walk u u},
        c.IsCycle → c.length = 8 →
        ((c.getVert 0).1.1 = 0 ∧ (c.getVert 4).1.1 = 0 ∧
          (c.getVert 0).2 ⟨1, by decide⟩ ≠ (c.getVert 4).2 ⟨1, by decide⟩) →
        ((c.getVert 1).1.1 = 1 ∧ (c.getVert 5).1.1 = 1 ∧
          (c.getVert 1).2 ⟨0, by decide⟩ ≠ (c.getVert 5).2 ⟨0, by decide⟩ ∧
          (c.getVert 1).2 ⟨1, by decide⟩ ≠ (c.getVert 5).2 ⟨1, by decide⟩) →
        ((c.getVert 2).1.1 = 2 ∧ (c.getVert 6).1.1 = 2 ∧
          (c.getVert 2).2 ⟨0, by decide⟩ ≠ (c.getVert 6).2 ⟨0, by decide⟩) →
        ((c.getVert 3).1.1 = 1 ∧ (c.getVert 7).1.1 = 1 ∧
          (c.getVert 3).2 ⟨0, by decide⟩ ≠ (c.getVert 7).2 ⟨0, by decide⟩ ∧
          (c.getVert 3).2 ⟨1, by decide⟩ ≠ (c.getVert 7).2 ⟨1, by decide⟩) →
        c.IsIsometricCycle := fun hcyc hlen h0 h1 h2 h3 ↦
      isIsometricCycle_of_antipodal_dist hcyc (d := 4) hlen fun m hm ↦ by
        interval_cases m
        · have hd := sub_level_add_le_dist_of_bit_last_ne (r := 2) (by decide) h0.2.2
          rw [h0.1, h0.2.1] at hd; exact hd
        · exact four_le_dist_bf2_level_one h1.1 h1.2.1 h1.2.2.1 h1.2.2.2
        · have hd := add_level_le_dist_of_bit_zero_ne (r := 2) (by decide) h2.2.2
          rw [h2.1, h2.2.1] at hd; exact hd
        · exact four_le_dist_bf2_level_one h3.1 h3.2.1 h3.2.2.1 h3.2.2.2
    fin_cases i <;> exact hc ⟨⟨by rw [Walk.isTrail_def]; decide,
        fun h ↦ absurd (congrArg Walk.length h) (by decide)⟩, by decide⟩ rfl
      ⟨rfl, rfl, by decide⟩ ⟨rfl, rfl, by decide, by decide⟩
      ⟨rfl, rfl, by decide⟩ ⟨rfl, rfl, by decide, by decide⟩
  · rw [show σ = bf2Bits (σ 0) (σ 1) from by funext k; fin_cases k <;> rfl]
    cases h0 : σ 0 <;> cases h1 : σ 1 <;>
      [exact ⟨0, Or.inl rfl⟩; exact ⟨0, Or.inr rfl⟩;
       exact ⟨1, Or.inl rfl⟩; exact ⟨1, Or.inr rfl⟩]
  · dsimp only; rw [Set.disjoint_left]; intro e hei hej
    have hei' := List.mem_toFinset.mpr (Walk.mem_edgeSet.mp hei)
    have hej' := List.mem_toFinset.mpr (Walk.mem_edgeSet.mp hej)
    fin_cases i <;> fin_cases j <;>
      [exact hij rfl; exact Finset.disjoint_left.mp hdisj2 hei' hej';
       exact Finset.disjoint_left.mp hdisj2 hej' hei'; exact hij rfl]
  · rcases Finset.mem_union.mp (hcov2 (mem_edgeFinset.mpr he)) with h0 | h1 <;>
      [exact ⟨0, Walk.mem_edgeSet.mpr (List.mem_toFinset.mp h0)⟩;
       exact ⟨1, Walk.mem_edgeSet.mpr (List.mem_toFinset.mp h1)⟩]

end BaseCase

/-! ### 2. Bit Prepending and Bridge-Walk Construction -/

section BridgeWalks

/-- Prepend leading bit `b` at coordinate `0` to a bit string `s : Fin r → Bool`. -/
def prependBit {r : ℕ} (b : Bool) (s : Fin r → Bool) : Fin (r + 1) → Bool :=
  fun i ↦ if hi : i.1 = 0 then b else s ⟨i.1 - 1, by omega⟩

@[simp] theorem prependBit_zero {r : ℕ} (b : Bool) (s : Fin r → Bool) :
    prependBit b s 0 = b := by rfl

@[simp] theorem prependBit_succ {r : ℕ} (b : Bool) (s : Fin r → Bool) (i : Fin r) :
    prependBit b s i.succ = s i := by simp [prependBit]

/-- Injectivity of `prependBit`. -/
theorem prependBit_inj {r : ℕ} {b₁ b₂ : Bool} {s₁ s₂ : Fin r → Bool}
    (h : prependBit b₁ s₁ = prependBit b₂ s₂) : b₁ = b₂ ∧ s₁ = s₂ :=
  ⟨by simpa [prependBit_zero] using congrFun h 0,
   funext fun i ↦ by simpa [prependBit_succ] using congrFun h i.succ⟩

/-- Reconstruct a bit string `σ : Fin (r + 1) → Bool` from `σ 0` and its tail via `prependBit`. -/
theorem eq_prependBit_tail {r : ℕ} (σ : Fin (r + 1) → Bool) :
    σ = prependBit (σ 0) (fun i : Fin r ↦ σ i.succ) := by
  funext j
  cases j using Fin.cases with
  | zero => exact (prependBit_zero (σ 0) (fun k : Fin r ↦ σ k.succ)).symm
  | succ i => exact (prependBit_succ (σ 0) (fun k : Fin r ↦ σ k.succ) i).symm

/-- Adjacency between `(0, prependBit c s)` and `butterflySubEmbed (r + 1) _ b (0, s)`. -/
theorem adj_prependBit_subEmbed {r : ℕ} (c b : Bool) (s : Fin r → Bool) :
    (butterflyGraph (r + 1)).Adj (0, prependBit c s)
      (butterflySubEmbed (r + 1) (Nat.succ_pos r) b (0, s)) := by
  rw [butterflyGraph_adj_iff]; left
  refine ⟨by rw [butterflySubEmbed_apply]; rfl, fun i hi ↦ ?_⟩
  simp only [Fin.val_zero] at hi; rw [butterflySubEmbed_apply]; simp [prependBit, hi]

/-- Bridge walk in `butterflyGraph (r + 1)` lifting a level-`0` walk `W` of `butterflyGraph r`
into sub-butterfly `b` and connecting endpoints back to `(0, prependBit c s)` and
`(0, prependBit c t)`. -/
def bridgeWalk {r : ℕ} (c b : Bool) {s t : Fin r → Bool}
    (W : (butterflyGraph r).Walk (0, s) (0, t)) :
    (butterflyGraph (r + 1)).Walk (0, prependBit c s) (0, prependBit c t) :=
  Walk.cons (adj_prependBit_subEmbed c b s)
    ((W.map (butterflySubEmbed (r + 1) (Nat.succ_pos r) b).toHom).concat
      (adj_prependBit_subEmbed c b t).symm)

/-- Length of `bridgeWalk c b W`. -/
@[simp] theorem length_bridgeWalk {r : ℕ} (c b : Bool) {s t : Fin r → Bool}
    (W : (butterflyGraph r).Walk (0, s) (0, t)) :
    (bridgeWalk c b W).length = W.length + 2 := by simp [bridgeWalk]

/-- Interior vertex `k + 1` along `bridgeWalk c b W` equals `butterflySubEmbed _ b (W.getVert k)`.
-/
theorem getVert_bridgeWalk_succ {r : ℕ} (c b : Bool) {s t : Fin r → Bool}
    (W : (butterflyGraph r).Walk (0, s) (0, t)) {k : ℕ} (hk : k ≤ W.length) :
    (bridgeWalk c b W).getVert (k + 1) =
      butterflySubEmbed (r + 1) (Nat.succ_pos r) b (W.getVert k) := by
  simp only [bridgeWalk, Walk.getVert_cons_succ, Walk.concat_eq_append]
  rw [Walk.getVert_append']; split_ifs with hk'
  · rw [Walk.getVert_map]; rfl
  · exfalso; apply hk'; simpa using hk

/-- Edge characterization for `bridgeWalk c b W`. -/
theorem mem_edgeSet_bridgeWalk_iff {r : ℕ} (c b : Bool) {s t : Fin r → Bool}
    (W : (butterflyGraph r).Walk (0, s) (0, t))
    (e : Sym2 (Fin (r + 2) × (Fin (r + 1) → Bool))) :
    e ∈ (bridgeWalk c b W).edges ↔
      e = s((0, prependBit c s), butterflySubEmbed (r + 1) (Nat.succ_pos r) b (0, s)) ∨
      e = s((0, prependBit c t), butterflySubEmbed (r + 1) (Nat.succ_pos r) b (0, t)) ∨
      ∃ e₀ ∈ W.edges, e = Sym2.map (butterflySubEmbed (r + 1) (Nat.succ_pos r) b) e₀ := by
  simp only [bridgeWalk, Walk.concat_eq_append, Walk.edges_cons, Walk.edges_append,
    Walk.edges_nil, List.mem_cons, List.mem_append, List.mem_nil_iff, or_false, Walk.edges_map,
    List.mem_map]
  constructor
  · rintro (rfl | ⟨e₀, he₀, rfl⟩ | rfl) <;>
      [exact Or.inl rfl; exact Or.inr (Or.inr ⟨e₀, he₀, rfl⟩); exact Or.inr (Or.inl Sym2.eq_swap)]
  · rintro (rfl | rfl | ⟨e₀, he₀, rfl⟩) <;>
      [exact Or.inl rfl; exact Or.inr (Or.inr Sym2.eq_swap); exact Or.inr (Or.inl ⟨e₀, he₀, rfl⟩)]

/-- Images of `butterflySubEmbed` never lie at level `0`. -/
theorem subEmbed_ne_level_zero {r : ℕ} (b : Bool) (w : Fin (r + 1) × (Fin r → Bool))
    (z : Fin (r + 1) → Bool) :
    butterflySubEmbed (r + 1) (Nat.succ_pos r) b w ≠ (0, z) := fun h ↦ by
  have h1 := one_le_level_butterflySubEmbed (r + 1) (Nat.succ_pos r) b w; rw [h] at h1; simp at h1

/-- `bridgeWalk c b W` is a path whenever `s ≠ t` and `W` is a path. -/
theorem bridgeWalk_isPath {r : ℕ} (c b : Bool) {s t : Fin r → Bool}
    (hst : s ≠ t) {W : (butterflyGraph r).Walk (0, s) (0, t)} (hW : W.IsPath) :
    (bridgeWalk c b W).IsPath := by
  let ι := butterflySubEmbed (r + 1) (Nat.succ_pos r) b
  have hcat : ((W.map ι.toHom).concat (adj_prependBit_subEmbed c b t).symm).IsPath :=
    (Walk.isPath_concat _).mpr ⟨hW.map ι.injective, fun hmem ↦ by
      rw [Walk.support_map, List.mem_map] at hmem; obtain ⟨w, _, hw⟩ := hmem
      exact subEmbed_ne_level_zero b w (prependBit c t) hw⟩
  refine (Walk.cons_isPath_iff _ _).mpr ⟨hcat, fun hmem ↦ ?_⟩
  rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hmem
  rcases hmem with hsub | heq
  · rw [Walk.support_map, List.mem_map] at hsub; obtain ⟨w, _, hw⟩ := hsub
    exact subEmbed_ne_level_zero b w (prependBit c s) hw
  · exact hst (prependBit_inj (congrArg Prod.snd heq)).2

/-- Gluing `bridgeWalk c false W` and `(bridgeWalk c true W).reverse` produces a simple cycle. -/
theorem bridgeCycle_isCycle {r : ℕ} (c : Bool) {s t : Fin r → Bool}
    (hst : s ≠ t) {W : (butterflyGraph r).Walk (0, s) (0, t)} (hW : W.IsPath) :
    ((bridgeWalk c false W).append (bridgeWalk c true W).reverse).IsCycle := by
  refine Walk.IsPath.isCycle_append (bridgeWalk_isPath c false hst hW)
    (bridgeWalk_isPath c true hst hW).reverse ?_ (Or.inl (by rw [length_bridgeWalk]; omega))
  intro z hzP hzQ
  have hzP' : z ∈ ((W.map (butterflySubEmbed (r + 1) (Nat.succ_pos r) false).toHom).concat
      (adj_prependBit_subEmbed c false t).symm).support := by simpa [bridgeWalk] using hzP
  have hzQ' : z ∈ (bridgeWalk c true W).support.dropLast := by
    rwa [Walk.support_reverse, List.tail_reverse, List.mem_reverse] at hzQ
  rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hzP'
  have hzQ'' : z = (0, prependBit c s) ∨
      z ∈ (W.map (butterflySubEmbed (r + 1) (Nat.succ_pos r) true).toHom).support := by
    have hsup : (bridgeWalk c true W).support = (0, prependBit c s) ::
        ((W.map (butterflySubEmbed (r + 1) (Nat.succ_pos r) true).toHom).support ++
          [(0, prependBit c t)]) := by simp [bridgeWalk, Walk.support_concat]
    rw [hsup, List.dropLast_cons_of_ne_nil (by simp), List.dropLast_concat] at hzQ'
    simpa using hzQ'
  rcases hzP' with hPf | rfl
  · rw [Walk.support_map, List.mem_map] at hPf; obtain ⟨w₁, _, rfl⟩ := hPf
    rcases hzQ'' with heq | hQt
    · exact subEmbed_ne_level_zero false w₁ (prependBit c s) heq
    · rw [Walk.support_map, List.mem_map] at hQt; obtain ⟨w₂, _, hw⟩ := hQt
      have hb := congrFun (congrArg Prod.snd hw) ⟨0, Nat.succ_pos r⟩
      change (butterflySubEmbed (r + 1) (Nat.succ_pos r) true w₂).2 ⟨0, Nat.succ_pos r⟩ =
        (butterflySubEmbed (r + 1) (Nat.succ_pos r) false w₁).2 ⟨0, Nat.succ_pos r⟩ at hb
      rw [butterflySubEmbed_bit_zero, butterflySubEmbed_bit_zero] at hb; cases hb
  · rcases hzQ'' with heq | hQt
    · exact hst (prependBit_inj (congrArg Prod.snd heq)).2.symm
    · rw [Walk.support_map, List.mem_map] at hQt; obtain ⟨w₂, _, hw⟩ := hQt
      exact subEmbed_ne_level_zero true w₂ (prependBit c t) hw

end BridgeWalks

end Papers.arxiv_2210_12675
