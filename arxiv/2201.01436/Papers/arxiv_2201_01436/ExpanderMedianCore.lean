module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ching-Lueh Chang, "Deterministic metric
   $1$-median selection with very few queries", arXiv:2201.01436,
   https://arxiv.org/abs/2201.01436, DOI: https://doi.org/10.1016/j.tcs.2024.114720. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.Expander.Mixing
public import Papers.arxiv_2201_01436.MetricOneMedian

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spectral Expander $k$-Core Analysis for Nonadaptive Metric $1$-Median

Self-contained spectral-expander analysis underpinning Theorem 6 (,
`median_lower_bound_few_queries.tex:755-764`) of Ching-Lueh Chang, *Deterministic metric
$1$-median selection with very few queries* (`arXiv:2201.01436`), built on the explicit lazy
shear-translation rotation maps `Cslib.RotationMap.shearTranslation` and their graph powers
`Cslib.RotationMap.pow` under standard Lean axioms.

Given a `D`-regular rotation map `G : Cslib.RotationMap V L` (`4 ∣ D`, `D ≥ 1`) with spectral
expansion at most `γ ≤ 1 / 32` on a finite metric space `(V, d)` of size `N ≥ 16`:
1. The Markov ball of radius `16 * OPT / N` around an exact `1`-median contains a `(3 * D / 4)`-core
   `C` of cardinality `#C ≥ 7 * N / 8 > N / 2`, all of whose internal edges have metric length at
   most `32 * OPT / N` (`exists_dense_expander_core`).
2. Every `(τ, 3 * D / 4)`-core `K` of cardinality `#K > N / 2` has weighted graph diameter (and
   hence metric diameter) at most `2 * k₀ * τ` whenever `N ≤ (1 / (16 * γ ^ 2)) ^ k₀`
   (`rotDist_le_of_isDistCore`).
3. The sum of weighted shortest-walk distances from `V \ C` back into `C` is at most `4 * OPT`
   (`sum_exitDist_le_four_mul_medianCost`).
4. Consequently, every point of any `(τ*, 3 * D / 4)`-core `K` with `#K > N / 2` and
   `τ* ≤ 32 * OPT / N` is a `(132 * k₀)`-approximate `1`-median of `V`
   (`isApproxOneMedian_of_isDistCore`).

## Main definitions

* `Papers.arxiv_2201_01436.goodDeg`, `Papers.arxiv_2201_01436.IsDistCore`: threshold-filtered
  internal degree and `(τ, k)`-core predicate on a rotation map over a metric space.
* `Papers.arxiv_2201_01436.shearExpander`: explicit `16 ^ t`-regular rotation map on
  `ZMod m × ZMod m` obtained as the `t`-th power of the lazy shear-translation expander.
* `Papers.arxiv_2201_01436.finShearExpander`: explicit computable transport of
  `shearExpander m t` to `Fin (m * m)` and `Fin (16 ^ t)`.

## Main results

* `Papers.arxiv_2201_01436.exists_dense_expander_core`: existence of a majority `(3 * D / 4)`-core
  with realized maximum internal edge weight `τ ≤ 32 * OPT / N`.
* `Papers.arxiv_2201_01436.isApproxOneMedian_of_isDistCore`: every vertex in a majority
  `(τ*, 3 * D / 4)`-core with `τ* ≤ 32 * OPT / N` is a `(132 * k₀)`-approximate `1`-median.
* `Papers.arxiv_2201_01436.spectralExpansion_finShearExpander_le`: explicit spectral expansion
  and exponential growth bounds for `finShearExpander m (expanderPower ε)`.
-/

public section

namespace Papers.arxiv_2201_01436

open Finset
open scoped BigOperators

/-! ### 1. Filtered degrees, `(τ, k)`-cores, and weighted walks on rotation maps -/

/-- Number of darts of `G` at `u` landing inside `S`. -/
def rotInDeg {V L : Type*} [DecidableEq V] [Fintype L]
    (G : Cslib.RotationMap V L) (S : Finset V) (u : V) : ℕ :=
  #{w : L | G.neighbor u w ∈ S}

/-- Number of darts of `G` at `u` landing inside `S` with metric weight at most `τ`. -/
noncomputable def goodDeg {V L : Type*} [DecidableEq V] [Fintype L] [Dist V]
    (G : Cslib.RotationMap V L) (τ : ℝ) (S : Finset V) (u : V) : ℕ := by
  classical
  exact #{w : L | G.neighbor u w ∈ S ∧ dist u (G.neighbor u w) ≤ τ}

/-- A subset `S ⊆ V` is a `(τ, k)`-core of `G` if every `u ∈ S` has at least `k` incident darts
landing in `S` of metric length at most `τ`. -/
def IsDistCore {V L : Type*} [DecidableEq V] [Fintype L] [Dist V]
    (G : Cslib.RotationMap V L) (k : ℕ) (τ : ℝ) (S : Finset V) : Prop :=
  ∀ u ∈ S, k ≤ goodDeg G τ S u

/-- Explicit filter-cardinality formula for `goodDeg`. -/
theorem goodDeg_eq_card {V L : Type*} [DecidableEq V] [Fintype L] [Dist V]
    (G : Cslib.RotationMap V L) (τ : ℝ) (S : Finset V) (u : V) [DecidablePred fun w : L ↦
      G.neighbor u w ∈ S ∧ dist u (G.neighbor u w) ≤ τ] :
    goodDeg G τ S u = #{w : L | G.neighbor u w ∈ S ∧ dist u (G.neighbor u w) ≤ τ} := by
  classical
  dsimp only [goodDeg]
  congr!

/-- The empty set is vacuously a `(τ, k)`-core. -/
@[simp]
theorem isDistCore_empty {V L : Type*} [DecidableEq V] [Fintype L] [Dist V]
    (G : Cslib.RotationMap V L) (k : ℕ) (τ : ℝ) : IsDistCore G k τ ∅ :=
  fun _ h ↦ (notMem_empty _ h).elim

/-- Characterization of `IsDistCore G k τ S`: every `u ∈ S` satisfies `k ≤ goodDeg G τ S u`. -/
theorem isDistCore_iff {V L : Type*} [DecidableEq V] [Fintype L] [Dist V]
    {G : Cslib.RotationMap V L} {k : ℕ} {τ : ℝ} {S : Finset V} :
    IsDistCore G k τ S ↔ ∀ u ∈ S, k ≤ goodDeg G τ S u :=
  Iff.rfl

/-- Monotonicity of `goodDeg` in both the threshold `τ` and vertex set `S`. -/
theorem goodDeg_mono {V L : Type*} [DecidableEq V] [Fintype L] [Dist V]
    (G : Cslib.RotationMap V L) {τ₁ τ₂ : ℝ} {S₁ S₂ : Finset V}
    (hτ : τ₁ ≤ τ₂) (hS : S₁ ⊆ S₂) (u : V) :
    goodDeg G τ₁ S₁ u ≤ goodDeg G τ₂ S₂ u := by
  classical
  exact card_le_card fun w hw ↦ by
    simp only [mem_filter, mem_univ, true_and] at hw ⊢
    exact ⟨hS hw.1, hw.2.trans hτ⟩

/-- Summing `rotInDeg G T u` over `u ∈ S` yields `#(G.interedges S T)`. -/
theorem sum_rotInDeg_eq_card_interedges {V L : Type*} [DecidableEq V] [Fintype L]
    (G : Cslib.RotationMap V L) (S T : Finset V) :
    ∑ u ∈ S, rotInDeg G T u = #(G.interedges S T) := by
  simp only [rotInDeg, Cslib.RotationMap.interedges, card_filter, sum_product]

/-- Formal walks along darts of a rotation map `G`. -/
inductive RotWalk {V L : Type*} (G : Cslib.RotationMap V L) : V → V → Type _
  /-- Trivial zero-step walk at `u`. -/
  | nil (u : V) : RotWalk G u u
  /-- Prepend dart `(u, w)` to a walk from `G.neighbor u w` to `v`. -/
  | cons {u v : V} (w : L) (rest : RotWalk G (G.neighbor u w) v) : RotWalk G u v

namespace RotWalk

/-- Concatenate two rotation-map walks. -/
def append {V L : Type*} {G : Cslib.RotationMap V L} {u v z : V} :
    RotWalk G u v → RotWalk G v z → RotWalk G u z
  | .nil _, q => q
  | .cons w rest, q => .cons w (rest.append q)

/-- Metric weight (sum of endpoint distances) of a rotation-map walk. -/
def weight {V L : Type*} [Dist V] {G : Cslib.RotationMap V L} {u v : V} :
    RotWalk G u v → ℝ
  | .nil _ => 0
  | .cons (u := u) w rest => dist u (G.neighbor u w) + rest.weight

/-- `weight` is additive under `append`. -/
theorem weight_append {V L : Type*} [Dist V] {G : Cslib.RotationMap V L} {u v z : V}
    (p : RotWalk G u v) (q : RotWalk G v z) :
    (p.append q).weight = p.weight + q.weight := by
  induction p with
  | nil _ => simp [append, weight]
  | cons w rest ih => simp [append, weight, ih, add_assoc]

/-- Reverse a rotation-map walk using `G.rot_involutive`. -/
def reverse {V L : Type*} {G : Cslib.RotationMap V L} {u v : V} :
    RotWalk G u v → RotWalk G v u
  | .nil u => .nil u
  | .cons (u := u) w rest =>
    let back : RotWalk G (G.neighbor u w) u :=
      .cons (G.rot (u, w)).2
        (Eq.rec (motive := fun z _ ↦ RotWalk G z u) (.nil u) (G.neighbor_neighbor_rot u w).symm)
    rest.reverse.append back

/-- In a metric space, every rotation-map walk has nonnegative weight bounding `dist u v`. -/
theorem dist_le_weight {V L : Type*} [MetricSpace V] {G : Cslib.RotationMap V L} {u v : V}
    (p : RotWalk G u v) : dist u v ≤ p.weight := by
  induction p with
  | nil u => simp [weight]
  | @cons u v w rest ih =>
    simp only [weight]
    linarith [dist_triangle u (G.neighbor u w) v]

/-- Every rotation-map walk in a metric space has nonnegative weight. -/
theorem weight_nonneg {V L : Type*} [MetricSpace V] {G : Cslib.RotationMap V L} {u v : V}
    (p : RotWalk G u v) : 0 ≤ p.weight :=
  dist_nonneg.trans p.dist_le_weight

/-- Reversing a walk preserves its metric weight. -/
theorem weight_reverse {V L : Type*} [MetricSpace V] {G : Cslib.RotationMap V L} {u v : V}
    (p : RotWalk G u v) : p.reverse.weight = p.weight := by
  induction p with
  | nil _ => simp [reverse]
  | @cons u v w rest ih =>
    simp only [reverse, weight_append, ih, weight]
    have hback : ∀ {z : V} (hz : u = z),
        (Eq.rec (motive := fun z _ ↦ RotWalk G z u) (.nil u) hz).weight = 0 := by
      rintro _ rfl
      simp [weight]
    rw [hback (G.neighbor_neighbor_rot u w).symm, add_zero, G.neighbor_neighbor_rot u w,
      dist_comm (G.neighbor u w) u, add_comm]

end RotWalk

/-- A rotation map with `spectralExpansion < 1` and nonempty label type connects every pair of
vertices by a `RotWalk`. -/
theorem nonempty_rotWalk_of_spectralExpansion_lt_one {V L : Type*} [Fintype V] [Fintype L]
    [Nonempty L] (G : Cslib.RotationMap V L) (hγ : G.spectralExpansion < 1) (u v : V) :
    Nonempty (RotWalk G u v) := by
  classical
  let S : Finset V := univ.filter fun z ↦ Nonempty (RotWalk G u z)
  have hu : u ∈ S := mem_filter.mpr ⟨mem_univ u, ⟨.nil u⟩⟩
  have hclosed : G.interedges S Sᶜ = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro p hp
    rw [Cslib.RotationMap.mem_interedges, mem_compl] at hp
    rcases (mem_filter.mp hp.1).2 with ⟨pw⟩
    exact hp.2 (mem_filter.mpr ⟨mem_univ _, ⟨pw.append (.cons p.2 (.nil _))⟩⟩)
  have heml := G.le_card_interedges_compl S
  rw [hclosed, card_empty, Nat.cast_zero] at heml
  have hN : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨u⟩)
  have hD : (0 : ℝ) < Fintype.card L := Nat.cast_pos.mpr Fintype.card_pos
  have hS : (0 : ℝ) < #S := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨u, hu⟩)
  have h1γ : 0 < 1 - G.spectralExpansion := sub_pos.mpr hγ
  have hSc0 : (#Sᶜ : ℝ) = 0 := by
    by_contra hne
    have hpos : 0 < (#Sᶜ : ℝ) := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hne)
    have : 0 < (1 - G.spectralExpansion) * Fintype.card L * #S * #Sᶜ / Fintype.card V := by
      positivity
    linarith
  have hSc_empty : Sᶜ = ∅ := card_eq_zero.mp (by exact_mod_cast hSc0)
  have hvS : v ∈ S := by
    by_contra hnv
    have : v ∈ Sᶜ := mem_compl.mpr hnv
    simp [hSc_empty] at this
  exact (mem_filter.mp hvS).2

/-- Shortest weighted-walk distance between `u` and `v` in `G`. -/
noncomputable def rotDist {V L : Type*} [MetricSpace V] (G : Cslib.RotationMap V L)
    (u v : V) : ℝ :=
  sInf {x : ℝ | ∃ p : RotWalk G u v, p.weight = x}

private lemma bddBelow_rotWalk_weights {V L : Type*} [MetricSpace V]
    (G : Cslib.RotationMap V L) (u v : V) :
    BddBelow {x : ℝ | ∃ p : RotWalk G u v, p.weight = x} :=
  ⟨0, fun _ ⟨p, hp⟩ ↦ hp ▸ p.weight_nonneg⟩

private lemma rotDist_le_weight {V L : Type*} [MetricSpace V] {G : Cslib.RotationMap V L}
    {u v : V} (p : RotWalk G u v) : rotDist G u v ≤ p.weight :=
  csInf_le (bddBelow_rotWalk_weights G u v) ⟨p, rfl⟩

private lemma dist_le_rotDist {V L : Type*} [Fintype V] [Fintype L] [Nonempty L] [MetricSpace V]
    {G : Cslib.RotationMap V L} (hγ : G.spectralExpansion < 1) (u v : V) :
    dist u v ≤ rotDist G u v := by
  obtain ⟨p₀⟩ := nonempty_rotWalk_of_spectralExpansion_lt_one G hγ u v
  exact le_csInf ⟨p₀.weight, p₀, rfl⟩ fun _ ⟨p, hp⟩ ↦ hp ▸ p.dist_le_weight

private lemma rotDist_self {V L : Type*} [MetricSpace V] (G : Cslib.RotationMap V L) (u : V) :
    rotDist G u u = 0 :=
  le_antisymm (by simpa [RotWalk.weight] using rotDist_le_weight (RotWalk.nil (G := G) u))
    (le_csInf ⟨0, .nil u, rfl⟩ fun _ ⟨p, hp⟩ ↦ hp ▸ p.weight_nonneg)

private lemma rotDist_comm {V L : Type*} [MetricSpace V] (G : Cslib.RotationMap V L) (u v : V) :
    rotDist G u v = rotDist G v u := by
  unfold rotDist
  congr 1
  ext x
  exact ⟨fun ⟨p, hp⟩ ↦ ⟨p.reverse, p.weight_reverse.trans hp⟩,
    fun ⟨p, hp⟩ ↦ ⟨p.reverse, p.weight_reverse.trans hp⟩⟩

private lemma rotDist_triangle {V L : Type*} [Fintype V] [Fintype L] [Nonempty L] [MetricSpace V]
    {G : Cslib.RotationMap V L} (hγ : G.spectralExpansion < 1) (u v z : V) :
    rotDist G u z ≤ rotDist G u v + rotDist G v z := by
  obtain ⟨p₀⟩ := nonempty_rotWalk_of_spectralExpansion_lt_one G hγ u v
  obtain ⟨q₀⟩ := nonempty_rotWalk_of_spectralExpansion_lt_one G hγ v z
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have hδ2 : 0 < δ / 2 := half_pos hδ
  have hne1 : ({x : ℝ | ∃ p : RotWalk G u v, p.weight = x}).Nonempty := ⟨p₀.weight, p₀, rfl⟩
  have hne2 : ({x : ℝ | ∃ p : RotWalk G v z, p.weight = x}).Nonempty := ⟨q₀.weight, q₀, rfl⟩
  obtain ⟨x, ⟨p, rfl⟩, hpx⟩ := exists_lt_of_csInf_lt hne1
    (lt_add_of_pos_right (rotDist G u v) hδ2)
  obtain ⟨y, ⟨q, rfl⟩, hqy⟩ := exists_lt_of_csInf_lt hne2
    (lt_add_of_pos_right (rotDist G v z) hδ2)
  have hle := rotDist_le_weight (p.append q)
  rw [RotWalk.weight_append] at hle
  linarith

private lemma rotDist_neighbor_le {V L : Type*} [MetricSpace V] (G : Cslib.RotationMap V L)
    (u : V) (w : L) : rotDist G u (G.neighbor u w) ≤ dist u (G.neighbor u w) := by
  simpa [RotWalk.weight] using rotDist_le_weight (RotWalk.cons (G := G) w (.nil _))

/-! ### 2. Existence of a dense `(3 * D / 4)`-core inside the Markov ball -/

private noncomputable def peelUnweighted {V L : Type*} [DecidableEq V] [Fintype L]
    (G : Cslib.RotationMap V L) (k : ℕ) : ℕ → Finset V → Finset V × List V
  | 0, S => (S, [])
  | fuel + 1, S =>
    if h : ∃ u ∈ S, rotInDeg G S u < k then
      let u := Classical.choose h
      let res := peelUnweighted G k fuel (S.erase u)
      (res.1, u :: res.2)
    else
      (S, [])

private lemma peelUnweighted_spec {V L : Type*} [DecidableEq V] [Fintype L]
    (G : Cslib.RotationMap V L) (k fuel : ℕ) (S : Finset V) (hfuel : #S = fuel) :
    (fun res ↦
      res.1 ⊆ S ∧
        res.2.Nodup ∧
        (∀ u ∈ res.2, u ∈ S ∧ u ∉ res.1) ∧
        #S = #(res.1) + res.2.length ∧
        (∀ u ∈ res.1, k ≤ rotInDeg G res.1 u) ∧
        ∀ (s : ℕ), s ≤ res.2.length →
          ∀ (i : Fin (res.2.take s).length),
            rotInDeg G (S \ ((res.2.take s).take i.val).toFinset) (res.2.take s)[i] < k)
      (peelUnweighted G k fuel S) := by
  induction fuel generalizing S with
  | zero =>
    have hS : S = ∅ := card_eq_zero.mp hfuel
    subst hS
    simp [peelUnweighted]
  | succ fuel ih =>
    by_cases h : ∃ u ∈ S, rotInDeg G S u < k
    · have hpeel : peelUnweighted G k (fuel + 1) S =
          ((peelUnweighted G k fuel (S.erase (Classical.choose h))).1,
            Classical.choose h :: (peelUnweighted G k fuel (S.erase (Classical.choose h))).2) := by
        simp [peelUnweighted, h]
      rw [hpeel]
      dsimp only
      obtain ⟨huS, hudeg⟩ := Classical.choose_spec h
      have hcard : #(S.erase (Classical.choose h)) = fuel := by rw [card_erase_of_mem huS]; omega
      obtain ⟨hsub, hnd, hmem, hlen, hcore, hpfx⟩ := ih (S.erase (Classical.choose h)) hcard
      refine ⟨hsub.trans (erase_subset _ S),
        List.nodup_cons.mpr ⟨fun hm ↦ (notMem_erase _ S) (hmem _ hm).1, hnd⟩, ?_,
        by simp only [List.length_cons]; omega, hcore, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hrest
        · exact ⟨huS, fun hC ↦ (notMem_erase _ S) (hsub hC)⟩
        · exact ⟨erase_subset _ S (hmem x hrest).1, (hmem x hrest).2⟩
      · intro s hs ⟨i, hi⟩
        cases s with
        | zero => simp at hi
        | succ s =>
          simp only [List.take_succ_cons, List.length_cons] at hs hi ⊢
          cases i with
          | zero => simpa using hudeg
          | succ j =>
            set tl := (peelUnweighted G k fuel (S.erase (Classical.choose h))).2.take s
            have hj : j < tl.length := by omega
            have hstep := hpfx s (by omega) ⟨j, hj⟩
            have hset : S.erase (Classical.choose h) \ (tl.take j).toFinset =
                S \ insert (Classical.choose h) (tl.take j).toFinset := by
              ext z
              simp only [mem_sdiff, mem_erase, mem_insert]
              tauto
            rw [hset] at hstep
            simpa [tl] using hstep
    · have hpeel : peelUnweighted G k (fuel + 1) S = (S, []) := by simp [peelUnweighted, h]
      rw [hpeel]
      dsimp only
      refine ⟨Subset.rfl, List.nodup_nil, by simp, by simp, fun u hu ↦ not_lt.mp fun hlt ↦
        h ⟨u, hu, hlt⟩, fun s hs i ↦ ?_⟩
      have hs0 : s = 0 := by simpa using hs
      subst hs0
      exact Fin.elim0 i

private lemma prefix_peel_edge_bound {V L : Type*} [Fintype V] [DecidableEq V] [Fintype L]
    (G : Cslib.RotationMap V L) {k : ℕ} (hk : k ≤ Fintype.card L) (B₀ : Finset V)
    (pfx : List V) (hnd : pfx.Nodup)
    (hdeg : ∀ i : Fin pfx.length, rotInDeg G (B₀ \ (pfx.take i.val).toFinset) pfx[i] < k) :
    2 * ((Fintype.card L - k) * pfx.length) ≤
      2 * #(G.interedges pfx.toFinset (univ \ B₀)) + #(G.interedges pfx.toFinset pfx.toFinset) := by
  classical
  let P : Finset V := pfx.toFinset
  let idxOf (x : V) : ℕ := pfx.idxOf x
  have hidx_get : ∀ i : Fin pfx.length, idxOf pfx[i] = i.val :=
    fun i ↦ List.Nodup.idxOf_getElem hnd i.val i.isLt
  have hmem_take_imp : ∀ (i : Fin pfx.length) (z : V), z ∈ (pfx.take i.val).toFinset →
      z ∈ P ∧ idxOf z < i.val := by
    intro i z hz
    rw [List.mem_toFinset] at hz
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hz
    have hj_pfx : j < pfx.length := by simp only [List.length_take] at hj; omega
    have hgj : (pfx.take i.val)[j] = pfx[j] := List.getElem_take
    rw [hgj]
    exact ⟨List.mem_toFinset.mpr (List.getElem_mem hj_pfx), by
      change pfx.idxOf pfx[j] < i.val
      rw [List.Nodup.idxOf_getElem hnd j hj_pfx]
      simp only [List.length_take] at hj
      omega⟩
  let backDarts : Finset (V × L) :=
    (G.interedges P P).filter fun d ↦ idxOf (G.neighbor d.1 d.2) < idxOf d.1
  have hback_twice : 2 * #backDarts ≤ #(G.interedges P P) := by
    let fwdDarts : Finset (V × L) := backDarts.image G.rot
    have hfwd_card : #fwdDarts = #backDarts :=
      card_image_of_injective backDarts G.rot_involutive.injective
    have hfwd_sub : fwdDarts ⊆ G.interedges P P := by
      intro d hd
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hd
      have hpI : p ∈ G.interedges P P := (mem_filter.mp hp).1
      rw [Cslib.RotationMap.mem_interedges] at hpI ⊢
      refine ⟨hpI.2, ?_⟩
      have hrr : G.neighbor (G.rot p).1 (G.rot p).2 = p.1 := by
        simp [Cslib.RotationMap.neighbor]
      rw [hrr]
      exact hpI.1
    have hdisj : Disjoint backDarts fwdDarts := by
      rw [disjoint_left]
      intro d hdb hdf
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hdf
      have h1 : idxOf (G.neighbor p.1 p.2) < idxOf p.1 := (mem_filter.mp hp).2
      have h2 : idxOf (G.neighbor (G.rot p).1 (G.rot p).2) < idxOf (G.rot p).1 :=
        (mem_filter.mp hdb).2
      have hr1 : (G.rot p).1 = G.neighbor p.1 p.2 := rfl
      have hr2 : G.neighbor (G.rot p).1 (G.rot p).2 = p.1 := by
        simp [Cslib.RotationMap.neighbor]
      rw [hr2, hr1] at h2
      omega
    have hunion : #(backDarts ∪ fwdDarts) ≤ #(G.interedges P P) :=
      card_le_card (union_subset (filter_subset _ _) hfwd_sub)
    rw [card_union_of_disjoint hdisj, hfwd_card] at hunion
    omega
  have hper_i : ∀ i : Fin pfx.length,
      Fintype.card L - k ≤
        #{w : L | G.neighbor pfx[i] w ∈ univ \ B₀} +
        #{w : L | G.neighbor pfx[i] w ∈ P ∧ idxOf (G.neighbor pfx[i] w) < idxOf pfx[i]} := by
    intro i
    let Si := B₀ \ (pfx.take i.val).toFinset
    have hlt := hdeg i
    have hcompl : #{w : L | G.neighbor pfx[i] w ∈ Si} + #{w : L | G.neighbor pfx[i] w ∉ Si} =
        Fintype.card L := by
      simpa using card_filter_add_card_filter_not (s := (univ : Finset L))
        (fun w ↦ G.neighbor pfx[i] w ∈ Si)
    change #{w : L | G.neighbor pfx[i] w ∈ Si} < k at hlt
    have hsub_w : (univ.filter fun w : L ↦ G.neighbor pfx[i] w ∉ Si) ⊆
        (univ.filter fun w : L ↦ G.neighbor pfx[i] w ∈ univ \ B₀) ∪
        (univ.filter fun w : L ↦
          G.neighbor pfx[i] w ∈ P ∧ idxOf (G.neighbor pfx[i] w) < idxOf pfx[i]) := by
      intro w hw
      simp only [mem_filter, mem_univ, true_and, mem_union, mem_sdiff, Si] at hw ⊢
      by_cases hB : G.neighbor pfx[i] w ∈ B₀
      · right
        have htk : G.neighbor pfx[i] w ∈ (pfx.take i.val).toFinset := by tauto
        rw [hidx_get i]
        exact hmem_take_imp i _ htk
      · left
        exact hB
    have hcu := (card_le_card hsub_w).trans (card_union_le _ _)
    omega
  have hsum_P : ∀ f : V → ℕ, ∑ i : Fin pfx.length, f pfx[i] = ∑ u ∈ P, f u := by
    intro f
    change ∑ i : Fin pfx.length, f pfx[i] = ∑ u ∈ pfx.toFinset, f u
    clear * - hnd
    induction pfx with
    | nil => simp
    | cons a l ih =>
      obtain ⟨ha, hl⟩ := List.nodup_cons.mp hnd
      rw [List.toFinset_cons, sum_insert (List.mem_toFinset.not.mpr ha), ← ih hl]
      exact Fin.sum_univ_succ _
  have hsum1 : ∑ u ∈ P, #{w : L | G.neighbor u w ∈ univ \ B₀} = #(G.interedges P (univ \ B₀)) :=
    sum_rotInDeg_eq_card_interedges G P (univ \ B₀)
  have hsum2 :
      ∑ u ∈ P, #{w : L | G.neighbor u w ∈ P ∧ idxOf (G.neighbor u w) < idxOf u} = #backDarts := by
    simp only [backDarts, Cslib.RotationMap.interedges, filter_filter, card_filter, sum_product]
  have htot : (Fintype.card L - k) * pfx.length ≤ #(G.interedges P (univ \ B₀)) + #backDarts := by
    calc (Fintype.card L - k) * pfx.length
        = ∑ _i : Fin pfx.length, (Fintype.card L - k) := by simp [Nat.mul_comm]
      _ ≤ ∑ i : Fin pfx.length,
            (#{w : L | G.neighbor pfx[i] w ∈ univ \ B₀} +
             #{w : L | G.neighbor pfx[i] w ∈ P ∧ idxOf (G.neighbor pfx[i] w) < idxOf pfx[i]}) :=
          sum_le_sum fun i _ ↦ hper_i i
      _ = #(G.interedges P (univ \ B₀)) + #backDarts := by
          rw [sum_add_distrib,
            hsum_P (fun u ↦ #{w : L | G.neighbor u w ∈ univ \ B₀}),
            hsum_P (fun u ↦ #{w : L | G.neighbor u w ∈ P ∧ idxOf (G.neighbor u w) < idxOf u}),
            hsum1, hsum2]
  have htot' : (Fintype.card L - k) * pfx.length ≤
      #(G.interedges pfx.toFinset (univ \ B₀)) + #backDarts := htot
  have hback' : 2 * #backDarts ≤ #(G.interedges pfx.toFinset pfx.toFinset) := hback_twice
  omega

/-- Existence of a dense `(3 * (D / 4))`-core `C` of cardinality `#(univ \ C) ≤ N / 8` inside the
Markov ball of radius `16 * OPT / N` around an exact `1`-median `qStar`, together with a realized
edge weight `τ_C ≤ 32 * OPT / N` such that `IsDistCore G (3 * (D / 4)) τ_C C`. -/
theorem exists_dense_expander_core {V L : Type*} [Fintype V] [DecidableEq V] [Fintype L]
    [MetricSpace V] (G : Cslib.RotationMap V L)
    (hN : 16 ≤ Fintype.card V) (hDpos : 1 ≤ Fintype.card L) (hD4 : 4 ∣ Fintype.card L)
    (hγ : G.spectralExpansion ≤ 1 / 32) (qStar : V) :
    let N := Fintype.card V
    let D := Fintype.card L
    let k := 3 * (D / 4)
    let r := medianCost qStar / (N : ℝ)
    ∃ (C : Finset V) (τC : ℝ),
      8 * #(univ \ C) ≤ N ∧
      N < 2 * #C ∧
      (∀ u ∈ C, dist qStar u ≤ 16 * r) ∧
      IsDistCore G k (32 * r) C ∧
      IsDistCore G k τC C ∧
      0 ≤ τC ∧
      τC ≤ 32 * r ∧
      ∃ (u : V) (w : L), dist u (G.neighbor u w) = τC := by
  classical
  set N := Fintype.card V
  set D := Fintype.card L
  set k := 3 * (D / 4)
  set r := medianCost qStar / (N : ℝ)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hD_pos : (0 : ℝ) < (D : ℝ) := by positivity
  have hr_nn : 0 ≤ r := div_nonneg (medianCost_nonneg qStar) hN_pos.le
  have hk_le_D : k ≤ D := by omega
  have hDsub : ((D - k : ℕ) : ℝ) = (D : ℝ) / 4 := by
    have hnat : 4 * (D - k) = D := by omega
    have hr4 : (4 : ℝ) * ((D - k : ℕ) : ℝ) = (D : ℝ) := by exact_mod_cast hnat
    linarith
  let B₀ : Finset V := univ.filter fun x : V ↦ dist qStar x ≤ 16 * r
  have hmarkov : 16 * #(univ \ B₀) ≤ N := by
    rcases hr_nn.eq_or_lt with hr0 | hr_pos
    · have hopt0 : medianCost qStar = 0 := by
        have : r * (N : ℝ) = medianCost qStar := div_mul_cancel₀ _ hN_pos.ne'
        rw [← hr0, zero_mul] at this
        exact this.symm
      have hall : univ \ B₀ = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro x hx
        have hgt : 16 * r < dist qStar x := by
          simp only [mem_sdiff, mem_univ, true_and, B₀, mem_filter, not_le] at hx
          exact hx
        have hle : dist qStar x ≤ medianCost qStar := by
          rw [medianCost_eq_sum]
          exact single_le_sum (f := fun y ↦ dist qStar y) (fun _ _ ↦ dist_nonneg) (mem_univ x)
        linarith
      simp [hall]
    · have hsum : (16 * r) * (#(univ \ B₀) : ℝ) ≤ r * (N : ℝ) := by
        calc (16 * r) * (#(univ \ B₀) : ℝ)
            = ∑ _x ∈ univ \ B₀, (16 * r) := by rw [sum_const, nsmul_eq_mul, mul_comm]
          _ ≤ ∑ x ∈ univ \ B₀, dist qStar x := sum_le_sum fun x hx ↦ by
              simp only [mem_sdiff, mem_univ, true_and, B₀, mem_filter, not_le] at hx
              exact hx.le
          _ ≤ medianCost qStar := by
              rw [medianCost_eq_sum]
              exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ dist_nonneg
          _ = r * (N : ℝ) := (div_mul_cancel₀ _ hN_pos.ne').symm
      have hreal : (16 : ℝ) * (#(univ \ B₀) : ℝ) ≤ (N : ℝ) := by nlinarith
      have hnat : ((16 * #(univ \ B₀) : ℕ) : ℝ) ≤ (N : ℝ) := by push_cast; exact hreal
      exact Nat.cast_le.mp hnat
  set res := peelUnweighted G k (#B₀) B₀
  obtain ⟨hC_sub, hnd, hmem, hcard_split, hC_core, hpfx⟩ := peelUnweighted_spec G k (#B₀) B₀ rfl
  have hcard_split' : #B₀ = #(res.1) + res.2.length := hcard_split
  have hrem_le : res.2.length ≤ N / 16 := by
    by_contra hgt
    let s : ℕ := N / 16 + 1
    have hs_le : s ≤ res.2.length := by omega
    have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
    have hs_le_N8 : (s : ℝ) ≤ (N : ℝ) / 8 := by
      have hnat : 8 * s ≤ N := by omega
      have hr8 : (8 : ℝ) * (s : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnat
      linarith
    let pfx := res.2.take s
    have hpfx_len : pfx.length = s := List.length_take_of_le hs_le
    have hpfx_nd : pfx.Nodup := hnd.take
    have hP_card : #(pfx.toFinset) = s := by rw [List.toFinset_card_of_nodup hpfx_nd, hpfx_len]
    have hedge := prefix_peel_edge_bound G hk_le_D B₀ pfx hpfx_nd (hpfx s hs_le)
    rw [hpfx_len] at hedge
    have hedge_r :
        (2 : ℝ) * (((D : ℝ) / 4) * (s : ℝ)) ≤
          2 * (#(G.interedges pfx.toFinset (univ \ B₀)) : ℝ) +
            (#(G.interedges pfx.toFinset pfx.toFinset) : ℝ) := by
      rw [← hDsub]
      exact_mod_cast hedge
    have hQ_le_N16 : (#(univ \ B₀) : ℝ) ≤ (N : ℝ) / 16 := by
      have : (16 : ℝ) * (#(univ \ B₀) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hmarkov
      linarith
    have hQ_le_s : (#(univ \ B₀) : ℝ) ≤ (s : ℝ) := by
      have : #(univ \ B₀) ≤ s := by omega
      exact_mod_cast this
    have hsqrt_PQ : √((#(pfx.toFinset) : ℝ) * (#(univ \ B₀) : ℝ)) ≤ (s : ℝ) := by
      rw [hP_card]
      exact (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hQ_le_s hs_pos.le)).trans_eq
        (Real.sqrt_mul_self hs_pos.le)
    have hsqrt_PP : √((#(pfx.toFinset) : ℝ) * (#(pfx.toFinset) : ℝ)) = (s : ℝ) := by
      rw [hP_card, ← sq, Real.sqrt_sq hs_pos.le]
    have heml1 := (le_abs_self _).trans (G.abs_card_interedges_sub_le_mul_sqrt pfx.toFinset
      (univ \ B₀))
    have heml2 := (le_abs_self _).trans (G.abs_card_interedges_sub_le_mul_sqrt pfx.toFinset
      pfx.toFinset)
    have hb1 : (#(G.interedges pfx.toFinset (univ \ B₀)) : ℝ) ≤ (3 / 32) * (D : ℝ) * (s : ℝ) := by
      have hd1 : (D : ℝ) * #(pfx.toFinset) * #(univ \ B₀) / (N : ℝ) ≤
          (1 / 16) * (D : ℝ) * (s : ℝ) := by
        rw [hP_card, div_le_iff₀ hN_pos]
        have hDs : 0 ≤ (D : ℝ) * (s : ℝ) := by positivity
        nlinarith
      have hd2 : G.spectralExpansion * (D : ℝ) * √((#(pfx.toFinset) : ℝ) * #(univ \ B₀)) ≤
          (1 / 32) * (D : ℝ) * (s : ℝ) := by
        have h1 : G.spectralExpansion * (D : ℝ) ≤ (1 / 32) * (D : ℝ) :=
          mul_le_mul_of_nonneg_right hγ hD_pos.le
        exact mul_le_mul h1 hsqrt_PQ (Real.sqrt_nonneg _) (by positivity)
      linarith
    have hb2 : (#(G.interedges pfx.toFinset pfx.toFinset) : ℝ) ≤ (5 / 32) * (D : ℝ) * (s : ℝ) := by
      have hd1 : (D : ℝ) * #(pfx.toFinset) * #(pfx.toFinset) / (N : ℝ) ≤
          (1 / 8) * (D : ℝ) * (s : ℝ) := by
        rw [hP_card, div_le_iff₀ hN_pos]
        have hDs : 0 ≤ (D : ℝ) * (s : ℝ) := by positivity
        nlinarith
      have hd2 : G.spectralExpansion * (D : ℝ) * √((#(pfx.toFinset) : ℝ) * #(pfx.toFinset)) ≤
          (1 / 32) * (D : ℝ) * (s : ℝ) := by
        rw [hsqrt_PP]
        have hDs : 0 ≤ (D : ℝ) * (s : ℝ) := by positivity
        nlinarith
      linarith
    have hDs_pos : 0 < (D : ℝ) * (s : ℝ) := mul_pos hD_pos hs_pos
    nlinarith
  have hcompl_card : #(univ \ res.1) = #(univ \ B₀) + res.2.length := by
    have hB : #(univ \ B₀) + #B₀ = N := by
      rw [card_sdiff_of_subset (subset_univ B₀), card_univ]
      have := card_le_univ B₀
      omega
    have hC : #(univ \ res.1) + #(res.1) = N := by
      rw [card_sdiff_of_subset (subset_univ res.1), card_univ]
      have := card_le_univ res.1
      omega
    omega
  have h8 : 8 * #(univ \ res.1) ≤ N := by omega
  have hmaj : N < 2 * #(res.1) := by
    have hC : #(univ \ res.1) + #(res.1) = N := by
      rw [card_sdiff_of_subset (subset_univ res.1), card_univ]
      have := card_le_univ res.1
      omega
    omega
  have hC_rad : ∀ u ∈ res.1, dist qStar u ≤ 16 * r :=
    fun u hu ↦ (mem_filter.mp (hC_sub hu)).2
  have hC_edge_le : ∀ u ∈ res.1, ∀ w : L, G.neighbor u w ∈ res.1 →
      dist u (G.neighbor u w) ≤ 32 * r := fun u hu w hw ↦ by
    have h1 := hC_rad u hu
    have h2 := hC_rad (G.neighbor u w) hw
    have h3 := dist_triangle_left u (G.neighbor u w) qStar
    linarith
  have hC_ne : res.1.Nonempty := card_pos.mp (by omega)
  obtain ⟨u₀, hu₀⟩ := hC_ne
  have hk_pos : 0 < k := by omega
  have hE_ne : (G.interedges res.1 res.1).Nonempty := by
    have h0 : 0 < rotInDeg G res.1 u₀ := hk_pos.trans_le (hC_core u₀ hu₀)
    obtain ⟨w₀, hw₀⟩ := card_pos.mp h0
    exact ⟨(u₀, w₀), Cslib.RotationMap.mem_interedges.mpr ⟨hu₀, (mem_filter.mp hw₀).2⟩⟩
  let wtSet : Finset ℝ := (G.interedges res.1 res.1).image fun p ↦ dist p.1 (G.neighbor p.1 p.2)
  let τC : ℝ := wtSet.max' (hE_ne.image _)
  obtain ⟨pmax, hpmax, hτ_eq⟩ := mem_image.mp (max'_mem wtSet (hE_ne.image _))
  have hτ_eq' : dist pmax.1 (G.neighbor pmax.1 pmax.2) = τC := hτ_eq
  have hτ_nn : 0 ≤ τC := by rw [← hτ_eq']; exact dist_nonneg
  have hτ_le : τC ≤ 32 * r := by
    rw [← hτ_eq']
    obtain ⟨h1, h2⟩ := Cslib.RotationMap.mem_interedges.mp hpmax
    exact hC_edge_le pmax.1 h1 pmax.2 h2
  have hcore_τ : IsDistCore G k τC res.1 := fun u hu ↦ by
    refine (hC_core u hu).trans ?_
    change #{w : L | G.neighbor u w ∈ res.1} ≤ goodDeg G τC res.1 u
    dsimp only [goodDeg]
    refine card_le_card fun w hw ↦ ?_
    have hwC : G.neighbor u w ∈ res.1 := (mem_filter.mp hw).2
    refine mem_filter.mpr ⟨mem_univ w, hwC, le_max' wtSet _ ?_⟩
    have hmemE : (u, w) ∈ G.interedges res.1 res.1 :=
      Cslib.RotationMap.mem_interedges.mpr ⟨hu, hwC⟩
    exact mem_image_of_mem (fun p : V × L ↦ dist p.1 (G.neighbor p.1 p.2)) hmemE
  have hcore_32 : IsDistCore G k (32 * r) res.1 :=
    fun u hu ↦ (hcore_τ u hu).trans (goodDeg_mono G hτ_le Subset.rfl u)
  exact ⟨res.1, τC, h8, hmaj, hC_rad, hcore_32, hcore_τ, hτ_nn, hτ_le, pmax.1, pmax.2, hτ_eq⟩

/-! ### 3. Logarithmic diameter of majority `(τ, 3 * D / 4)`-cores -/

private noncomputable def coreReachBall {V L : Type*} [DecidableEq V] [Fintype L] [Dist V]
    (G : Cslib.RotationMap V L) (K : Finset V) (τ : ℝ) (x : V) : ℕ → Finset V
  | 0 => {x}
  | i + 1 =>
    let A := coreReachBall G K τ x i
    A ∪ K.filter fun v ↦ ∃ u ∈ A, ∃ w : L, G.neighbor u w = v ∧ dist u v ≤ τ

private lemma coreReachBall_spec {V L : Type*} [Fintype V] [DecidableEq V] [Fintype L] [Nonempty L]
    [MetricSpace V] (G : Cslib.RotationMap V L) (hγ1 : G.spectralExpansion < 1)
    {K : Finset V} {τ : ℝ} (hτ : 0 ≤ τ) {x : V} (hx : x ∈ K) (i : ℕ) :
    x ∈ coreReachBall G K τ x i ∧
      coreReachBall G K τ x i ⊆ K ∧
      ∀ v ∈ coreReachBall G K τ x i, rotDist G x v ≤ (i : ℝ) * τ := by
  induction i with
  | zero =>
    simp only [coreReachBall, mem_singleton, singleton_subset_iff, hx, forall_eq, Nat.cast_zero,
      zero_mul, rotDist_self, le_refl, true_and]
  | succ i ih =>
    obtain ⟨hxA, hAK, hdist⟩ := ih
    refine ⟨mem_union_left _ hxA, union_subset hAK (filter_subset _ K), fun v hv ↦ ?_⟩
    rcases mem_union.mp hv with hvA | hvF
    · refine (hdist v hvA).trans ?_
      rw [Nat.cast_succ, add_mul, one_mul]
      linarith
    · obtain ⟨_, u, huA, w, rfl, huw⟩ := mem_filter.mp hvF
      calc rotDist G x (G.neighbor u w)
          ≤ rotDist G x u + rotDist G u (G.neighbor u w) := rotDist_triangle hγ1 x u _
        _ ≤ (i : ℝ) * τ + τ := add_le_add (hdist u huA) ((rotDist_neighbor_le G u w).trans huw)
        _ = ((i + 1 : ℕ) : ℝ) * τ := by push_cast; ring

/-- Every majority `(τ, 3 * (D / 4))`-core `K` (`N < 2 * #K`) has `rotDist`-diameter (and metric
diameter) at most `2 * k₀ * τ` whenever `(N : ℝ) ≤ (1 / (16 * γ ^ 2)) ^ k₀`. -/
theorem rotDist_le_of_isDistCore {V L : Type*} [Fintype V] [DecidableEq V] [Fintype L]
    [MetricSpace V] (G : Cslib.RotationMap V L)
    (hDpos : 1 ≤ Fintype.card L) (hD4 : 4 ∣ Fintype.card L)
    {γ : ℝ} (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1 / 32) (hGγ : G.spectralExpansion ≤ γ)
    {K : Finset V} {τ : ℝ} (hτ : 0 ≤ τ)
    (hcore : IsDistCore G (3 * (Fintype.card L / 4)) τ K)
    {k₀ : ℕ} (hk₀ : (Fintype.card V : ℝ) ≤ (1 / (16 * γ ^ 2)) ^ k₀)
    {x y : V} (hx : x ∈ K) (hy : y ∈ K) :
    rotDist G x y ≤ 2 * (k₀ : ℝ) * τ := by
  classical
  let _ : Nonempty L := Fintype.card_pos_iff.mp (by omega)
  have hγ1 : G.spectralExpansion < 1 := by linarith
  set N := Fintype.card V
  set D := Fintype.card L
  set k := 3 * (D / 4)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨x⟩)
  have hD_pos : (0 : ℝ) < (D : ℝ) := by positivity
  have hk_eq : (k : ℝ) = (3 / 4) * (D : ℝ) := by
    have hnat : 4 * k = 3 * D := by omega
    have hr : (4 : ℝ) * (k : ℝ) = 3 * (D : ℝ) := by exact_mod_cast hnat
    linarith
  have hball_big : ∀ z ∈ K, N < 2 * #(coreReachBall G K τ z k₀) := by
    intro z hz
    by_contra hle_half
    push Not at hle_half
    have hmono : ∀ i ≤ k₀, 2 * #(coreReachBall G K τ z i) ≤ N := by
      intro i hi
      have hsub : ∀ a b, a ≤ b → coreReachBall G K τ z a ⊆ coreReachBall G K τ z b := by
        intro a b hab
        induction hab with
        | refl => exact Subset.rfl
        | step _ ih => exact ih.trans subset_union_left
      have hcard := card_le_card (hsub i k₀ hi)
      omega
    have hgrow : ∀ i ≤ k₀, (1 / (16 * γ ^ 2)) ^ i ≤ (#(coreReachBall G K τ z i) : ℝ) := by
      intro i hi
      induction i with
      | zero => simp [coreReachBall]
      | succ i ih =>
        let A := coreReachBall G K τ z i
        let A' := coreReachBall G K τ z (i + 1)
        obtain ⟨hzA, hAK, -⟩ := coreReachBall_spec G hγ1 hτ hz i
        have hA_pos : (0 : ℝ) < (#A : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨z, hzA⟩)
        have hA'_half : (2 : ℝ) * (#A' : ℝ) ≤ (N : ℝ) := by exact_mod_cast hmono (i + 1) hi
        have hdarts_lb : k * #A ≤ #(G.interedges A A') := by
          rw [← sum_rotInDeg_eq_card_interedges]
          calc k * #A = ∑ _u ∈ A, k := by simp [Nat.mul_comm]
            _ ≤ ∑ u ∈ A, rotInDeg G A' u := sum_le_sum fun u hu ↦ by
                refine (hcore u (hAK hu)).trans ?_
                classical
                dsimp only [goodDeg, rotInDeg]
                refine card_le_card fun w hw ↦ ?_
                obtain ⟨hwK, hwτ⟩ := (mem_filter.mp hw).2
                exact mem_filter.mpr ⟨mem_univ w,
                  mem_union_right _ (mem_filter.mpr ⟨hwK, u, hu, w, rfl, hwτ⟩)⟩
        have hlb_r : (3 / 4) * (D : ℝ) * (#A : ℝ) ≤ (#(G.interedges A A') : ℝ) := by
          rw [← hk_eq]
          exact_mod_cast hdarts_lb
        have heml := (le_abs_self _).trans (G.abs_card_interedges_sub_le_mul_sqrt A A')
        have hmean : (D : ℝ) * (#A : ℝ) * (#A' : ℝ) / (N : ℝ) ≤ (1 / 2) * (D : ℝ) * (#A : ℝ) := by
          rw [div_le_iff₀ hN_pos]
          have hDA : 0 ≤ (D : ℝ) * (#A : ℝ) := by positivity
          nlinarith
        have herr : G.spectralExpansion * (D : ℝ) * √((#A : ℝ) * (#A' : ℝ)) ≤
            γ * (D : ℝ) * √((#A : ℝ) * (#A' : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hGγ hD_pos.le) (Real.sqrt_nonneg _)
        have hquarter : (1 / 4) * (#A : ℝ) ≤ γ * √((#A : ℝ) * (#A' : ℝ)) := by nlinarith
        have hsq : ((1 / 4) * (#A : ℝ)) ^ 2 ≤ (γ * √((#A : ℝ) * (#A' : ℝ))) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hquarter 2
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at hsq
        have hstep : (#A : ℝ) * (1 / (16 * γ ^ 2)) ≤ (#A' : ℝ) := by
          rw [mul_one_div, div_le_iff₀ (by positivity)]
          nlinarith
        calc (1 / (16 * γ ^ 2)) ^ (i + 1)
            = (1 / (16 * γ ^ 2)) ^ i * (1 / (16 * γ ^ 2)) := pow_succ _ _
          _ ≤ (#A : ℝ) * (1 / (16 * γ ^ 2)) :=
              mul_le_mul_of_nonneg_right (ih (by omega)) (by positivity)
          _ ≤ (#A' : ℝ) := hstep
    have hpow_le : (N : ℝ) ≤ (#(coreReachBall G K τ z k₀) : ℝ) := hk₀.trans (hgrow k₀ le_rfl)
    have hhalf_r : (2 : ℝ) * (#(coreReachBall G K τ z k₀) : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast hle_half
    linarith
  let Bx := coreReachBall G K τ x k₀
  let By := coreReachBall G K τ y k₀
  have hBx := hball_big x hx
  have hBy := hball_big y hy
  have hinter : (Bx ∩ By).Nonempty := by
    refine card_pos.mp ?_
    have hu : #(Bx ∪ By) + #(Bx ∩ By) = #Bx + #By := card_union_add_card_inter Bx By
    have hle : #(Bx ∪ By) ≤ N := card_le_univ _
    have h1 : N < 2 * #Bx := hBx
    have h2 : N < 2 * #By := hBy
    omega
  obtain ⟨z, hz⟩ := hinter
  have hdx := (coreReachBall_spec G hγ1 hτ hx k₀).2.2 z (mem_inter.mp hz).1
  have hdy := (coreReachBall_spec G hγ1 hτ hy k₀).2.2 z (mem_inter.mp hz).2
  calc rotDist G x y
      ≤ rotDist G x z + rotDist G z y := rotDist_triangle hγ1 x z y
    _ = rotDist G x z + rotDist G y z := by rw [rotDist_comm G z y]
    _ ≤ (k₀ : ℝ) * τ + (k₀ : ℝ) * τ := add_le_add hdx hdy
    _ = 2 * (k₀ : ℝ) * τ := by ring

/-! ### 4. Average exit distance from `univ \ C` to `C` and `1`-median guarantee -/

/-- Shortest weighted-walk distance from `u` to a nonempty subset `C ⊆ V`. -/
noncomputable def exitDist {V L : Type*} [MetricSpace V] (G : Cslib.RotationMap V L)
    (C : Finset V) (hC : C.Nonempty) (u : V) : ℝ := by
  classical
  exact (C.image (rotDist G u)).min' (hC.image _)

private lemma exitDist_eq_zero_of_mem {V L : Type*} [Fintype V] [Fintype L] [Nonempty L]
    [MetricSpace V] {G : Cslib.RotationMap V L} (hγ1 : G.spectralExpansion < 1)
    {C : Finset V} (hC : C.Nonempty) {u : V} (hu : u ∈ C) :
    exitDist G C hC u = 0 := by
  classical
  refine le_antisymm ?_ ?_
  · rw [← rotDist_self G u]
    exact min'_le _ _ (mem_image_of_mem _ hu)
  · obtain ⟨z, -, hz⟩ := mem_image.mp (min'_mem (C.image (rotDist G u)) (hC.image _))
    have hz' : rotDist G u z = exitDist G C hC u := hz
    rw [← hz']
    exact dist_nonneg.trans (dist_le_rotDist hγ1 u z)

private lemma exitDist_nonneg {V L : Type*} [Fintype V] [Fintype L] [Nonempty L] [MetricSpace V]
    {G : Cslib.RotationMap V L} (hγ1 : G.spectralExpansion < 1)
    {C : Finset V} (hC : C.Nonempty) (u : V) :
    0 ≤ exitDist G C hC u := by
  classical
  obtain ⟨z, -, hz⟩ := mem_image.mp (min'_mem (C.image (rotDist G u)) (hC.image _))
  have hz' : rotDist G u z = exitDist G C hC u := hz
  rw [← hz']
  exact dist_nonneg.trans (dist_le_rotDist hγ1 u z)

private lemma exitDist_step_le {V L : Type*} [Fintype V] [Fintype L] [Nonempty L] [MetricSpace V]
    {G : Cslib.RotationMap V L} (hγ1 : G.spectralExpansion < 1)
    {C : Finset V} (hC : C.Nonempty) (u : V) (w : L) :
    exitDist G C hC u ≤ dist u (G.neighbor u w) + exitDist G C hC (G.neighbor u w) := by
  classical
  obtain ⟨z, hzC, hz⟩ :=
    mem_image.mp (min'_mem (C.image (rotDist G (G.neighbor u w))) (hC.image _))
  have h1 : exitDist G C hC u ≤ rotDist G u z := min'_le _ _ (mem_image_of_mem _ hzC)
  have h2 := rotDist_triangle hγ1 u (G.neighbor u w) z
  have h3 := rotDist_neighbor_le G u w
  have h4 : rotDist G (G.neighbor u w) z = exitDist G C hC (G.neighbor u w) := hz
  linarith

private lemma exists_low_deg_order {V L : Type*} [Fintype V] [DecidableEq V] [Fintype L]
    (G : Cslib.RotationMap V L) (hDpos : 1 ≤ Fintype.card L) (hD4 : 4 ∣ Fintype.card L)
    (hγ : G.spectralExpansion ≤ 1 / 32) (U : Finset V) (hU : 8 * #U ≤ Fintype.card V) :
    ∃ ord : List V,
      ord.Nodup ∧
      ord.toFinset = U ∧
      ∀ i : Fin ord.length, rotInDeg G (ord.drop i.val).toFinset ord[i] ≤ Fintype.card L / 4 := by
  set n := #U with hn_def
  clear_value n
  induction n generalizing U with
  | zero =>
    have hU0 : U = ∅ := card_eq_zero.mp hn_def.symm
    subst hU0
    exact ⟨[], List.nodup_nil, rfl, fun i ↦ Fin.elim0 i⟩
  | succ n ih =>
    have hUne : U.Nonempty := card_pos.mp (by omega)
    have hlow : ∃ u ∈ U, rotInDeg G U u ≤ Fintype.card L / 4 := by
      by_contra hall
      push Not at hall
      have hD_pos : (0 : ℝ) < Fintype.card L := by positivity
      have hU_pos : (0 : ℝ) < (#U : ℝ) := Nat.cast_pos.mpr hUne.card_pos
      have hN_pos : (0 : ℝ) < Fintype.card V := by
        have : 0 < Fintype.card V := by have := hUne.card_pos; omega
        positivity
      have hD4_eq : ((Fintype.card L / 4 : ℕ) : ℝ) = (Fintype.card L : ℝ) / 4 := by
        have hnat : 4 * (Fintype.card L / 4) = Fintype.card L := by omega
        have hr : (4 : ℝ) * ((Fintype.card L / 4 : ℕ) : ℝ) = Fintype.card L := by
          exact_mod_cast hnat
        linarith
      have hlb_nat : (Fintype.card L / 4) * #U ≤ #(G.interedges U U) := by
        rw [← sum_rotInDeg_eq_card_interedges]
        calc (Fintype.card L / 4) * #U = ∑ _u ∈ U, (Fintype.card L / 4) := by simp [Nat.mul_comm]
          _ ≤ ∑ u ∈ U, rotInDeg G U u := sum_le_sum fun u hu ↦ (hall u hu).le
      have hlb : ((Fintype.card L : ℝ) / 4) * (#U : ℝ) ≤ (#(G.interedges U U) : ℝ) := by
        rw [← hD4_eq]
        exact_mod_cast hlb_nat
      have heml := (le_abs_self _).trans (G.abs_card_interedges_sub_le_mul_sqrt U U)
      have hsqrt : √((#U : ℝ) * (#U : ℝ)) = (#U : ℝ) := by rw [← sq, Real.sqrt_sq hU_pos.le]
      rw [hsqrt] at heml
      have hU8 : (8 : ℝ) * (#U : ℝ) ≤ (Fintype.card V : ℝ) := by
        have hU' : 8 * #U ≤ Fintype.card V := by omega
        have : ((8 * #U : ℕ) : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_le.mpr hU'
        push_cast at this
        exact this
      have hDU_pos : 0 < (Fintype.card L : ℝ) * (#U : ℝ) := mul_pos hD_pos hU_pos
      have hmean : (Fintype.card L : ℝ) * (#U : ℝ) * (#U : ℝ) / Fintype.card V ≤
          (1 / 8) * (Fintype.card L : ℝ) * (#U : ℝ) := by
        rw [div_le_iff₀ hN_pos]
        nlinarith
      have herr : G.spectralExpansion * (Fintype.card L : ℝ) * (#U : ℝ) ≤
          (1 / 32) * (Fintype.card L : ℝ) * (#U : ℝ) := by nlinarith
      nlinarith
    obtain ⟨u, huU, hudeg⟩ := hlow
    have hcard_er : n = #(U.erase u) := by rw [card_erase_of_mem huU]; omega
    obtain ⟨rest, hnd, hfin, hdeg⟩ := ih (U.erase u) (by omega) hcard_er
    have hunot : u ∉ rest := fun hm ↦ (notMem_erase u U) (hfin ▸ List.mem_toFinset.mpr hm)
    have hcons_fin : (u :: rest).toFinset = U := by
      rw [List.toFinset_cons, hfin, insert_erase huU]
    refine ⟨u :: rest, List.nodup_cons.mpr ⟨hunot, hnd⟩, hcons_fin, fun ⟨i, hi⟩ ↦ ?_⟩
    cases i with
    | zero => simpa [hcons_fin] using hudeg
    | succ j =>
      have hj : j < rest.length := by simp only [List.length_cons] at hi; omega
      simpa using hdeg ⟨j, hj⟩

/-- The sum of shortest weighted-walk distances from `univ \ C` to `C` is at most
`4 * medianCost x` whenever `8 * #(univ \ C) ≤ Fintype.card V` and `G.spectralExpansion ≤ 1 / 32`.
-/
theorem sum_exitDist_le_four_mul_medianCost {V L : Type*} [Fintype V] [DecidableEq V] [Fintype L]
    [MetricSpace V] (G : Cslib.RotationMap V L)
    (hDpos : 1 ≤ Fintype.card L) (hD4 : 4 ∣ Fintype.card L)
    (hγ : G.spectralExpansion ≤ 1 / 32) {C : Finset V} (hC : C.Nonempty)
    (hU : 8 * #(univ \ C) ≤ Fintype.card V) (x : V) :
    ∑ u ∈ univ \ C, exitDist G C hC u ≤ 4 * medianCost x := by
  classical
  let _ : Nonempty L := Fintype.card_pos_iff.mp (by omega)
  have hγ1 : G.spectralExpansion < 1 := by linarith
  set D := Fintype.card L
  set U := univ \ C
  set g := exitDist G C hC
  have hD_pos : (0 : ℝ) < (D : ℝ) := by positivity
  obtain ⟨ord, hnd, hfin, hbad⟩ := exists_low_deg_order G hDpos hD4 hγ U hU
  let suff (j : Fin ord.length) : Finset V := (ord.drop j.val).toFinset
  let outW (j : Fin ord.length) : Finset L := univ.filter fun w ↦ G.neighbor ord[j] w ∉ suff j
  let badW (i : Fin ord.length) : Finset L := univ.filter fun w ↦ G.neighbor ord[i] w ∈ suff i
  have hk_le : ∀ j : Fin ord.length, 3 * (D / 4) ≤ #(outW j) := by
    intro j
    have hpart : #(badW j) + #(outW j) = D :=
      card_filter_add_card_filter_not (fun w : L ↦ G.neighbor ord[j] w ∈ suff j)
    have hb : #(badW j) ≤ D / 4 := hbad j
    omega
  have hper_j : ∀ j : Fin ord.length,
      ((3 * (D / 4) : ℕ) : ℝ) * g ord[j] ≤
        (D : ℝ) * dist x ord[j] +
        (∑ w ∈ outW j, dist x (G.neighbor ord[j] w)) +
        (∑ w ∈ outW j, g (G.neighbor ord[j] w)) := by
    intro j
    have hgj : 0 ≤ g ord[j] := exitDist_nonneg hγ1 hC ord[j]
    have hout_le : (#(outW j) : ℝ) ≤ (D : ℝ) := by exact_mod_cast card_filter_le _ _
    have hk_r : ((3 * (D / 4) : ℕ) : ℝ) ≤ (#(outW j) : ℝ) := by exact_mod_cast hk_le j
    calc ((3 * (D / 4) : ℕ) : ℝ) * g ord[j]
        ≤ (#(outW j) : ℝ) * g ord[j] := mul_le_mul_of_nonneg_right hk_r hgj
      _ = ∑ _w ∈ outW j, g ord[j] := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ w ∈ outW j, (dist x ord[j] + dist x (G.neighbor ord[j] w) +
            g (G.neighbor ord[j] w)) :=
          sum_le_sum fun w _ ↦ by
            have hs := exitDist_step_le hγ1 hC ord[j] w
            have ht := dist_triangle_left ord[j] (G.neighbor ord[j] w) x
            linarith
      _ = (#(outW j) : ℝ) * dist x ord[j] + (∑ w ∈ outW j, dist x (G.neighbor ord[j] w)) +
            (∑ w ∈ outW j, g (G.neighbor ord[j] w)) := by
          simp only [sum_add_distrib, sum_const, nsmul_eq_mul]
      _ ≤ (D : ℝ) * dist x ord[j] + (∑ w ∈ outW j, dist x (G.neighbor ord[j] w)) +
            (∑ w ∈ outW j, g (G.neighbor ord[j] w)) := by
          gcongr
  have hsum_ord : ∀ φ : V → ℝ, ∑ j : Fin ord.length, φ ord[j] = ∑ u ∈ U, φ u := by
    intro φ
    rw [← hfin]
    clear * - hnd
    induction ord with
    | nil => simp
    | cons a l ih =>
      obtain ⟨ha, hl⟩ := List.nodup_cons.mp hnd
      rw [List.toFinset_cons, sum_insert (List.mem_toFinset.not.mpr ha), ← ih hl]
      exact Fin.sum_univ_succ _
  have hterm1 : ∑ j : Fin ord.length, (D : ℝ) * dist x ord[j] ≤ (D : ℝ) * medianCost x := by
    rw [hsum_ord fun u ↦ (D : ℝ) * dist x u, ← mul_sum, medianCost_eq_sum]
    exact mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (subset_univ U) fun _ _ _ ↦ dist_nonneg) hD_pos.le
  let outDarts : Finset (V × L) :=
    univ.biUnion fun j : Fin ord.length ↦ (outW j).image fun w ↦ (ord[j], w)
  have hdisj_j : (↑(univ : Finset (Fin ord.length)) : Set (Fin ord.length)).PairwiseDisjoint
      (fun j : Fin ord.length ↦ (outW j).image fun w ↦ (ord[j], w)) := by
    intro j₁ _ j₂ _ hne
    refine disjoint_left.mpr fun p hp1 hp2 ↦ ?_
    obtain ⟨w₁, -, rfl⟩ := mem_image.mp hp1
    obtain ⟨w₂, -, heq⟩ := mem_image.mp hp2
    exact hne (Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp (congrArg Prod.fst heq).symm))
  have hsum_outDarts : ∀ ψ : V × L → ℝ,
      ∑ j : Fin ord.length, ∑ w ∈ outW j, ψ (ord[j], w) = ∑ p ∈ outDarts, ψ p := by
    intro ψ
    dsimp only [outDarts]
    rw [sum_biUnion hdisj_j]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [sum_image fun _ _ _ _ h ↦ congrArg Prod.snd h]
  have hterm2 : ∑ j : Fin ord.length, ∑ w ∈ outW j, dist x (G.neighbor ord[j] w) ≤
      (D : ℝ) * medianCost x := by
    rw [hsum_outDarts fun p ↦ dist x (G.neighbor p.1 p.2)]
    calc ∑ p ∈ outDarts, dist x (G.neighbor p.1 p.2)
        = ∑ p ∈ outDarts, dist x (G.rot p).1 := rfl
      _ ≤ ∑ p : V × L, dist x (G.rot p).1 :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ dist_nonneg
      _ = ∑ p : V × L, dist x p.1 :=
          Equiv.sum_comp (Function.Involutive.toPerm G.rot G.rot_involutive) (fun p ↦ dist x p.1)
      _ = (D : ℝ) * medianCost x := by
          rw [Fintype.sum_prod_type_right]
          simp [medianCost_eq_sum, sum_const, card_univ, nsmul_eq_mul, D, mul_sum]
  let badDarts : Finset (V × L) :=
    univ.biUnion fun i : Fin ord.length ↦ (badW i).image fun w ↦ (ord[i], w)
  have hdisj_bad : (↑(univ : Finset (Fin ord.length)) : Set (Fin ord.length)).PairwiseDisjoint
      (fun i : Fin ord.length ↦ (badW i).image fun w ↦ (ord[i], w)) := by
    intro i₁ _ i₂ _ hne
    refine disjoint_left.mpr fun p hp1 hp2 ↦ ?_
    obtain ⟨w₁, -, rfl⟩ := mem_image.mp hp1
    obtain ⟨w₂, -, heq⟩ := mem_image.mp hp2
    exact hne (Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp (congrArg Prod.fst heq).symm))
  have hterm3 : ∑ j : Fin ord.length, ∑ w ∈ outW j, g (G.neighbor ord[j] w) ≤
      ((D / 4 : ℕ) : ℝ) * ∑ u ∈ U, g u := by
    rw [hsum_outDarts fun p ↦ g (G.neighbor p.1 p.2)]
    let outU : Finset (V × L) := outDarts.filter fun p ↦ G.neighbor p.1 p.2 ∈ U
    have hsplit : ∑ p ∈ outDarts, g (G.neighbor p.1 p.2) = ∑ p ∈ outU, g (G.neighbor p.1 p.2) := by
      symm
      refine sum_subset (filter_subset _ _) fun p hp hnot ↦ ?_
      have hmemC : G.neighbor p.1 p.2 ∈ C := by
        by_contra hnC
        exact hnot (mem_filter.mpr ⟨hp, mem_sdiff.mpr ⟨mem_univ _, hnC⟩⟩)
      exact exitDist_eq_zero_of_mem hγ1 hC hmemC
    have himg_sub : outU.image G.rot ⊆ badDarts := by
      intro q hq
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
      obtain ⟨hpO, hpU⟩ := mem_filter.mp hp
      obtain ⟨j, -, hpj⟩ := mem_biUnion.mp hpO
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hpj
      have hnot_suff : G.neighbor ord[j] w ∉ suff j := (mem_filter.mp hw).2
      have hmem_ord : G.neighbor ord[j] w ∈ ord :=
        List.mem_toFinset.mp (hfin.symm ▸ hpU)
      obtain ⟨i, hi, hgi⟩ := List.mem_iff_getElem.mp hmem_ord
      have hij : i < j.val := by
        by_contra hge
        push Not at hge
        have hdrop : ord[i] ∈ ord.drop j.val := by
          have hlt : i - j.val < (ord.drop j.val).length := by simp; omega
          have heq : (ord.drop j.val)[i - j.val] = ord[i] := by
            rw [List.getElem_drop]
            congr 1
            omega
          exact heq ▸ List.getElem_mem hlt
        exact hnot_suff (List.mem_toFinset.mpr (hgi ▸ hdrop))
      have hj_in_suff_i : ord[j] ∈ suff ⟨i, hi⟩ := by
        refine List.mem_toFinset.mpr ?_
        have hlt : j.val - i < (ord.drop i).length := by simp; omega
        have heq : (ord.drop i)[j.val - i] = ord[j.val] := by
          rw [List.getElem_drop]
          congr 1
          omega
        exact heq ▸ List.getElem_mem hlt
      refine mem_biUnion.mpr ⟨⟨i, hi⟩, mem_univ _, mem_image.mpr ⟨(G.rot (ord[j], w)).2, ?_, ?_⟩⟩
      · refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        change G.neighbor ord[i] (G.rot (ord[j], w)).2 ∈ suff ⟨i, hi⟩
        rw [hgi, G.neighbor_neighbor_rot ord[j] w]
        exact hj_in_suff_i
      · exact Prod.ext hgi rfl
    rw [hsplit]
    calc ∑ p ∈ outU, g (G.neighbor p.1 p.2)
        = ∑ p ∈ outU, g (G.rot p).1 := rfl
      _ = ∑ q ∈ outU.image G.rot, g q.1 :=
          (sum_image (f := fun q : V × L ↦ g q.1) fun _ _ _ _ h ↦ G.rot_involutive.injective h).symm
      _ ≤ ∑ q ∈ badDarts, g q.1 :=
          sum_le_sum_of_subset_of_nonneg himg_sub fun q _ _ ↦ exitDist_nonneg hγ1 hC q.1
      _ = ∑ i : Fin ord.length, (#(badW i) : ℝ) * g ord[i] := by
          dsimp only [badDarts]
          rw [sum_biUnion hdisj_bad]
          refine sum_congr rfl fun i _ ↦ ?_
          rw [sum_image (f := fun q : V × L ↦ g q.1) fun _ _ _ _ h ↦ congrArg Prod.snd h]
          simp [sum_const, nsmul_eq_mul]
      _ ≤ ∑ i : Fin ord.length, ((D / 4 : ℕ) : ℝ) * g ord[i] :=
          sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (by exact_mod_cast hbad i)
            (exitDist_nonneg hγ1 hC ord[i])
      _ = ((D / 4 : ℕ) : ℝ) * ∑ u ∈ U, g u := by rw [← mul_sum, hsum_ord]
  have hsum_all := sum_le_sum (s := (univ : Finset (Fin ord.length))) fun j _ ↦ hper_j j
  simp only [sum_add_distrib, ← mul_sum, hsum_ord] at hsum_all
  have hk_r : ((3 * (D / 4) : ℕ) : ℝ) = (3 / 4) * (D : ℝ) := by
    have hnat : 4 * (3 * (D / 4)) = 3 * D := by omega
    have hr : (4 : ℝ) * ((3 * (D / 4) : ℕ) : ℝ) = 3 * (D : ℝ) := by exact_mod_cast hnat
    linarith
  have hd4_r : ((D / 4 : ℕ) : ℝ) = (1 / 4) * (D : ℝ) := by
    have hnat : 4 * (D / 4) = D := by omega
    have hr : (4 : ℝ) * ((D / 4 : ℕ) : ℝ) = (D : ℝ) := by exact_mod_cast hnat
    linarith
  rw [hk_r] at hsum_all
  rw [hd4_r] at hterm3
  rw [← mul_sum, hsum_ord] at hterm1
  nlinarith

/-- Any vertex `pStar` belonging to a majority `(τStar, 3 * (D / 4))`-core `K` with
`0 ≤ τStar ≤ 32 * OPT / N` is a `(132 * k₀)`-approximate `1`-median of `V`. -/
theorem isApproxOneMedian_of_isDistCore {V L : Type*} [Fintype V] [DecidableEq V] [Fintype L]
    [MetricSpace V] (G : Cslib.RotationMap V L)
    (hN : 16 ≤ Fintype.card V) (hDpos : 1 ≤ Fintype.card L) (hD4 : 4 ∣ Fintype.card L)
    {γ : ℝ} (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1 / 32) (hGγ : G.spectralExpansion ≤ γ)
    {k₀ : ℕ} (hk₀_pos : 1 ≤ k₀) (hk₀ : (Fintype.card V : ℝ) ≤ (1 / (16 * γ ^ 2)) ^ k₀)
    {qStar : V} (hq : IsOneMedian qStar)
    {K : Finset V} {τStar : ℝ} (hτ0 : 0 ≤ τStar)
    (hτ_le : τStar ≤ 32 * (medianCost qStar / (Fintype.card V : ℝ)))
    (hK_core : IsDistCore G (3 * (Fintype.card L / 4)) τStar K)
    (hK_maj : Fintype.card V < 2 * #K) {pStar : V} (hp : pStar ∈ K) :
    IsApproxOneMedian (132 * (k₀ : ℝ)) pStar := by
  classical
  classical
  let _ : Nonempty L := Fintype.card_pos_iff.mp (by omega)
  have hG32 : G.spectralExpansion ≤ 1 / 32 := hGγ.trans hγ_le
  have hγ1 : G.spectralExpansion < 1 := by linarith
  set N := Fintype.card V
  set OPT := medianCost qStar
  set r := OPT / (N : ℝ)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hr_mul : (N : ℝ) * r = OPT := mul_div_cancel₀ OPT hN_pos.ne'
  have hr_nn : 0 ≤ r := div_nonneg (medianCost_nonneg qStar) hN_pos.le
  have hk₀_r : (1 : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast hk₀_pos
  obtain ⟨C, _, h8U, hC_maj, -, hC_core, -, -, -, -⟩ :=
    exists_dense_expander_core G hN hDpos hD4 hG32 qStar
  have hC_ne : C.Nonempty := card_pos.mp (by omega)
  have hinter : (K ∩ C).Nonempty := by
    refine card_pos.mp ?_
    have hu := card_union_add_card_inter K C
    have hle : #(K ∪ C) ≤ N := card_le_univ _
    omega
  obtain ⟨z₀, hz₀⟩ := hinter
  obtain ⟨hzK, hzC⟩ := mem_inter.mp hz₀
  have hpz : dist pStar z₀ ≤ 64 * (k₀ : ℝ) * r := by
    calc dist pStar z₀
        ≤ rotDist G pStar z₀ := dist_le_rotDist hγ1 pStar z₀
      _ ≤ 2 * (k₀ : ℝ) * τStar :=
          rotDist_le_of_isDistCore G hDpos hD4 hγ_pos hγ_le hGγ hτ0 hK_core hk₀ hp hzK
      _ ≤ 2 * (k₀ : ℝ) * (32 * r) := mul_le_mul_of_nonneg_left hτ_le (by positivity)
      _ = 64 * (k₀ : ℝ) * r := by ring
  have hC_diam : ∀ z ∈ C, dist z₀ z ≤ 64 * (k₀ : ℝ) * r := fun z hz ↦ by
    calc dist z₀ z
        ≤ rotDist G z₀ z := dist_le_rotDist hγ1 z₀ z
      _ ≤ 2 * (k₀ : ℝ) * (32 * r) := rotDist_le_of_isDistCore G hDpos hD4 hγ_pos hγ_le hGγ
          (by positivity) hC_core hk₀ hzC hz
      _ = 64 * (k₀ : ℝ) * r := by ring
  have hpt_cost : ∀ y : V, dist z₀ y ≤ 64 * (k₀ : ℝ) * r + exitDist G C hC_ne y := fun y ↦ by
    classical
    obtain ⟨z, hz, hmin⟩ := mem_image.mp (min'_mem (C.image (rotDist G y)) (hC_ne.image _))
    have hmin' : rotDist G y z = exitDist G C hC_ne y := hmin
    calc dist z₀ y
        ≤ dist z₀ z + dist z y := dist_triangle z₀ z y
      _ = dist z₀ z + dist y z := by rw [dist_comm z y]
      _ ≤ 64 * (k₀ : ℝ) * r + rotDist G y z := add_le_add (hC_diam z hz) (dist_le_rotDist hγ1 y z)
      _ = 64 * (k₀ : ℝ) * r + exitDist G C hC_ne y := by rw [hmin']
  have hexit_sum : ∑ y : V, exitDist G C hC_ne y ≤ 4 * OPT := by
    have hsplit : ∑ y : V, exitDist G C hC_ne y =
        (∑ y ∈ C, exitDist G C hC_ne y) + (∑ y ∈ univ \ C, exitDist G C hC_ne y) := by
      rw [← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset (subset_univ C)]
    rw [hsplit, sum_eq_zero fun y hy ↦ exitDist_eq_zero_of_mem hγ1 hC_ne hy, zero_add]
    exact sum_exitDist_le_four_mul_medianCost G hDpos hD4 hG32 hC_ne h8U qStar
  have hz_cost : medianCost z₀ ≤ (64 * (k₀ : ℝ) + 4) * OPT := by
    calc medianCost z₀
        = ∑ y : V, dist z₀ y := medianCost_eq_sum z₀
      _ ≤ ∑ y : V, (64 * (k₀ : ℝ) * r + exitDist G C hC_ne y) := sum_le_sum fun y _ ↦ hpt_cost y
      _ = 64 * (k₀ : ℝ) * ((N : ℝ) * r) + ∑ y : V, exitDist G C hC_ne y := by
          rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
          ring
      _ ≤ (64 * (k₀ : ℝ) + 4) * OPT := by rw [hr_mul]; linarith
  have hp_cost : medianCost pStar ≤ 132 * (k₀ : ℝ) * OPT := by
    have heq1 := medianCost_le_card_mul_dist_add_medianCost pStar z₀
    have hNdist : (N : ℝ) * dist pStar z₀ ≤ 64 * (k₀ : ℝ) * OPT := by
      calc (N : ℝ) * dist pStar z₀
          ≤ (N : ℝ) * (64 * (k₀ : ℝ) * r) := mul_le_mul_of_nonneg_left hpz hN_pos.le
        _ = 64 * (k₀ : ℝ) * OPT := by rw [← hr_mul]; ring
    have hopt_nn : 0 ≤ OPT := medianCost_nonneg qStar
    nlinarith
  have hβ1 : (1 : ℝ) ≤ 132 * (k₀ : ℝ) := by linarith
  refine isApproxOneMedian_iff.mpr ⟨hβ1, fun q ↦ ?_⟩
  exact hp_cost.trans (mul_le_mul_of_nonneg_left (isOneMedian_iff.mp hq q) (by positivity))

end Papers.arxiv_2201_01436
