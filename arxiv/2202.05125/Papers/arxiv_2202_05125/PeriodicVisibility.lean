module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jonas Berx, "Hierarchical deposition and scale-free networks: a visibility algorithm approach",
arXiv:2202.05125 (v3), https://arxiv.org/abs/2202.05125, published in Phys. Rev. E 106, 064305
(2022), https://doi.org/10.1103/PhysRevE.106.064305. Original paper copyright (c) 2022 Jonas Berx,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2202_05125.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General HVG Mean-Degree Bounds and Periodic Visibility Formula

This module formalizes the general horizontal visibility graph (HVG) edge and mean-degree bounds
and the periodic series formula  from Sections II.A and III.A of
Jonas Berx, *"Hierarchical deposition and scale-free networks: a visibility algorithm approach"*
(`arXiv:2202.05125v3`), proved under standard Lean axioms:

1. **Finite HVG edge and mean-degree bounds (`main.tex:292`)**: for any linear-order series on
   $N \ge 2$ vertices, $|E| \le 2N - 3$, so for all $N \ge 1$, $|E| \le 2(N - 1)$ and the mean
   degree satisfies $\langle k \rangle \le 4(1 - 1/N) < 4$.
2. **Bi-infinite periodic HVG mean degree (, `main.tex:150-154`)**:
   `BiinfHorizVisible`, `biinfHorizVisibilityGraph`, `periodicHorizDegree`, exact degree sum
   $4T - 2$ and mean degree $\langle k \rangle = 4(1 - 1/(2T))$ for $T$-periodic bi-infinite series
   injective on one period (`periodicHorizDegree_mean`), constant series specialization
   $\langle k \rangle = 2$ at $T = 1$ (`periodicHorizDegree_mean_one`), and aperiodic limit
   $\lim_{T \to \infty} 4(1 - 1/(2T)) = 4$ (`tendsto_periodicHorizDegree_mean`).

## Source correspondence

- Sec. III.A (`main.tex:292`): `card_edgeFinset_horizontalVisibilityGraph_le_two_mul_sub_three`,
  `card_edgeFinset_horizontalVisibilityGraph_le`, `mean_degree_horizontalVisibilityGraph_le`,
  `mean_degree_horizontalVisibilityGraph_lt_four`.
-  (`main.tex:150-154`): `BiinfHorizVisible`,
  `biinfHorizVisibilityGraph`, `periodicHorizDegree`, `sum_periodicHorizDegree`,
  `periodicHorizDegree_mean`, `periodicHorizDegree_mean_one`,
  `tendsto_periodicHorizDegree_mean`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2202_05125

open Filter Topology

/-! ### 1. General Finite HVG Edge and Mean-Degree Bounds (`main.tex:292`) -/

private def hvgOrdEdges {N : ℕ} {α : Type*} [LinearOrder α] (x : Fin N → α) :
    Finset (Fin N × Fin N) :=
  Finset.univ.filter fun p ↦ p.1 < p.2 ∧ (horizontalVisibilityGraph x).Adj p.1 p.2

private def hvgRightEdges {N : ℕ} {α : Type*} [LinearOrder α] (x : Fin N → α) :
    Finset (Fin N × Fin N) :=
  (hvgOrdEdges x).filter fun p ↦ x p.1 ≤ x p.2

private def hvgLeftEdges {N : ℕ} {α : Type*} [LinearOrder α] (x : Fin N → α) :
    Finset (Fin N × Fin N) :=
  (hvgOrdEdges x).filter fun p ↦ x p.2 < x p.1

private lemma card_edgeFinset_hvg_eq_card_hvgOrdEdges {N : ℕ} {α : Type*} [LinearOrder α]
    (x : Fin N → α) : (horizontalVisibilityGraph x).edgeFinset.card = (hvgOrdEdges x).card := by
  refine Eq.symm (Finset.card_bij (fun p _ ↦ s(p.1, p.2)) ?_ ?_ ?_)
  · intro p hp; dsimp only [hvgOrdEdges] at hp
    exact SimpleGraph.mem_edgeFinset.mpr (Finset.mem_filter.mp hp).2.2
  · intro p hp q hq hpq
    dsimp only [hvgOrdEdges] at hp hq; rw [Finset.mem_filter] at hp hq
    rcases Sym2.eq_iff.mp hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exfalso; have hp1 : p.1 < p.2 := hp.2.1; rw [h1, h2] at hp1; exact lt_asymm hp1 hq.2.1
  · intro e he; induction e using Sym2.ind with | _ u v =>
      have hadj : (horizontalVisibilityGraph x).Adj u v := SimpleGraph.mem_edgeFinset.mp he
      have hne : u ≠ v := (horizontalVisibilityGraph x).ne_of_adj hadj
      rcases lt_trichotomy u v with huv | huv | hvu
      · exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, hadj⟩, rfl⟩
      · exact (hne huv).elim
      · exact ⟨(v, u), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvu, hadj.symm⟩, Sym2.eq_swap⟩

private lemma card_hvgOrdEdges_eq_add {N : ℕ} {α : Type*} [LinearOrder α] (x : Fin N → α) :
    (hvgOrdEdges x).card = (hvgRightEdges x).card + (hvgLeftEdges x).card := by
  have hunion : hvgOrdEdges x = hvgRightEdges x ∪ hvgLeftEdges x := by
    ext p; simp only [hvgRightEdges, hvgLeftEdges, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun hp ↦ (le_or_gt (x p.1) (x p.2)).imp (⟨hp, ·⟩) (⟨hp, ·⟩),
      fun h ↦ h.elim And.left And.left⟩
  have hdisj : Disjoint (hvgRightEdges x) (hvgLeftEdges x) := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    dsimp only [hvgRightEdges, hvgLeftEdges] at hp1 hp2
    rw [Finset.mem_filter] at hp1 hp2; exact not_lt_of_ge hp1.2 hp2.2
  rw [hunion, Finset.card_union_of_disjoint hdisj]

private lemma hvgRightEdges_fst_injOn {N : ℕ} {α : Type*} [LinearOrder α] (x : Fin N → α) :
    Set.InjOn Prod.fst (hvgRightEdges x : Set (Fin N × Fin N)) := by
  rintro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ hu; dsimp only at hu; subst hu
  dsimp only [hvgRightEdges, hvgOrdEdges] at h₁ h₂
  rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter] at h₁ h₂
  by_contra hne
  have hvne : v₁ ≠ v₂ := fun h ↦ hne (congrArg (u₁, ·) h)
  rcases lt_or_gt_of_ne hvne with hlt | hgt
  · have hadj := h₂.1.2.2
    rw [horizontalVisibilityGraph_adj, horizVisible_iff_of_lt x h₂.1.2.1] at hadj
    exact absurd (hadj v₁ h₁.1.2.1 hlt).1 (not_lt_of_ge h₁.2)
  · have hadj := h₁.1.2.2
    rw [horizontalVisibilityGraph_adj, horizVisible_iff_of_lt x h₁.1.2.1] at hadj
    exact absurd (hadj v₂ h₂.1.2.1 hgt).1 (not_lt_of_ge h₂.2)

private lemma hvgLeftEdges_snd_injOn {N : ℕ} {α : Type*} [LinearOrder α] (x : Fin N → α) :
    Set.InjOn Prod.snd (hvgLeftEdges x : Set (Fin N × Fin N)) := by
  rintro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ hv; dsimp only at hv; subst hv
  dsimp only [hvgLeftEdges, hvgOrdEdges] at h₁ h₂
  rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter] at h₁ h₂
  by_contra hne
  have hune : u₁ ≠ u₂ := fun h ↦ hne (congrArg (·, v₁) h)
  rcases lt_or_gt_of_ne hune with hlt | hgt
  · have hadj := h₁.1.2.2
    rw [horizontalVisibilityGraph_adj, horizVisible_iff_of_lt x h₁.1.2.1] at hadj
    exact absurd (hadj u₂ hlt h₂.1.2.1).2 (not_lt_of_gt h₂.2)
  · have hadj := h₂.1.2.2
    rw [horizontalVisibilityGraph_adj, horizVisible_iff_of_lt x h₂.1.2.1] at hadj
    exact absurd (hadj u₁ hgt h₁.1.2.1).2 (not_lt_of_gt h₁.2)

/-- Any finite horizontal visibility graph on $N \ge 2$ vertices has at most $2N - 3$ edges. -/
theorem card_edgeFinset_horizontalVisibilityGraph_le_two_mul_sub_three {N : ℕ} (hN : 2 ≤ N)
    {α : Type*} [LinearOrder α] (x : Fin N → α) :
    (horizontalVisibilityGraph x).edgeFinset.card ≤ 2 * N - 3 := by
  rw [card_edgeFinset_hvg_eq_card_hvgOrdEdges, card_hvgOrdEdges_eq_add]
  have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨m₀, _, hm₀⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin N)) x hne
  let Smax := Finset.univ.filter fun i : Fin N ↦ ∀ j : Fin N, x j ≤ x i
  have hm₀_mem : m₀ ∈ Smax :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j ↦ hm₀ j (Finset.mem_univ j)⟩
  let m : Fin N := Smax.max' ⟨m₀, hm₀_mem⟩
  have hm_max : ∀ j : Fin N, x j ≤ x m := (Finset.mem_filter.mp (Smax.max'_mem ⟨m₀, hm₀_mem⟩)).2
  have hm_rightmost : ∀ k : Fin N, m < k → x k < x m := fun k hmk ↦ by
    by_contra hle
    exact not_le_of_gt hmk (Smax.le_max' k
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j ↦ (hm_max j).trans (not_lt.mp hle)⟩))
  let v0 : Fin N := ⟨0, by omega⟩
  let vLast : Fin N := ⟨N - 1, by omega⟩
  have hlast_not : vLast ∉ (hvgRightEdges x).image Prod.fst := by
    rw [Finset.mem_image]; rintro ⟨⟨u, v⟩, hp, h⟩; dsimp only at h; subst h
    dsimp only [hvgRightEdges, hvgOrdEdges] at hp
    rw [Finset.mem_filter, Finset.mem_filter] at hp
    have huv := Fin.lt_def.mp hp.1.2.1; have hv := v.isLt; dsimp [vLast] at huv; omega
  have hm_not_right : m ∉ (hvgRightEdges x).image Prod.fst := by
    rw [Finset.mem_image]; rintro ⟨⟨u, v⟩, hp, h⟩; dsimp only at h; subst h
    dsimp only [hvgRightEdges, hvgOrdEdges] at hp
    rw [Finset.mem_filter, Finset.mem_filter] at hp
    exact not_lt_of_ge hp.2 (hm_rightmost v hp.1.2.1)
  have hv0_not : v0 ∉ (hvgLeftEdges x).image Prod.snd := by
    rw [Finset.mem_image]; rintro ⟨⟨u, v⟩, hp, h⟩; dsimp only at h; subst h
    dsimp only [hvgLeftEdges, hvgOrdEdges] at hp
    rw [Finset.mem_filter, Finset.mem_filter] at hp
    have huv := Fin.lt_def.mp hp.1.2.1; dsimp [v0] at huv; omega
  have hm_not_left : m ∉ (hvgLeftEdges x).image Prod.snd := by
    rw [Finset.mem_image]; rintro ⟨⟨u, v⟩, hp, h⟩; dsimp only at h; subst h
    dsimp only [hvgLeftEdges, hvgOrdEdges] at hp
    rw [Finset.mem_filter, Finset.mem_filter] at hp
    exact not_le_of_gt hp.2 (hm_max u)
  rw [← Finset.card_image_of_injOn (hvgRightEdges_fst_injOn x),
    ← Finset.card_image_of_injOn (hvgLeftEdges_snd_injOn x)]
  by_cases hm_last : m = vLast
  · have hm_ne_0 : m ≠ v0 := fun heq ↦ by
      have h0 := congrArg Fin.val (hm_last.symm.trans heq); dsimp [vLast, v0] at h0; omega
    have hR_le : ((hvgRightEdges x).image Prod.fst).card ≤ (Finset.univ.erase vLast).card :=
      Finset.card_le_card fun u hu ↦
        Finset.mem_erase.mpr ⟨fun heq ↦ hlast_not (heq ▸ hu), Finset.mem_univ u⟩
    have hL_le : ((hvgLeftEdges x).image Prod.snd).card ≤ ((Finset.univ.erase v0).erase m).card :=
      Finset.card_le_card fun v hv ↦ Finset.mem_erase.mpr ⟨fun heq ↦ hm_not_left (heq ▸ hv),
        Finset.mem_erase.mpr ⟨fun heq ↦ hv0_not (heq ▸ hv), Finset.mem_univ v⟩⟩
    rw [Finset.card_erase_of_mem (Finset.mem_univ vLast), Finset.card_fin] at hR_le
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hm_ne_0, Finset.mem_univ m⟩),
      Finset.card_erase_of_mem (Finset.mem_univ v0), Finset.card_fin] at hL_le
    omega
  · have hR_le : ((hvgRightEdges x).image Prod.fst).card ≤
        ((Finset.univ.erase vLast).erase m).card :=
      Finset.card_le_card fun u hu ↦ Finset.mem_erase.mpr ⟨fun heq ↦ hm_not_right (heq ▸ hu),
        Finset.mem_erase.mpr ⟨fun heq ↦ hlast_not (heq ▸ hu), Finset.mem_univ u⟩⟩
    have hL_le : ((hvgLeftEdges x).image Prod.snd).card ≤ (Finset.univ.erase v0).card :=
      Finset.card_le_card fun v hv ↦
        Finset.mem_erase.mpr ⟨fun heq ↦ hv0_not (heq ▸ hv), Finset.mem_univ v⟩
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hm_last, Finset.mem_univ m⟩),
      Finset.card_erase_of_mem (Finset.mem_univ vLast), Finset.card_fin] at hR_le
    rw [Finset.card_erase_of_mem (Finset.mem_univ v0), Finset.card_fin] at hL_le
    omega

/-- Any finite horizontal visibility graph on $N \ge 1$ vertices has at most $2(N - 1)$ edges. -/
theorem card_edgeFinset_horizontalVisibilityGraph_le {N : ℕ} (hN : 1 ≤ N) {α : Type*}
    [LinearOrder α] (x : Fin N → α) :
    (horizontalVisibilityGraph x).edgeFinset.card ≤ 2 * (N - 1) := by
  rcases eq_or_lt_of_le hN with rfl | h2
  · have h0 : (horizontalVisibilityGraph x).edgeFinset = ∅ := by
      ext e; induction e using Sym2.ind with | _ u v =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
        horizontalVisibilityGraph_adj, horizVisible_iff, Finset.notMem_empty, iff_false]
      rintro ⟨hne, _⟩; exact hne (Subsingleton.elim u v)
    simp [h0]
  · have h := card_edgeFinset_horizontalVisibilityGraph_le_two_mul_sub_three h2 x; omega

/-- The mean degree of any finite horizontal visibility graph on $N \ge 1$ vertices is bounded
above by $4(1 - 1/N)$. -/
theorem mean_degree_horizontalVisibilityGraph_le {N : ℕ} (hN : 1 ≤ N) {α : Type*}
    [LinearOrder α] (x : Fin N → α) :
    ((∑ v : Fin N, ((horizontalVisibilityGraph x).degree v : ℝ))) / (N : ℝ) ≤
      4 * (1 - 1 / (N : ℝ)) := by
  have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges (horizontalVisibilityGraph x)
  have hcard := card_edgeFinset_horizontalVisibilityGraph_le hN x
  have hle_real :
      (∑ v : Fin N, ((horizontalVisibilityGraph x).degree v : ℝ)) ≤ 4 * ((N : ℝ) - 1) := by
    have hcast : ((∑ v : Fin N, (horizontalVisibilityGraph x).degree v : ℕ) : ℝ) ≤
        ((4 * (N - 1) : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
    push_cast [Nat.cast_sub hN] at hcast
    exact hcast
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  calc (∑ v : Fin N, ((horizontalVisibilityGraph x).degree v : ℝ)) / (N : ℝ)
      ≤ (4 * ((N : ℝ) - 1)) / (N : ℝ) := div_le_div_of_nonneg_right hle_real (le_of_lt hNpos)
    _ = 4 * (1 - 1 / (N : ℝ)) := by field_simp

/-- The mean degree of any finite horizontal visibility graph on $N \ge 1$ vertices is strictly less
than $4$. -/
theorem mean_degree_horizontalVisibilityGraph_lt_four {N : ℕ} (hN : 1 ≤ N) {α : Type*}
    [LinearOrder α] (x : Fin N → α) :
    ((∑ v : Fin N, ((horizontalVisibilityGraph x).degree v : ℝ))) / (N : ℝ) < 4 := by
  have hle := mean_degree_horizontalVisibilityGraph_le hN x
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpos : 0 < 4 * (1 / (N : ℝ)) := by positivity
  linarith

/-! ### 2. Bi-Infinite Periodic HVG and Mean Degree -/

/-- Two distinct integer sites $i, j \in \mathbb{Z}$ have mutual horizontal visibility with respect
to a bi-infinite series $x : \mathbb{Z} \to \alpha$ if every intermediate datum $k$ strictly
between $i$ and $j$ satisfies $x_k < x_i$ and $x_k < x_j$. -/
def BiinfHorizVisible {α : Type*} [Preorder α] (x : ℤ → α) (i j : ℤ) : Prop :=
  i ≠ j ∧ ∀ k : ℤ, min i j < k → k < max i j → x k < x i ∧ x k < x j

/-- Definitional characterization of `BiinfHorizVisible`. -/
theorem biinfHorizVisible_iff {α : Type*} [Preorder α] (x : ℤ → α) (i j : ℤ) :
    BiinfHorizVisible x i j ↔
      i ≠ j ∧ ∀ k : ℤ, min i j < k → k < max i j → x k < x i ∧ x k < x j := by rfl

/-- Characterization of bi-infinite horizontal visibility when $i < j$. -/
theorem biinfHorizVisible_iff_of_lt {α : Type*} [Preorder α] (x : ℤ → α) {i j : ℤ}
    (hij : i < j) :
    BiinfHorizVisible x i j ↔ ∀ k : ℤ, i < k → k < j → x k < x i ∧ x k < x j := by
  rw [biinfHorizVisible_iff, min_eq_left (le_of_lt hij), max_eq_right (le_of_lt hij)]
  exact and_iff_right (ne_of_lt hij)

/-- Characterization of bi-infinite horizontal visibility in terms of `min (x i) (x j)` under a
linear order. -/
theorem biinfHorizVisible_iff_lt_min {α : Type*} [LinearOrder α] (x : ℤ → α) (i j : ℤ) :
    BiinfHorizVisible x i j ↔
      i ≠ j ∧ ∀ k : ℤ, min i j < k → k < max i j → x k < min (x i) (x j) := by
  simp only [BiinfHorizVisible, lt_min_iff]

/-- The bi-infinite horizontal visibility graph on $\mathbb{Z}$ associated with $x : \mathbb{Z} \to
\alpha$. -/
def biinfHorizVisibilityGraph {α : Type*} [Preorder α] (x : ℤ → α) : SimpleGraph ℤ where
  Adj := BiinfHorizVisible x
  symm := ⟨fun i j h ↦ ⟨h.1.symm, fun k hk1 hk2 ↦ by
    rw [min_comm] at hk1; rw [max_comm] at hk2; exact (h.2 k hk1 hk2).symm⟩⟩
  loopless := ⟨fun i h ↦ h.1 rfl⟩

@[simp] theorem biinfHorizVisibilityGraph_adj {α : Type*} [Preorder α] (x : ℤ → α) (i j : ℤ) :
    (biinfHorizVisibilityGraph x).Adj i j ↔ BiinfHorizVisible x i j := by rfl

/-- Decidability of adjacency in `biinfHorizVisibilityGraph x` when `<` on $\alpha$ is
decidable. -/
instance instDecidableRelBiinfHorizVisibilityGraphAdj {α : Type*} [Preorder α] [DecidableLT α]
    (x : ℤ → α) : DecidableRel (biinfHorizVisibilityGraph x).Adj :=
  fun i j ↦ decidable_of_iff
    (i ≠ j ∧ ∀ k ∈ Finset.Ioo (min i j) (max i j), x k < x i ∧ x k < x j)
    (by simp [BiinfHorizVisible, Finset.mem_Ioo])

private lemma per_sub {α : Type*} (x : ℤ → α) {T : ℕ} (hper : ∀ k : ℤ, x (k + T) = x k)
    (k : ℤ) : x (k - T) = x k := by
  simpa using (hper (k - T)).symm

/-- Periodicity of `x` with period $T$ makes adjacency in `biinfHorizVisibilityGraph x` invariant
under shifts by $T$. -/
theorem biinfHorizVisibilityGraph_adj_add_period {α : Type*} [Preorder α] (x : ℤ → α) {T : ℕ}
    (hper : ∀ k : ℤ, x (k + T) = x k) (i j : ℤ) :
    (biinfHorizVisibilityGraph x).Adj (i + T) (j + T) ↔
      (biinfHorizVisibilityGraph x).Adj i j := by
  simp only [biinfHorizVisibilityGraph_adj, biinfHorizVisible_iff, hper]
  refine ⟨fun ⟨hne, hvis⟩ ↦ ⟨fun h ↦ hne (by omega), fun k hk1 hk2 ↦ ?_⟩,
    fun ⟨hne, hvis⟩ ↦ ⟨fun h ↦ hne (by omega), fun k hk1 hk2 ↦ ?_⟩⟩
  · simpa only [hper] using hvis (k + T) (by omega) (by omega)
  · simpa only [per_sub x hper k] using hvis (k - T) (by omega) (by omega)

/-- For any $T$-periodic series ($T \ge 1$), every neighbor of $i$ in `biinfHorizVisibilityGraph x`
lies in `[i - T, i + T]`. -/
theorem neighborSet_biinfHorizVisibilityGraph_subset_Icc {α : Type*} [Preorder α] (x : ℤ → α)
    {T : ℕ} (hT : 1 ≤ T) (hper : ∀ k : ℤ, x (k + T) = x k) (i : ℤ) :
    (biinfHorizVisibilityGraph x).neighborSet i ⊆ (Finset.Icc (i - T) (i + T) : Set ℤ) := by
  intro j hj
  rw [SimpleGraph.mem_neighborSet, biinfHorizVisibilityGraph_adj, biinfHorizVisible_iff] at hj
  rw [Finset.mem_coe, Finset.mem_Icc]
  refine ⟨?_, ?_⟩
  · by_contra hlt; have hlt' : j < i - (T : ℤ) := not_le.mp hlt
    have hxi := (hj.2 (i - T) (by omega) (by omega)).1
    rw [per_sub x hper i] at hxi; exact lt_irrefl _ hxi
  · by_contra hgt; have hgt' : i + (T : ℤ) < j := not_le.mp hgt
    have hxi := (hj.2 (i + T) (by omega) (by omega)).1
    rw [hper i] at hxi; exact lt_irrefl _ hxi

/-- For any $T$-periodic series ($T \ge 1$), every vertex in `biinfHorizVisibilityGraph x` has
finite neighbor set. -/
theorem finite_neighborSet_biinfHorizVisibilityGraph {α : Type*} [Preorder α] (x : ℤ → α)
    {T : ℕ} (hT : 1 ≤ T) (hper : ∀ k : ℤ, x (k + T) = x k) (i : ℤ) :
    ((biinfHorizVisibilityGraph x).neighborSet i).Finite :=
  (Finset.Icc (i - T) (i + T)).finite_toSet.subset
    (neighborSet_biinfHorizVisibilityGraph_subset_Icc x hT hper i)

private noncomputable def biinfDegWindow {α : Type*} [Preorder α] (x : ℤ → α) (T : ℕ)
    (i : ℤ) : ℕ := by
  classical
  exact ((Finset.Icc (i - T) (i + T)).filter fun j ↦ (biinfHorizVisibilityGraph x).Adj i j).card

private lemma biinfDegWindow_eq_card {α : Type*} [Preorder α] (x : ℤ → α) (T : ℕ) (i : ℤ)
    [DecidableRel (biinfHorizVisibilityGraph x).Adj] :
    biinfDegWindow x T i = ((Finset.Icc (i - T) (i + T)).filter
      fun j ↦ (biinfHorizVisibilityGraph x).Adj i j).card := by
  dsimp only [biinfDegWindow]; convert rfl

/-- Degree of residue class $r \in \mathrm{Fin}\,T$ in the $T$-periodic bi-infinite horizontal
visibility graph `biinfHorizVisibilityGraph x`. -/
noncomputable def periodicHorizDegree {α : Type*} [Preorder α] (x : ℤ → α) (T : ℕ)
    (r : Fin T) : ℕ :=
  biinfDegWindow x T (r : ℤ)

/-- Definitional unfolding of `periodicHorizDegree`. -/
theorem periodicHorizDegree_def {α : Type*} [Preorder α] (x : ℤ → α) (T : ℕ) (r : Fin T) :
    periodicHorizDegree x T r =
      by classical exact ((Finset.Icc ((r : ℤ) - T) ((r : ℤ) + T)).filter
        fun j ↦ (biinfHorizVisibilityGraph x).Adj (r : ℤ) j).card := by rfl

private lemma biinfDegWindow_add_period {α : Type*} [Preorder α] (x : ℤ → α) {T : ℕ}
    (hper : ∀ k : ℤ, x (k + T) = x k) (i : ℤ) :
    biinfDegWindow x T (i + T) = biinfDegWindow x T i := by
  classical
  rw [biinfDegWindow_eq_card, biinfDegWindow_eq_card]
  refine Finset.card_bij (fun j _ ↦ j - T) ?_ (fun _ _ _ _ h ↦ by omega) ?_
  · intro j hj; simp only [Finset.mem_filter, Finset.mem_Icc] at hj ⊢
    have heq : (j - T : ℤ) + T = j := by omega
    exact ⟨⟨by omega, by omega⟩,
      by rw [← biinfHorizVisibilityGraph_adj_add_period x hper i (j - T), heq]; exact hj.2⟩
  · intro j hj; simp only [Finset.mem_filter, Finset.mem_Icc] at hj
    exact ⟨j + T, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      (biinfHorizVisibilityGraph_adj_add_period x hper i j).mpr hj.2⟩, by omega⟩

private lemma biinfDegWindow_add_zmul {α : Type*} [Preorder α] (x : ℤ → α) {T : ℕ}
    (hper : ∀ k : ℤ, x (k + T) = x k) (i q : ℤ) :
    biinfDegWindow x T (i + q * T) = biinfDegWindow x T i := by
  induction q using Int.induction_on with
  | zero => simp
  | succ q ih =>
    have heq : i + ((q : ℤ) + 1) * T = (i + q * T) + T := by ring
    rw [heq, biinfDegWindow_add_period x hper, ih]
  | pred q ih =>
    have heq : i + (-q : ℤ) * T = (i + (-(q : ℤ) - 1) * T) + T := by ring
    have h := biinfDegWindow_add_period x hper (i + (-(q : ℤ) - 1) * T)
    rw [← heq, ih] at h; exact h.symm

private lemma biinfDegWindow_eq_degree {α : Type*} [Preorder α] (x : ℤ → α) {T : ℕ}
    (hT : 1 ≤ T) (hper : ∀ k : ℤ, x (k + T) = x k) (i : ℤ)
    [Fintype ((biinfHorizVisibilityGraph x).neighborSet i)] :
    biinfDegWindow x T i = (biinfHorizVisibilityGraph x).degree i := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree, biinfDegWindow_eq_card]
  refine Finset.card_bij (fun j _ ↦ j) ?_ (fun _ _ _ _ h ↦ h) ?_
  · intro j hj; rw [Finset.mem_filter] at hj; exact (SimpleGraph.mem_neighborFinset _ i j).mpr hj.2
  · intro j hj
    have hadj := (SimpleGraph.mem_neighborFinset _ i j).mp hj
    have hsub := neighborSet_biinfHorizVisibilityGraph_subset_Icc x hT hper i
      ((SimpleGraph.mem_neighborSet _ i j).mpr hadj)
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hsub, hadj⟩, rfl⟩

/-- For any $T$-periodic series ($T \ge 1$), `periodicHorizDegree x T r` equals the graph degree of
`(r : ℤ)` in `biinfHorizVisibilityGraph x`. -/
theorem periodicHorizDegree_eq_degree {α : Type*} [Preorder α] (x : ℤ → α) {T : ℕ} (hT : 1 ≤ T)
    (hper : ∀ k : ℤ, x (k + T) = x k) (r : Fin T)
    [Fintype ((biinfHorizVisibilityGraph x).neighborSet (r : ℤ))] :
    periodicHorizDegree x T r = (biinfHorizVisibilityGraph x).degree (r : ℤ) :=
  biinfDegWindow_eq_degree x hT hper (r : ℤ)

/-- Shifting by any integer multiple $q T$ preserves vertex degrees in
`biinfHorizVisibilityGraph x`. -/
theorem periodicHorizDegree_eq_degree_add_mul {α : Type*} [Preorder α] (x : ℤ → α) {T : ℕ}
    (hT : 1 ≤ T) (hper : ∀ k : ℤ, x (k + T) = x k) (r : Fin T) (q : ℤ)
    [Fintype ((biinfHorizVisibilityGraph x).neighborSet ((r : ℤ) + q * T))] :
    periodicHorizDegree x T r = (biinfHorizVisibilityGraph x).degree ((r : ℤ) + q * T) := by
  rw [← biinfDegWindow_eq_degree x hT hper ((r : ℤ) + q * T), biinfDegWindow_add_zmul x hper]
  rfl

private lemma periodic_apply_add_zmul {α : Type*} (x : ℤ → α) {T : ℕ}
    (hper : ∀ k : ℤ, x (k + T) = x k) (k q : ℤ) : x (k + q * T) = x k := by
  induction q using Int.induction_on with
  | zero => simp
  | succ q ih =>
    have heq : k + ((q : ℤ) + 1) * T = (k + q * T) + T := by ring
    rw [heq, hper, ih]
  | pred q ih =>
    have heq : k + (-q : ℤ) * T = (k + (-(q : ℤ) - 1) * T) + T := by ring
    have h := hper (k + (-(q : ℤ) - 1) * T)
    rw [← heq, ih] at h; exact h.symm

private lemma exists_fin_add_zmul (T : ℕ) (hT : 1 ≤ T) (k : ℤ) :
    ∃ (r : Fin T) (q : ℤ), k = (r : ℤ) + q * (T : ℤ) := by
  have hTpos : (0 : ℤ) < (T : ℤ) := by omega
  have hr0 := Int.emod_nonneg k (ne_of_gt hTpos)
  have hrT := Int.emod_lt_of_pos k hTpos
  refine ⟨⟨(k % (T : ℤ)).toNat, by omega⟩, k / (T : ℤ), ?_⟩
  have htoNat : ((k % (T : ℤ)).toNat : ℤ) = k % (T : ℤ) := Int.toNat_of_nonneg hr0
  have hdiv := Int.ediv_mul_add_emod k (T : ℤ)
  dsimp; omega

private lemma card_edgeFinset_hvg_period_window {T : ℕ} (hT : 1 ≤ T) {α : Type*} [LinearOrder α]
    (y : Fin (T + 1) → α) (hend : y ⟨0, by omega⟩ = y ⟨T, by omega⟩)
    (hmax : ∀ k : Fin (T + 1), 0 < k.val → k.val < T → y k < y ⟨0, by omega⟩)
    (hinj : ∀ k l : Fin (T + 1), k.val < l.val → l.val < T → y k ≠ y l) :
    (horizontalVisibilityGraph y).edgeFinset.card = 2 * T - 1 := by
  rw [card_edgeFinset_hvg_eq_card_hvgOrdEdges, card_hvgOrdEdges_eq_add]
  let v0 : Fin (T + 1) := ⟨0, by omega⟩
  let vT : Fin (T + 1) := ⟨T, by omega⟩
  have hR : (hvgRightEdges y).card = T := by
    rw [← Finset.card_image_of_injOn (hvgRightEdges_fst_injOn y)]
    have him : (hvgRightEdges y).image Prod.fst = Finset.univ.erase vT := by
      ext u; simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · rintro ⟨⟨u', v⟩, hp, h⟩; dsimp only at h; subst h
        dsimp only [hvgRightEdges, hvgOrdEdges] at hp
        rw [Finset.mem_filter, Finset.mem_filter] at hp
        have huv := Fin.lt_def.mp hp.1.2.1; have hv := v.isLt
        intro heq; rw [heq] at huv; dsimp [vT] at huv; omega
      · intro hu
        have hu_lt : u.val < T :=
          lt_of_le_of_ne (by have := u.isLt; omega) fun h ↦ hu (Fin.ext h)
        let S := Finset.univ.filter fun v : Fin (T + 1) ↦ u < v ∧ y u ≤ y v
        have hS : S.Nonempty := by
          refine ⟨vT, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr hu_lt, ?_⟩⟩
          rw [← hend]
          rcases eq_or_lt_of_le (Nat.zero_le u.val) with hu0 | hu0
          · have : u = v0 := Fin.ext hu0.symm; rw [this]
          · exact le_of_lt (hmax u hu0 hu_lt)
        let v := S.min' hS
        have hv_mem := Finset.mem_filter.mp (S.min'_mem hS)
        have hadj : (horizontalVisibilityGraph y).Adj u v := by
          rw [horizontalVisibilityGraph_adj, horizVisible_iff_of_lt y hv_mem.2.1]
          intro k huk hkv
          have hk_not : ¬ (y u ≤ y k) := fun hle ↦
            not_le_of_gt hkv (S.min'_le k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huk, hle⟩))
          have hku := not_le.mp hk_not
          exact ⟨hku, lt_of_lt_of_le hku hv_mem.2.2⟩
        exact ⟨(u, v), Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_mem.2.1, hadj⟩, hv_mem.2.2⟩, rfl⟩
    rw [him, Finset.card_erase_of_mem (Finset.mem_univ vT), Finset.card_fin]; omega
  have hL : (hvgLeftEdges y).card = T - 1 := by
    rw [← Finset.card_image_of_injOn (hvgLeftEdges_snd_injOn y)]
    have him : (hvgLeftEdges y).image Prod.snd = (Finset.univ.erase v0).erase vT := by
      ext v; simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · rintro ⟨⟨u, v'⟩, hp, h⟩; dsimp only at h; subst h
        dsimp only [hvgLeftEdges, hvgOrdEdges] at hp
        rw [Finset.mem_filter, Finset.mem_filter] at hp
        have huv := Fin.lt_def.mp hp.1.2.1; have hvlt := v'.isLt
        refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
        · have hvT : v'.val = T := by simpa [vT] using congrArg Fin.val heq
          rw [heq, ← hend] at hp
          rcases eq_or_lt_of_le (Nat.zero_le u.val) with hu0 | hu0
          · have hu_eq : u = v0 := Fin.ext hu0.symm; rw [hu_eq] at hp; exact lt_irrefl _ hp.2
          · exact not_lt_of_gt (hmax u hu0 (by dsimp [vT] at huv; omega)) hp.2
        · have hv0 : v'.val = 0 := by simpa [v0] using congrArg Fin.val heq
          dsimp only at huv; omega
      · rintro ⟨hvT, hv0⟩
        have hv0_lt : 0 < v.val := Nat.pos_of_ne_zero fun h ↦ hv0 (Fin.ext h)
        have hvT_lt : v.val < T :=
          lt_of_le_of_ne (by have := v.isLt; omega) fun h ↦ hvT (Fin.ext h)
        let S := Finset.univ.filter fun u : Fin (T + 1) ↦ u < v ∧ y v < y u
        have hS : S.Nonempty := ⟨v0, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Fin.lt_def.mpr hv0_lt, hmax v hv0_lt hvT_lt⟩⟩
        let u := S.max' hS
        have hu_mem := Finset.mem_filter.mp (S.max'_mem hS)
        have hadj : (horizontalVisibilityGraph y).Adj u v := by
          rw [horizontalVisibilityGraph_adj, horizVisible_iff_of_lt y hu_mem.2.1]
          intro k huk hkv
          have hk_not : ¬ (y v < y k) := fun hlt ↦
            not_le_of_gt huk (S.le_max' k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkv, hlt⟩))
          have hkv_y := lt_of_le_of_ne (not_lt.mp hk_not) (hinj k v (Fin.lt_def.mp hkv) hvT_lt)
          exact ⟨lt_trans hkv_y hu_mem.2.2, hkv_y⟩
        exact ⟨(u, v), Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_mem.2.1, hadj⟩, hu_mem.2.2⟩, rfl⟩
    have hvT_ne_0 : vT ≠ v0 := fun heq ↦ by
      have := congrArg Fin.val heq; dsimp [vT, v0] at this; omega
    rw [him, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hvT_ne_0, Finset.mem_univ vT⟩),
      Finset.card_erase_of_mem (Finset.mem_univ v0), Finset.card_fin]
    omega
  rw [hR, hL]; omega

/-- For any $T$-periodic bi-infinite series ($T \ge 1$) that is injective on a period window, the
sum of degrees over one period equals $4T - 2$. -/
theorem sum_periodicHorizDegree {α : Type*} [LinearOrder α] (x : ℤ → α) {T : ℕ} (hT : 1 ≤ T)
    (hper : ∀ k : ℤ, x (k + T) = x k) (hinj : Function.Injective (fun i : Fin T ↦ x i)) :
    ∑ r : Fin T, periodicHorizDegree x T r = 4 * T - 2 := by
  have hne : (Finset.univ : Finset (Fin T)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨m₀, _, hm₀⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin T)) (fun i ↦ x i) hne
  let m : ℤ := (m₀ : ℤ)
  have hm_ge : (0 : ℤ) ≤ m := Nat.cast_nonneg _
  have hm_lt : m < (T : ℤ) := Int.ofNat_lt.mpr m₀.isLt
  have hmax_all : ∀ k : ℤ, x k ≤ x m := fun k ↦ by
    obtain ⟨r, q, rfl⟩ := exists_fin_add_zmul T hT k
    rw [periodic_apply_add_zmul x hper]; exact hm₀ r (Finset.mem_univ r)
  have hinj_win : ∀ a b : ℤ, a < b → b - a < (T : ℤ) → x a ≠ x b := fun a b hab hdiff heq ↦ by
    obtain ⟨ra, qa, rfl⟩ := exists_fin_add_zmul T hT a
    obtain ⟨rb, qb, rfl⟩ := exists_fin_add_zmul T hT b
    rw [periodic_apply_add_zmul x hper, periodic_apply_add_zmul x hper] at heq
    have hr : (ra : ℤ) = (rb : ℤ) := congrArg (fun z : Fin T ↦ (z : ℤ)) (hinj heq)
    have hq_pos : 0 < qb - qa := by
      by_contra hle
      have : (qb - qa) * (T : ℤ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hle) (by omega)
      have : ((rb : ℤ) + qb * T) - ((ra : ℤ) + qa * T) = (qb - qa) * T := by rw [hr]; ring
      omega
    have hge_T : (T : ℤ) ≤ (qb - qa) * (T : ℤ) := le_mul_of_one_le_left (by omega) hq_pos
    have : ((rb : ℤ) + qb * T) - ((ra : ℤ) + qa * T) = (qb - qa) * T := by rw [hr]; ring
    omega
  have hmax_strict : ∀ k : ℤ, m < k → k < m + (T : ℤ) → x k < x m := fun k hk1 hk2 ↦
    lt_of_le_of_ne (hmax_all k) (fun heq ↦ hinj_win m k hk1 (by omega) heq.symm)
  have hshift_sum : ∑ r : Fin T, periodicHorizDegree x T r =
      ∑ i ∈ Finset.Ico m (m + T), biinfDegWindow x T i := by
    have h1 : ∑ r : Fin T, periodicHorizDegree x T r =
        ∑ i ∈ Finset.Ico (0 : ℤ) T, biinfDegWindow x T i :=
      Finset.sum_bij (fun r _ ↦ (r : ℤ))
        (fun r _ ↦ Finset.mem_Ico.mpr ⟨Nat.cast_nonneg _, Int.ofNat_lt.mpr r.isLt⟩)
        (fun _ _ _ _ h ↦ Fin.ext (by omega))
        (fun i hi ↦ ⟨⟨i.toNat, by rw [Finset.mem_Ico] at hi; omega⟩,
          Finset.mem_univ _, by rw [Finset.mem_Ico] at hi; simp [hi.1]⟩) (fun _ _ ↦ rfl)
    have htail : ∑ i ∈ Finset.Ico (0 : ℤ) m, biinfDegWindow x T i =
        ∑ i ∈ Finset.Ico (T : ℤ) (m + T), biinfDegWindow x T i :=
      Finset.sum_bij (fun i _ ↦ i + T) (fun i hi ↦ by rw [Finset.mem_Ico] at hi ⊢; omega)
        (fun _ _ _ _ h ↦ by omega)
        (fun i hi ↦ ⟨i - T, by rw [Finset.mem_Ico] at hi ⊢; omega, by omega⟩)
        (fun i _ ↦ (biinfDegWindow_add_period x hper i).symm)
    rw [h1, ← Finset.Ico_union_Ico_eq_Ico hm_ge (le_of_lt hm_lt),
      Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive 0 m T),
      ← Finset.Ico_union_Ico_eq_Ico (le_of_lt hm_lt) (by omega : (T : ℤ) ≤ m + T),
      Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive m T (m + T)), htail, add_comm]
  let G := biinfHorizVisibilityGraph x
  classical
  let degWin (i : ℤ) : ℕ := ((Finset.Icc m (m + T)).filter fun j ↦ G.Adj i j).card
  have hmid_deg : ∀ i ∈ Finset.Ioo m (m + T), biinfDegWindow x T i = degWin i := by
    intro i hi; rw [Finset.mem_Ioo] at hi; rw [biinfDegWindow_eq_card]
    refine Finset.card_bij (fun j _ ↦ j) ?_ (fun _ _ _ _ h ↦ h) ?_
    · intro j hj; simp only [Finset.mem_filter, Finset.mem_Icc] at hj ⊢
      refine ⟨⟨?_, ?_⟩, hj.2⟩
      · by_contra hlt; have hlt' : j < m := not_le.mp hlt
        have hadj := hj.2; rw [biinfHorizVisibilityGraph_adj, biinfHorizVisible_iff] at hadj
        exact not_le_of_gt (hadj.2 m (by omega) (by omega)).1 (hmax_all i)
      · by_contra hgt; have hgt' : m + T < j := not_le.mp hgt
        have hadj := hj.2; rw [biinfHorizVisibilityGraph_adj, biinfHorizVisible_iff] at hadj
        have hxm := (hadj.2 (m + T) (by omega) (by omega)).1
        rw [hper m] at hxm; exact not_le_of_gt hxm (hmax_all i)
    · intro j hj; simp only [Finset.mem_filter, Finset.mem_Icc] at hj ⊢
      exact ⟨j, ⟨⟨by omega, by omega⟩, hj.2⟩, rfl⟩
  let L := (Finset.Ioo (m - T) m).filter fun j ↦ G.Adj m j
  let R := (Finset.Ioo m (m + T)).filter fun j ↦ G.Adj (m + T) j
  have hm_deg_eq : biinfDegWindow x T m = 1 + L.card + degWin m := by
    rw [biinfDegWindow_eq_card]
    have hsplit : (Finset.Icc (m - T) (m + T)).filter (fun j ↦ G.Adj m j) =
        insert (m - T) (L ∪ (Finset.Icc m (m + T)).filter fun j ↦ G.Adj m j) := by
      ext j; simp only [L, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
        Finset.mem_Icc, Finset.mem_Ioo]
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨h1, h2⟩, hadj⟩
        rcases lt_trichotomy j m with hjm | rfl | hmj
        · rcases eq_or_lt_of_le h1 with rfl | h1'
          · exact Or.inl rfl
          · exact Or.inr (Or.inl ⟨⟨h1', hjm⟩, hadj⟩)
        · exact (G.ne_of_adj hadj rfl).elim
        · exact Or.inr (Or.inr ⟨⟨le_of_lt hmj, h2⟩, hadj⟩)
      · rintro (rfl | ⟨⟨h1, h2⟩, hadj⟩ | ⟨⟨h1, h2⟩, hadj⟩)
        · refine ⟨⟨le_rfl, by omega⟩, ?_⟩
          have hlt_m : m - T < m := by omega
          rw [G.adj_comm, biinfHorizVisibilityGraph_adj, biinfHorizVisible_iff_of_lt x hlt_m]
          intro k hk1 hk2
          have hxk := hmax_strict (k + T) (by omega) (by omega)
          rw [hper k] at hxk
          exact ⟨per_sub x hper m ▸ hxk, hxk⟩
        · exact ⟨⟨le_of_lt h1, by omega⟩, hadj⟩
        · exact ⟨⟨by omega, h2⟩, hadj⟩
    have hnot1 : (m - T) ∉ L ∪ (Finset.Icc m (m + T)).filter fun j ↦ G.Adj m j := by
      simp only [L, Finset.mem_union, Finset.mem_filter, Finset.mem_Ioo, Finset.mem_Icc]; omega
    have hdisj : Disjoint L ((Finset.Icc m (m + T)).filter fun j ↦ G.Adj m j) := by
      rw [Finset.disjoint_left]; intro j hj1 hj2
      simp only [L, Finset.mem_filter, Finset.mem_Ioo, Finset.mem_Icc] at hj1 hj2; omega
    rw [hsplit, Finset.card_insert_of_notMem hnot1, Finset.card_union_of_disjoint hdisj]
    dsimp only [degWin]; omega
  have hLR : L.card = R.card := by
    refine Finset.card_bij (fun j _ ↦ j + T) ?_ (fun _ _ _ _ h ↦ by omega) ?_
    · intro j hj; simp only [L, R, Finset.mem_filter, Finset.mem_Ioo] at hj ⊢
      exact ⟨⟨by omega, by omega⟩, (biinfHorizVisibilityGraph_adj_add_period x hper m j).mpr hj.2⟩
    · intro j hj; simp only [L, R, Finset.mem_filter, Finset.mem_Ioo] at hj ⊢
      have heq : (j - T : ℤ) + T = j := by omega
      exact ⟨j - T, ⟨⟨by omega, by omega⟩,
        by rw [← biinfHorizVisibilityGraph_adj_add_period x hper m (j - T), heq]; exact hj.2⟩,
        by omega⟩
  have hmT_deg : degWin (m + T) = 1 + R.card := by
    have hsplit : (Finset.Icc m (m + T)).filter (fun j ↦ G.Adj (m + T) j) = insert m R := by
      ext j; simp only [R, Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioo]
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨h1, h2⟩, hadj⟩
        rcases eq_or_lt_of_le h1 with rfl | h1'
        · exact Or.inl rfl
        · rcases eq_or_lt_of_le h2 with rfl | h2'
          · exact (G.ne_of_adj hadj rfl).elim
          · exact Or.inr ⟨⟨h1', h2'⟩, hadj⟩
      · rintro (rfl | ⟨⟨h1, h2⟩, hadj⟩)
        · refine ⟨⟨le_rfl, by omega⟩, ?_⟩
          rw [biinfHorizVisibilityGraph_adj, biinfHorizVisible_iff]
          refine ⟨by omega, fun k hk1 hk2 ↦ ?_⟩
          have hxk := hmax_strict k (by omega) (by omega)
          exact ⟨hper m ▸ hxk, hxk⟩
        · exact ⟨⟨le_of_lt h1, le_of_lt h2⟩, hadj⟩
    have hnot : m ∉ R := by simp only [R, Finset.mem_filter, Finset.mem_Ioo]; omega
    dsimp only [degWin]; rw [hsplit, Finset.card_insert_of_notMem hnot]; omega
  have hsum_degWin : ∑ i ∈ Finset.Ico m (m + T), biinfDegWindow x T i =
      ∑ i ∈ Finset.Icc m (m + T), degWin i := by
    have hico : Finset.Ico m (m + T) = insert m (Finset.Ioo m (m + T)) := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Ioo]; omega
    have hicc : Finset.Icc m (m + T) = insert (m + T) (Finset.Ico m (m + T)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
    have hm_not : m ∉ Finset.Ioo m (m + T) := by simp [Finset.mem_Ioo]
    have hmT_not : m + T ∉ Finset.Ico m (m + T) := by simp [Finset.mem_Ico]
    rw [hicc, Finset.sum_insert hmT_not, hico, Finset.sum_insert hm_not, Finset.sum_insert hm_not,
      hm_deg_eq, hLR, hmT_deg, Finset.sum_congr rfl hmid_deg]
    ring
  let y : Fin (T + 1) → α := fun u ↦ x (m + u)
  let H := horizontalVisibilityGraph y
  have hadj_y : ∀ u v : Fin (T + 1), H.Adj u v ↔ G.Adj (m + u) (m + v) := by
    suffices h : ∀ {u v : Fin (T + 1)}, u < v → (H.Adj u v ↔ G.Adj (m + u) (m + v)) by
      intro u v
      rcases lt_trichotomy u v with huv | rfl | hvu
      · exact h huv
      · simp
      · simpa [H.adj_comm, G.adj_comm] using h hvu
    intro u v huv
    have huv' : (m + (u : ℤ)) < m + (v : ℤ) := by have := Fin.lt_def.mp huv; omega
    rw [horizontalVisibilityGraph_adj, horizVisible_iff_of_lt y huv,
      biinfHorizVisibilityGraph_adj, biinfHorizVisible_iff_of_lt x huv']
    refine ⟨fun hvis k hk1 hk2 ↦ ?_, fun hvis k hk1 hk2 ↦ ?_⟩
    · have hvlt := v.isLt; let k' : Fin (T + 1) := ⟨(k - m).toNat, by omega⟩
      have hk'_eq : m + (k' : ℤ) = k := by dsimp [k']; omega
      simpa only [y, hk'_eq] using
        hvis k' (Fin.lt_def.mpr (by dsimp [k']; omega)) (Fin.lt_def.mpr (by dsimp [k']; omega))
    · exact hvis (m + k) (by have := Fin.lt_def.mp hk1; omega)
        (by have := Fin.lt_def.mp hk2; omega)
  have hdeg_bij : ∑ i ∈ Finset.Icc m (m + T), degWin i = ∑ u : Fin (T + 1), H.degree u := by
    refine Finset.sum_bij (fun i hi ↦ ⟨(i - m).toNat, by rw [Finset.mem_Icc] at hi; omega⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun i₁ h₁ i₂ h₂ heq ↦ by
        rw [Finset.mem_Icc] at h₁ h₂; have := congrArg Fin.val heq; dsimp at this; omega)
      (fun u _ ↦ ⟨m + u, Finset.mem_Icc.mpr ⟨by omega, by have := u.isLt; omega⟩, by ext; simp⟩)
      ?_
    intro i hi; rw [Finset.mem_Icc] at hi; dsimp only [degWin]
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun j hj ↦ ⟨(j - m).toNat, by
        simp only [Finset.mem_filter, Finset.mem_Icc] at hj; omega⟩) ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_filter, Finset.mem_Icc] at hj
      rw [SimpleGraph.mem_neighborFinset, hadj_y]
      have hi' : m + ((i - m).toNat : ℤ) = i := by omega
      have hj' : m + ((j - m).toNat : ℤ) = j := by omega
      simpa only [hi', hj'] using hj.2
    · intro j₁ hj₁ j₂ hj₂ heq; simp only [Finset.mem_filter, Finset.mem_Icc] at hj₁ hj₂
      have := congrArg Fin.val heq; dsimp at this; omega
    · intro v hv; rw [SimpleGraph.mem_neighborFinset, hadj_y] at hv
      have hi' : m + ((i - m).toNat : ℤ) = i := by omega
      rw [hi'] at hv
      refine ⟨m + v, ?_, by ext; simp⟩
      simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, by have := v.isLt; omega⟩, hv⟩
  have hcard_H : H.edgeFinset.card = 2 * T - 1 :=
    card_edgeFinset_hvg_period_window hT y (by simpa [y] using (hper m).symm)
      (fun k hk1 hk2 ↦ by simpa [y] using hmax_strict (m + k) (by omega) (by omega))
      (fun k l hkl hlT ↦ by simpa [y] using hinj_win (m + k) (m + l) (by omega) (by omega))
  rw [hshift_sum, hsum_degWin, hdeg_bij, SimpleGraph.sum_degrees_eq_twice_card_edges H, hcard_H]
  omega

/-- Periodic horizontal visibility mean degree: for a
$T$-periodic bi-infinite series ($T \ge 1$) injective on one period, the mean degree equals
$4(1 - 1/(2T))$. -/
theorem periodicHorizDegree_mean {α : Type*} [LinearOrder α] (x : ℤ → α) {T : ℕ} (hT : 1 ≤ T)
    (hper : ∀ k : ℤ, x (k + T) = x k) (hinj : Function.Injective (fun i : Fin T ↦ x i)) :
    ((∑ r : Fin T, periodicHorizDegree x T r : ℕ) : ℝ) / (T : ℝ) =
      4 * (1 - 1 / (2 * (T : ℝ))) := by
  rw [sum_periodicHorizDegree x hT hper hinj]
  have h2le : 2 ≤ 4 * T := by omega
  have hTne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Nat.cast_sub h2le]
  push_cast
  field_simp
  ring

/-- For a constant bi-infinite series ($T = 1$), the periodic mean degree equals $2$. -/
theorem periodicHorizDegree_mean_one {α : Type*} [LinearOrder α] (x : ℤ → α)
    (hper : ∀ k : ℤ, x (k + 1) = x k) :
    ((∑ r : Fin 1, periodicHorizDegree x 1 r : ℕ) : ℝ) / (1 : ℝ) = 2 := by
  have hper' : ∀ k : ℤ, x (k + (1 : ℕ)) = x k := by simpa using hper
  have hinj : Function.Injective (fun i : Fin 1 ↦ x i) := fun a b _ ↦ Subsingleton.elim a b
  have h := periodicHorizDegree_mean x le_rfl hper' hinj
  norm_num at h ⊢
  exact h

/-- As the period $T \to \infty$, the periodic horizontal visibility mean degree $4(1 - 1/(2T))$
converges to $4$. -/
theorem tendsto_periodicHorizDegree_mean :
    Tendsto (fun T : ℕ ↦ (4 : ℝ) * (1 - 1 / (2 * (T : ℝ)))) atTop (𝓝 4) := by
  have hinv : Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hterm : Tendsto (fun T : ℕ ↦ (4 : ℝ) * (1 - 2⁻¹ * (T : ℝ)⁻¹)) atTop (𝓝 4) := by
    simpa using (tendsto_const_nhds (x := (4 : ℝ))).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub (hinv.const_mul 2⁻¹))
  refine hterm.congr' ?_
  filter_upwards with T
  ring

end Papers.arxiv_2202_05125

end
