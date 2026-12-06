module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shangyou Zhang, "The nodal basis of
   $C^m$-$P_{k}^{(3)}$ and $C^m$-$P_{k}^{(4)}$ finite elements on tetrahedral and 4D simplicial
   grids", arXiv:2202.05837, https://arxiv.org/abs/2202.05837. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/


public import Papers.arxiv_2202_05837.PolyDimFormulas
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General $n$-Dimensional Barycentric Nodal Index Partition and 3D/4D Block Counts

Formalizes the greedy barycentric nodal index partition (`maxNormalOrder`, `nodalIndexSet`),
order-independence (`eq_of_mem_unassigned_same_card`), disjointness and completeness
(`disjiUnion_nodalIndexSet_eq_univ`), $S_{n+1}$-equivariance (`card_nodalIndexSet_perm`), exact
per-subsimplex 3D and 4D block-count identifications, and the Appendix A `(3, 3, 2)` benchmark
(`4060`) for `main.tex`.

## Main declarations

* `Papers.arxiv_2202_05837.maxNormalOrder`, `nodalIndexSet`, `nodalPairFinset`: greedy
  barycentric nodal index assignment on an $n$-simplex for $C^m$-$P_k^{(n)}$ ($k \ge 2^n m + 1$).
* `Papers.arxiv_2202_05837.eq_of_mem_unassigned_same_card`, `disjoint_nodalIndexSet`,
  `existsUnique_mem_nodalIndexSet`, `disjiUnion_nodalIndexSet_eq_univ`: disjoint partition of
  `SimplexBaryIndex n k`.
* `Papers.arxiv_2202_05837.permBaryIndex`, `card_nodalIndexSet_perm`,
  `sum_level_card_nodalIndexSet_eq_dimPoly`: $S_{n+1}$-equivariance and level-grouped summation.
* `Papers.arxiv_2202_05837.card_nodalIndexSet_dim3_l0`--`card_nodalIndexSet_dim3_l3`,
  `card_nodalIndexSet_dim4_l0`--`card_nodalIndexSet_dim4_l4`, `benchmark_dim3_m3_k27`: exact 3D
  and 4D sub-simplex degree-of-freedom matches and the `(3, 3, 2)` verification.

## Source correspondence

* `main.tex`: Section 4 and Appendix A (lines 582--933);
  Sections 2--3 block counts (`(2.1)`--`(2.5)`, `(3.1)`--`(3.6)`).

## Formalization Notes

See `Papers/arxiv_2202_05837/PolyDimFormulas.lean` and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2202_05837

/-- Maximum normal derivative order `m * 2^(n - 1 - l)` assigned to an `l`-face (`0` at `l = n`). -/
@[nolint defsWithUnderscore]
def maxNormalOrder (n m l : ℕ) : ℕ := if l < n then m * 2 ^ (n - 1 - l) else 0

theorem maxNormalOrder_def (n m l : ℕ) :
    maxNormalOrder n m l = if l < n then m * 2 ^ (n - 1 - l) else 0 := by rfl

@[simp] theorem maxNormalOrder_self (n m : ℕ) : maxNormalOrder n m n = 0 := by
  simp [maxNormalOrder]

private lemma maxNormalOrder_lt_of_le {n m l k : ℕ} (hk : 2 ^ n * m + 1 ≤ k) (_hl : l ≤ n) :
    maxNormalOrder n m l < k := by
  unfold maxNormalOrder; split_ifs with h
  · have hp : 2 ^ (n - 1 - l) ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (by omega); nlinarith
  · omega

private lemma two_mul_maxNormalOrder_le_of_lt {n m r l : ℕ} (hrl : r < l) (hl : l ≤ n) :
    2 * maxNormalOrder n m l ≤ maxNormalOrder n m r := by
  have hr : r < n := lt_of_lt_of_le hrl hl
  unfold maxNormalOrder; simp only [hr, ite_true]; split_ifs with h
  · have hpow : 2 * 2 ^ (n - 1 - l) ≤ 2 ^ (n - 1 - r) := by
      rw [mul_comm, ← pow_succ]; exact Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  · omega

private lemma maxNormalOrder_add_maxNormalOrder_lt {n m l₁ l₂ k : ℕ}
    (hk : 2 ^ n * m + 1 ≤ k) (h₁ : l₁ < n) (_h₂ : l₂ ≤ n) :
    maxNormalOrder n m l₁ + maxNormalOrder n m l₂ < k := by
  have hn : 1 ≤ n := by omega
  have ha : maxNormalOrder n m l₁ ≤ m * 2 ^ (n - 1) := by
    simp only [maxNormalOrder, h₁, ↓reduceIte]
    exact Nat.mul_le_mul_left m (Nat.pow_le_pow_right (by omega) (by omega))
  have hb : maxNormalOrder n m l₂ ≤ m * 2 ^ (n - 1) := by
    unfold maxNormalOrder; split_ifs with h
    · exact Nat.mul_le_mul_left m (Nat.pow_le_pow_right (by omega) (by omega))
    · exact Nat.zero_le _
  have h2pow : 2 * 2 ^ (n - 1) = 2 ^ n := by
    rw [mul_comm, ← pow_succ, show n - 1 + 1 = n by omega]
  nlinarith

/-- Barycentric multi-indices assigned to sub-simplex `F` at normal derivative order `kd`. -/
@[nolint defsWithUnderscore]
def nodalIndexSet (n m k : ℕ) (F : Finset (Fin (n + 1))) (kd : ℕ) :
    Finset (SimplexBaryIndex n k) :=
  Finset.univ.filter fun c ↦
    F.Nonempty ∧ kd ≤ maxNormalOrder n m (F.card - 1) ∧ ∑ v ∈ F, c.1 v = k - kd ∧
      ∀ G : Finset (Fin (n + 1)), G.Nonempty → G.card < F.card →
        ∑ v ∈ G, c.1 v < k - maxNormalOrder n m (G.card - 1)

theorem mem_nodalIndexSet_iff {n m k : ℕ} {F : Finset (Fin (n + 1))} {kd : ℕ}
    {c : SimplexBaryIndex n k} :
    c ∈ nodalIndexSet n m k F kd ↔
      F.Nonempty ∧ kd ≤ maxNormalOrder n m (F.card - 1) ∧ ∑ v ∈ F, c.1 v = k - kd ∧
        ∀ r < F.card - 1, ∀ G : Finset (Fin (n + 1)), G.card = r + 1 →
          ∑ v ∈ G, c.1 v < k - maxNormalOrder n m r := by
  simp only [nodalIndexSet, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hF, hkd, hsum, hG⟩; refine ⟨hF, hkd, hsum, fun r hr G hGc ↦ ?_⟩
    simpa [hGc] using hG G (Finset.card_pos.mp (by omega)) (by have := hF.card_pos; omega)
  · rintro ⟨hF, hkd, hsum, hr⟩; refine ⟨hF, hkd, hsum, fun G hGn hlt ↦ ?_⟩
    exact hr (G.card - 1) (by have := hGn.card_pos; omega) G (by have := hGn.card_pos; omega)

/-- Finset of all valid `(F, kd)` sub-simplex and normal-order pairs for an `n`-simplex. -/
@[nolint defsWithUnderscore]
def nodalPairFinset (n m : ℕ) : Finset (Finset (Fin (n + 1)) × ℕ) :=
  (Finset.univ.filter Finset.Nonempty).biUnion fun F ↦
    (Finset.range (maxNormalOrder n m (F.card - 1) + 1)).map
      ⟨fun kd ↦ (F, kd), fun _ _ h ↦ (Prod.mk.inj h).2⟩

theorem mem_nodalPairFinset_iff {n m : ℕ} {p : Finset (Fin (n + 1)) × ℕ} :
    p ∈ nodalPairFinset n m ↔ p.1.Nonempty ∧ p.2 ≤ maxNormalOrder n m (p.1.card - 1) := by
  simp only [nodalPairFinset, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_map, Finset.mem_range]
  constructor
  · rintro ⟨F, hF, kd, hkd, heq⟩
    have h1 : F = p.1 := congrArg Prod.fst (heq : (F, kd) = p)
    have h2 : kd = p.2 := congrArg Prod.snd (heq : (F, kd) = p)
    rw [h1] at hF hkd; rw [h2] at hkd; exact ⟨hF, by omega⟩
  · rintro ⟨hF, hkd⟩; exact ⟨p.1, hF, p.2, by omega, rfl⟩

/-- Order-independence lemma for `2 ^ n * m + 1 ≤ k`. -/
theorem eq_of_mem_unassigned_same_card {n m k l : ℕ} (hk : 2 ^ n * m + 1 ≤ k)
    {F₁ F₂ : Finset (Fin (n + 1))} (hF₁ : F₁.card = l + 1) (hF₂ : F₂.card = l + 1)
    {c : SimplexBaryIndex n k}
    (hc₁ : k - maxNormalOrder n m l ≤ ∑ v ∈ F₁, c.1 v)
    (hc₂ : k - maxNormalOrder n m l ≤ ∑ v ∈ F₂, c.1 v)
    (hun : ∀ r < l, ∀ G : Finset (Fin (n + 1)), G.card = r + 1 →
      ∑ v ∈ G, c.1 v < k - maxNormalOrder n m r) : F₁ = F₂ := by
  by_contra hneq
  have hl_le : l ≤ n := by have := F₁.card_le_univ; rw [Fintype.card_fin] at this; omega
  have hl_lt : l < n := by
    rcases lt_or_eq_of_le hl_le with h | rfl
    · exact h
    · exact False.elim <| hneq ((Finset.eq_univ_of_card F₁ (by simp [hF₁])).trans
        (Finset.eq_univ_of_card F₂ (by simp [hF₂])).symm)
  have hsum_union : ∑ v ∈ F₁ ∪ F₂, c.1 v ≤ k := by
    calc ∑ v ∈ F₁ ∪ F₂, c.1 v ≤ ∑ v : Fin (n + 1), c.1 v :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ = k := c.2
  have hcut := maxNormalOrder_lt_of_le hk hl_le
  by_cases hinter : (F₁ ∩ F₂).Nonempty
  · have hlt_card : (F₁ ∩ F₂).card < l + 1 := by
      by_contra hge
      exact hneq ((Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)).symm.trans
        (Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)))
    have hr : (F₁ ∩ F₂).card - 1 < l := by have := hinter.card_pos; omega
    have hI := hun ((F₁ ∩ F₂).card - 1) hr (F₁ ∩ F₂) (by have := hinter.card_pos; omega)
    have h2m := two_mul_maxNormalOrder_le_of_lt (m := m) hr hl_le
    have hcr := maxNormalOrder_lt_of_le hk (le_trans (le_of_lt hr) hl_le)
    have hui := Finset.sum_union_inter (s₁ := F₁) (s₂ := F₂) (f := c.1); omega
  · rw [Finset.not_nonempty_iff_eq_empty, ← Finset.disjoint_iff_inter_eq_empty] at hinter
    have hdisj : ∑ v ∈ F₁, c.1 v + ∑ v ∈ F₂, c.1 v = ∑ v ∈ F₁ ∪ F₂, c.1 v :=
      (Finset.sum_union hinter).symm
    have h2m := maxNormalOrder_add_maxNormalOrder_lt hk hl_lt hl_le; omega

theorem mem_nodalIndexSet_iff_subset {n m k : ℕ} (hk : 2 ^ n * m + 1 ≤ k)
    {F : Finset (Fin (n + 1))} (hF : F.Nonempty) {kd : ℕ}
    (hkd : kd ≤ maxNormalOrder n m (F.card - 1)) {c : SimplexBaryIndex n k} :
    c ∈ nodalIndexSet n m k F kd ↔
      ∑ v ∈ F, c.1 v = k - kd ∧
        ∀ G ⊂ F, G.Nonempty → ∑ v ∈ G, c.1 v < k - maxNormalOrder n m (G.card - 1) := by
  simp only [nodalIndexSet, Finset.mem_filter, Finset.mem_univ, true_and, hF, hkd, true_and]
  constructor
  · rintro ⟨hsum, hG⟩; exact ⟨hsum, fun G hGF hGn ↦ hG G hGn (Finset.card_lt_card hGF)⟩
  · rintro ⟨hsum, hsub⟩; refine ⟨hsum, fun G hGn hlt ↦ ?_⟩
    suffices ∀ mcard : ℕ, ∀ G : Finset (Fin (n + 1)), G.card = mcard →
        G.Nonempty → G.card < F.card → ∑ v ∈ G, c.1 v < k - maxNormalOrder n m (G.card - 1) from
      this G.card G rfl hGn hlt
    intro mcard
    induction mcard using Nat.strong_induction_on with
    | ind mcard ih =>
      intro G hGc hGn hlt
      by_cases hGF : G ⊆ F
      · exact hsub G (Finset.ssubset_iff_subset_ne.mpr
          ⟨hGF, fun heq ↦ by rw [heq] at hlt; exact lt_irrefl _ hlt⟩) hGn
      · have hFc : F.card ≤ n + 1 := by have := F.card_le_univ; rwa [Fintype.card_fin] at this
        have hGc' : G.card ≤ n + 1 := by have := G.card_le_univ; rwa [Fintype.card_fin] at this
        have hGpos := hGn.card_pos
        have hFle : F.card - 1 ≤ n := by omega
        have hGle : G.card - 1 < n := by omega
        have hGF_sum : ∑ v ∈ G \ F, c.1 v ≤ kd := by
          have hle : ∑ v ∈ F, c.1 v + ∑ v ∈ G \ F, c.1 v ≤ k := by
            rw [← Finset.sum_union (disjoint_sdiff_self_right : Disjoint F (G \ F))]
            calc ∑ v ∈ F ∪ (G \ F), c.1 v ≤ ∑ v : Fin (n + 1), c.1 v :=
                  Finset.sum_le_sum_of_subset (Finset.subset_univ _)
              _ = k := c.2
          have hcut := maxNormalOrder_lt_of_le hk hFle; omega
        have hsplit : ∑ v ∈ G, c.1 v = ∑ v ∈ F ∩ G, c.1 v + ∑ v ∈ G \ F, c.1 v := by
          have hu : F ∩ G ∪ G \ F = G := by
            ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
          conv_lhs => rw [← hu]
          exact Finset.sum_union (Finset.disjoint_left.mpr fun x _ _ ↦ by simp_all)
        by_cases hi : (F ∩ G).Nonempty
        · have hicard : (F ∩ G).card < G.card := Finset.card_lt_card
            (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right, fun heq ↦
              hGF (by rw [← heq]; exact Finset.inter_subset_left)⟩)
          have hI := ih (F ∩ G).card (by omega) (F ∩ G) rfl hi (by omega)
          have hrl : (F ∩ G).card - 1 < G.card - 1 := by have := hi.card_pos; omega
          have hgl : G.card - 1 < F.card - 1 := by omega
          have h2a := two_mul_maxNormalOrder_le_of_lt (m := m) hrl (le_of_lt hGle)
          have h2b := two_mul_maxNormalOrder_le_of_lt (m := m) hgl hFle
          have hma := maxNormalOrder_lt_of_le hk (le_of_lt hGle); omega
        · rw [Finset.not_nonempty_iff_eq_empty] at hi
          rw [hi, Finset.sum_empty, zero_add] at hsplit
          have hmadd := maxNormalOrder_add_maxNormalOrder_lt hk hGle hFle; omega

theorem disjoint_nodalIndexSet {n m k : ℕ} (hk : 2 ^ n * m + 1 ≤ k)
    {p₁ p₂ : Finset (Fin (n + 1)) × ℕ} (hne : p₁ ≠ p₂) :
    Disjoint (nodalIndexSet n m k p₁.1 p₁.2) (nodalIndexSet n m k p₂.1 p₂.2) := by
  rw [Finset.disjoint_left]; intro c hc₁ hc₂
  rw [mem_nodalIndexSet_iff] at hc₁ hc₂
  rcases hc₁ with ⟨hF₁, hkd₁, hs₁, hun₁⟩; rcases hc₂ with ⟨hF₂, hkd₂, hs₂, hun₂⟩
  have hc₁' : p₁.1.card ≤ n + 1 := by have := p₁.1.card_le_univ; rwa [Fintype.card_fin] at this
  have hc₂' : p₂.1.card ≤ n + 1 := by have := p₂.1.card_le_univ; rwa [Fintype.card_fin] at this
  have h1 : p₁.1.card - 1 ≤ n := by omega
  have h2 : p₂.1.card - 1 ≤ n := by omega
  have hc1 := maxNormalOrder_lt_of_le hk h1; have hc2 := maxNormalOrder_lt_of_le hk h2
  rcases lt_trichotomy p₁.1.card p₂.1.card with hlt | heq | hgt
  · have := hun₂ (p₁.1.card - 1) (by have := hF₁.card_pos; omega) p₁.1
      (by have := hF₁.card_pos; omega); omega
  · by_cases hF : p₁.1 = p₂.1
    · have hkd_ne : p₁.2 ≠ p₂.2 := fun h ↦ hne (Prod.ext hF h); rw [hF] at hs₁ hkd₁; omega
    · have hcard_eq : p₂.1.card - 1 = p₁.1.card - 1 := by omega
      rw [hcard_eq] at hkd₂
      exact hF (eq_of_mem_unassigned_same_card hk (by have := hF₁.card_pos; omega)
        (by have := hF₂.card_pos; omega) (by omega) (by omega) hun₁)
  · have := hun₁ (p₂.1.card - 1) (by have := hF₂.card_pos; omega) p₂.1
      (by have := hF₂.card_pos; omega); omega

theorem existsUnique_mem_nodalIndexSet {n m k : ℕ} (hk : 2 ^ n * m + 1 ≤ k)
    (c : SimplexBaryIndex n k) :
    ∃! p ∈ nodalPairFinset n m, c ∈ nodalIndexSet n m k p.1 p.2 := by
  let S : Finset (Finset (Fin (n + 1))) :=
    Finset.univ.filter fun F ↦ F.Nonempty ∧ k - maxNormalOrder n m (F.card - 1) ≤ ∑ v ∈ F, c.1 v
  have hS_ne : S.Nonempty :=
    ⟨Finset.univ, by simp [S, Finset.univ_nonempty, maxNormalOrder_self, c.2]⟩
  obtain ⟨F, hFS, hFmin⟩ := S.exists_min_image Finset.card hS_ne
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hFS
  rcases hFS with ⟨hF, hsum_ge⟩
  have hFsum_le : ∑ v ∈ F, c.1 v ≤ k := by
    calc ∑ v ∈ F, c.1 v ≤ ∑ v : Fin (n + 1), c.1 v :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ = k := c.2
  let kd : ℕ := k - ∑ v ∈ F, c.1 v
  have hFc' : F.card ≤ n + 1 := by have := F.card_le_univ; rwa [Fintype.card_fin] at this
  have hcut := maxNormalOrder_lt_of_le hk (by omega : F.card - 1 ≤ n)
  have hkd_le : kd ≤ maxNormalOrder n m (F.card - 1) := by dsimp [kd]; omega
  have hmem : c ∈ nodalIndexSet n m k F kd := by
    rw [mem_nodalIndexSet_iff]
    refine ⟨hF, hkd_le, by dsimp [kd]; omega, fun r hr G hGc ↦ ?_⟩
    by_contra hnot
    have hGS : G ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨Finset.card_pos.mp (by omega), by simp only [hGc, Nat.add_sub_cancel]; omega⟩
    have := hFmin G hGS; omega
  refine ⟨(F, kd), ⟨mem_nodalPairFinset_iff.mpr ⟨hF, hkd_le⟩, hmem⟩, ?_⟩
  rintro q ⟨_, hq⟩; by_contra hne
  exact (Finset.disjoint_left.mp (disjoint_nodalIndexSet hk hne)) hq hmem

theorem disjiUnion_nodalIndexSet_eq_univ {n m k : ℕ} (hk : 2 ^ n * m + 1 ≤ k) :
    (nodalPairFinset n m).disjiUnion (fun p ↦ nodalIndexSet n m k p.1 p.2)
      (fun _ _ _ _ h ↦ disjoint_nodalIndexSet hk h) = Finset.univ := by
  ext c; simp only [Finset.mem_univ, iff_true]
  obtain ⟨p, ⟨hp, hpc⟩, _⟩ := existsUnique_mem_nodalIndexSet hk c
  exact Finset.mem_disjiUnion.mpr ⟨p, hp, hpc⟩

theorem sum_card_nodalIndexSet_eq_dimPoly {n m k : ℕ} (hk : 2 ^ n * m + 1 ≤ k) :
    ∑ p ∈ nodalPairFinset n m, (nodalIndexSet n m k p.1 p.2).card = dimPoly n k := by
  have h := congrArg Finset.card (disjiUnion_nodalIndexSet_eq_univ (n := n) (m := m) hk)
  have hcard := Finset.card_disjiUnion (nodalPairFinset n m)
    (fun p ↦ nodalIndexSet n m k p.1 p.2) (fun _ _ _ _ h ↦ disjoint_nodalIndexSet hk h)
  rw [hcard, Finset.card_univ, card_simplexBaryIndex] at h; exact h

/-! ### $S_{n+1}$-Symmetry and Sub-Simplex Dimension Grouping -/

/-- Action of a vertex permutation `σ` on barycentric multi-indices `SimplexBaryIndex n k`. -/
@[nolint defsWithUnderscore]
def permBaryIndex {n k : ℕ} (σ : Equiv.Perm (Fin (n + 1))) :
    SimplexBaryIndex n k ≃ SimplexBaryIndex n k where
  toFun c := ⟨c.1 ∘ σ.symm, by have hs := c.2; rw [← Equiv.sum_comp σ.symm c.1] at hs; exact hs⟩
  invFun c := ⟨c.1 ∘ σ, by have hs := c.2; rw [← Equiv.sum_comp σ c.1] at hs; exact hs⟩
  left_inv c := Subtype.ext <| funext fun v ↦ by simp
  right_inv c := Subtype.ext <| funext fun v ↦ by simp

theorem mem_nodalIndexSet_perm_iff {n m k : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    (F : Finset (Fin (n + 1))) (kd : ℕ) (c : SimplexBaryIndex n k) :
    c ∈ nodalIndexSet n m k F kd ↔
      permBaryIndex σ c ∈ nodalIndexSet n m k (F.map σ.toEmbedding) kd := by
  simp only [mem_nodalIndexSet_iff, Finset.map_nonempty, Finset.card_map, Finset.sum_map]
  constructor
  · rintro ⟨hF, hkd, hsum, hun⟩
    refine ⟨hF, hkd, by simpa [permBaryIndex] using hsum, fun r hr G hGc ↦ ?_⟩
    have hsumG : ∑ v ∈ G, (permBaryIndex σ c).1 v = ∑ w ∈ G.map σ.symm.toEmbedding, c.1 w := by
      rw [Finset.sum_map]; simp [permBaryIndex]
    rw [hsumG]; exact hun r hr (G.map σ.symm.toEmbedding) (by simpa using hGc)
  · rintro ⟨hF, hkd, hsum, hun⟩
    refine ⟨hF, hkd, by simpa [permBaryIndex] using hsum, fun r hr G hGc ↦ ?_⟩
    have hsumG : ∑ w ∈ G, c.1 w = ∑ v ∈ G.map σ.toEmbedding, (permBaryIndex σ c).1 v := by
      rw [Finset.sum_map]; simp [permBaryIndex]
    rw [hsumG]; exact hun r hr (G.map σ.toEmbedding) (by simpa using hGc)

theorem card_nodalIndexSet_perm {n m k : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    (F : Finset (Fin (n + 1))) (kd : ℕ) :
    (nodalIndexSet n m k (F.map σ.toEmbedding) kd).card = (nodalIndexSet n m k F kd).card := by
  symm
  refine Finset.card_bij (fun c _ ↦ permBaryIndex σ c)
    (fun c hc ↦ (mem_nodalIndexSet_perm_iff σ F kd c).mp hc)
    (fun _ _ _ _ h ↦ (permBaryIndex σ).injective h)
    (fun c' hc' ↦ ⟨(permBaryIndex σ).symm c',
      (mem_nodalIndexSet_perm_iff σ F kd _).mpr (by simpa using hc'), by simp⟩)

theorem exists_perm_map_eq_of_card_eq {α : Type*} [Finite α]
    {F₁ F₂ : Finset α} (hcard : F₁.card = F₂.card) :
    ∃ σ : Equiv.Perm α, F₁.map σ.toEmbedding = F₂ := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  obtain ⟨e₁⟩ := Fintype.truncEquivOfCardEq (by simp [hcard] : Fintype.card F₁ = Fintype.card F₂)
  obtain ⟨e₂⟩ := Fintype.truncEquivOfCardEq
    (by simp [hcard] : Fintype.card (F₁ᶜ : Finset α) = Fintype.card (F₂ᶜ : Finset α))
  let toFun : α → α := fun a ↦
    if h : a ∈ F₁ then (e₁ ⟨a, h⟩).1 else (e₂ ⟨a, Finset.mem_compl.mpr h⟩).1
  let invFun : α → α := fun b ↦
    if h : b ∈ F₂ then (e₁.symm ⟨b, h⟩).1 else (e₂.symm ⟨b, Finset.mem_compl.mpr h⟩).1
  have hleft : Function.LeftInverse invFun toFun := fun a ↦ by
    dsimp only [toFun, invFun]; split_ifs with ha hb hb
    · simp
    · exact absurd (e₁ ⟨a, ha⟩).2 hb
    · exact absurd (Finset.mem_compl.mp (e₂ ⟨a, Finset.mem_compl.mpr ha⟩).2) (not_not.mpr hb)
    · simp
  have hright : Function.RightInverse invFun toFun := fun b ↦ by
    dsimp only [toFun, invFun]; split_ifs with hb ha ha
    · simp
    · exact absurd (e₁.symm ⟨b, hb⟩).2 ha
    · exact absurd (Finset.mem_compl.mp (e₂.symm ⟨b, Finset.mem_compl.mpr hb⟩).2) (not_not.mpr ha)
    · simp
  refine ⟨⟨toFun, invFun, hleft, hright⟩, ?_⟩
  ext b; simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.coe_fn_mk]
  constructor
  · rintro ⟨a, ha, rfl⟩; dsimp only [toFun]; split_ifs; exact (e₁ ⟨a, ha⟩).2
  · intro hb; refine ⟨invFun b, ?_, hright b⟩
    dsimp only [invFun]; split_ifs; exact (e₁.symm ⟨b, hb⟩).2

theorem card_nodalIndexSet_eq_of_card_eq {n m k : ℕ} {F₁ F₂ : Finset (Fin (n + 1))}
    (hcard : F₁.card = F₂.card) (kd : ℕ) :
    (nodalIndexSet n m k F₁ kd).card = (nodalIndexSet n m k F₂ kd).card := by
  obtain ⟨σ, rfl⟩ := exists_perm_map_eq_of_card_eq hcard
  exact (card_nodalIndexSet_perm σ F₁ kd).symm

/-- Canonical `l`-dimensional sub-simplex `{0, ..., l}` of `Fin (n + 1)`. -/
@[nolint defsWithUnderscore]
def canonFace (n l : ℕ) : Finset (Fin (n + 1)) := Finset.univ.filter fun v : Fin (n + 1) ↦ v.1 ≤ l

theorem card_canonFace {n l : ℕ} (hl : l ≤ n) : (canonFace n l).card = l + 1 := by
  have heq : canonFace n l = Finset.univ.map (Fin.castLEEmb (by omega : l + 1 ≤ n + 1)) := by
    ext v; simp only [canonFace, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Fin.castLEEmb_apply]
    exact ⟨fun hv ↦ ⟨⟨v.1, by omega⟩, rfl⟩, by rintro ⟨x, rfl⟩; exact Nat.lt_succ_iff.mp x.2⟩
  rw [heq, Finset.card_map, Finset.card_fin]

theorem sum_level_card_nodalIndexSet_eq_dimPoly {n m k : ℕ} (hk : 2 ^ n * m + 1 ≤ k) :
    ∑ l ∈ Finset.range (n + 1), (n + 1).choose (l + 1) *
        ∑ kd ∈ Finset.range (maxNormalOrder n m l + 1),
          (nodalIndexSet n m k (canonFace n l) kd).card = dimPoly n k := by
  rw [← sum_card_nodalIndexSet_eq_dimPoly (m := m) hk]
  have h1 : ∑ p ∈ nodalPairFinset n m, (nodalIndexSet n m k p.1 p.2).card =
      ∑ F ∈ Finset.univ.filter Finset.Nonempty,
        ∑ kd ∈ Finset.range (maxNormalOrder n m (F.card - 1) + 1),
          (nodalIndexSet n m k F kd).card := by
    unfold nodalPairFinset
    have hb := Finset.sum_biUnion (s := Finset.univ.filter Finset.Nonempty)
      (t := fun F ↦ (Finset.range (maxNormalOrder n m (F.card - 1) + 1)).map
        ⟨fun kd ↦ (F, kd), fun _ _ h ↦ (Prod.mk.inj h).2⟩)
      (f := fun p ↦ (nodalIndexSet n m k p.1 p.2).card) (by
        intro F₁ _ F₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; rintro p h₁ h₂
        simp only [Finset.mem_map, Finset.mem_range] at h₁ h₂
        obtain ⟨k₁, _, h1⟩ := h₁; obtain ⟨k₂, _, h2⟩ := h₂
        have heq : (F₁, k₁) = (F₂, k₂) := h1.trans h2.symm
        exact hne (congrArg Prod.fst heq))
    rw [hb]; refine Finset.sum_congr rfl fun F _ ↦ ?_; rw [Finset.sum_map]; rfl
  have hfaces : ∑ F ∈ Finset.univ.filter Finset.Nonempty,
        ∑ kd ∈ Finset.range (maxNormalOrder n m (F.card - 1) + 1),
          (nodalIndexSet n m k F kd).card =
      ∑ F ∈ (Finset.range (n + 1)).biUnion
          (fun l ↦ (Finset.univ : Finset (Fin (n + 1))).powersetCard (l + 1)),
        ∑ kd ∈ Finset.range (maxNormalOrder n m (F.card - 1) + 1),
          (nodalIndexSet n m k F kd).card := by
    congr 1; ext F; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ]
    exact ⟨fun hF ↦ ⟨F.card - 1, by have := F.card_le_univ; rw [Fintype.card_fin] at this; omega,
      by have := hF.card_pos; omega⟩, fun ⟨l, _, hc⟩ ↦ Finset.card_pos.mp (by omega)⟩
  have hb2 := Finset.sum_biUnion (s := Finset.range (n + 1))
    (t := fun l ↦ (Finset.univ : Finset (Fin (n + 1))).powersetCard (l + 1))
    (f := fun F ↦ ∑ kd ∈ Finset.range (maxNormalOrder n m (F.card - 1) + 1),
      (nodalIndexSet n m k F kd).card) (by
      intro l₁ _ l₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro F h₁ h₂
      simp only [Finset.mem_powersetCard] at h₁ h₂; omega)
  rw [h1, hfaces, hb2]; refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hl_le : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  have hconst : ∀ F ∈ (Finset.univ : Finset (Fin (n + 1))).powersetCard (l + 1),
      ∑ kd ∈ Finset.range (maxNormalOrder n m (F.card - 1) + 1),
        (nodalIndexSet n m k F kd).card =
      ∑ kd ∈ Finset.range (maxNormalOrder n m l + 1),
        (nodalIndexSet n m k (canonFace n l) kd).card := fun F hF ↦ by
    have hFc : F.card = l + 1 := (Finset.mem_powersetCard.mp hF).2
    rw [hFc, Nat.add_sub_cancel]
    exact Finset.sum_congr rfl fun kd _ ↦
      card_nodalIndexSet_eq_of_card_eq (hFc.trans (card_canonFace hl_le).symm) kd
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-! ### Per-Subsimplex 3D and 4D Block-Count Identifications and Benchmark -/

private def sumEqFinset {α : Type*} [Fintype α] [DecidableEq α] (s : ℕ) : Finset (α → ℕ) :=
  {f ∈ Fintype.piFinset (fun _ : α ↦ Finset.range (s + 1)) | ∑ a : α, f a = s}

private lemma mem_sumEqFinset {α : Type*} [Fintype α] [DecidableEq α] {s : ℕ} {f : α → ℕ} :
    f ∈ sumEqFinset s ↔ ∑ a : α, f a = s := by
  simp only [sumEqFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro h a
  have hle := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a) (f := f)
  omega

private lemma card_sumEqFinset_eq_dimPoly {α : Type*} [Fintype α] [DecidableEq α]
    {d : ℕ} (hc : Fintype.card α = d + 1) (s : ℕ) :
    (sumEqFinset (α := α) s).card = dimPoly d s := by
  have heq : Fintype.card α = Fintype.card (Fin (d + 1)) := by rw [hc, Fintype.card_fin]
  obtain ⟨e⟩ := Fintype.truncEquivOfCardEq heq
  rw [← card_simplexBaryIndex d s]
  refine Finset.card_bij (fun f hf ↦ ⟨fun i ↦ f (e.symm i), by
    rw [Equiv.sum_comp e.symm f]; exact mem_sumEqFinset.mp hf⟩) (fun _ _ ↦ Finset.mem_univ _)
    (fun f₁ _ f₂ _ h ↦ funext fun a ↦ by
      have hv := congrFun (congrArg Subtype.val h) (e a); simpa using hv)
    (fun c _ ↦ ⟨fun a ↦ c.1 (e a), mem_sumEqFinset.mpr (by rw [Equiv.sum_comp e c.1]; exact c.2),
      Subtype.ext (funext fun i ↦ by simp)⟩)

private noncomputable def faceCoreFinset (n m k l kd : ℕ) : Finset (Fin (l + 1) → ℕ) := by
  classical
  exact (sumEqFinset (α := Fin (l + 1)) (k - kd)).filter fun a ↦
    ∀ G : Finset (Fin (l + 1)), G.Nonempty → G.card < l + 1 →
      ∑ i ∈ G, a i < k - maxNormalOrder n m (G.card - 1)

private lemma card_nodalIndexSet_canonFace_eq {n m k l kd : ℕ} (hl : l ≤ n)
    (hk : 2 ^ n * m + 1 ≤ k) (hkd : kd ≤ maxNormalOrder n m l) :
    (nodalIndexSet n m k (canonFace n l) kd).card =
      (faceCoreFinset n m k l kd).card * (if l < n then dimPoly (n - l - 1) kd else 1) := by
  have hkd_lt : kd < k := lt_of_le_of_lt hkd (maxNormalOrder_lt_of_le hk hl)
  let e : Fin (l + 1) ⊕ Fin (n - l) ≃ Fin (n + 1) :=
    finSumFinEquiv.trans (finCongr (by omega : l + 1 + (n - l) = n + 1))
  have hcan : canonFace n l = Finset.univ.map (Function.Embedding.inl.trans e.toEmbedding) := by
    ext v; simp only [canonFace, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.trans_apply, Function.Embedding.inl_apply, Equiv.coe_toEmbedding]
    exact ⟨fun hv ↦ ⟨⟨v.1, by omega⟩, by ext; simp [e, finSumFinEquiv]⟩,
      by rintro ⟨i, rfl⟩; simp [e, finSumFinEquiv]; omega⟩
  let prodSet := faceCoreFinset n m k l kd ×ˢ sumEqFinset (α := Fin (n - l)) kd
  have hbij : (nodalIndexSet n m k (canonFace n l) kd).card = prodSet.card := by
    refine Finset.card_bij (fun c _ ↦ (fun i ↦ c.1 (e (Sum.inl i)), fun j ↦ c.1 (e (Sum.inr j))))
      (fun c hc ↦ ?_) (fun _ _ _ _ h ↦ ?_) (fun ⟨a, b⟩ hab ↦ ?_)
    · rw [mem_nodalIndexSet_iff_subset hk (by
        rw [Finset.nonempty_iff_ne_empty]; intro heq
        have := card_canonFace hl; rw [heq, Finset.card_empty] at this; omega)
        (by rw [card_canonFace hl, Nat.add_sub_cancel]; exact hkd)] at hc
      rcases hc with ⟨hsumF, hsub⟩
      have hsum_a : ∑ i : Fin (l + 1), c.1 (e (Sum.inl i)) = k - kd := by
        rw [← hsumF, hcan, Finset.sum_map]; rfl
      have hsum_tot := c.2; rw [← Equiv.sum_comp e c.1, Fintype.sum_sum_type] at hsum_tot
      have hsum_b : ∑ j : Fin (n - l), c.1 (e (Sum.inr j)) = kd := by omega
      refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨mem_sumEqFinset.mpr hsum_a,
        fun G hGn hGlt ↦ ?_⟩, mem_sumEqFinset.mpr hsum_b⟩
      let G' := G.map (Function.Embedding.inl.trans e.toEmbedding)
      have hG'_ss : G' ⊂ canonFace n l := Finset.ssubset_iff_subset_ne.mpr
        ⟨by rw [hcan]; exact Finset.map_subset_map.mpr (Finset.subset_univ G), fun heq ↦ by
          have hlt_c : G'.card < (canonFace n l).card := by rw [card_canonFace hl]; simp [G', hGlt]
          rw [heq] at hlt_c; exact lt_irrefl _ hlt_c⟩
      simpa [G'] using hsub G' hG'_ss (by simpa [G'])
    · ext v; obtain ⟨x, rfl⟩ := e.surjective v
      rcases x with i | j
      · exact congrFun (Prod.mk.inj h).1 i
      · exact congrFun (Prod.mk.inj h).2 j
    · simp only [prodSet, Finset.mem_product, faceCoreFinset, Finset.mem_filter,
        mem_sumEqFinset] at hab
      rcases hab with ⟨⟨ha_sum, ha_core⟩, hb_sum⟩
      let f : Fin (n + 1) → ℕ := Sum.elim a b ∘ e.symm
      have hf_sum : ∑ v : Fin (n + 1), f v = k := by
        rw [← Equiv.sum_comp e f, Fintype.sum_sum_type]
        simp only [f, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
        omega
      refine ⟨⟨f, hf_sum⟩, ?_, by ext s <;> simp [f]⟩
      rw [mem_nodalIndexSet_iff_subset hk (by
        rw [Finset.nonempty_iff_ne_empty]; intro heq
        have := card_canonFace hl; rw [heq, Finset.card_empty] at this; omega)
        (by rw [card_canonFace hl, Nat.add_sub_cancel]; exact hkd)]
      refine ⟨by rw [hcan, Finset.sum_map]; simpa [f] using ha_sum, fun G hGF hGn ↦ ?_⟩
      let G₀ : Finset (Fin (l + 1)) := Finset.univ.filter fun i ↦ e (Sum.inl i) ∈ G
      have hG_eq : G = G₀.map (Function.Embedding.inl.trans e.toEmbedding) := by
        ext v; simp only [G₀, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.Embedding.trans_apply, Function.Embedding.inl_apply, Equiv.coe_toEmbedding]
        exact ⟨fun hv ↦ by
          have := hcan ▸ hGF.subset hv
          simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.trans_apply,
            Function.Embedding.inl_apply, Equiv.coe_toEmbedding] at this
          obtain ⟨i, rfl⟩ := this; exact ⟨i, hv, rfl⟩, by rintro ⟨i, hi, rfl⟩; exact hi⟩
      have hG₀_ne : G₀.Nonempty := by
        obtain ⟨v, hv⟩ := hGn; rw [hG_eq] at hv; obtain ⟨i, hi, _⟩ := Finset.mem_map.mp hv
        exact ⟨i, hi⟩
      have hG₀_lt : G₀.card < l + 1 := by
        have h1 := Finset.card_lt_card hGF
        rw [card_canonFace hl, hG_eq, Finset.card_map] at h1; exact h1
      rw [hG_eq, Finset.sum_map, Finset.card_map]; simpa [f] using ha_core G₀ hG₀_ne hG₀_lt
  rw [hbij, Finset.card_product]; congr 1
  split_ifs with hln
  · exact card_sumEqFinset_eq_dimPoly (by simp; omega) kd
  · have hln' : l = n := by omega
    have hkd0 : kd = 0 := by rw [hln', maxNormalOrder_self] at hkd; omega
    subst hkd0
    have hem : IsEmpty (Fin (n - l)) := by rw [hln', Nat.sub_self]; exact Fin.isEmpty
    rw [Finset.card_eq_one]
    exact ⟨fun a ↦ hem.elim a, by
      ext f; simp only [mem_sumEqFinset, Finset.mem_singleton, funext_iff]
      exact ⟨fun _ a ↦ hem.elim a, fun _ ↦ by simp⟩⟩

private lemma card_cornerFilter {d : ℕ} (T R : ℕ) (hRT : R ≤ T) (v : Fin (d + 1)) :
    ((sumEqFinset (α := Fin (d + 1)) T).filter
      (fun b ↦ ∑ i : Fin d, b (v.succAbove i) ≤ R)).card = dimPoly d R := by
  rw [dimPoly_natCast, ← MvPolynomial.card_principalLattice d R]
  refine Finset.card_bij (fun b hb ↦ ⟨fun i ↦ b (v.succAbove i), (Finset.mem_filter.mp hb).2⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun b₁ hb₁ b₂ hb₂ h ↦ funext fun x ↦ ?_)
    (fun α _ ↦ ⟨Fin.insertNth v (T - ∑ i : Fin d, α.1 i) α.1, Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩)
  · by_cases hx : x = v
    · have hs₁ := mem_sumEqFinset.mp (Finset.mem_filter.mp hb₁).1
      have hs₂ := mem_sumEqFinset.mp (Finset.mem_filter.mp hb₂).1
      rw [Fin.sum_univ_succAbove _ v] at hs₁ hs₂
      have hi : ∀ i, b₁ (v.succAbove i) = b₂ (v.succAbove i) :=
        fun i ↦ congrFun (congrArg Subtype.val h) i
      simp_rw [hi] at hs₁; subst hx; omega
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hx; exact congrFun (congrArg Subtype.val h) i
  · rw [mem_sumEqFinset, Fin.sum_univ_succAbove _ v]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]; have := α.2; omega
  · simp only [Fin.insertNth_apply_succAbove]; exact α.2
  · ext i; simp [Fin.insertNth_apply_succAbove]

private lemma card_shift_bij {N S s₀ : ℕ} (hs : N * s₀ ≤ S) (U₁ U₂ : Finset (Fin N → ℕ))
    (h₁ : ∀ a, a ∈ U₁ ↔ a ∈ sumEqFinset S ∧ (∀ v, s₀ ≤ a v) ∧ (fun v ↦ a v - s₀) ∈ U₂)
    (h₂ : ∀ b, b ∈ U₂ → b ∈ sumEqFinset (S - N * s₀)) : U₁.card = U₂.card := by
  refine Finset.card_bij (fun a _ i ↦ a i - s₀) (fun a ha ↦ ((h₁ a).mp ha).2.2)
    (fun a₁ ha₁ a₂ ha₂ h ↦ funext fun v ↦ by
      have := congrFun h v; have := ((h₁ a₁).mp ha₁).2.1 v; have := ((h₁ a₂).mp ha₂).2.1 v; omega)
    (fun b hb ↦ ?_)
  let a : Fin N → ℕ := fun i ↦ b i + s₀
  have hb_sum := mem_sumEqFinset.mp (h₂ b hb)
  have ha_sum : a ∈ sumEqFinset S := by
    rw [mem_sumEqFinset]
    have hsum_add : ∑ i : Fin N, (b i + s₀) = ∑ i : Fin N, b i + N * s₀ := by
      simp [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul]
    change ∑ i : Fin N, (b i + s₀) = S; omega
  have ha_sub : (fun v ↦ a v - s₀) = b := funext fun i ↦ Nat.add_sub_cancel _ _
  exact ⟨a, (h₁ a).mpr ⟨ha_sum, fun v ↦ Nat.le_add_left _ _, by simpa [ha_sub] using hb⟩, ha_sub⟩

private lemma card_boxSumEqFinset {d T B : ℕ} (hTB : T < 2 * B) :
    (((sumEqFinset (α := Fin (d + 1)) T).filter (fun b ↦ ∀ v : Fin (d + 1), b v < B)).card : ℤ) =
      (dimPoly d T : ℤ) - (d + 1) * dimPoly d ((T : ℤ) - B) := by
  let U := sumEqFinset (α := Fin (d + 1)) T
  let goodU := U.filter fun b ↦ ∀ v : Fin (d + 1), b v < B
  let badV (v : Fin (d + 1)) := U.filter fun b ↦ B ≤ b v
  have hdisj_bad : Set.PairwiseDisjoint (Set.univ : Set (Fin (d + 1))) badV := by
    intro u _ v _ huv; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro b hu hv
    simp only [badV, U, Finset.mem_filter, mem_sumEqFinset] at hu hv
    have hle : b u + b v ≤ ∑ i : Fin (d + 1), b i := by
      rw [← Finset.sum_pair huv]; exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    omega
  have hsplit : U = goodU ∪ Finset.univ.disjiUnion badV (fun u _ v _ h ↦ hdisj_bad (Set.mem_univ u)
      (Set.mem_univ v) h) := by
    ext b; simp only [goodU, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hb
      by_cases h : ∀ v, b v < B
      · exact Or.inl ⟨hb, h⟩
      · push Not at h; obtain ⟨v, hv⟩ := h
        exact Or.inr (Finset.mem_disjiUnion.mpr
          ⟨v, Finset.mem_univ v, Finset.mem_filter.mpr ⟨hb, hv⟩⟩)
    · rintro (⟨hb, _⟩ | hbad)
      · exact hb
      · obtain ⟨_, _, hmem⟩ := Finset.mem_disjiUnion.mp hbad
        exact (Finset.mem_filter.mp hmem).1
  have hdisj_gb : Disjoint goodU (Finset.univ.disjiUnion badV (fun u _ v _ h ↦
      hdisj_bad (Set.mem_univ u) (Set.mem_univ v) h)) := by
    rw [Finset.disjoint_left]; intro b hg hb
    simp only [goodU, Finset.mem_filter] at hg
    obtain ⟨v, _, hmem⟩ := Finset.mem_disjiUnion.mp hb
    exact absurd (hg.2 v) (not_lt.mpr (Finset.mem_filter.mp hmem).2)
  have hcard_all := congrArg Finset.card hsplit
  have hcd := Finset.card_disjiUnion Finset.univ badV
    (fun u _ v _ h ↦ hdisj_bad (Set.mem_univ u) (Set.mem_univ v) h)
  rw [Finset.card_union_of_disjoint hdisj_gb, hcd,
    card_sumEqFinset_eq_dimPoly (d := d) (by simp) T] at hcard_all
  have hbad : ∀ v : Fin (d + 1), (badV v).card = dimPoly d ((T : ℤ) - B) := fun v ↦ by
    by_cases hBT : B ≤ T
    · have heq_b : badV v = U.filter (fun b ↦ ∑ i : Fin d, b (v.succAbove i) ≤ T - B) := by
        ext b; simp only [badV, U, Finset.mem_filter, mem_sumEqFinset]
        constructor <;> rintro ⟨hsum, hb⟩
        · have hsum' := hsum; rw [Fin.sum_univ_succAbove _ v] at hsum'; exact ⟨hsum, by omega⟩
        · have hsum' := hsum; rw [Fin.sum_univ_succAbove _ v] at hsum'; exact ⟨hsum, by omega⟩
      rw [heq_b, card_cornerFilter T (T - B) (by omega) v,
        show ((T - B : ℕ) : ℤ) = (T : ℤ) - B by omega]
    · have hnone : badV v = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro b hb
        simp only [badV, U, Finset.mem_filter, mem_sumEqFinset] at hb
        have hle := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v) (f := b)
        omega
      rw [hnone, Finset.card_empty, dimPoly_of_neg (by omega)]
  rw [Finset.sum_congr rfl fun v _ ↦ hbad v, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hcard_all
  change (dimPoly d T : ℕ) = goodU.card + (d + 1) * dimPoly d ((T : ℤ) - B) at hcard_all
  have hz : ((dimPoly d T : ℕ) : ℤ) =
      (goodU.card : ℤ) + ((d + 1 : ℕ) : ℤ) * (dimPoly d ((T : ℤ) - B) : ℤ) := by
    exact_mod_cast hcard_all
  change (goodU.card : ℤ) = (dimPoly d T : ℤ) - (d + 1) * dimPoly d ((T : ℤ) - B)
  push_cast at hz; omega

private lemma erase_lt_iff_le_coord {d k kd M : ℕ} {a : Fin (d + 1) → ℕ}
    (ha : ∑ i : Fin (d + 1), a i = k - kd) (hkd : kd ≤ k) (hMk : M < k) (v : Fin (d + 1)) :
    ∑ i ∈ Finset.univ.erase v, a i < k - M ↔ M + 1 - kd ≤ a v := by
  have h := Finset.sum_erase_add Finset.univ a (Finset.mem_univ v); rw [ha] at h; omega

private lemma sum_compl_one_lt {d k kd M : ℕ} {a : Fin (d + 1) → ℕ}
    (ha : ∑ i : Fin (d + 1), a i = k - kd) {G : Finset (Fin (d + 1))} (hGc : G.card = d)
    (hge : ∀ v, M + 1 - kd ≤ a v) (hkd : kd ≤ k) (hMk : M < k) : ∑ i ∈ G, a i < k - M := by
  have hc : (Finset.univ \ G).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_fin]; omega
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hc
  have hs := Finset.sum_union (f := a) (disjoint_sdiff_self_right : Disjoint G (Finset.univ \ G))
  rw [Finset.union_sdiff_of_subset (Finset.subset_univ G), hw, Finset.sum_singleton, ha] at hs
  have := hge w; omega

private lemma card_faceCore_l0 {n m k kd : ℕ} : (faceCoreFinset n m k 0 kd).card = 1 := by
  have heq : faceCoreFinset n m k 0 kd = sumEqFinset (α := Fin 1) (k - kd) := by
    ext a; simp only [faceCoreFinset, Finset.mem_filter, and_iff_left_iff_imp]
    intro _ G hGn hlt; have := hGn.card_pos; omega
  rw [heq, card_sumEqFinset_eq_dimPoly (d := 0) (by simp) (k - kd), dimPoly_zero_nat]

private lemma card_faceCore_l1 {n m k kd : ℕ} (hn : 1 ≤ n) (hk : 2 ^ n * m + 1 ≤ k)
    (hkd : kd ≤ maxNormalOrder n m 1) :
    (faceCoreFinset n m k 1 kd).card =
      dimPoly 1 ((k : ℤ) - 2 * maxNormalOrder n m 0 - 2 + kd) := by
  let M₀ := maxNormalOrder n m 0
  have hM₀_lt : M₀ < k := maxNormalOrder_lt_of_le hk (by omega)
  have hkd_lt : kd < k := lt_of_le_of_lt hkd (maxNormalOrder_lt_of_le hk hn)
  have h2M₀ : 2 * M₀ < k := by
    have := maxNormalOrder_add_maxNormalOrder_lt (m := m) hk (by omega : 0 < n) (by omega : 0 ≤ n)
    change M₀ + M₀ < k at this; omega
  have hkd_le_M₀ : kd ≤ M₀ := by
    have := two_mul_maxNormalOrder_le_of_lt (m := m) (r := 0) (l := 1) (by omega) hn; omega
  have heq : (faceCoreFinset n m k 1 kd).card = (Finset.Icc (M₀ + 1 - kd) (k - M₀ - 1)).card := by
    refine Finset.card_bij (fun a _ ↦ a 0) (fun a ha ↦ ?_)
      (fun a₁ ha₁ a₂ ha₂ h ↦ ?_) (fun x hx ↦ ?_)
    · simp only [faceCoreFinset, Finset.mem_filter, mem_sumEqFinset] at ha
      rw [Fin.sum_univ_two] at ha
      have h0 := ha.2 {0} (by simp) (by simp); have h1 := ha.2 {1} (by simp) (by simp)
      simp only [Finset.card_singleton, Nat.sub_self, Finset.sum_singleton] at h0 h1
      rw [Finset.mem_Icc]; omega
    · simp only [faceCoreFinset, Finset.mem_filter, mem_sumEqFinset] at ha₁ ha₂
      have hs₁ := ha₁.1; have hs₂ := ha₂.1; rw [Fin.sum_univ_two] at hs₁ hs₂
      ext i; fin_cases i
      · exact h
      · dsimp; omega
    · rw [Finset.mem_Icc] at hx
      refine ⟨![x, k - kd - x], Finset.mem_filter.mpr ⟨mem_sumEqFinset.mpr ?_, ?_⟩, rfl⟩
      · rw [Fin.sum_univ_two]; simp; omega
      · intro G hGn hGlt
        obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp (by have := hGn.card_pos; omega : G.card = 1)
        simp only [Finset.card_singleton, Nat.sub_self, Finset.sum_singleton]
        fin_cases v <;> simp <;> omega
  rw [heq, Nat.card_Icc]
  have hdim := dimPoly_one_eq (d := (k : ℤ) - 2 * M₀ - 2 + kd) (by omega)
  have hcast : ((k - M₀ - 1 + 1 - (M₀ + 1 - kd) : ℕ) : ℤ) =
      (k : ℤ) - 2 * M₀ - 2 + kd + 1 := by
    have h1 : M₀ + 1 ≤ k := hM₀_lt
    have h2 : kd ≤ M₀ + 1 := by omega
    have h3 : 2 * M₀ + 1 ≤ k + kd := by omega
    omega
  exact Nat.cast_injective (R := ℤ) (hcast.trans hdim.symm)

private lemma card_faceCore_l2 {n m k kd : ℕ} (hn : 2 ≤ n) (hk : 2 ^ n * m + 1 ≤ k)
    (hkd : kd ≤ maxNormalOrder n m 2) :
    ((faceCoreFinset n m k 2 kd).card : ℤ) =
      (dimPoly 2 ((k : ℤ) - 3 * maxNormalOrder n m 1 - 3 + 2 * kd) : ℤ) -
        3 * (dimPoly 2 ((kd : ℤ) - 2) : ℤ) := by
  let M₀ := maxNormalOrder n m 0; let M₁ := maxNormalOrder n m 1
  have hM₀_eq : M₀ = 2 * M₁ := by
    unfold M₀ M₁ maxNormalOrder
    simp only [show (0 : ℕ) < n by omega, show (1 : ℕ) < n by omega, ↓reduceIte]
    rw [show n - 1 - 0 = (n - 1 - 1) + 1 by omega, pow_succ']; ring
  have hkd_le_M₁ : kd ≤ M₁ := by
    have := two_mul_maxNormalOrder_le_of_lt (m := m) (r := 1) (l := 2) (by omega) hn; omega
  have hM₀_lt : M₀ < k := maxNormalOrder_lt_of_le hk (by omega)
  have hM₁_lt : M₁ < k := maxNormalOrder_lt_of_le hk (by omega)
  have h2M₀_lt : 2 * M₀ < k := by
    have := maxNormalOrder_add_maxNormalOrder_lt (m := m) hk (by omega : 0 < n) (by omega : 0 ≤ n)
    change M₀ + M₀ < k at this; omega
  let s₀ := M₁ + 1 - kd
  have hs₀_eq : s₀ = M₁ + 1 - kd := rfl
  by_cases h3s : k - kd < 3 * s₀
  · have hne : faceCoreFinset n m k 2 kd = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro a ha
      simp only [faceCoreFinset, Finset.mem_filter, mem_sumEqFinset] at ha
      have hge : ∀ v : Fin 3, s₀ ≤ a v := fun v ↦
        (erase_lt_iff_le_coord ha.1 (by omega) hM₁_lt v).mp
          (by simpa [Finset.card_erase_of_mem (Finset.mem_univ v)] using
            ha.2 (Finset.univ.erase v) ⟨if v = 0 then 1 else 0, by fin_cases v <;> simp⟩ (by simp))
      have h3le : 3 * s₀ ≤ ∑ v : Fin 3, a v := by
        have hsum_c : ∑ _ : Fin 3, s₀ = 3 * s₀ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        rw [← hsum_c]; exact Finset.sum_le_sum fun v _ ↦ hge v
      have ha1 : ∑ v : Fin 3, a v = k - kd := ha.1
      omega
    have hkd2 : kd < 2 := by
      by_contra hge
      have hn3 : 3 ≤ n := by
        by_contra hn2; have hn_eq : n = 2 := by omega
        simp [maxNormalOrder, hn_eq] at hkd; omega
      have hM₁_eq : M₁ = m * 2 ^ (n - 2) := by
        simp only [M₁, maxNormalOrder_def, show (1 : ℕ) < n by omega, ↓reduceIte]
        rw [show n - 1 - 1 = n - 2 by omega]
      have hp : 2 ^ n = 2 ^ (n - 2) * 4 := by
        rw [show n = (n - 2) + 2 by omega, pow_add]; norm_num
      have h4M : 4 * M₁ + 1 ≤ k := by rw [hM₁_eq]; rw [hp] at hk; linarith
      have hk3 : k - kd < 3 * (M₁ + 1 - kd) := h3s
      omega
    rw [hne, Finset.card_empty, Nat.cast_zero,
      dimPoly_of_neg (by omega : (k : ℤ) - 3 * M₁ - 3 + 2 * kd < 0),
      dimPoly_of_neg (by omega : (kd : ℤ) - 2 < 0)]; norm_num
  · push Not at h3s; let T := k - kd - 3 * s₀
    have hT_eq : T = k - kd - 3 * s₀ := rfl
    let goodU := (sumEqFinset (α := Fin 3) T).filter fun b ↦ ∀ v : Fin 3, b v < k - M₀ - s₀
    have hshift : (faceCoreFinset n m k 2 kd).card = goodU.card := by
      refine card_shift_bij h3s _ _ (fun a ↦ ?_) (fun b hb ↦ (Finset.mem_filter.mp hb).1)
      simp only [faceCoreFinset, goodU, Finset.mem_filter, mem_sumEqFinset]
      refine ⟨fun ⟨hsum, hsub⟩ ↦ ?_, fun ⟨hsum, hge, _, hlt_v⟩ ↦ ⟨hsum, fun G hGn hGlt ↦ ?_⟩⟩
      · have hge : ∀ v : Fin 3, s₀ ≤ a v := fun v ↦
          (erase_lt_iff_le_coord hsum (by omega) hM₁_lt v).mp (by
            simpa [Finset.card_erase_of_mem (Finset.mem_univ v)] using hsub (Finset.univ.erase v)
              ⟨if v = 0 then 1 else 0, by fin_cases v <;> simp⟩ (by simp))
        have hsum_b : ∑ i : Fin 3, (a i - s₀) = T := by
          have hadd : ∑ i : Fin 3, (a i - s₀) + 3 * s₀ = ∑ i : Fin 3, a i := by
            have h1 :=
              Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) ↦ Nat.sub_add_cancel (hge i))
            rw [Finset.sum_add_distrib] at h1
            have h2 : ∑ _ : Fin 3, s₀ = 3 * s₀ := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
            rw [h2] at h1; exact h1
          have hsum' : ∑ i : Fin 3, a i = k - kd := hsum
          omega
        exact ⟨hsum, hge, hsum_b, fun v ↦ by
          have h0 := hsub {v} (by simp) (by simp)
          simp only [Finset.card_singleton, Nat.sub_self, Finset.sum_singleton] at h0
          have := hge v; change a v < k - M₀ at h0; omega⟩
      · rcases (by have := hGn.card_pos; omega : G.card = 1 ∨ G.card = 2) with h1 | h2
        · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h1
          have := hlt_v v; have := hge v
          simp only [Finset.card_singleton, Nat.sub_self, Finset.sum_singleton]
          change a v < k - M₀
          omega
        · rw [h2]; simp only [Nat.reduceSub]
          exact sum_compl_one_lt hsum h2 (fun v ↦ (hge v : M₁ + 1 - kd ≤ a v)) (by omega) hM₁_lt
    have hbox := card_boxSumEqFinset (d := 2) (by omega : T < 2 * (k - M₀ - s₀))
    have hT1 : (T : ℤ) = (k : ℤ) - 3 * M₁ - 3 + 2 * kd := by omega
    have hT2 : (T : ℤ) - ((k - M₀ - s₀ : ℕ) : ℤ) = (kd : ℤ) - 2 := by omega
    rw [← hshift, hT2, hT1] at hbox; simpa [Nat.cast_ofNat] using hbox

private lemma card_edgeWedge_dim4 {m k : ℕ} (hk : 16 * m + 1 ≤ k) (h5m : 5 * m + 5 ≤ k)
    (e : Finset (Fin 5)) (he : e.card = 2) :
    (((sumEqFinset (α := Fin 5) (k - 5 * m - 5)).filter fun b ↦
        (∀ v : Fin 5, b v < k - 9 * m - 1) ∧ k - 6 * m - 2 ≤ ∑ v ∈ e, b v).card : ℤ) =
      ∑ i ∈ Finset.Icc 3 m,
        (dimPoly 2 ((m : ℤ) - i) : ℤ) * (4 * m + ((k : ℤ) - 16 * m - 1) - i + 3) := by
  let T := k - 5 * m - 5; let U := sumEqFinset (α := Fin 5) T; let e₀ : Finset (Fin 5) := {0, 1}
  obtain ⟨σ, hσ⟩ := exists_perm_map_eq_of_card_eq (F₁ := e) (F₂ := e₀) (by rw [he]; decide)
  have hperm : (U.filter fun b ↦
      (∀ v : Fin 5, b v < k - 9 * m - 1) ∧ k - 6 * m - 2 ≤ ∑ v ∈ e, b v).card =
      (U.filter fun b ↦ (∀ v : Fin 5, b v < k - 9 * m - 1) ∧ k - 6 * m - 2 ≤ b 0 + b 1).card := by
    refine Finset.card_bij (fun b _ v ↦ b (σ.symm v)) (fun b hb ↦ ?_)
      (fun b₁ _ b₂ _ h ↦ funext fun v ↦ by simpa using congrFun h (σ v))
      (fun b' hb' ↦ ⟨fun v ↦ b' (σ v), ?_, funext fun v ↦ by simp⟩)
    · rw [Finset.mem_filter, mem_sumEqFinset] at hb ⊢
      have he0 : ∑ v ∈ e₀, b (σ.symm v) = b (σ.symm 0) + b (σ.symm 1) :=
        Finset.sum_pair (by decide)
      have he1 : ∑ v ∈ e, b v = ∑ v ∈ e₀, b (σ.symm v) := by rw [← hσ, Finset.sum_map]; simp
      refine ⟨by rw [Equiv.sum_comp σ.symm b]; exact hb.1, fun v ↦ hb.2.1 (σ.symm v), ?_⟩
      change k - 6 * m - 2 ≤ b (σ.symm 0) + b (σ.symm 1); rw [← he0, ← he1]; exact hb.2.2
    · rw [Finset.mem_filter, mem_sumEqFinset] at hb' ⊢
      have he0 : ∑ v ∈ e₀, b' v = b' 0 + b' 1 := Finset.sum_pair (by decide)
      have he1 : ∑ v ∈ e, b' (σ v) = ∑ v ∈ e₀, b' v := by rw [← hσ, Finset.sum_map]; simp
      refine ⟨by rw [Equiv.sum_comp σ b']; exact hb'.1, fun v ↦ hb'.2.1 (σ v), ?_⟩
      rw [he1, he0]; exact hb'.2.2
  let sigSet := (Finset.Icc 3 m).sigma fun i ↦
    sumEqFinset (α := Fin 3) (m - i) ×ˢ Finset.Icc (3 * m - 3 + i) (k - 9 * m - 2)
  have hbij : (U.filter fun b ↦ (∀ v : Fin 5, b v < k - 9 * m - 1) ∧
      k - 6 * m - 2 ≤ b 0 + b 1).card = sigSet.card := by
    refine Finset.card_bij
      (fun b _ ↦ ⟨m - (b 2 + b 3 + b 4), (fun j : Fin 3 ↦ b ⟨j.1 + 2, by omega⟩, b 0)⟩)
      (fun b hb ↦ ?_) (fun b₁ hb₁ b₂ hb₂ h ↦ ?_) (fun ⟨i, g, bx⟩ hmem ↦ ?_)
    · rw [Finset.mem_filter, mem_sumEqFinset] at hb; rcases hb with ⟨hsum, hlt, hge⟩
      rw [Fin.sum_univ_five] at hsum
      have hT_eq : T = k - 5 * m - 5 := rfl
      have h6m : 6 * m + 2 ≤ k := by omega
      have h9m : 9 * m + 1 ≤ k := by omega
      have h0 := hlt 0; have h1 := hlt 1
      have h234 : b 2 + b 3 + b 4 + 3 ≤ m := by omega
      have hm3 : 3 ≤ m := by omega
      have hbi : 3 ≤ m - (b 2 + b 3 + b 4) := by omega
      have hbm : m - (b 2 + b 3 + b 4) ≤ m := by omega
      have hbx_lo : 3 * m - 3 + (m - (b 2 + b 3 + b 4)) ≤ b 0 := by omega
      have hbx_hi : b 0 ≤ k - 9 * m - 2 := by omega
      rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_product, mem_sumEqFinset, Finset.mem_Icc]
      refine ⟨⟨hbi, hbm⟩, ?_, hbx_lo, hbx_hi⟩
      rw [Fin.sum_univ_three]
      change b 2 + b 3 + b 4 = m - (m - (b 2 + b 3 + b 4)); omega
    · rw [Finset.mem_filter, mem_sumEqFinset] at hb₁ hb₂
      have hs₁ := hb₁.1; have hs₂ := hb₂.1; rw [Fin.sum_univ_five] at hs₁ hs₂
      have h0 : b₁ 0 = b₂ 0 := by
        simpa using congrArg (fun p : (i : ℕ) × (Fin 3 → ℕ) × ℕ ↦ p.2.2) h
      have h2 : b₁ 2 = b₂ 2 := by
        simpa using congrArg (fun p : (i : ℕ) × (Fin 3 → ℕ) × ℕ ↦ p.2.1 0) h
      have h3 : b₁ 3 = b₂ 3 := by
        simpa using congrArg (fun p : (i : ℕ) × (Fin 3 → ℕ) × ℕ ↦ p.2.1 1) h
      have h4 : b₁ 4 = b₂ 4 := by
        simpa using congrArg (fun p : (i : ℕ) × (Fin 3 → ℕ) × ℕ ↦ p.2.1 2) h
      ext v; fin_cases v <;> dsimp <;> [exact h0; omega; exact h2; exact h3; exact h4]
    · simp only [sigSet, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_product,
        mem_sumEqFinset] at hmem
      rcases hmem with ⟨⟨hi3, him⟩, hg, hbx_lo, hbx_hi⟩
      have hg3 : g 0 + g 1 + g 2 = m - i := by simpa [Fin.sum_univ_three] using hg
      let b : Fin 5 → ℕ := ![bx, T - (m - i) - bx, g 0, g 1, g 2]
      have hb0 : b 0 = bx := rfl; have hb1 : b 1 = T - (m - i) - bx := rfl
      have hb2 : b 2 = g 0 := rfl; have hb3 : b 3 = g 1 := rfl; have hb4 : b 4 = g 2 := rfl
      have hsum_b : ∑ v : Fin 5, b v = T := by
        rw [Fin.sum_univ_five, hb0, hb1, hb2, hb3, hb4]; omega
      have hlt_b : ∀ v : Fin 5, b v < k - 9 * m - 1 := fun v ↦ by
        fin_cases v <;> dsimp [b] <;> omega
      refine ⟨b, Finset.mem_filter.mpr
        ⟨mem_sumEqFinset.mpr hsum_b, hlt_b, by rw [hb0, hb1]; omega⟩, ?_⟩
      exact Sigma.ext (by simp [hb2, hb3, hb4]; omega)
        (heq_of_eq (Prod.ext (funext fun j ↦ by fin_cases j <;> rfl) hb0))
  rw [hperm, hbij, Finset.card_sigma, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi
  rw [Finset.card_product, card_sumEqFinset_eq_dimPoly (d := 2) (by simp) (m - i), Nat.card_Icc,
    Nat.cast_mul, show ((m - i : ℕ) : ℤ) = (m : ℤ) - i by omega]
  congr 1; exact_mod_cast (by omega : ((k - 9 * m - 2 + 1 - (3 * m - 3 + i) : ℕ) : ℤ) =
    4 * m + ((k : ℤ) - 16 * m - 1) - i + 3)

private lemma card_faceCore_dim4_l4_shift {m k : ℕ} (hk : 16 * m + 1 ≤ k) (h5m : 5 * m + 5 ≤ k) :
    (faceCoreFinset 4 m k 4 0).card =
      ((sumEqFinset (α := Fin 5) (k - 5 * m - 5)).filter fun b ↦
        (∀ v : Fin 5, b v < k - 9 * m - 1) ∧
          ∀ e : Finset (Fin 5), e.card = 2 → ∑ v ∈ e, b v < k - 6 * m - 2).card := by
  have hm0 : maxNormalOrder 4 m 0 = 8 * m := by simp [maxNormalOrder]; ring
  have hm1 : maxNormalOrder 4 m 1 = 4 * m := by simp [maxNormalOrder]; ring
  have hm2 : maxNormalOrder 4 m 2 = 2 * m := by simp [maxNormalOrder]; ring
  have hm3 : maxNormalOrder 4 m 3 = m := by simp [maxNormalOrder]
  let T := k - 5 * m - 5
  refine card_shift_bij (N := 5) (S := k - 0) (s₀ := m + 1) (by omega) _ _
    (fun a ↦ ?_) (fun b hb ↦ (Finset.mem_filter.mp hb).1)
  dsimp only [faceCoreFinset]
  rw [Finset.mem_filter, mem_sumEqFinset, Finset.mem_filter, mem_sumEqFinset]
  change (∑ v, a v = k - 0 ∧ ∀ G : Finset (Fin 5), G.Nonempty → G.card < 4 + 1 →
      ∑ i ∈ G, a i < k - maxNormalOrder 4 m (G.card - 1)) ↔
    ∑ v, a v = k - 0 ∧ (∀ v : Fin 5, m + 1 ≤ a v) ∧ (∑ v, (a v - (m + 1)) = T ∧
      (∀ v : Fin 5, a v - (m + 1) < k - 9 * m - 1) ∧
      ∀ e : Finset (Fin 5), e.card = 2 → ∑ v ∈ e, (a v - (m + 1)) < k - 6 * m - 2)
  constructor
  · rintro ⟨hsum, hsub⟩
    have hge : ∀ v : Fin 5, m + 1 ≤ a v := fun v ↦
      (erase_lt_iff_le_coord (kd := 0) hsum (by omega) (by omega : m < k) v).mp (by
        simpa [Finset.card_erase_of_mem (Finset.mem_univ v), hm3] using
          hsub (Finset.univ.erase v)
            ⟨if v = 0 then 1 else 0, by fin_cases v <;> simp⟩ (by simp))
    have hsum_b : ∑ i : Fin 5, (a i - (m + 1)) = T := by
      have h1 :=
        Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) ↦ Nat.sub_add_cancel (hge i))
      rw [Finset.sum_add_distrib] at h1
      have h2 : ∑ _ : Fin 5, (m + 1) = 5 * (m + 1) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      rw [h2] at h1
      have hsum' : ∑ i : Fin 5, a i = k := hsum
      rw [hsum'] at h1
      change ∑ i : Fin 5, (a i - (m + 1)) = k - 5 * m - 5
      omega
    refine ⟨hsum, hge, hsum_b, fun v ↦ ?_, fun e he ↦ ?_⟩
    · have h0 := hsub {v} (by simp) (by simp)
      simp only [Finset.card_singleton, Nat.sub_self, Finset.sum_singleton, hm0] at h0
      have hv := hge v; omega
    · have h0 := hsub e (Finset.card_pos.mp (by omega)) (by omega)
      rw [he] at h0; simp only [Nat.reduceSub, hm1] at h0
      have hs_e : ∑ v ∈ e, (a v - (m + 1)) + 2 * (m + 1) = ∑ v ∈ e, a v := by
        have h1 := Finset.sum_congr rfl (fun v (_ : v ∈ e) ↦ Nat.sub_add_cancel (hge v))
        rw [Finset.sum_add_distrib] at h1
        have h2 : ∑ _ ∈ e, (m + 1) = 2 * (m + 1) := by
          rw [Finset.sum_const, he, smul_eq_mul]
        rw [h2] at h1; exact h1
      omega
  · rintro ⟨hsum, hge, _, hlt_v, hlt_e⟩
    refine ⟨hsum, fun G hGn hGlt ↦ ?_⟩
    rcases (by have := hGn.card_pos; omega :
      G.card = 1 ∨ G.card = 2 ∨ G.card = 3 ∨ G.card = 4) with h1 | h2 | h3 | h4
    · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h1; have := hlt_v v; have := hge v
      simp only [Finset.card_singleton, Nat.sub_self, Finset.sum_singleton, hm0]; omega
    · have hlt2 := hlt_e G h2
      have hs_e : ∑ v ∈ G, (a v - (m + 1)) + 2 * (m + 1) = ∑ v ∈ G, a v := by
        have h1 := Finset.sum_congr rfl (fun v (_ : v ∈ G) ↦ Nat.sub_add_cancel (hge v))
        rw [Finset.sum_add_distrib] at h1
        have h2' : ∑ _ ∈ G, (m + 1) = 2 * (m + 1) := by
          rw [Finset.sum_const, h2, smul_eq_mul]
        rw [h2'] at h1; exact h1
      rw [h2]; simp only [Nat.reduceSub, hm1]; omega
    · have hcomp : (Finset.univ \ G).card = 2 := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_fin]; omega
      obtain ⟨x, y, hxy, hxy_eq⟩ := Finset.card_eq_two.mp hcomp
      have hs := Finset.sum_union
        (f := a) (disjoint_sdiff_self_right : Disjoint G (Finset.univ \ G))
      rw [Finset.union_sdiff_of_subset (Finset.subset_univ G), hxy_eq,
        Finset.sum_pair hxy, hsum] at hs
      have := hge x; have := hge y; rw [h3]; simp only [Nat.reduceSub, hm2]; omega
    · rw [h4]; simp only [Nat.reduceSub, hm3]
      exact sum_compl_one_lt hsum h4 (fun v ↦ (hge v : m + 1 - 0 ≤ a v)) (by omega) (by omega)

private lemma card_faceCore_dim4_l4 {m k : ℕ} (hk : 16 * m + 1 ≤ k) :
    ((faceCoreFinset 4 m k 4 0).card : ℤ) = dof4Simplex m k := by
  classical
  have hm3 : maxNormalOrder 4 m 3 = m := by simp [maxNormalOrder]
  by_cases h5m : k < 5 * m + 5
  · have hne : faceCoreFinset 4 m k 4 0 = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro a ha
      simp only [faceCoreFinset, Finset.mem_filter, mem_sumEqFinset] at ha
      have hge : ∀ v : Fin 5, m + 1 ≤ a v := fun v ↦
        (erase_lt_iff_le_coord (kd := 0) ha.1 (by omega) (by omega : m < k) v).mp (by
          simpa [Finset.card_erase_of_mem (Finset.mem_univ v), hm3] using
            ha.2 (Finset.univ.erase v) ⟨if v = 0 then 1 else 0, by fin_cases v <;> simp⟩ (by simp))
      have h5le : 5 * (m + 1) ≤ ∑ v : Fin 5, a v := by
        have hsum_c : ∑ _ : Fin 5, (m + 1) = 5 * (m + 1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        rw [← hsum_c]; exact Finset.sum_le_sum fun v _ ↦ hge v
      have ha1 : ∑ v : Fin 5, a v = k - 0 := ha.1
      omega
    have hm_zero : m = 0 := by omega
    subst hm_zero; rw [hne, Finset.card_empty, Nat.cast_zero, dof4Simplex_def]
    rw [dimPoly_of_neg (by omega), dimPoly_of_neg (by omega),
      Finset.Icc_eq_empty (by omega), Finset.sum_empty]; norm_num
  · push Not at h5m; let T := k - 5 * m - 5; let U := sumEqFinset (α := Fin 5) T
    have hT_eq : T = k - 5 * m - 5 := rfl
    let goodU := U.filter fun b ↦
      (∀ v : Fin 5, b v < k - 9 * m - 1) ∧
        ∀ e : Finset (Fin 5), e.card = 2 → ∑ v ∈ e, b v < k - 6 * m - 2
    have hshift : (faceCoreFinset 4 m k 4 0).card = goodU.card :=
      card_faceCore_dim4_l4_shift hk h5m
    let badV (v : Fin 5) := U.filter fun b ↦ k - 9 * m - 1 ≤ b v
    let edges5 := (Finset.univ : Finset (Fin 5)).powersetCard 2
    let badE (e : Finset (Fin 5)) := U.filter fun b ↦
      (∀ v : Fin 5, b v < k - 9 * m - 1) ∧ k - 6 * m - 2 ≤ ∑ v ∈ e, b v
    have hdisj_V : Set.PairwiseDisjoint (Set.univ : Set (Fin 5)) badV := by
      intro u _ v _ huv; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro b hu hv
      simp only [badV, U, Finset.mem_filter, mem_sumEqFinset] at hu hv
      have hle : b u + b v ≤ ∑ i : Fin 5, b i := by
        rw [← Finset.sum_pair huv]; exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      omega
    have hdisj_E : Set.PairwiseDisjoint (edges5 : Set (Finset (Fin 5))) badE := by
      intro e₁ he₁ e₂ he₂ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro b hb₁ hb₂
      simp only [badE, U, Finset.mem_filter, mem_sumEqFinset] at hb₁ hb₂
      have hc₁ := (Finset.mem_powersetCard.mp he₁).2
      have hc₂ := (Finset.mem_powersetCard.mp he₂).2
      by_cases hinter : (e₁ ∩ e₂).Nonempty
      · have hle1 : (e₁ ∩ e₂).card ≤ 1 := by
          have hsub1 : (e₁ ∩ e₂).card ≤ e₁.card := Finset.card_le_card Finset.inter_subset_left
          have hsub2 : (e₁ ∩ e₂).card ≤ e₂.card := Finset.card_le_card Finset.inter_subset_right
          by_contra hge
          exact hne
            ((Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)).symm.trans
              (Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)))
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (Nat.le_antisymm hle1 hinter.card_pos)
        have hsum_ui := Finset.sum_union_inter (s₁ := e₁) (s₂ := e₂) (f := b)
        rw [hx, Finset.sum_singleton] at hsum_ui
        have hle_u : ∑ v ∈ e₁ ∪ e₂, b v ≤ ∑ v : Fin 5, b v :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        have hbx : b x < k - 9 * m - 1 := hb₁.2.1 x
        have hs1 : ∑ v : Fin 5, b v = k - 5 * m - 5 := hb₁.1
        have he1_lo : k - 6 * m - 2 ≤ ∑ v ∈ e₁, b v := hb₁.2.2
        have he2_lo : k - 6 * m - 2 ≤ ∑ v ∈ e₂, b v := hb₂.2.2
        have hle2 : ∑ v ∈ e₁, b v + ∑ v ∈ e₂, b v ≤ ∑ v : Fin 5, b v + b x := by
          rw [← hsum_ui]; exact add_le_add hle_u le_rfl
        omega
      · rw [Finset.not_nonempty_iff_eq_empty, ← Finset.disjoint_iff_inter_eq_empty] at hinter
        have hle : ∑ v ∈ e₁, b v + ∑ v ∈ e₂, b v ≤ ∑ v : Fin 5, b v := by
          rw [← Finset.sum_union hinter]; exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        have hs1 : ∑ v : Fin 5, b v = k - 5 * m - 5 := hb₁.1
        have he1_lo : k - 6 * m - 2 ≤ ∑ v ∈ e₁, b v := hb₁.2.2
        have he2_lo : k - 6 * m - 2 ≤ ∑ v ∈ e₂, b v := hb₂.2.2
        omega
    let VSet := Finset.univ.disjiUnion badV
      (fun u _ v _ h ↦ hdisj_V (Set.mem_univ u) (Set.mem_univ v) h)
    let ESet := edges5.disjiUnion badE hdisj_E
    have hsplit_U : U = goodU ∪ (VSet ∪ ESet) := by
      ext b; simp only [goodU, VSet, ESet, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hb
        by_cases hv : ∀ v : Fin 5, b v < k - 9 * m - 1
        · by_cases he : ∀ e : Finset (Fin 5), e.card = 2 → ∑ v ∈ e, b v < k - 6 * m - 2
          · exact Or.inl ⟨hb, hv, he⟩
          · push Not at he; obtain ⟨e, hc, hge⟩ := he
            exact Or.inr (Or.inr (Finset.mem_disjiUnion.mpr ⟨e, Finset.mem_powersetCard.mpr
              ⟨Finset.subset_univ _, hc⟩, Finset.mem_filter.mpr ⟨hb, hv, hge⟩⟩))
        · push Not at hv; obtain ⟨v, hge⟩ := hv
          exact Or.inr (Or.inl (Finset.mem_disjiUnion.mpr
            ⟨v, Finset.mem_univ v, Finset.mem_filter.mpr ⟨hb, hge⟩⟩))
      · rintro (⟨hb, _⟩ | hV | hE)
        · exact hb
        · obtain ⟨_, _, hmem⟩ := Finset.mem_disjiUnion.mp hV
          exact (Finset.mem_filter.mp hmem).1
        · obtain ⟨_, _, hmem⟩ := Finset.mem_disjiUnion.mp hE
          exact (Finset.mem_filter.mp hmem).1
    have hdisj_VE : Disjoint VSet ESet := by
      rw [Finset.disjoint_left]; intro b hV hE
      obtain ⟨v, _, hbv⟩ := Finset.mem_disjiUnion.mp hV
      obtain ⟨e, _, hbE⟩ := Finset.mem_disjiUnion.mp hE
      simp only [badV, badE, Finset.mem_filter] at hbv hbE
      exact absurd (hbE.2.1 v) (not_lt.mpr hbv.2)
    have hdisj_gVE : Disjoint goodU (VSet ∪ ESet) := by
      rw [Finset.disjoint_left]; intro b hg hVE
      simp only [goodU, Finset.mem_filter, Finset.mem_union] at hg hVE
      rcases hVE with hV | hE
      · obtain ⟨v, _, hbv⟩ := Finset.mem_disjiUnion.mp hV
        simp only [badV, Finset.mem_filter] at hbv; exact absurd (hg.2.1 v) (not_lt.mpr hbv.2)
      · obtain ⟨e, he, hbE⟩ := Finset.mem_disjiUnion.mp hE
        simp only [badE, edges5, Finset.mem_powersetCard, Finset.mem_filter] at he hbE
        exact absurd (hg.2.2 e he.2) (not_lt.mpr hbE.2.2)
    have hcard_all := congrArg Finset.card hsplit_U
    have hcdV := Finset.card_disjiUnion Finset.univ badV
      (fun u _ v _ h ↦ hdisj_V (Set.mem_univ u) (Set.mem_univ v) h)
    have hcdE := Finset.card_disjiUnion edges5 badE hdisj_E
    rw [Finset.card_union_of_disjoint hdisj_gVE, Finset.card_union_of_disjoint hdisj_VE,
      show VSet.card = ∑ a, (badV a).card from hcdV,
      show ESet.card = ∑ a ∈ edges5, (badE a).card from hcdE,
      card_sumEqFinset_eq_dimPoly (d := 4) (by simp) T] at hcard_all
    have hV_eq : ∀ v : Fin 5, (badV v).card = dimPoly 4 (4 * (m : ℤ) - 4) := fun v ↦ by
      by_cases hm1 : 1 ≤ m
      · have heq_b : badV v = U.filter (fun b ↦ ∑ i : Fin 4, b (v.succAbove i) ≤ 4 * m - 4) := by
          ext b; simp only [badV, U, Finset.mem_filter, mem_sumEqFinset]
          constructor <;> rintro ⟨hsum, hb⟩
          · have hsum' := hsum; rw [Fin.sum_univ_succAbove _ v] at hsum'; exact ⟨hsum, by omega⟩
          · have hsum' := hsum; rw [Fin.sum_univ_succAbove _ v] at hsum'; exact ⟨hsum, by omega⟩
        rw [heq_b, card_cornerFilter T (4 * m - 4) (by omega) v,
          show ((4 * m - 4 : ℕ) : ℤ) = 4 * (m : ℤ) - 4 by omega]
      · have hnone : badV v = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro b hb
          simp only [badV, U, Finset.mem_filter, mem_sumEqFinset] at hb
          have hle := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v) (f := b)
          omega
        rw [hnone, Finset.card_empty, dimPoly_of_neg (by omega)]
    have hV_sum : ∑ v : Fin 5, (badV v).card = 5 * dimPoly 4 (4 * (m : ℤ) - 4) := by
      rw [Finset.sum_congr rfl fun v _ ↦ hV_eq v, Finset.sum_const, Finset.card_fin, smul_eq_mul]
    have hE_sum : (∑ e ∈ edges5, ((badE e).card : ℤ)) =
        10 * ∑ i ∈ Finset.Icc 3 m,
          (dimPoly 2 ((m : ℤ) - i) : ℤ) * (4 * m + ((k : ℤ) - 16 * m - 1) - i + 3) := by
      rw [Finset.sum_congr rfl fun e he ↦
        card_edgeWedge_dim4 hk h5m e (Finset.mem_powersetCard.mp he).2,
        Finset.sum_const]
      have hcard_e5 : edges5.card = 10 := by decide
      rw [hcard_e5, nsmul_eq_mul]; push_cast; ring
    change dimPoly 4 T =
      goodU.card + (∑ v, (badV v).card + ∑ e ∈ edges5, (badE e).card) at hcard_all
    rw [hV_sum] at hcard_all
    have hz : ((dimPoly 4 T : ℕ) : ℤ) =
        (goodU.card : ℤ) + 5 * (dimPoly 4 (4 * (m : ℤ) - 4) : ℤ) +
          ∑ e ∈ edges5, ((badE e).card : ℤ) := by
      have hz0 := congrArg (Nat.cast (R := ℤ)) hcard_all
      push_cast at hz0
      linarith
    rw [← hshift, hE_sum] at hz
    rw [dof4Simplex_def]
    have hT_int : (k : ℤ) - 5 * m - 5 = (T : ℤ) := by omega
    rw [hT_int, dimPoly_natCast]
    have hT_c : ((4 + T).choose T : ℤ) = (dimPoly 4 T : ℤ) := by rw [dimPoly_natCast]
    rw [hT_c]
    linarith

theorem card_nodalIndexSet_dim3_l0 {m k : ℕ} (hk : 8 * m + 1 ≤ k) :
    ∑ kd ∈ Finset.range (maxNormalOrder 3 m 0 + 1),
      (nodalIndexSet 3 m k (canonFace 3 0) kd).card = dof3Vertex m := by
  have hm0 : maxNormalOrder 3 m 0 = 4 * m := by simp [maxNormalOrder]; ring
  rw [hm0, dof3Vertex_def]; refine Finset.sum_congr rfl fun kd hkd ↦ ?_
  have hkd' : kd ≤ maxNormalOrder 3 m 0 := by
    rw [hm0]; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hkd)
  rw [card_nodalIndexSet_canonFace_eq (by omega) hk hkd', card_faceCore_l0, one_mul]
  simp only [show (0 : ℕ) < 3 by decide, ↓reduceIte, show 3 - 0 - 1 = 2 by rfl]

theorem card_nodalIndexSet_dim3_l1 {m k : ℕ} (hk : 8 * m + 1 ≤ k) :
    ∑ kd ∈ Finset.range (maxNormalOrder 3 m 1 + 1),
      (nodalIndexSet 3 m k (canonFace 3 1) kd).card = dof3Edge m k := by
  have hm1 : maxNormalOrder 3 m 1 = 2 * m := by simp [maxNormalOrder]; ring
  have hm0 : maxNormalOrder 3 m 0 = 4 * m := by simp [maxNormalOrder]; ring
  rw [hm1, dof3Edge_def]; refine Finset.sum_congr rfl fun kd hkd ↦ ?_
  have hkd' : kd ≤ maxNormalOrder 3 m 1 := by
    rw [hm1]; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hkd)
  rw [card_nodalIndexSet_canonFace_eq (by omega) hk hkd', card_faceCore_l1 (by omega) hk hkd', hm0]
  simp only [show (1 : ℕ) < 3 by decide, ↓reduceIte, show 3 - 1 - 1 = 1 by rfl, dimPoly_one_nat]
  rw [mul_comm, show kd + 1 = 1 + kd by omega,
    show (k : ℤ) - 2 * ↑(4 * m) - 2 + ↑kd = (k : ℤ) - 8 * m - 2 + kd by push_cast; ring]

theorem card_nodalIndexSet_dim3_l2 {m k : ℕ} (hk : 8 * m + 1 ≤ k) :
    ∑ kd ∈ Finset.range (maxNormalOrder 3 m 2 + 1),
      (nodalIndexSet 3 m k (canonFace 3 2) kd).card = dof3FaceNat m k := by
  have hm2 : maxNormalOrder 3 m 2 = m := by simp [maxNormalOrder]
  have hm1 : maxNormalOrder 3 m 1 = 2 * m := by simp [maxNormalOrder]; ring
  have hz : (∑ kd ∈ Finset.range (m + 1), ((nodalIndexSet 3 m k (canonFace 3 2) kd).card : ℤ)) =
      dof3Face m k := by
    have hterm : ∀ kd ∈ Finset.range (m + 1),
        ((nodalIndexSet 3 m k (canonFace 3 2) kd).card : ℤ) =
          (dimPoly 2 ((k : ℤ) - 6 * m - 3 + 2 * kd) : ℤ) - 3 * dimPoly 2 ((kd : ℤ) - 2) :=
        fun kd hkd ↦ by
      have hkd' : kd ≤ maxNormalOrder 3 m 2 := by
        rw [hm2]; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hkd)
      rw [card_nodalIndexSet_canonFace_eq (by omega) hk hkd']
      simp only [show (2 : ℕ) < 3 by decide, ↓reduceIte, show 3 - 2 - 1 = 0 by rfl,
        dimPoly_zero_nat, mul_one]
      have hf := card_faceCore_l2 (n := 3) (m := m) (k := k) (kd := kd) (by omega) hk hkd'
      rw [hm1] at hf; simp only [Nat.cast_mul, Nat.cast_ofNat] at hf
      rw [hf, show (k : ℤ) - 3 * (2 * ↑m) - 3 + 2 * ↑kd = (k : ℤ) - 6 * m - 3 + 2 * kd by ring]
    have hc : ∀ N : ℕ, ∑ kd ∈ Finset.range (N + 1), (dimPoly 2 ((kd : ℤ) - 2) : ℤ) =
        dimPoly 3 ((N : ℤ) - 2) := fun N ↦ by
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, ih]; rcases N with _ | N
        · simp
        · rcases N with _ | N
          · simp [dimPoly_def]
          · rw [show ((N + 1 + 1 + 1 : ℕ) : ℤ) - 2 = ((N + 1 : ℕ) : ℤ) by push_cast; ring,
              show ((N + 1 + 1 : ℕ) : ℤ) - 2 = (N : ℤ) by push_cast; ring]
            norm_cast; simp only [dimPoly_natCast]
            rw [add_comm 3 (N + 1), add_comm 2 (N + 1), add_comm 3 N,
              show N + 1 + 3 = N + 4 by omega, show N + 1 + 2 = N + 3 by omega]
            exact (Nat.choose_succ_succ (N + 3) N).symm
    rw [dof3Face_def, Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, hc m]
  rw [hm2]; exact_mod_cast (hz.trans (dof3FaceNat_cast hk).symm)

theorem card_nodalIndexSet_dim3_l3 {m k : ℕ} (hk : 8 * m + 1 ≤ k) :
    (nodalIndexSet 3 m k (canonFace 3 3) 0).card = dof3TetNat m k := by
  have hsum := sum_level_card_nodalIndexSet_eq_dimPoly (n := 3) (m := m) hk
  rw [← dof3Total_eq_dimPoly hk] at hsum
  have h0 := card_nodalIndexSet_dim3_l0 hk; have h1 := card_nodalIndexSet_dim3_l1 hk
  have h2 := card_nodalIndexSet_dim3_l2 hk
  have hm3 : maxNormalOrder 3 m 3 = 0 := maxNormalOrder_self 3 m
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one] at hsum
  have hc1 : (3 + 1).choose (0 + 1) = 4 := by decide
  have hc2 : (3 + 1).choose (1 + 1) = 6 := by decide
  have hc3 : (3 + 1).choose (2 + 1) = 4 := by decide
  have hc4 : (3 + 1).choose (3 + 1) = 1 := by decide
  rw [hc1, hc2, hc3, hc4, h0, h1, h2, hm3, Finset.range_one, Finset.sum_singleton, one_mul] at hsum
  rw [dof3Total_def] at hsum; omega

theorem card_nodalIndexSet_dim4_l0 {m k : ℕ} (hk : 16 * m + 1 ≤ k) :
    ∑ kd ∈ Finset.range (maxNormalOrder 4 m 0 + 1),
      (nodalIndexSet 4 m k (canonFace 4 0) kd).card = dof4Vertex m := by
  have hm0 : maxNormalOrder 4 m 0 = 8 * m := by simp [maxNormalOrder]; ring
  rw [hm0, dof4Vertex_def, show (8 : ℤ) * m = ((8 * m : ℕ) : ℤ) by push_cast; ring,
    ← sum_range_dimPoly_natCast 3 (8 * m)]
  refine Finset.sum_congr rfl fun kd hkd ↦ ?_
  have hkd' : kd ≤ maxNormalOrder 4 m 0 := by
    rw [hm0]; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hkd)
  rw [card_nodalIndexSet_canonFace_eq (by omega) hk hkd', card_faceCore_l0, one_mul]
  simp only [show (0 : ℕ) < 4 by decide, ↓reduceIte, show 4 - 0 - 1 = 3 by rfl]

theorem card_nodalIndexSet_dim4_l1 {m k : ℕ} (hk : 16 * m + 1 ≤ k) :
    ∑ kd ∈ Finset.range (maxNormalOrder 4 m 1 + 1),
      (nodalIndexSet 4 m k (canonFace 4 1) kd).card = dof4Edge m k := by
  have hm1 : maxNormalOrder 4 m 1 = 4 * m := by simp [maxNormalOrder]; ring
  have hm0 : maxNormalOrder 4 m 0 = 8 * m := by simp [maxNormalOrder]; ring
  rw [hm1, dof4Edge_def]; refine Finset.sum_congr rfl fun kd hkd ↦ ?_
  have hkd' : kd ≤ maxNormalOrder 4 m 1 := by
    rw [hm1]; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hkd)
  rw [card_nodalIndexSet_canonFace_eq (by omega) hk hkd', card_faceCore_l1 (by omega) hk hkd', hm0]
  simp only [show (1 : ℕ) < 4 by decide, ↓reduceIte, show 4 - 1 - 1 = 2 by rfl]
  rw [show (k : ℤ) - 2 * ↑(8 * m) - 2 + ↑kd = (k : ℤ) - 16 * m - 2 + kd by push_cast; ring,
    mul_comm]

theorem card_nodalIndexSet_dim4_l2 {m k : ℕ} (hk : 16 * m + 1 ≤ k) :
    ∑ kd ∈ Finset.range (maxNormalOrder 4 m 2 + 1),
      (nodalIndexSet 4 m k (canonFace 4 2) kd).card = dof4FaceTriNat m k := by
  have hm2 : maxNormalOrder 4 m 2 = 2 * m := by simp [maxNormalOrder]; ring
  have hm1 : maxNormalOrder 4 m 1 = 4 * m := by simp [maxNormalOrder]; ring
  have hz :
      (∑ kd ∈ Finset.range (2 * m + 1), ((nodalIndexSet 4 m k (canonFace 4 2) kd).card : ℤ)) =
      dof4FaceTri m k := by
    have hterm : ∀ kd ∈ Finset.range (2 * m + 1),
        ((nodalIndexSet 4 m k (canonFace 4 2) kd).card : ℤ) =
          (dimPoly 1 kd : ℤ) * dimPoly 2 ((k : ℤ) - 12 * m - 3 + 2 * kd) -
            3 * dimPoly 1 kd * dimPoly 2 ((kd : ℤ) - 2) := fun kd hkd ↦ by
      have hkd' : kd ≤ maxNormalOrder 4 m 2 := by
        rw [hm2]; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hkd)
      rw [card_nodalIndexSet_canonFace_eq (by omega) hk hkd']
      simp only [show (2 : ℕ) < 4 by decide, ↓reduceIte, show 4 - 2 - 1 = 1 by rfl]
      have hf := card_faceCore_l2 (n := 4) (m := m) (k := k) (kd := kd) (by omega) hk hkd'
      rw [hm1] at hf; simp only [Nat.cast_mul, Nat.cast_ofNat] at hf; push_cast at hf ⊢
      rw [hf, show (k : ℤ) - 3 * (4 * ↑m) - 3 + 2 * ↑kd = (k : ℤ) - 12 * m - 3 + 2 * kd by ring]
      ring
    rw [dof4FaceTri_def, Finset.sum_congr rfl hterm]
  rw [hm2]; exact_mod_cast (hz.trans (dof4FaceTriNat_cast hk).symm)

theorem card_nodalIndexSet_dim4_l4 {m k : ℕ} (hk : 16 * m + 1 ≤ k) :
    (nodalIndexSet 4 m k (canonFace 4 4) 0).card = dof4SimplexNat m k := by
  have hz : ((nodalIndexSet 4 m k (canonFace 4 4) 0).card : ℤ) = dof4Simplex m k := by
    rw [card_nodalIndexSet_canonFace_eq (by omega) hk (by simp)]
    simp only [show ¬((4 : ℕ) < 4) by decide, ↓reduceIte, mul_one]
    exact card_faceCore_dim4_l4 hk
  exact_mod_cast hz.trans (dof4SimplexNat_cast hk).symm

theorem card_nodalIndexSet_dim4_l3 {m k : ℕ} (hk : 16 * m + 1 ≤ k) :
    ∑ kd ∈ Finset.range (maxNormalOrder 4 m 3 + 1),
      (nodalIndexSet 4 m k (canonFace 4 3) kd).card = dof4FaceTetNat m k := by
  have hsum := sum_level_card_nodalIndexSet_eq_dimPoly (n := 4) (m := m) hk
  rw [← dof4Total_eq_dimPoly hk] at hsum
  have h0 := card_nodalIndexSet_dim4_l0 hk; have h1 := card_nodalIndexSet_dim4_l1 hk
  have h2 := card_nodalIndexSet_dim4_l2 hk; have h4 := card_nodalIndexSet_dim4_l4 hk
  have hm4 : maxNormalOrder 4 m 4 = 0 := maxNormalOrder_self 4 m
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one] at hsum
  have hc1 : (4 + 1).choose (0 + 1) = 5 := by decide
  have hc2 : (4 + 1).choose (1 + 1) = 10 := by decide
  have hc3 : (4 + 1).choose (2 + 1) = 10 := by decide
  have hc4 : (4 + 1).choose (3 + 1) = 5 := by decide
  have hc5 : (4 + 1).choose (4 + 1) = 1 := by decide
  rw [hc1, hc2, hc3, hc4, hc5, h0, h1, h2, hm4, Finset.range_one, Finset.sum_singleton, h4,
    one_mul] at hsum
  rw [dof4Total_def] at hsum; omega

/-- Appendix A `(3, 3, 2)` benchmark (`k = 27`) matching all DOF counts and `4060`. -/
theorem benchmark_dim3_m3_k27 :
    dof3Vertex 3 = 455 ∧ dof3Edge 3 27 = 168 ∧ dof3FaceNat 3 27 = 218 ∧
      dof3TetNat 3 27 = 360 ∧ dof3Total 3 27 = 4060 ∧ dimPoly 3 27 = 4060 := by
  have hv : dof3Vertex 3 = 455 := by have := six_mul_dof3Vertex 3; norm_num at this; omega
  have he : dof3Edge 3 27 = 168 := by have := six_mul_dof3Edge 3 2; norm_num at this; omega
  have hf : dof3FaceNat 3 27 = 218 := by
    have h1 := six_mul_dof3Face 3 2; have h2 := dof3FaceNat_cast (m := 3) (k := 27) (by omega)
    norm_num at h1; omega
  have ht : dof3TetNat 3 27 = 360 := by
    have h1 := six_mul_dof3Tet 3 2; have h2 := dof3TetNat_cast (m := 3) (k := 27) (by omega)
    norm_num at h1; omega
  have htot : dof3Total 3 27 = 4060 := by rw [dof3Total_def, hv, he, hf, ht]
  have hdim : dimPoly 3 27 = 4060 := by
    have h3 : dof3Total 3 27 = dimPoly 3 27 := dof3Total_eq_dimPoly (m := 3) (k := 27) (by omega)
    omega
  exact ⟨hv, he, hf, ht, htot, hdim⟩

end Papers.arxiv_2202_05837

end
