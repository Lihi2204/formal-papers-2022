module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thang Pham, Steven Senger, Dung The Tran,
   "The Erdos-Falconer distance problem in the tree setting", arXiv:2203.10423 (v3),
   https://arxiv.org/abs/2203.10423. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2203_10423.Defs
public import Papers.arxiv_2203_10423.PinnedLemmas
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pinned Planar Trees over Prime Fields

This module proves the inductive two-set pinned-tree realization theorem and the main single-set
pinned-tree theorem over prime fields $\mathbb{Z}/p\mathbb{Z}$ from Pham–Senger–Tran
(`arXiv:2203.10423v3`). All inductive tree decompositions, disjoint set splittings, and
regime-bridging reductions are proved atop the prime-field non-isotropic isosceles triple corollary
`PlanarDistance.murphy_isoscelesTriples_prime_le` (via `Papers.«arxiv-2203.10423».PinnedLemmas`,
whose underlying pillar is
`FiniteFieldIncidence.murphy_petridis_pham_rudnev_stevens_nonzeroIsoscelesTriples`).
Because `lemma_2_2_medium_size_strong` establishes the two-set pinned nonzero distance bound for
all balanced subsets $E, H \subseteq (\mathbb{Z}/p\mathbb{Z})^2$ with $|E| = |H| \ge 5 p^{5/4}$
without any upper cardinality cap, the inductive tree theorem holds uniformly across all point-set
sizes $|E| = |H| \ge 5 \cdot 2^{16k} p^{5/4}$, yielding both the medium-size two-set theorem and
the full prime-field pinned-tree theorem across medium, intermediate, and large regimes
simultaneously.

## Main declarations

- `Papers.«arxiv-2203.10423».primePinnedDistConst`,
  `Papers.«arxiv-2203.10423».primePinnedDistConst_def`,
  `Papers.«arxiv-2203.10423».primePinnedDistConst_pos`: canonical positive constant from
  `lemma_2_2_medium_size_strong`.
- `Papers.«arxiv-2203.10423».exists_medium_subset_pinnedTreeEdgeLengthVectors_prime`,
  `Papers.«arxiv-2203.10423».theorem_3_1_medium_size`: for any finite tree $T$ with $k \ge 1$
  edges, any root $v$, any prime $p$, and any $E, H \subseteq (\mathbb{Z}/p\mathbb{Z})^2$ with
  $|E| = |H| \ge 5 \cdot 2^{16k} p^{5/4}$, there exists $E' \subseteq E$ of cardinality
  $|E'| \ge |E| / 2^{8k}$ such that every $x \in E'$ determines at least
  `primePinnedDistConst ^ k * p ^ k` (resp. $c p^k$) distinct pinned tree edge-length vectors with
  unpinned vertices in $H$.
- `Papers.«arxiv-2203.10423».exists_pinned_trees_prime`,
  `Papers.«arxiv-2203.10423».theorem_1_2_pinned_trees_prime`: for any finite tree $T$ with
  $k \ge 1$ edges, any root $v$, any prime $p$, and any $E \subseteq (\mathbb{Z}/p\mathbb{Z})^2$
  with $|E| \ge 5 \cdot 2^{16k} p^{5/4}$, there exists $E' \subseteq E$ of cardinality
  $|E'| \ge |E| / 2^{24k + 2}$ such that every $x \in E'$ determines at least
  `primePinnedDistConst ^ k * p ^ k` (resp. $c p^k$) distinct pinned tree edge-length vectors in
  $E$.

## Source correspondence

- `arXiv:2203.10423v3` (`main.tex`):
  - Theorem 3.1 (`\label{techP}`, lines 264–298): `primePinnedDistConst`,
    `exists_medium_subset_pinnedTreeEdgeLengthVectors_prime`, `theorem_3_1_medium_size`.
  - Theorem 1.2 (`\label{tree0}`, lines 122–124 and 306–309):
    `exists_pinned_trees_prime`, `theorem_1_2_pinned_trees_prime`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2203_10423

open PlanarDistance FiniteFieldIncidence

/-! ### 1. Arithmetic and Tree Degree Helpers -/

section Helpers

private lemma one_le_rpow_five_fourths {q : ℝ} (hq : 1 ≤ q) : 1 ≤ q ^ (5 / 4 : ℝ) :=
  Real.one_le_rpow hq (by positivity)

/-- In a finite tree with at least one edge, every vertex has positive degree. -/
private lemma one_le_degree_of_isTree {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree)
    (hk : 1 ≤ T.edgeFinset.card) (v : V) :
    1 ≤ T.degree v := by
  classical
  have hcardV : 2 ≤ Fintype.card V := by have := hT.card_edgeFinset; omega
  obtain ⟨w, hw⟩ := Fintype.exists_ne_of_one_lt_card (by omega) v
  obtain ⟨p, _⟩ := hT.connected.exists_isPath v w
  have hadj : T.Adj v p.snd := p.adj_snd (SimpleGraph.Walk.not_nil_of_ne hw.symm)
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  exact Finset.card_pos.mpr ⟨p.snd, (SimpleGraph.mem_neighborFinset T v p.snd).mpr hadj⟩

end Helpers

/-! ### 2. Inductive Pinned-Tree Realization Bounds over Prime Fields -/

section PrimeFieldPinnedTrees

/-- Canonical positive constant from `lemma_2_2_medium_size_strong`: over any prime field
$\mathbb{Z}/p\mathbb{Z}$, balanced subsets $E, H \subseteq (\mathbb{Z}/p\mathbb{Z})^2$ with
$5 p^{5/4} \le |E| = |H|$ satisfy $|\Delta^*_x(E)| \ge \mathrm{primePinnedDistConst} \cdot p$ for
at least $(|H| + 1) / 2^7$ pins $x \in H$. -/
noncomputable def primePinnedDistConst : ℝ :=
  lemma_2_2_medium_size_strong.choose

theorem primePinnedDistConst_def :
    primePinnedDistConst = lemma_2_2_medium_size_strong.choose := by
  rfl

/-- Positivity of `primePinnedDistConst`. -/
theorem primePinnedDistConst_pos : 0 < primePinnedDistConst :=
  lemma_2_2_medium_size_strong.choose_spec.1

/-- Inductive disjoint-set pinned-tree theorem over $\mathbb{Z}/p\mathbb{Z}$: when $E$ and $H$ are
disjoint subsets of $(\mathbb{Z}/p\mathbb{Z})^2$ of equal cardinality at least
$5 \cdot 2^{14k} p^{5/4}$, at least $|E| / 2^{7k}$ points of $E$ each determine at least
$(\mathrm{primePinnedDistConst} \cdot p)^k$ distinct pinned tree edge-length vectors with unpinned
vertices in $H$. -/
private theorem exists_subset_disjoint_medium_prime.{u}
    {p : ℕ} [Fact p.Prime] :
    ∀ k : ℕ, 1 ≤ k →
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj],
        T.IsTree → T.edgeFinset.card = k → ∀ (v : V),
        ∀ (E H : Finset (ZMod p × ZMod p)),
          Disjoint E H → E.card = H.card →
          5 * (2 : ℝ) ^ (14 * k) * (p : ℝ) ^ (5 / 4 : ℝ) ≤ (E.card : ℝ) →
          ∃ E' ⊆ E, (E.card : ℝ) / (2 : ℝ) ^ (7 * k) ≤ (E'.card : ℝ) ∧
            ∀ x ∈ E', (primePinnedDistConst * (p : ℝ)) ^ k ≤
              ((pinnedTreeEdgeLengthVectors T v x H).card : ℝ) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk V _ _ T _ hT hk_edges v E H hdisj hEH hcard
    set p54 : ℝ := (p : ℝ) ^ (5 / 4 : ℝ)
    have hc_pos : 0 < primePinnedDistConst := primePinnedDistConst_pos
    have hp_one : (1 : ℝ) ≤ (p : ℝ) := Nat.one_le_cast.mpr (Fact.out : p.Prime).pos
    have hp_pos : 0 < (p : ℝ) := by linarith
    have hp54_one : 1 ≤ p54 := one_le_rpow_five_fourths hp_one
    rcases eq_or_lt_of_le hk with rfl | hk2
    · -- Base case `k = 1`
      have hpow14 : (1 : ℝ) ≤ (2 : ℝ) ^ (14 * 1) := by norm_num
      have hE_lo : 5 * p54 ≤ (E.card : ℝ) := by nlinarith
      have hH_lo : 5 * (p : ℝ) ^ (5 / 4 : ℝ) ≤ (H.card : ℝ) := by
        have hH_eq : (H.card : ℝ) = (E.card : ℝ) := by exact_mod_cast hEH.symm
        change 5 * p54 ≤ (H.card : ℝ); linarith
      obtain ⟨E', hE'_sub, hE'_card, hE'_dist⟩ :=
        lemma_2_2_medium_size_strong.choose_spec.2 H E hEH.symm hH_lo
      rw [← primePinnedDistConst_def] at hE'_dist
      refine ⟨E', hE'_sub, ?_, ?_⟩
      · have hle : (E.card : ℝ) / (2 : ℝ) ^ (7 * 1) ≤ ((E.card : ℝ) + 1) / (2 : ℝ) ^ 7 := by
          norm_num; linarith
        exact hle.trans hE'_card
      · intro x hx
        rw [pow_one]
        refine (hE'_dist x hx).trans ?_
        exact_mod_cast card_pinnedNonzeroDistSet_le_card_pinnedTreeEdgeLengthVectors
          hT hk_edges v x H
    · -- Inductive step `2 ≤ k`
      have hdeg_pos : 1 ≤ T.degree v := one_le_degree_of_isTree hT (by omega) v
      rcases eq_or_lt_of_le hdeg_pos with hv1 | hv2
      · -- Case 1: `T.degree v = 1`
        have hv : T.degree v = 1 := hv1.symm
        have hncard : (T.neighborFinset v).card = 1 := by
          rwa [SimpleGraph.card_neighborFinset_eq_degree]
        obtain ⟨u, hu_singleton⟩ := Finset.card_eq_one.mp hncard
        have hvu : T.Adj v u := (SimpleGraph.mem_neighborFinset T v u).mp
          (hu_singleton ▸ Finset.mem_singleton_self u)
        let u₁ : {w : V | w ≠ v} := ⟨u, hvu.ne'⟩
        have hT₁ : (T.induce {w : V | w ≠ v}).IsTree :=
          isTree_induce_compl_of_degree_eq_one hT hv
        have hk₁ : (T.induce {w : V | w ≠ v}).edgeFinset.card = k - 1 := by
          have h := card_edgeFinset_induce_compl_of_degree_eq_one hT hv; omega
        let m : ℕ := H.card / 2
        obtain ⟨H₁, H₂, hH₁_sub, hH₂_sub, hdisj_H, hH₁_card, hH₂_card⟩ :=
          exists_disjoint_subsets_card H m m (by omega)
        have h2m : (E.card : ℝ) ≤ 2 * (m : ℝ) + 1 := by
          exact_mod_cast (show E.card ≤ 2 * m + 1 by omega)
        have hpow_split : (2 : ℝ) ^ (14 * k) = 16384 * (2 : ℝ) ^ (14 * (k - 1)) := by
          rw [show 14 * k = 14 + 14 * (k - 1) by omega, pow_add]; norm_num
        have hbase_one : 1 ≤ (2 : ℝ) ^ (14 * (k - 1)) * p54 :=
          one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hp54_one
        have hm_thresh : 5 * (2 : ℝ) ^ (14 * (k - 1)) * p54 ≤ (m : ℝ) := by
          rw [hpow_split] at hcard; linarith
        obtain ⟨H₂', hH₂'_sub, hH₂'_card, hH₂'_vec⟩ :=
          ih (k - 1) (by omega) (by omega) (T.induce {w : V | w ≠ v}) hT₁ hk₁ u₁ H₂ H₁
            hdisj_H.symm (hH₂_card.trans hH₁_card.symm) (by rwa [hH₂_card])
        rw [hH₂_card] at hH₂'_card
        have hm_med : 5 * (2 : ℝ) ^ (7 * (k - 1)) * p54 ≤ (m : ℝ) := by
          have hpow_le : (2 : ℝ) ^ (7 * (k - 1)) ≤ (2 : ℝ) ^ (14 * (k - 1)) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          nlinarith
        have hH₂'_lo : 5 * (p : ℝ) ^ (5 / 4 : ℝ) ≤ (H₂'.card : ℝ) := by
          have hdiv : 5 * p54 ≤ (m : ℝ) / (2 : ℝ) ^ (7 * (k - 1)) := by
            rw [le_div_iff₀ (by positivity)]; linarith
          exact hdiv.trans hH₂'_card
        have hr_pos : 1 ≤ H₂'.card := by
          have h5 : (5 : ℝ) ≤ (H₂'.card : ℝ) := by
            change 5 * p54 ≤ (H₂'.card : ℝ) at hH₂'_lo; linarith
          exact_mod_cast (by linarith : (1 : ℝ) ≤ (H₂'.card : ℝ))
        have hr_le_m : H₂'.card ≤ m := (Finset.card_le_card hH₂'_sub).trans_eq hH₂_card
        let s : ℕ := E.card / H₂'.card
        have hs_ge_two : 2 ≤ s := (Nat.le_div_iff_mul_le hr_pos).mpr (by omega)
        obtain ⟨G, hG_sub, hG_card, hG_disj⟩ :=
          exists_disjoint_family_card E s H₂'.card (Nat.div_mul_le_self _ _)
        have hexG' : ∀ j : Fin s, ∃ G' ⊆ G j,
            ((H₂'.card : ℝ) + 1) / (2 : ℝ) ^ 7 ≤ (G'.card : ℝ) ∧
              ∀ x ∈ G', primePinnedDistConst * (p : ℝ) ≤
                ((pinnedNonzeroDistSet x H₂').card : ℝ) := by
          intro j
          obtain ⟨G', hsub, hcard', hdist'⟩ :=
            lemma_2_2_medium_size_strong.choose_spec.2 H₂' (G j) (hG_card j).symm hH₂'_lo
          rw [← primePinnedDistConst_def] at hdist'
          rw [hG_card j] at hcard'
          exact ⟨G', hsub, hcard', hdist'⟩
        let G' : Fin s → Finset (ZMod p × ZMod p) := fun j ↦ (hexG' j).choose
        have hG'_sub : ∀ j, G' j ⊆ G j := fun j ↦ (hexG' j).choose_spec.1
        have hG'_card : ∀ j, ((H₂'.card : ℝ) + 1) / (2 : ℝ) ^ 7 ≤ ((G' j).card : ℝ) :=
          fun j ↦ (hexG' j).choose_spec.2.1
        have hG'_dist : ∀ j, ∀ x ∈ G' j,
            primePinnedDistConst * (p : ℝ) ≤ ((pinnedNonzeroDistSet x H₂').card : ℝ) :=
          fun j ↦ (hexG' j).choose_spec.2.2
        let E' : Finset (ZMod p × ZMod p) := Finset.univ.biUnion G'
        have hE'_sub : E' ⊆ E :=
          Finset.biUnion_subset.mpr fun j _ ↦ (hG'_sub j).trans (hG_sub j)
        refine ⟨E', hE'_sub, ?_, ?_⟩
        · have hdisj_G' : ((Finset.univ : Finset (Fin s)) : Set (Fin s)).PairwiseDisjoint G' :=
            fun i _ j _ hij ↦ (hG_disj hij).mono (hG'_sub i) (hG'_sub j)
          have hcard_biUnion : (E'.card : ℝ) = ∑ j : Fin s, ((G' j).card : ℝ) := by
            rw [Finset.card_biUnion hdisj_G']; push_cast; rfl
          have hsum_ge : (s : ℝ) * (((H₂'.card : ℝ) + 1) / (2 : ℝ) ^ 7) ≤ (E'.card : ℝ) := by
            rw [hcard_biUnion]
            simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin s)))
              fun j _ ↦ hG'_card j
          have hP_one : (1 : ℝ) ≤ (2 : ℝ) ^ (7 * (k - 1)) := one_le_pow₀ (by norm_num)
          have hE_le_H₂' :
              (E.card : ℝ) / (2 * (2 : ℝ) ^ (7 * (k - 1))) ≤ (H₂'.card : ℝ) + 1 := by
            have hdiv : (E.card : ℝ) / (2 * (2 : ℝ) ^ (7 * (k - 1))) ≤
                (m : ℝ) / (2 : ℝ) ^ (7 * (k - 1)) + 1 := by
              rw [div_le_iff₀ (by positivity)]
              have hmul : ((m : ℝ) / (2 : ℝ) ^ (7 * (k - 1)) + 1) *
                  (2 * (2 : ℝ) ^ (7 * (k - 1))) = 2 * (m : ℝ) + 2 * (2 : ℝ) ^ (7 * (k - 1)) := by
                field_simp
              linarith
            linarith
          have hstep_div :
              (E.card : ℝ) / (2 * (2 : ℝ) ^ (7 * k)) ≤ ((H₂'.card : ℝ) + 1) / (2 : ℝ) ^ 7 := by
            have hpow7 :
                2 * (2 : ℝ) ^ (7 * (k - 1)) * (2 : ℝ) ^ 7 = 2 * (2 : ℝ) ^ (7 * k) := by
              rw [mul_assoc, ← pow_add, show 7 * (k - 1) + 7 = 7 * k by omega]
            rw [← hpow7, ← div_div]
            exact div_le_div_of_nonneg_right hE_le_H₂' (by positivity)
          have hs_real : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_ge_two
          have hnonneg : 0 ≤ (E.card : ℝ) / (2 * (2 : ℝ) ^ (7 * k)) :=
            div_nonneg (Nat.cast_nonneg _) (by positivity)
          calc
            (E.card : ℝ) / (2 : ℝ) ^ (7 * k)
              = 2 * ((E.card : ℝ) / (2 * (2 : ℝ) ^ (7 * k))) := by ring
            _ ≤ (s : ℝ) * ((E.card : ℝ) / (2 * (2 : ℝ) ^ (7 * k))) :=
                mul_le_mul_of_nonneg_right hs_real hnonneg
            _ ≤ (s : ℝ) * (((H₂'.card : ℝ) + 1) / (2 : ℝ) ^ 7) :=
                mul_le_mul_of_nonneg_left hstep_div (Nat.cast_nonneg _)
            _ ≤ (E'.card : ℝ) := hsum_ge
        · intro x hx
          obtain ⟨j, -, hxj⟩ := Finset.mem_biUnion.mp hx
          have hxE : x ∈ E := hE'_sub hx
          have hx_not_H₁ : x ∉ H₁ :=
            fun hx₁ ↦ Finset.disjoint_left.mp hdisj hxE (hH₁_sub hx₁)
          let m_vec : ℕ := ⌈(primePinnedDistConst * (p : ℝ)) ^ (k - 1)⌉₊
          have hm_vec : ∀ y ∈ H₂',
              m_vec ≤ (pinnedTreeEdgeLengthVectors
                (T.induce {w : V | w ≠ v}) u₁ y H₁).card :=
            fun y hy ↦ Nat.ceil_le.mpr (hH₂'_vec y hy)
          have hglue_nat :
              (pinnedNonzeroDistSet x H₂').card * m_vec ≤
                (pinnedTreeEdgeLengthVectors T v x H).card :=
            (card_pinnedTreeEdgeLengthVectors_ge_of_degree_eq_one hvu hH₂'_sub
              hx_not_H₁ hm_vec).trans
              (Finset.card_le_card (pinnedTreeEdgeLengthVectors_mono T v x
                (Finset.union_subset hH₁_sub hH₂_sub)))
          have hglue_real :
              ((pinnedNonzeroDistSet x H₂').card : ℝ) * (m_vec : ℝ) ≤
                ((pinnedTreeEdgeLengthVectors T v x H).card : ℝ) := by
            exact_mod_cast hglue_nat
          have hprod :
              (primePinnedDistConst * (p : ℝ)) ^ k ≤
                ((pinnedNonzeroDistSet x H₂').card : ℝ) * (m_vec : ℝ) := by
            rw [show k = 1 + (k - 1) by omega, pow_add, pow_one]
            exact mul_le_mul (hG'_dist j x hxj) (Nat.le_ceil _)
              (by positivity) (Nat.cast_nonneg _)
          exact hprod.trans hglue_real
      · -- Case 2: `2 ≤ T.degree v`
        obtain ⟨S₁, S₂, hv₁, hv₂, huniv, hinter, hT₁, hT₂, hk₁_pos, hk₂_pos, hk_sum, -⟩ :=
          exists_tree_partition_of_two_le_degree hT hv2
        set k₁ := (T.induce (S₁ : Set V)).edgeFinset.card
        set k₂ := (T.induce (S₂ : Set V)).edgeFinset.card
        have hk_sum' : k₁ + k₂ = k := hk_sum.trans hk_edges
        have hn_ge_two : 2 ≤ E.card := by
          have : (2 : ℝ) ≤ 5 * (2 : ℝ) ^ (14 * k) * p54 := by
            have h14 : (1 : ℝ) ≤ (2 : ℝ) ^ (14 * k) := one_le_pow₀ (by norm_num)
            nlinarith
          exact_mod_cast this.trans hcard
        have hhalf : ∀ (A : Finset (ZMod p × ZMod p)), A ⊆ E → E.card / 2 ≤ A.card →
            A.card ≤ E.card - E.card / 2 →
            ∃ A'' ⊆ A, (A.card : ℝ) / (2 : ℝ) ^ (7 * k) ≤ (A''.card : ℝ) ∧
              ∀ x ∈ A'', (primePinnedDistConst * (p : ℝ)) ^ k ≤
                ((pinnedTreeEdgeLengthVectors T v x H).card : ℝ) := by
          intro A hA_sub hA_lo hA_hi
          have hA_le_H : A.card ≤ H.card := by omega
          obtain ⟨H₁, hH₁_mem⟩ := Finset.powersetCard_nonempty.mpr hA_le_H
          obtain ⟨hH₁_sub, hH₁_card⟩ := Finset.mem_powersetCard.mp hH₁_mem
          let H₂ := H \ H₁
          have hH₂_sub : H₂ ⊆ H := Finset.sdiff_subset
          have hdisj_H₁₂ : Disjoint H₁ H₂ := disjoint_sdiff_self_right
          have hH₂_card_ge : E.card / 2 ≤ H₂.card := by
            rw [Finset.card_sdiff_of_subset hH₁_sub, hH₁_card]
            omega
          have h2A : (E.card : ℝ) ≤ 2 * (A.card : ℝ) + 1 := by
            have : E.card ≤ 2 * A.card + 1 := by omega
            exact_mod_cast this
          have hA_thresh : 5 * (2 : ℝ) ^ (14 * k₁) * p54 ≤ (A.card : ℝ) := by
            have hpow : 16384 * (2 : ℝ) ^ (14 * k₁) ≤ (2 : ℝ) ^ (14 * k) := by
              rw [show (16384 : ℝ) = (2 : ℝ) ^ 14 by norm_num, ← pow_add]
              exact pow_le_pow_right₀ (by norm_num) (by omega)
            have h1 : 1 ≤ (2 : ℝ) ^ (14 * k₁) * p54 :=
              one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hp54_one
            nlinarith
          obtain ⟨A', hA'_sub, hA'_card, hA'_vec⟩ :=
            ih k₁ (by omega) hk₁_pos (T.induce (S₁ : Set V)) hT₁ rfl ⟨v, hv₁⟩ A H₁
              (hdisj.mono hA_sub hH₁_sub) hH₁_card.symm hA_thresh
          let r : ℕ := min A'.card H₂.card
          have hr_ge : (A.card : ℝ) / (2 : ℝ) ^ (7 * k₁) ≤ (r : ℝ) := by
            rw [Nat.cast_min]
            refine le_min hA'_card ?_
            have hA_le_2H₂ : (A.card : ℝ) ≤ 2 * (H₂.card : ℝ) := by
              have : A.card ≤ 2 * H₂.card := by omega
              exact_mod_cast this
            have hpow7 : (2 : ℝ) ≤ (2 : ℝ) ^ (7 * k₁) := by
              have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 1 ≤ 7 * k₁)
              linarith
            calc
              (A.card : ℝ) / (2 : ℝ) ^ (7 * k₁) ≤ (A.card : ℝ) / 2 :=
                div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num) hpow7
              _ ≤ (H₂.card : ℝ) := by linarith
          have hr_thresh : 5 * (2 : ℝ) ^ (14 * k₂) * p54 ≤ (r : ℝ) := by
            have hpow : 128 * (2 : ℝ) ^ (7 * k₁) * (2 : ℝ) ^ (14 * k₂) ≤ (2 : ℝ) ^ (14 * k) := by
              rw [show (128 : ℝ) = (2 : ℝ) ^ 7 by norm_num, ← pow_add, ← pow_add]
              exact pow_le_pow_right₀ (by norm_num) (by omega)
            have h1 : 1 ≤ (2 : ℝ) ^ (7 * k₁) * ((2 : ℝ) ^ (14 * k₂) * p54) :=
              one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
                (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hp54_one)
            have hdiv : 5 * (2 : ℝ) ^ (14 * k₂) * p54 ≤ (A.card : ℝ) / (2 : ℝ) ^ (7 * k₁) := by
              rw [le_div_iff₀ (by positivity)]
              nlinarith
            exact hdiv.trans hr_ge
          obtain ⟨A_star, hA_star_mem⟩ := Finset.powersetCard_nonempty.mpr (Nat.min_le_left _ _)
          obtain ⟨hA_star_sub, hA_star_card⟩ := Finset.mem_powersetCard.mp hA_star_mem
          obtain ⟨H₂', hH₂'_mem⟩ := Finset.powersetCard_nonempty.mpr (Nat.min_le_right _ _)
          obtain ⟨hH₂'_sub, hH₂'_card⟩ := Finset.mem_powersetCard.mp hH₂'_mem
          obtain ⟨A'', hA''_sub, hA''_card, hA''_vec⟩ :=
            ih k₂ (by omega) hk₂_pos (T.induce (S₂ : Set V)) hT₂ rfl ⟨v, hv₂⟩ A_star H₂'
              (hdisj.mono (hA_star_sub.trans (hA'_sub.trans hA_sub)) (hH₂'_sub.trans hH₂_sub))
              (hA_star_card.trans hH₂'_card.symm) (by rwa [hA_star_card])
          refine ⟨A'', hA''_sub.trans (hA_star_sub.trans hA'_sub), ?_, ?_⟩
          · rw [hA_star_card] at hA''_card
            calc
              (A.card : ℝ) / (2 : ℝ) ^ (7 * k)
                = ((A.card : ℝ) / (2 : ℝ) ^ (7 * k₁)) / (2 : ℝ) ^ (7 * k₂) := by
                  rw [div_div, ← pow_add, show 7 * k₁ + 7 * k₂ = 7 * k by omega]
              _ ≤ (r : ℝ) / (2 : ℝ) ^ (7 * k₂) :=
                  div_le_div_of_nonneg_right hr_ge (by positivity)
              _ ≤ (A''.card : ℝ) := hA''_card
          · intro x hx
            have hx₁ : x ∈ A' := hA_star_sub (hA''_sub hx)
            have hpart_nat :
                (pinnedTreeEdgeLengthVectors (T.induce (S₁ : Set V)) ⟨v, hv₁⟩ x H₁).card *
                  (pinnedTreeEdgeLengthVectors (T.induce (S₂ : Set V)) ⟨v, hv₂⟩ x H₂').card ≤
                  (pinnedTreeEdgeLengthVectors T v x H).card :=
              (card_pinnedTreeEdgeLengthVectors_ge_of_partition hv₁ hv₂ huniv hinter
                (hdisj_H₁₂.mono_right hH₂'_sub) x).trans
                (Finset.card_le_card (pinnedTreeEdgeLengthVectors_mono T v x
                  (Finset.union_subset hH₁_sub (hH₂'_sub.trans hH₂_sub))))
            have hpart_real :
                ((pinnedTreeEdgeLengthVectors (T.induce (S₁ : Set V)) ⟨v, hv₁⟩ x H₁).card : ℝ) *
                  ((pinnedTreeEdgeLengthVectors (T.induce (S₂ : Set V))
                    ⟨v, hv₂⟩ x H₂').card : ℝ) ≤
                  ((pinnedTreeEdgeLengthVectors T v x H).card : ℝ) := by
              exact_mod_cast hpart_nat
            calc
              (primePinnedDistConst * (p : ℝ)) ^ k
                = (primePinnedDistConst * (p : ℝ)) ^ k₁ *
                    (primePinnedDistConst * (p : ℝ)) ^ k₂ := by
                  rw [← hk_sum', pow_add]
              _ ≤ ((pinnedTreeEdgeLengthVectors (T.induce (S₁ : Set V)) ⟨v, hv₁⟩ x H₁).card : ℝ) *
                    ((pinnedTreeEdgeLengthVectors (T.induce (S₂ : Set V))
                      ⟨v, hv₂⟩ x H₂').card : ℝ) :=
                  mul_le_mul (hA'_vec x hx₁) (hA''_vec x hx) (by positivity) (Nat.cast_nonneg _)
              _ ≤ ((pinnedTreeEdgeLengthVectors T v x H).card : ℝ) := hpart_real
        obtain ⟨E₁, hE₁_mem⟩ := Finset.powersetCard_nonempty.mpr (Nat.div_le_self E.card 2)
        obtain ⟨hE₁_sub, hE₁_card⟩ := Finset.mem_powersetCard.mp hE₁_mem
        let E₂ := E \ E₁
        have hE₂_sub : E₂ ⊆ E := Finset.sdiff_subset
        have hE₂_card : E₂.card = E.card - E.card / 2 := by
          rw [Finset.card_sdiff_of_subset hE₁_sub, hE₁_card]
        obtain ⟨E₁'', hE₁''_sub, hE₁''_card, hE₁''_vec⟩ :=
          hhalf E₁ hE₁_sub (by omega) (by omega)
        obtain ⟨E₂'', hE₂''_sub, hE₂''_card, hE₂''_vec⟩ :=
          hhalf E₂ hE₂_sub (by omega) (by omega)
        refine ⟨E₁'' ∪ E₂'', Finset.union_subset (hE₁''_sub.trans hE₁_sub)
          (hE₂''_sub.trans hE₂_sub), ?_, ?_⟩
        · have hdisj'' : Disjoint E₁'' E₂'' :=
            disjoint_sdiff_self_right.mono hE₁''_sub hE₂''_sub
          have hcard_union : ((E₁'' ∪ E₂'').card : ℝ) = (E₁''.card : ℝ) + (E₂''.card : ℝ) := by
            rw [Finset.card_union_of_disjoint hdisj'']; push_cast; rfl
          have hsum_E : (E₁.card : ℝ) + (E₂.card : ℝ) = (E.card : ℝ) := by
            have : E₁.card + E₂.card = E.card := by omega
            exact_mod_cast this
          rw [hcard_union]
          calc
            (E.card : ℝ) / (2 : ℝ) ^ (7 * k)
              = (E₁.card : ℝ) / (2 : ℝ) ^ (7 * k) + (E₂.card : ℝ) / (2 : ℝ) ^ (7 * k) := by
                rw [← add_div, hsum_E]
            _ ≤ (E₁''.card : ℝ) + (E₂''.card : ℝ) := add_le_add hE₁''_card hE₂''_card
        · intro x hx
          rcases Finset.mem_union.mp hx with hx₁ | hx₂
          · exact hE₁''_vec x hx₁
          · exact hE₂''_vec x hx₂

/-- Explicit-constant two-set pinned-tree theorem over prime fields $\mathbb{Z}/p\mathbb{Z}$:
for any finite tree $T$ with $k \ge 1$ edges, root $v$, prime $p$, and balanced subsets
$E, H \subseteq (\mathbb{Z}/p\mathbb{Z})^2$ with $|E| = |H| \ge 5 \cdot 2^{16k} p^{5/4}$, at least
$|E| / 2^{8k}$ points $x \in E$ each determine at least $\mathrm{primePinnedDistConst}^k p^k$
distinct pinned tree edge-length vectors with unpinned vertices in $H$. -/
theorem exists_medium_subset_pinnedTreeEdgeLengthVectors_prime
    {V : Type*} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj]
    (hT : T.IsTree) {k : ℕ} (hk : 1 ≤ k) (hk_edges : T.edgeFinset.card = k) (v : V)
    (p : ℕ) [Fact p.Prime] (E H : Finset (ZMod p × ZMod p)) (hEH : E.card = H.card)
    (hcard : 5 * (2 : ℝ) ^ (16 * k) * (p : ℝ) ^ (5 / 4 : ℝ) ≤ (E.card : ℝ)) :
    ∃ E' ⊆ E, (E.card : ℝ) / (2 : ℝ) ^ (8 * k) ≤ (E'.card : ℝ) ∧
      ∀ x ∈ E', primePinnedDistConst ^ k * (p : ℝ) ^ k ≤
        ((pinnedTreeEdgeLengthVectors T v x H).card : ℝ) := by
  set p54 : ℝ := (p : ℝ) ^ (5 / 4 : ℝ)
  have hp_one : (1 : ℝ) ≤ (p : ℝ) := Nat.one_le_cast.mpr (Fact.out : p.Prime).pos
  have hp54_one : 1 ≤ p54 := one_le_rpow_five_fourths hp_one
  have hbase_one : 1 ≤ (2 : ℝ) ^ (14 * k) * p54 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hp54_one
  have hpow_14_16 : 4 * (2 : ℝ) ^ (14 * k) ≤ (2 : ℝ) ^ (16 * k) := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hn_ge_two : 2 ≤ E.card := by
    have : (20 : ℝ) ≤ (E.card : ℝ) := by nlinarith
    exact_mod_cast (by linarith : (2 : ℝ) ≤ (E.card : ℝ))
  let m : ℕ := E.card / 2
  have hm_thresh : 5 * (2 : ℝ) ^ (14 * k) * p54 ≤ (m : ℝ) := by
    have h2m : (E.card : ℝ) ≤ 2 * (m : ℝ) + 1 := by
      have : E.card ≤ 2 * m + 1 := by omega
      exact_mod_cast this
    nlinarith
  obtain ⟨E₁, E₂, hE₁_sub, hE₂_sub, hdisj_E, hE₁_card, hE₂_card⟩ :=
    exists_disjoint_subsets_card E m m (by omega)
  have hpiece : ∀ (A : Finset (ZMod p × ZMod p)), A.card = m →
      ∃ A' ⊆ A, (m : ℝ) / (2 : ℝ) ^ (7 * k) ≤ (A'.card : ℝ) ∧
        ∀ x ∈ A', primePinnedDistConst ^ k * (p : ℝ) ^ k ≤
          ((pinnedTreeEdgeLengthVectors T v x H).card : ℝ) := by
    intro A hA_card
    have hsdiff_card : m ≤ (H \ A).card := by
      have hadd := Finset.card_sdiff_add_card_inter H A
      have hinter_le : (H ∩ A).card ≤ A.card := Finset.card_le_card Finset.inter_subset_right
      omega
    obtain ⟨HA, hHA_mem⟩ := Finset.powersetCard_nonempty.mpr hsdiff_card
    obtain ⟨hHA_sub, hHA_card⟩ := Finset.mem_powersetCard.mp hHA_mem
    have hdisj_AHA : Disjoint A HA := Disjoint.mono_right hHA_sub disjoint_sdiff_self_right
    obtain ⟨A', hA'_sub, hA'_card, hA'_vec⟩ :=
      exists_subset_disjoint_medium_prime k hk T hT hk_edges v A HA
        hdisj_AHA (hA_card.trans hHA_card.symm) (by rwa [hA_card])
    rw [hA_card] at hA'_card
    refine ⟨A', hA'_sub, hA'_card, fun x hx ↦ ?_⟩
    rw [← mul_pow]
    exact (hA'_vec x hx).trans (Nat.cast_le.mpr (Finset.card_le_card
      (pinnedTreeEdgeLengthVectors_mono T v x (hHA_sub.trans Finset.sdiff_subset))))
  obtain ⟨E₁', hE₁'_sub, hE₁'_card, hE₁'_vec⟩ := hpiece E₁ hE₁_card
  obtain ⟨E₂', hE₂'_sub, hE₂'_card, hE₂'_vec⟩ := hpiece E₂ hE₂_card
  refine ⟨E₁' ∪ E₂', Finset.union_subset (hE₁'_sub.trans hE₁_sub) (hE₂'_sub.trans hE₂_sub),
    ?_, ?_⟩
  · have hdisj' : Disjoint E₁' E₂' := hdisj_E.mono hE₁'_sub hE₂'_sub
    have hcard_union : ((E₁' ∪ E₂').card : ℝ) = (E₁'.card : ℝ) + (E₂'.card : ℝ) := by
      rw [Finset.card_union_of_disjoint hdisj']; push_cast; rfl
    have h4m : (E.card : ℝ) ≤ 4 * (m : ℝ) := by
      have : E.card ≤ 4 * m := by omega
      exact_mod_cast this
    have hpow_8_7 : 2 * (2 : ℝ) ^ (7 * k) ≤ (2 : ℝ) ^ (8 * k) := by
      rw [show (2 : ℝ) * (2 : ℝ) ^ (7 * k) = (2 : ℝ) ^ (1 + 7 * k) by rw [pow_add, pow_one]]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    rw [hcard_union]
    calc
      (E.card : ℝ) / (2 : ℝ) ^ (8 * k) ≤ (E.card : ℝ) / (2 * (2 : ℝ) ^ (7 * k)) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hpow_8_7
      _ ≤ 4 * (m : ℝ) / (2 * (2 : ℝ) ^ (7 * k)) :=
        div_le_div_of_nonneg_right h4m (by positivity)
      _ = (m : ℝ) / (2 : ℝ) ^ (7 * k) + (m : ℝ) / (2 : ℝ) ^ (7 * k) := by ring
      _ ≤ (E₁'.card : ℝ) + (E₂'.card : ℝ) := add_le_add hE₁'_card hE₂'_card
  · intro x hx
    rcases Finset.mem_union.mp hx with hx₁ | hx₂
    · exact hE₁'_vec x hx₁
    · exact hE₂'_vec x hx₂

/-- Two-set pinned-tree realization theorem over prime fields $\mathbb{Z}/p\mathbb{Z}$: for every
$k \ge 1$, there exists $c > 0$ depending only on $k$ such that for any finite tree $T$ with $k$
edges, root $v$, prime $p$, and balanced subsets $E, H \subseteq (\mathbb{Z}/p\mathbb{Z})^2$ with
$|E| = |H| \ge 5 \cdot 2^{16k} p^{5/4}$ (including in particular the medium-size range
$5 \cdot 2^{16k} p^{5/4} \le |E| = |H| \le p^{4/3}$), at least $|E| / 2^{8k}$ points $x \in E$ each
determine at least $c p^k$ distinct pinned tree edge-length vectors with unpinned vertices in
$H$. -/
theorem theorem_3_1_medium_size.{u} {k : ℕ} (hk : 1 ≤ k) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj],
        T.IsTree → T.edgeFinset.card = k → ∀ (v : V),
        ∀ (p : ℕ) [Fact p.Prime] (E H : Finset (ZMod p × ZMod p)),
          E.card = H.card →
          5 * (2 : ℝ) ^ (16 * k) * (p : ℝ) ^ (5 / 4 : ℝ) ≤ (E.card : ℝ) →
          ∃ E' ⊆ E, (E.card : ℝ) / (2 : ℝ) ^ (8 * k) ≤ (E'.card : ℝ) ∧
            ∀ x ∈ E', c * (p : ℝ) ^ k ≤
              ((pinnedTreeEdgeLengthVectors T v x H).card : ℝ) :=
  ⟨primePinnedDistConst ^ k, pow_pos primePinnedDistConst_pos k,
    fun T _ hT hk_edges v p _ E H hEH hcard ↦
      exists_medium_subset_pinnedTreeEdgeLengthVectors_prime
        T hT hk hk_edges v p E H hEH hcard⟩

/-- Explicit-constant single-set pinned-tree theorem over prime fields $\mathbb{Z}/p\mathbb{Z}$:
for any finite tree $T$ with $k \ge 1$ edges, root $v$, prime $p$, and subset
$E \subseteq (\mathbb{Z}/p\mathbb{Z})^2$ with $|E| \ge 5 \cdot 2^{16k} p^{5/4}$, there exists
$E' \subseteq E$ with $|E'| \ge |E| / 2^{24k + 2}$ such that every $x \in E'$ determines at least
$\mathrm{primePinnedDistConst}^k p^k$ distinct pinned tree edge-length vectors in $E$. -/
theorem exists_pinned_trees_prime
    {V : Type*} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj]
    (hT : T.IsTree) {k : ℕ} (hk : 1 ≤ k) (hk_edges : T.edgeFinset.card = k) (v : V)
    (p : ℕ) [Fact p.Prime] (E : Finset (ZMod p × ZMod p))
    (hcard : 5 * (2 : ℝ) ^ (16 * k) * (p : ℝ) ^ (5 / 4 : ℝ) ≤ (E.card : ℝ)) :
    ∃ E' ⊆ E, (E.card : ℝ) / (2 : ℝ) ^ (24 * k + 2) ≤ (E'.card : ℝ) ∧
      ∀ x ∈ E', primePinnedDistConst ^ k * (p : ℝ) ^ k ≤
        ((pinnedTreeEdgeLengthVectors T v x E).card : ℝ) := by
  obtain ⟨E', hE'_sub, hE'_card, hE'_vec⟩ :=
    exists_medium_subset_pinnedTreeEdgeLengthVectors_prime T hT hk hk_edges v p E E rfl hcard
  have hpow : (2 : ℝ) ^ (8 * k) ≤ (2 : ℝ) ^ (24 * k + 2) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  refine ⟨E', hE'_sub, ?_, hE'_vec⟩
  exact (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hpow).trans hE'_card

/-- Main prime-field pinned-tree theorem: for every $k \ge 1$, there exists $c > 0$ depending only
on $k$ such that for any finite tree $T$ with $k$ edges, root $v$, prime $p$, and point set
$E \subseteq (\mathbb{Z}/p\mathbb{Z})^2$ with $|E| \ge 5 \cdot 2^{16k} p^{5/4}$, there exists a
subset $E' \subseteq E$ with $|E'| \ge |E| / 2^{24k + 2}$ such that every $x \in E'$ determines at
least $c p^k$ distinct pinned tree edge-length vectors in $E$. -/
theorem theorem_1_2_pinned_trees_prime.{u} {k : ℕ} (hk : 1 ≤ k) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj],
        T.IsTree → T.edgeFinset.card = k → ∀ (v : V),
        ∀ (p : ℕ) [Fact p.Prime] (E : Finset (ZMod p × ZMod p)),
          5 * (2 : ℝ) ^ (16 * k) * (p : ℝ) ^ (5 / 4 : ℝ) ≤ (E.card : ℝ) →
          ∃ E' ⊆ E, (E.card : ℝ) / (2 : ℝ) ^ (24 * k + 2) ≤ (E'.card : ℝ) ∧
            ∀ x ∈ E', c * (p : ℝ) ^ k ≤
              ((pinnedTreeEdgeLengthVectors T v x E).card : ℝ) :=
  ⟨primePinnedDistConst ^ k, pow_pos primePinnedDistConst_pos k,
    fun T _ hT hk_edges v p _ E hcard ↦
      exists_pinned_trees_prime T hT hk hk_edges v p E hcard⟩

end PrimeFieldPinnedTrees

end Papers.arxiv_2203_10423

end
