module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jia-Bao Liu, Yan Bao, and Wu-Ting Zheng, "Analyses of Some Structural Properties on a Class of
Hierarchical Scale-free Networks", arXiv:2203.12361 (v1, 2022), https://arxiv.org/abs/2203.12361v1,
DOI: 10.1142/S0218348X22501365. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
statements, and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.ClusteringCoefficient
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.Order.Basic
public import Papers.arxiv_2203_12361.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Local and Network Clustering Coefficients of Hierarchical Scale-Free Networks

This module formalizes Section 3.4 (`\label{sct3.4}`) of Liu, Bao, and Zheng
(`arXiv:2203.12361v1`), deriving exact vertexwise and network-average clustering coefficients on
`Papers.arxiv_2203_12361.hierarchicalNet z t` for all block counts $z > 2$ and generations
$t \in \mathbb{N}$ using `SimpleGraph.vertexClusteringCoeff` and
`SimpleGraph.localClusteringCoeff`, proving strict monotonicity in $t$, establishing uniform
positive lower bounds and exact large-$t$ convergence, and providing machine-checked counterexamples
for the neighborhood-edge miscount and numerical limit discrepancies in Section 3.4.

## Main declarations

- `Papers.arxiv_2203_12361.triangleCountAt_hierarchicalNet_of_isHub`,
  `Papers.arxiv_2203_12361.card_edgeFinset_induce_neighborSet_of_isHub`,
  `Papers.arxiv_2203_12361.vertexClusteringCoeff_hierarchicalNet_of_isHub`: for every hub vertex
  $u$ in $G_t^z$ ($z > 2$), its open neighborhood induces a disjoint union of $k / 2$ edges, giving
  `triangleCountAt = k` and $C_u = \frac{1}{k - 1}$ where $k = \deg(u)$.
- `Papers.arxiv_2203_12361.triangleCountAt_hierarchicalNet_of_isBottom`,
  `Papers.arxiv_2203_12361.card_edgeFinset_induce_neighborSet_of_isBottom`,
  `Papers.arxiv_2203_12361.vertexClusteringCoeff_hierarchicalNet_of_isBottom`: for every bottom
  vertex $u$ in $G_t^z$ ($z > 2$), its open neighborhood induces a star of $k - 1$ edges centered at
  its sibling bottom vertex, giving `triangleCountAt = 2 (k - 1)` and $C_u = \frac{2}{k}$ where
  $k = \deg(u)$.
- `Papers.arxiv_2203_12361.localClusteringCoeff_hierarchicalNet_zero`,
  `Papers.arxiv_2203_12361.localClusteringCoeff_hierarchicalNet_one`,
  `Papers.arxiv_2203_12361.localClusteringCoeff_hierarchicalNet_three_one`,
  `Papers.arxiv_2203_12361.localClusteringCoeff_hierarchicalNet_eq`: exact closed-form evaluations
  of $\overline{C}(G_t^z)$ at $t = 0$, $t = 1$, $(z, t) = (3, 1)$, and arbitrary $t \in \mathbb{N}$.
- `Papers.arxiv_2203_12361.localClusteringCoeff_hierarchicalNet_succ_sub`,
  `Papers.arxiv_2203_12361.strictAnti_localClusteringCoeff_hierarchicalNet`,
  `Papers.arxiv_2203_12361.antitone_localClusteringCoeff_hierarchicalNet`: exact telescoping step
  difference and strict decrease of $\overline{C}(G_t^z)$ in $t$.
- `Papers.arxiv_2203_12361.le_localClusteringCoeff_hierarchicalNet`,
  `Papers.arxiv_2203_12361.exists_pos_lower_bound_localClusteringCoeff`,
  `Papers.arxiv_2203_12361.asymptoticLocalClusteringCoeff`,
  `Papers.arxiv_2203_12361.tendsto_localClusteringCoeff_hierarchicalNet`,
  `Papers.arxiv_2203_12361.exists_pos_tendsto_localClusteringCoeff`,
  `Papers.arxiv_2203_12361.asymptoticLocalClusteringCoeff_three_bounds`: explicit uniform positive
  lower bound $\frac{z + 1}{3 z} \le \overline{C}(G_t^z)$ for all $z > 2$ and $t \in \mathbb{N}$,
  exact analytic limit $L(z) > 0$ as $t \to \infty$, and sharp enclosure $0.671 < L(3) < 0.672$.
- `Papers.arxiv_2203_12361.erratum_clustering_one_line286_ne`,
  `Papers.arxiv_2203_12361.erratum_clustering_one_algebra_line287_ne`,
  `Papers.arxiv_2203_12361.erratum_clustering_formula_eq_C_ne`,
  `Papers.arxiv_2203_12361.erratum_clustering_three_limit_ne`: counterexamples for the Section 3.4
  equations and $z = 3$ asymptotic limit claim.

## Source correspondence

- Equations (8)–(9) (`\label{c1}`, `\label{cm}`): `SimpleGraph.vertexClusteringCoeff`,
  `SimpleGraph.localClusteringCoeff` (imported from
  `PaperLib.Combinatorics.SimpleGraph.ClusteringCoefficient`).
- Section 3.4 (`\label{sct3.4}`), $t = 0$ and $t = 1$ evaluations:
  `Papers.arxiv_2203_12361.localClusteringCoeff_hierarchicalNet_zero`,
  `Papers.arxiv_2203_12361.localClusteringCoeff_hierarchicalNet_one`,
  `Papers.arxiv_2203_12361.localClusteringCoeff_hierarchicalNet_three_one`.
- Equation (10) (`\label{C}`), repaired exact closed form:
  `Papers.arxiv_2203_12361.localClusteringCoeff_hierarchicalNet_eq`.
- Section 3.4 monotonicity, lower-bound, and asymptotic analysis:
  `Papers.arxiv_2203_12361.strictAnti_localClusteringCoeff_hierarchicalNet`,
  `Papers.arxiv_2203_12361.antitone_localClusteringCoeff_hierarchicalNet`,
  `Papers.arxiv_2203_12361.le_localClusteringCoeff_hierarchicalNet`,
  `Papers.arxiv_2203_12361.exists_pos_lower_bound_localClusteringCoeff`,
  `Papers.arxiv_2203_12361.tendsto_localClusteringCoeff_hierarchicalNet`,
  `Papers.arxiv_2203_12361.exists_pos_tendsto_localClusteringCoeff`,
  `Papers.arxiv_2203_12361.asymptoticLocalClusteringCoeff_three_bounds`.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2203_12361

open SimpleGraph

/-! ### Private Suffix-Length and Hub-Degree Helpers -/

private def trailingPredLen {z : ℕ} (P : Fin z → Prop) [DecidablePred P] :
    ∀ {t : ℕ}, (Fin t → Fin z) → ℕ
  | 0, _ => 0
  | t + 1, f => if trailingPredLen P (Fin.tail f) = t ∧ P (f 0) then t + 1
      else trailingPredLen P (Fin.tail f)

private lemma nat_sub_shift_two : ∀ {t j : ℕ}, 2 ≤ j → j ≤ t + 1 → t + 1 - j = t - 1 - (j - 2)
  | 0, _, h1, h2 => absurd (le_trans h1 h2) (by decide)
  | t + 1, j + 2, _, _ => by
    rw [Nat.add_sub_cancel, Nat.succ_sub_succ_eq_sub, Nat.succ_sub_succ_eq_sub, Nat.add_sub_cancel]
  | _ + 1, 0, h1, _ => absurd h1 (by decide)
  | _ + 1, 1, h1, _ => absurd h1 (by decide)

private lemma nat_succ_sub_eq_succ {t j : ℕ} (hj : j ≤ t + 1) :
    t + 2 - j = (t + 1 - j) + 1 := Nat.succ_sub hj

private lemma nat_succ_sub_split : ∀ {t j : ℕ}, 2 ≤ j → j ≤ t + 2 →
    t + 1 = (t + 2 - j) + (j - 1)
  | t, j, h1, h2 => by
    have hj1 : 1 ≤ j := le_trans (by decide) h1
    have hjt : j - 1 ≤ t + 1 := Nat.sub_le_iff_le_add.mpr h2
    have hsub : t + 2 - j = t + 1 - (j - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hj1]
      exact Nat.succ_sub_succ_eq_sub (t + 1) (j - 1)
    rw [hsub, Nat.sub_add_cancel hjt]

private lemma trailingPredLen_succ {z t : ℕ} (P : Fin z → Prop) [DecidablePred P]
    (f : Fin (t + 1) → Fin z) :
    trailingPredLen P f =
      if trailingPredLen P (Fin.tail f) = t ∧ P (f 0) then t + 1
      else trailingPredLen P (Fin.tail f) :=
  rfl

private lemma trailingPredLen_le {z t : ℕ} (P : Fin z → Prop) [DecidablePred P]
    (f : Fin t → Fin z) :
    trailingPredLen P f ≤ t := by
  induction t with
  | zero => exact Nat.zero_le 0
  | succ t ih =>
    rw [trailingPredLen_succ]
    split_ifs
    · exact le_rfl
    · exact Nat.le_succ_of_le (ih (Fin.tail f))

private lemma trailingPredLen_eq_top_iff {z t : ℕ} (P : Fin z → Prop) [DecidablePred P]
    (f : Fin t → Fin z) :
    trailingPredLen P f = t ↔ ∀ i : Fin t, P (f i) := by
  induction t with
  | zero => simp [trailingPredLen]
  | succ t ih =>
    rw [trailingPredLen_succ]
    have hle := trailingPredLen_le P (Fin.tail f)
    constructor
    · intro h
      split_ifs at h with hc
      · exact Fin.cases hc.2 ((ih (Fin.tail f)).mp hc.1)
      · omega
    · intro hall
      have ht : trailingPredLen P (Fin.tail f) = t := (ih (Fin.tail f)).mpr fun i ↦ hall i.succ
      simp [ht, hall 0]

private lemma card_trailingPredLen_top {z t : ℕ} (P : Fin z → Prop) [DecidablePred P] :
    #(Finset.univ.filter fun f : Fin t → Fin z ↦ trailingPredLen P f = t) =
      (#(Finset.univ.filter P)) ^ t := by
  induction t with
  | zero => simp [trailingPredLen]
  | succ t ih =>
    have hb :
        #(Finset.univ.filter fun f : Fin (t + 1) → Fin z ↦ trailingPredLen P f = t + 1) =
          #((Finset.univ.filter P) ×ˢ
            (Finset.univ.filter fun g : Fin t → Fin z ↦ trailingPredLen P g = t)) := by
      refine Finset.card_bij (fun f _ ↦ (f 0, Fin.tail f))
        (fun f hf ↦ ?_)
        (fun f₁ _ f₂ _ h ↦ ?_)
        (fun p hp ↦ ⟨Fin.cons p.1 p.2, ?_, by simp⟩)
      · have hf' := (Finset.mem_filter.mp hf).2
        rw [trailingPredLen_succ] at hf'
        have hle := trailingPredLen_le P (Fin.tail f)
        split_ifs at hf' with hc
        · exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc.2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc.1⟩⟩
        · omega
      · injection h with h0 ht
        exact funext (Fin.cases h0 (congrFun ht))
      · obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
        have hp1' := (Finset.mem_filter.mp hp1).2
        have hp2' := (Finset.mem_filter.mp hp2).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [trailingPredLen_succ]
        simp [hp1', hp2']
    rw [hb, Finset.card_product, ih, pow_succ]
    ring

private lemma card_trailingPredLen_lt {z : ℕ} (P : Fin z → Prop) [DecidablePred P] :
    ∀ (t m : ℕ), m < t →
      #(Finset.univ.filter fun f : Fin t → Fin z ↦ trailingPredLen P f = m) =
        (#(Finset.univ.filter fun c ↦ ¬P c)) * (#(Finset.univ.filter P)) ^ m * z ^ (t - 1 - m)
  | 0, _, hm => absurd hm (Nat.not_lt_zero _)
  | t + 1, m, hm => by
    by_cases hmt : m = t
    · subst hmt
      have hb :
          #(Finset.univ.filter fun f : Fin (m + 1) → Fin z ↦ trailingPredLen P f = m) =
            #((Finset.univ.filter fun c : Fin z ↦ ¬P c) ×ˢ
              (Finset.univ.filter fun g : Fin m → Fin z ↦ trailingPredLen P g = m)) := by
        refine Finset.card_bij (fun f _ ↦ (f 0, Fin.tail f))
          (fun f hf ↦ ?_)
          (fun f₁ _ f₂ _ h ↦ ?_)
          (fun p hp ↦ ⟨Fin.cons p.1 p.2, ?_, by simp⟩)
        · have hf' := (Finset.mem_filter.mp hf).2
          rw [trailingPredLen_succ] at hf'
          split_ifs at hf' with hc
          · omega
          · exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              fun hp0 ↦ hc ⟨hf', hp0⟩⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf'⟩⟩
        · injection h with h0 ht
          exact funext (Fin.cases h0 (congrFun ht))
        · obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [trailingPredLen_succ]
          simp [(Finset.mem_filter.mp hp1).2, (Finset.mem_filter.mp hp2).2]
      rw [hb, Finset.card_product, card_trailingPredLen_top]; simp
    · have hmt' : m < t := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hm) hmt
      have hb : #(Finset.univ.filter fun f : Fin (t + 1) → Fin z ↦ trailingPredLen P f = m) =
          #((Finset.univ : Finset (Fin z)) ×ˢ
            (Finset.univ.filter fun g : Fin t → Fin z ↦ trailingPredLen P g = m)) := by
        refine Finset.card_bij (fun f _ ↦ (f 0, Fin.tail f)) (fun f hf ↦ ?_)
          (fun _ _ _ _ h ↦ by injection h with h0 ht; exact funext (Fin.cases h0 (congrFun ht)))
          (fun p hp ↦ ⟨Fin.cons p.1 p.2, ?_, by simp⟩)
        · have hf' := (Finset.mem_filter.mp hf).2
          rw [trailingPredLen_succ] at hf'
          split_ifs at hf'
          · omega
          · exact Finset.mem_product.mpr ⟨Finset.mem_univ _,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf'⟩⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [trailingPredLen_succ]
          simp [(Finset.mem_filter.mp (Finset.mem_product.mp hp).2).2, hmt]
      rw [hb, Finset.card_product, Finset.card_univ, Fintype.card_fin,
        card_trailingPredLen_lt P t m hmt', Nat.add_sub_cancel,
        show t - m = (t - 1 - m) + 1 by omega, pow_succ]
      ring

private abbrev clustHubSuffix {z t : ℕ} (f : Fin t → Fin z) : ℕ :=
  trailingPredLen (fun c : Fin z ↦ c.1 = 0) f

private abbrev clustBottomSuffix {z t : ℕ} (f : Fin t → Fin z) : ℕ :=
  trailingPredLen (fun c : Fin z ↦ c.1 ≠ 0) f

private lemma card_fin_val_eq_zero {z : ℕ} (hz : 0 < z) :
    #(Finset.univ.filter fun c : Fin z ↦ c.1 = 0) = 1 := by
  have h : (Finset.univ.filter fun c : Fin z ↦ c.1 = 0) = {⟨0, hz⟩} := by
    ext c
    simp [Fin.ext_iff]
  rw [h, Finset.card_singleton]

private lemma card_fin_val_ne_zero {z : ℕ} (hz : 0 < z) :
    #(Finset.univ.filter fun c : Fin z ↦ c.1 ≠ 0) = z - 1 := by
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin z))) (p := fun c : Fin z ↦ c.1 = 0)
  have hneg : (Finset.univ.filter fun c : Fin z ↦ ¬c.1 = 0) =
      (Finset.univ.filter fun c : Fin z ↦ c.1 ≠ 0) := rfl
  rw [hneg, card_fin_val_eq_zero hz, Finset.card_univ, Fintype.card_fin] at hpart
  omega

private def clustHubDeg (z m : ℕ) : ℕ :=
  (2 * (z - 1) ^ (m + 1) - 2) / (z - 2)

private lemma clustHubDeg_step_identity {z : ℕ} (hz : 2 < z) (m : ℕ) :
    2 * (z - 1) ^ (m + 2) - 2 = (2 * (z - 1) ^ (m + 1) - 2) * (z - 1) + 2 * (z - 2) := by
  have hge1 : 2 ≤ 2 * (z - 1) ^ (m + 1) := by
    have : 1 ≤ (z - 1) ^ (m + 1) := Nat.one_le_pow _ _ (by omega)
    omega
  have hge2 : 2 ≤ 2 * (z - 1) ^ (m + 2) := by
    have : 1 ≤ (z - 1) ^ (m + 2) := Nat.one_le_pow _ _ (by omega)
    omega
  have hz1 : 1 ≤ z := by omega
  have hz2 : 2 ≤ z := by omega
  have hp : (z - 1) ^ (m + 2) = (z - 1) ^ (m + 1) * (z - 1) := pow_succ (z - 1) (m + 1)
  zify [hge1, hge2, hz1, hz2] at hp ⊢
  linear_combination 2 * hp

private lemma clustHubDeg_mul_sub_two {z : ℕ} (hz : 2 < z) (m : ℕ) :
    clustHubDeg z m * (z - 2) = 2 * (z - 1) ^ (m + 1) - 2 := by
  refine Nat.div_mul_cancel ?_
  induction m with
  | zero =>
    rw [pow_one, show 2 * (z - 1) - 2 = 2 * (z - 2) by omega]
    exact dvd_mul_left (z - 2) 2
  | succ m ih =>
    obtain ⟨q, hq⟩ := ih
    rw [clustHubDeg_step_identity hz m, hq]
    exact ⟨q * (z - 1) + 2, by ring⟩

private lemma clustHubDeg_zero {z : ℕ} (hz : 2 < z) :
    clustHubDeg z 0 = 2 := by
  have h := clustHubDeg_mul_sub_two hz 0
  rw [show 0 + 1 = 1 from rfl, pow_one, show 2 * (z - 1) - 2 = 2 * (z - 2) by omega] at h
  exact Nat.eq_of_mul_eq_mul_right (by omega) h

private lemma clustHubDeg_succ {z : ℕ} (hz : 2 < z) (m : ℕ) :
    clustHubDeg z (m + 1) = clustHubDeg z m + 2 * (z - 1) ^ (m + 1) := by
  have h1 := clustHubDeg_mul_sub_two hz (m + 1)
  have h2 := clustHubDeg_mul_sub_two hz m
  have hge : 2 ≤ 2 * (z - 1) ^ (m + 1) := by
    have : 1 ≤ (z - 1) ^ (m + 1) := Nat.one_le_pow _ _ (by omega)
    omega
  have hge2 : 2 ≤ 2 * (z - 1) ^ (m + 2) := by
    have : 1 ≤ (z - 1) ^ (m + 2) := Nat.one_le_pow _ _ (by omega)
    omega
  have hmul : (clustHubDeg z m + 2 * (z - 1) ^ (m + 1)) * (z - 2) =
      2 * (z - 1) ^ (m + 2) - 2 := by
    rw [add_mul, h2]
    have hp : (z - 1) ^ (m + 2) = (z - 1) ^ (m + 1) * (z - 1) := pow_succ (z - 1) (m + 1)
    zify [hge, hge2, show 1 ≤ z by omega, show 2 ≤ z by omega] at hp ⊢
    linear_combination -2 * hp
  exact Nat.eq_of_mul_eq_mul_right (by omega) (h1.trans hmul.symm)

private lemma two_le_clustHubDeg {z : ℕ} (hz : 2 < z) (m : ℕ) :
    2 ≤ clustHubDeg z m := by
  induction m with
  | zero => rw [clustHubDeg_zero hz]
  | succ m ih => rw [clustHubDeg_succ hz m]; omega

private lemma cast_clustHubDeg {z : ℕ} (hz : 2 < z) (m : ℕ) :
    (clustHubDeg z m : ℝ) = (2 * ((z : ℝ) - 1) ^ (m + 1) - 2) / ((z : ℝ) - 2) := by
  have h := congrArg (Nat.cast : ℕ → ℝ) (clustHubDeg_mul_sub_two hz m)
  have hge : 2 ≤ 2 * (z - 1) ^ (m + 1) := by
    have : 1 ≤ (z - 1) ^ (m + 1) := Nat.one_le_pow _ _ (by omega)
    omega
  push_cast [show 2 ≤ z by omega, show 1 ≤ z by omega, hge] at h
  have hne : (z : ℝ) - 2 ≠ 0 := by
    have : (2 : ℝ) < (z : ℝ) := by exact_mod_cast hz
    linarith
  exact (eq_div_iff hne).mpr h

/-! ### Recursive Vertex Degrees on `Papers.arxiv_2203_12361.hierarchicalNet` -/

private lemma neighborFinset_succ_decomp {z t : ℕ} (u : HierarchicalNetVertex z (t + 1)) :
    #((hierarchicalNet z (t + 1)).neighborFinset u) =
      #((hierarchicalNet z t).neighborFinset (Fin.tail u.1, u.2)) +
        ∑ c ∈ Finset.univ.erase (u.1 0),
          #(Finset.univ.filter fun v : HierarchicalNetVertex z t ↦
            (hierarchicalNet z (t + 1)).Adj u (hierarchicalBlockEmbed z t c v)) := by
  have hfilter :
      (hierarchicalNet z (t + 1)).neighborFinset u =
        Finset.univ.filter fun w : HierarchicalNetVertex z (t + 1) ↦
          (hierarchicalNet z (t + 1)).Adj u w := by
    ext w
    simp [mem_neighborFinset]
  rw [hfilter]
  have hbij :
      #(Finset.univ.filter fun w : HierarchicalNetVertex z (t + 1) ↦
          (hierarchicalNet z (t + 1)).Adj u w) =
        #(Finset.univ.filter fun p : Fin z × HierarchicalNetVertex z t ↦
          (hierarchicalNet z (t + 1)).Adj u (hierarchicalBlockEmbed z t p.1 p.2)) := by
    refine Finset.card_bij (fun w _ ↦ (hierarchicalNetVertexSuccEquiv z t).symm w)
      (fun w hw ↦ ?_) (fun _ _ _ _ h ↦ (hierarchicalNetVertexSuccEquiv z t).symm.injective h)
      (fun p hp ↦ ⟨hierarchicalNetVertexSuccEquiv z t p, ?_,
        (hierarchicalNetVertexSuccEquiv z t).symm_apply_apply p⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      have heq : hierarchicalBlockEmbed z t (w.1 0) (Fin.tail w.1, w.2) = w :=
        Prod.ext (Fin.cons_self_tail w.1) rfl
      simpa [heq] using hw
    · simpa using hp
  rw [hbij, Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (u.1 0))]
  congr 1
  · have hfun :
        (fun v : HierarchicalNetVertex z t ↦
          if (hierarchicalNet z (t + 1)).Adj u (hierarchicalBlockEmbed z t (u.1 0) v) then 1
          else 0) =
        (fun v : HierarchicalNetVertex z t ↦
          if (hierarchicalNet z t).Adj (Fin.tail u.1, u.2) v then 1 else 0) := by
      ext v
      have hadj : (hierarchicalNet z (t + 1)).Adj u (hierarchicalBlockEmbed z t (u.1 0) v) ↔
          (hierarchicalNet z t).Adj (Fin.tail u.1, u.2) v :=
        hierarchicalNet_adj_succ_of_eq (by simp)
      exact if_congr hadj rfl rfl
    rw [hfun, ← Finset.sum_filter, ← Finset.card_eq_sum_ones]
    congr 1; ext; simp [mem_neighborFinset]
  · refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]

private lemma degree_hierarchicalNet_zero_eq (z : ℕ) (u : HierarchicalNetVertex z 0) :
    (hierarchicalNet z 0).degree u = 2 := by
  rw [← card_neighborFinset_eq_degree]
  have hbij : #((hierarchicalNet z 0).neighborFinset u) = #(Finset.univ.erase u.2) := by
    refine Finset.card_bij (fun v _ ↦ v.2)
      (fun v hv ↦ Finset.mem_erase.mpr ⟨((mem_neighborFinset _ _ _).mp hv).symm, Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ Prod.ext (Subsingleton.elim _ _) h)
      (fun r hr ↦ ⟨(Fin.elim0, r), (mem_neighborFinset _ _ _).mpr (Finset.mem_erase.mp hr).1.symm,
        rfl⟩)
  rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ u.2), Finset.card_univ, Fintype.card_fin]

private lemma degree_of_isHub_eq_clustHubDeg {z t : ℕ} (hz : 2 < z)
    {u : HierarchicalNetVertex z t} (hu : isHub u) :
    (hierarchicalNet z t).degree u = clustHubDeg z (clustHubSuffix u.1) := by
  induction t with
  | zero =>
    change (hierarchicalNet z 0).degree u = clustHubDeg z 0
    rw [degree_hierarchicalNet_zero_eq, clustHubDeg_zero hz]
  | succ t ih =>
    rw [← card_neighborFinset_eq_degree, neighborFinset_succ_decomp,
      card_neighborFinset_eq_degree, ih hu]
    dsimp only [clustHubSuffix]
    rw [trailingPredLen_succ]
    have hu_eq : u = hierarchicalBlockEmbed z t (u.1 0) (Fin.tail u.1, u.2) :=
      Prod.ext (Fin.cons_self_tail u.1).symm rfl
    split_ifs with h
    · rw [h.1, clustHubDeg_succ hz t]
      congr 1
      have hhub : isLargestHub (Fin.tail u.1, u.2) :=
        ⟨hu, (trailingPredLen_eq_top_iff _ _).mp h.1⟩
      have hconst :
          ∀ c ∈ Finset.univ.erase (u.1 0),
            #(Finset.univ.filter fun v : HierarchicalNetVertex z t ↦
              (hierarchicalNet z (t + 1)).Adj u (hierarchicalBlockEmbed z t c v)) =
              2 * (z - 1) ^ t := by
        intro c hc
        have hne : u.1 0 ≠ c := (Finset.ne_of_mem_erase hc).symm
        have hc0 : c.1 ≠ 0 := fun hc0 ↦ hne (Fin.ext (h.2.trans hc0.symm))
        have hset :
            (Finset.univ.filter fun v : HierarchicalNetVertex z t ↦
              (hierarchicalNet z (t + 1)).Adj u (hierarchicalBlockEmbed z t c v)) =
              Finset.univ.filter (@isLastLayerBottom z t) := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hu_eq, hierarchicalBlockEmbed_adj_iff_of_ne hne]
          simp [h.2, hhub, hc0]
        rw [hset, card_isLastLayerBottom_hierarchicalNet (by omega) t]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, pow_succ]
      ring
    · suffices hzero :
          ∑ c ∈ Finset.univ.erase (u.1 0),
            #(Finset.univ.filter fun v : HierarchicalNetVertex z t ↦
              (hierarchicalNet z (t + 1)).Adj u (hierarchicalBlockEmbed z t c v)) = 0 by
        rw [hzero, add_zero]
      refine Finset.sum_eq_zero fun c hc ↦ ?_
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v _
      have hne : u.1 0 ≠ c := (Finset.ne_of_mem_erase hc).symm
      rw [hu_eq, hierarchicalBlockEmbed_adj_iff_of_ne hne]
      rintro (⟨hc0, hhub, _⟩ | ⟨_, _, hbot⟩)
      · exact h ⟨(trailingPredLen_eq_top_iff _ _).mpr hhub.2, hc0⟩
      · exact hbot.1 hu

private lemma degree_of_isBottom_eq {z t : ℕ} (hz : 2 < z)
    {u : HierarchicalNetVertex z t} (hu : isBottom u) :
    (hierarchicalNet z t).degree u = clustBottomSuffix u.1 + 2 := by
  induction t with
  | zero => rw [degree_hierarchicalNet_zero_eq]; rfl
  | succ t ih =>
    rw [← card_neighborFinset_eq_degree, neighborFinset_succ_decomp,
      card_neighborFinset_eq_degree, ih hu]
    dsimp only [clustBottomSuffix]
    rw [trailingPredLen_succ]
    have hu_eq : u = hierarchicalBlockEmbed z t (u.1 0) (Fin.tail u.1, u.2) :=
      Prod.ext (Fin.cons_self_tail u.1).symm rfl
    split_ifs with h
    · rw [h.1]
      let z0 : Fin z := ⟨0, by omega⟩
      have huz0 : u.1 0 ≠ z0 := fun heq ↦ h.2 (by simp [heq, z0])
      have hz0_mem : z0 ∈ Finset.univ.erase (u.1 0) :=
        Finset.mem_erase.mpr ⟨huz0.symm, Finset.mem_univ z0⟩
      rw [← Finset.add_sum_erase _ _ hz0_mem]
      have hbot : isLastLayerBottom (Fin.tail u.1, u.2) :=
        ⟨hu, (trailingPredLen_eq_top_iff _ _).mp h.1⟩
      have hz0_card :
          #(Finset.univ.filter fun v : HierarchicalNetVertex z t ↦
            (hierarchicalNet z (t + 1)).Adj u (hierarchicalBlockEmbed z t z0 v)) = 1 := by
        have hset :
            (Finset.univ.filter fun v : HierarchicalNetVertex z t ↦
              (hierarchicalNet z (t + 1)).Adj u (hierarchicalBlockEmbed z t z0 v)) =
              Finset.univ.filter (@isLargestHub z t) := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hu_eq, hierarchicalBlockEmbed_adj_iff_of_ne huz0]
          simp [h.2, hbot, z0]
        rw [hset, card_isLargestHub_hierarchicalNet (by omega) t]
      have hrest :
          ∑ c ∈ (Finset.univ.erase (u.1 0)).erase z0,
            #(Finset.univ.filter fun v : HierarchicalNetVertex z t ↦
              (hierarchicalNet z (t + 1)).Adj u (hierarchicalBlockEmbed z t c v)) = 0 := by
        refine Finset.sum_eq_zero fun c hc ↦ ?_
        have hcz0 : c ≠ z0 := Finset.ne_of_mem_erase hc
        have hc0 : c.1 ≠ 0 := fun hc0 ↦ hcz0 (Fin.ext hc0)
        have hne : u.1 0 ≠ c :=
          (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hc)).symm
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro v _
        rw [hu_eq, hierarchicalBlockEmbed_adj_iff_of_ne hne]
        rintro (⟨hu0, _, _⟩ | ⟨hc0', _, _⟩)
        · exact h.2 hu0
        · exact hc0 hc0'
      rw [hz0_card, hrest]
      omega
    · suffices hzero :
          ∑ c ∈ Finset.univ.erase (u.1 0),
            #(Finset.univ.filter fun v : HierarchicalNetVertex z t ↦
              (hierarchicalNet z (t + 1)).Adj u (hierarchicalBlockEmbed z t c v)) = 0 by
        rw [hzero, add_zero]
      refine Finset.sum_eq_zero fun c hc ↦ ?_
      have hne : u.1 0 ≠ c := (Finset.ne_of_mem_erase hc).symm
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v _
      rw [hu_eq, hierarchicalBlockEmbed_adj_iff_of_ne hne]
      rintro (⟨_, hhub, _⟩ | ⟨hc0, _, hbot⟩)
      · exact hu hhub.1
      · exact h ⟨(trailingPredLen_eq_top_iff _ _).mpr hbot.2,
          fun hu0 ↦ hne (Fin.ext (hu0.trans hc0.symm))⟩

/-! ### Exact Triangle Counts and Vertex Clustering Coefficients -/

private lemma triangleCountAt_zero_eq (z : ℕ) (u : HierarchicalNetVertex z 0) :
    (hierarchicalNet z 0).triangleCountAt u = 2 := by
  rw [triangleCountAt_def]
  let e : HierarchicalNetVertex z 0 ≃ Fin 3 :=
    ⟨fun v ↦ v.2, fun r ↦ (Fin.elim0, r),
      fun v ↦ Prod.ext (Subsingleton.elim _ _) rfl, fun _ ↦ rfl⟩
  have hsum :
      (∑ v : HierarchicalNetVertex z 0, ∑ w : HierarchicalNetVertex z 0,
        if (hierarchicalNet z 0).Adj v u ∧ (hierarchicalNet z 0).Adj u w ∧
          (hierarchicalNet z 0).Adj w v then 1 else 0) =
        ∑ r₁ : Fin 3, ∑ r₂ : Fin 3,
          if r₁ ≠ u.2 ∧ u.2 ≠ r₂ ∧ r₂ ≠ r₁ then 1 else 0 := by
    refine (Equiv.sum_comp e.symm _).symm.trans (Finset.sum_congr rfl fun r₁ _ ↦ ?_)
    refine (Equiv.sum_comp e.symm _).symm.trans (Finset.sum_congr rfl fun r₂ _ ↦ ?_)
    simp [e]
  rw [hsum]
  have hr_eval : ∀ r : Fin 3,
      (∑ r₁ : Fin 3, ∑ r₂ : Fin 3, if r₁ ≠ r ∧ r ≠ r₂ ∧ r₂ ≠ r₁ then 1 else 0) = 2 := by decide
  exact hr_eval u.2

private def siblingVertex {z t : ℕ} (u : HierarchicalNetVertex z t) : HierarchicalNetVertex z t :=
  (u.1, if u.2 = 1 then 2 else if u.2 = 2 then 1 else 0)

private lemma siblingVertex_fst {z t : ℕ} (u : HierarchicalNetVertex z t) :
    (siblingVertex u).1 = u.1 :=
  rfl

private lemma siblingVertex_ne_of_isBottom {z t : ℕ} {u : HierarchicalNetVertex z t}
    (hu : isBottom u) :
    (siblingVertex u).2 ≠ u.2 := by
  rcases u with ⟨_, r⟩
  have hr0 : r ≠ 0 := hu
  fin_cases r
  · exact absurd rfl hr0
  · change (if (1 : Fin 3) = 1 then (2 : Fin 3) else if 1 = 2 then 1 else 0) ≠ 1
    decide
  · change (if (2 : Fin 3) = 1 then (2 : Fin 3) else if 2 = 2 then 1 else 0) ≠ 2
    decide

private lemma siblingVertex_isBottom {z t : ℕ} {u : HierarchicalNetVertex z t}
    (hu : isBottom u) :
    isBottom (siblingVertex u) := by
  rcases u with ⟨_, r⟩
  have hr0 : r ≠ 0 := hu
  fin_cases r
  · exact absurd rfl hr0
  · change (if (1 : Fin 3) = 1 then (2 : Fin 3) else if 1 = 2 then 1 else 0) ≠ 0
    decide
  · change (if (2 : Fin 3) = 1 then (2 : Fin 3) else if 2 = 2 then 1 else 0) ≠ 0
    decide

private lemma adj_siblingVertex_of_isBottom {z t : ℕ} {u : HierarchicalNetVertex z t}
    (hu : isBottom u) :
    (hierarchicalNet z t).Adj u (siblingVertex u) :=
  hierarchicalNet_adj_of_fst_eq rfl (siblingVertex_ne_of_isBottom hu).symm

private lemma role_eq_zero_of_same_block {z t : ℕ} {u w : HierarchicalNetVertex z t}
    (hu : isBottom u) (hf : u.1 = w.1) (hw : w ≠ u) (hws : w ≠ siblingVertex u) :
    w.2 = 0 := by
  rcases u with ⟨fu, ru⟩
  rcases w with ⟨fw, rw⟩
  subst hf
  have hu0 : ru ≠ 0 := hu
  fin_cases ru
  · exact absurd rfl hu0
  · fin_cases rw
    · rfl
    · exact absurd rfl hw
    · exact absurd rfl hws
  · fin_cases rw
    · rfl
    · exact absurd rfl hws
    · exact absurd rfl hw

private lemma adj_iff_adj_siblingVertex {z t : ℕ} {u w : HierarchicalNetVertex z t}
    (hu : isBottom u) (hw : w ≠ u) (hws : w ≠ siblingVertex u) :
    (hierarchicalNet z t).Adj u w ↔ (hierarchicalNet z t).Adj (siblingVertex u) w := by
  rw [hierarchicalNet_adj_iff_exists_split, hierarchicalNet_adj_iff_exists_split]
  have hsib_bot : (siblingVertex u).2 ≠ 0 := siblingVertex_isBottom hu
  have hu_bot : u.2 ≠ 0 := hu
  simp only [siblingVertex_fst]
  refine or_congr ?_ (exists_congr fun s ↦ and_congr_right fun _ ↦ by simp [hu_bot, hsib_bot])
  exact ⟨fun ⟨hf, _⟩ ↦ ⟨hf, fun hr ↦ hsib_bot (hr.trans (role_eq_zero_of_same_block hu hf hw hws))⟩,
    fun ⟨hf, _⟩ ↦ ⟨hf, fun hr ↦ hu_bot (hr.trans (role_eq_zero_of_same_block hu hf hw hws))⟩⟩

private lemma isHub_of_adj_isBottom_ne_sibling {z t : ℕ} {u v : HierarchicalNetVertex z t}
    (hu : isBottom u) (huv : (hierarchicalNet z t).Adj u v) (hvs : v ≠ siblingVertex u) :
    v.2 = 0 := by
  have hvu : v ≠ u := huv.ne.symm
  rw [hierarchicalNet_adj_iff_exists_split] at huv
  rcases huv with ⟨hf, _⟩ | ⟨_, _, ⟨hu0, _, _, _⟩ | ⟨hv0, _, _, _⟩⟩
  · exact role_eq_zero_of_same_block hu hf hvu hvs
  · exact absurd hu0 hu
  · exact hv0

private lemma not_adj_between_non_sibling_neighbors_of_isBottom {z t : ℕ}
    {u v w : HierarchicalNetVertex z t} (hu : isBottom u)
    (huv : (hierarchicalNet z t).Adj u v) (huw : (hierarchicalNet z t).Adj u w)
    (hvs : v ≠ siblingVertex u) (hws : w ≠ siblingVertex u) :
    ¬(hierarchicalNet z t).Adj v w := by
  have hv0 := isHub_of_adj_isBottom_ne_sibling hu huv hvs
  have hw0 := isHub_of_adj_isBottom_ne_sibling hu huw hws
  intro hvw
  rw [hierarchicalNet_adj_iff_exists_split] at hvw
  rcases hvw with ⟨_, hne⟩ | ⟨_, _, ⟨_, _, hw_ne, _⟩ | ⟨_, _, hv_ne, _⟩⟩
  · exact hne (hv0.trans hw0.symm)
  · exact hw_ne hw0
  · exact hv_ne hv0

private lemma isBottom_of_adj_isHub {z t : ℕ} {u v : HierarchicalNetVertex z t}
    (hu : isHub u) (huv : (hierarchicalNet z t).Adj u v) :
    isBottom v := by
  rw [isBottom_def]
  intro hv0
  rw [hierarchicalNet_adj_iff_exists_split] at huv
  rcases huv with ⟨_, hne⟩ | ⟨_, _, ⟨_, _, hv_ne, _⟩ | ⟨_, _, hu_ne, _⟩⟩
  · exact hne (hu.trans hv0.symm)
  · exact hv_ne hv0
  · exact hu_ne hu

private lemma unique_neighbor_in_neighborhood_of_isHub {z t : ℕ}
    {u v : HierarchicalNetVertex z t} (hu : isHub u)
    (huv : (hierarchicalNet z t).Adj u v) :
    (hierarchicalNet z t).Adj u (siblingVertex v) ∧
      (∀ w ∈ (hierarchicalNet z t).neighborFinset u,
        (hierarchicalNet z t).Adj v w ↔ w = siblingVertex v) := by
  have hv_bot := isBottom_of_adj_isHub hu huv
  have hus : u ≠ siblingVertex v := fun heq ↦ siblingVertex_isBottom hv_bot (heq ▸ hu)
  have hadj_sib : (hierarchicalNet z t).Adj u (siblingVertex v) :=
    ((adj_iff_adj_siblingVertex hv_bot huv.ne hus).mp huv.symm).symm
  refine ⟨hadj_sib, fun w hw ↦ ?_⟩
  have hw_bot := isBottom_of_adj_isHub hu ((mem_neighborFinset _ _ _).mp hw)
  constructor
  · intro hvw
    by_contra hws
    exact hw_bot (isHub_of_adj_isBottom_ne_sibling hv_bot hvw hws)
  · rintro rfl
    exact adj_siblingVertex_of_isBottom hv_bot

/-- For every hub vertex `u` in `Papers.arxiv_2203_12361.hierarchicalNet z t`, each neighbor of `u`
has a unique neighbor inside `neighborFinset u` (its sibling bottom vertex), so `triangleCountAt u`
equals `(hierarchicalNet z t).degree u`. -/
theorem triangleCountAt_hierarchicalNet_of_isHub {z t : ℕ}
    {u : HierarchicalNetVertex z t} (hu : isHub u) :
    (hierarchicalNet z t).triangleCountAt u = (hierarchicalNet z t).degree u := by
  rw [triangleCountAt_eq_sum_neighborFinset, ← card_neighborFinset_eq_degree]
  have hrow :
      ∀ v ∈ (hierarchicalNet z t).neighborFinset u,
        (∑ w ∈ (hierarchicalNet z t).neighborFinset u,
          if (hierarchicalNet z t).Adj v w then 1 else 0) = 1 := by
    intro v hv
    obtain ⟨hadj_sib, hiff⟩ :=
      unique_neighbor_in_neighborhood_of_isHub hu ((mem_neighborFinset _ _ _).mp hv)
    have hsib_mem : siblingVertex v ∈ (hierarchicalNet z t).neighborFinset u :=
      (mem_neighborFinset _ _ _).mpr hadj_sib
    rw [Finset.sum_congr rfl fun w hw ↦ if_congr (hiff w hw) rfl rfl,
      Finset.sum_ite_eq' _ _ (fun _ ↦ 1), ite_eq_left_iff.mpr fun h ↦ absurd hsib_mem h]
  rw [Finset.sum_congr rfl hrow, Finset.sum_const, smul_eq_mul, mul_one]

/-- For every hub vertex `u` in `Papers.arxiv_2203_12361.hierarchicalNet z t`, the induced subgraph
on `neighborSet u` is a disjoint union of `degree u / 2` edges. -/
theorem card_edgeFinset_induce_neighborSet_of_isHub {z t : ℕ}
    {u : HierarchicalNetVertex z t} (hu : isHub u) :
    #((hierarchicalNet z t).induce ((hierarchicalNet z t).neighborSet u)).edgeFinset =
      (hierarchicalNet z t).degree u / 2 := by
  have h := (hierarchicalNet z t).triangleCountAt_eq_two_mul_card_edgeFinset_induce u
  rw [triangleCountAt_hierarchicalNet_of_isHub hu] at h
  omega

/-- For every hub vertex `u` in `Papers.arxiv_2203_12361.hierarchicalNet z t` with `z > 2`, its
local clustering coefficient equals `1 / (degree u - 1)`. -/
theorem vertexClusteringCoeff_hierarchicalNet_of_isHub {z t : ℕ} (hz : 2 < z)
    {u : HierarchicalNetVertex z t} (hu : isHub u) :
    (hierarchicalNet z t).vertexClusteringCoeff u =
      1 / (((hierarchicalNet z t).degree u : ℝ) - 1) := by
  rw [vertexClusteringCoeff_def, triangleCountAt_hierarchicalNet_of_isHub hu]
  have hdeg_ge : 2 ≤ (hierarchicalNet z t).degree u := by
    rw [degree_of_isHub_eq_clustHubDeg hz hu]
    exact two_le_clustHubDeg hz (clustHubSuffix u.1)
  push_cast [show 1 ≤ (hierarchicalNet z t).degree u by omega]
  have hdeg_ge_r : (2 : ℝ) ≤ ((hierarchicalNet z t).degree u : ℝ) := by exact_mod_cast hdeg_ge
  have hdeg_ne : ((hierarchicalNet z t).degree u : ℝ) ≠ 0 := by linarith
  have hpred_ne : ((hierarchicalNet z t).degree u : ℝ) - 1 ≠ 0 := by linarith
  field_simp [hdeg_ne, hpred_ne]

/-- For every bottom vertex `u` in `Papers.arxiv_2203_12361.hierarchicalNet z t`, the induced
subgraph on `neighborSet u` is a star centered at its sibling bottom vertex, yielding
`triangleCountAt u = 2 * (degree u - 1)`. -/
theorem triangleCountAt_hierarchicalNet_of_isBottom {z t : ℕ}
    {u : HierarchicalNetVertex z t} (hu : isBottom u) :
    (hierarchicalNet z t).triangleCountAt u = 2 * ((hierarchicalNet z t).degree u - 1) := by
  rw [triangleCountAt_eq_sum_neighborFinset, ← card_neighborFinset_eq_degree]
  let s := siblingVertex u
  have hs_mem : s ∈ (hierarchicalNet z t).neighborFinset u :=
    (mem_neighborFinset _ _ _).mpr (adj_siblingVertex_of_isBottom hu)
  rw [← Finset.add_sum_erase _ _ hs_mem]
  have hs_row :
      (∑ w ∈ (hierarchicalNet z t).neighborFinset u,
        if (hierarchicalNet z t).Adj s w then 1 else 0) =
        #((hierarchicalNet z t).neighborFinset u) - 1 := by
    rw [← Finset.add_sum_erase _ _ hs_mem]
    have hss : ¬(hierarchicalNet z t).Adj s s := (hierarchicalNet z t).loopless.irrefl s
    simp only [hss, ↓reduceIte, zero_add]
    have hall :
        ∀ w ∈ ((hierarchicalNet z t).neighborFinset u).erase s,
          (if (hierarchicalNet z t).Adj s w then 1 else 0) = 1 := by
      intro w hw
      have hws : w ≠ s := Finset.ne_of_mem_erase hw
      have huw : (hierarchicalNet z t).Adj u w :=
        (mem_neighborFinset _ _ _).mp (Finset.mem_of_mem_erase hw)
      have hsw : (hierarchicalNet z t).Adj s w :=
        (adj_iff_adj_siblingVertex hu huw.ne.symm hws).mp huw
      simp [hsw]
    rw [Finset.sum_congr rfl hall, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.card_erase_of_mem hs_mem]
  have hother_row :
      ∀ v ∈ ((hierarchicalNet z t).neighborFinset u).erase s,
        (∑ w ∈ (hierarchicalNet z t).neighborFinset u,
          if (hierarchicalNet z t).Adj v w then 1 else 0) = 1 := by
    intro v hv
    have hvs : v ≠ s := Finset.ne_of_mem_erase hv
    have huv : (hierarchicalNet z t).Adj u v :=
      (mem_neighborFinset _ _ _).mp (Finset.mem_of_mem_erase hv)
    rw [← Finset.add_sum_erase _ _ hs_mem]
    have hvs_adj : (hierarchicalNet z t).Adj v s :=
      ((adj_iff_adj_siblingVertex hu huv.ne.symm hvs).mp huv).symm
    simp only [hvs_adj, ↓reduceIte]
    have hrest_zero :
        ∑ w ∈ ((hierarchicalNet z t).neighborFinset u).erase s,
          (if (hierarchicalNet z t).Adj v w then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun w hw ↦ ?_
      have hws : w ≠ s := Finset.ne_of_mem_erase hw
      have huw : (hierarchicalNet z t).Adj u w :=
        (mem_neighborFinset _ _ _).mp (Finset.mem_of_mem_erase hw)
      simp [not_adj_between_non_sibling_neighbors_of_isBottom hu huv huw hvs hws]
    rw [hrest_zero, add_zero]
  rw [hs_row, Finset.sum_congr rfl hother_row, Finset.sum_const,
    Finset.card_erase_of_mem hs_mem, smul_eq_mul, mul_one]
  omega

/-- For every bottom vertex `u` in `Papers.arxiv_2203_12361.hierarchicalNet z t`, the induced
subgraph on `neighborSet u` has `degree u - 1` edges (forming a star centered at its sibling bottom
vertex). -/
theorem card_edgeFinset_induce_neighborSet_of_isBottom {z t : ℕ}
    {u : HierarchicalNetVertex z t} (hu : isBottom u) :
    #((hierarchicalNet z t).induce ((hierarchicalNet z t).neighborSet u)).edgeFinset =
      (hierarchicalNet z t).degree u - 1 := by
  have h := (hierarchicalNet z t).triangleCountAt_eq_two_mul_card_edgeFinset_induce u
  rw [triangleCountAt_hierarchicalNet_of_isBottom hu] at h
  omega

/-- For every bottom vertex `u` in `Papers.arxiv_2203_12361.hierarchicalNet z t` with `z > 2`, its
local clustering coefficient equals `2 / degree u`. -/
theorem vertexClusteringCoeff_hierarchicalNet_of_isBottom {z t : ℕ} (hz : 2 < z)
    {u : HierarchicalNetVertex z t} (hu : isBottom u) :
    (hierarchicalNet z t).vertexClusteringCoeff u =
      2 / ((hierarchicalNet z t).degree u : ℝ) := by
  rw [vertexClusteringCoeff_def, triangleCountAt_hierarchicalNet_of_isBottom hu]
  have hdeg_ge : 2 ≤ (hierarchicalNet z t).degree u := by
    rw [degree_of_isBottom_eq hz hu]
    omega
  push_cast [show 1 ≤ (hierarchicalNet z t).degree u by omega]
  have hdeg_ge_r : (2 : ℝ) ≤ ((hierarchicalNet z t).degree u : ℝ) := by exact_mod_cast hdeg_ge
  have hdeg_ne : ((hierarchicalNet z t).degree u : ℝ) ≠ 0 := by linarith
  have hpred_ne : ((hierarchicalNet z t).degree u : ℝ) - 1 ≠ 0 := by linarith
  field_simp [hdeg_ne, hpred_ne]

/-! ### Closed-Form Network Clustering Coefficient -/

private lemma card_clustHubSuffix_eq {z : ℕ} (hz : 0 < z) {t m : ℕ} (hm : m < t) :
    #(Finset.univ.filter fun f : Fin t → Fin z ↦ clustHubSuffix f = m) =
      (z - 1) * z ^ (t - 1 - m) := by
  rw [card_trailingPredLen_lt _ t m hm, card_fin_val_eq_zero hz, card_fin_val_ne_zero hz, one_pow,
    mul_one]

private lemma card_clustHubSuffix_eq_top {z : ℕ} (hz : 0 < z) (t : ℕ) :
    #(Finset.univ.filter fun f : Fin t → Fin z ↦ clustHubSuffix f = t) = 1 := by
  rw [card_trailingPredLen_top, card_fin_val_eq_zero hz, one_pow]

private lemma card_clustBottomSuffix_eq {z : ℕ} (hz : 0 < z) {t m : ℕ} (hm : m < t) :
    #(Finset.univ.filter fun f : Fin t → Fin z ↦ clustBottomSuffix f = m) =
      (z - 1) ^ m * z ^ (t - 1 - m) := by
  have hnot : (Finset.univ.filter fun c : Fin z ↦ ¬c.1 ≠ 0) =
      (Finset.univ.filter fun c : Fin z ↦ c.1 = 0) := by ext; simp
  rw [card_trailingPredLen_lt _ t m hm, hnot, card_fin_val_eq_zero hz, card_fin_val_ne_zero hz,
    one_mul]

private lemma card_clustBottomSuffix_eq_top {z : ℕ} (hz : 0 < z) (t : ℕ) :
    #(Finset.univ.filter fun f : Fin t → Fin z ↦ clustBottomSuffix f = t) = (z - 1) ^ t := by
  rw [card_trailingPredLen_top, card_fin_val_ne_zero hz]

/-- At generation `0`, the initial network $G_0^z$ is a triangle, so its network local clustering
coefficient equals `1`. -/
@[simp]
theorem localClusteringCoeff_hierarchicalNet_zero (z : ℕ) :
    (hierarchicalNet z 0).localClusteringCoeff = 1 := by
  rw [localClusteringCoeff_def, card_hierarchicalNetVertex, pow_zero, mul_one]
  have hall : ∀ u : HierarchicalNetVertex z 0,
      (hierarchicalNet z 0).vertexClusteringCoeff u = 1 := fun u ↦ by
    rw [vertexClusteringCoeff_def, triangleCountAt_zero_eq, degree_hierarchicalNet_zero_eq]
    norm_num
  rw [Finset.sum_congr rfl fun u _ ↦ hall u, Finset.sum_const, Finset.card_univ,
    card_hierarchicalNetVertex, pow_zero, mul_one, nsmul_eq_mul]
  norm_num

/-- Exact closed-form network local clustering coefficient of $G_t^z$ for every block count
$z > 2$ and generation $t \in \mathbb{N}$: summing $C_u = \frac{1}{k_m - 1}$ over the unique
largest hub ($m = t$) and $(z - 1) z^{t - 1 - m}$ smaller hubs ($0 \le m < t$), together with
$C_u = \frac{2}{t + 2}$ over the $2 (z - 1)^t$ last-layer bottom vertices and
$C_u = \frac{2}{j}$ over the $2 (z - 1)^{j - 2} z^{t + 1 - j}$ earlier bottom vertices
($2 \le j \le t + 1$). -/
theorem localClusteringCoeff_hierarchicalNet_eq {z : ℕ} (hz : 2 < z) (t : ℕ) :
    (hierarchicalNet z t).localClusteringCoeff =
      (1 / ((2 * ((z : ℝ) - 1) ^ (t + 1) - 2) / ((z : ℝ) - 2) - 1) +
        (∑ m ∈ Finset.range t,
          ((z : ℝ) - 1) * (z : ℝ) ^ (t - 1 - m) /
            ((2 * ((z : ℝ) - 1) ^ (m + 1) - 2) / ((z : ℝ) - 2) - 1)) +
        2 * ((z : ℝ) - 1) ^ t * (2 / ((t : ℝ) + 2)) +
        (∑ j ∈ Finset.Icc 2 (t + 1),
          2 * ((z : ℝ) - 1) ^ (j - 2) * (z : ℝ) ^ (t + 1 - j) * (2 / (j : ℝ)))) /
        (3 * (z : ℝ) ^ t) := by
  rw [localClusteringCoeff_def, card_hierarchicalNetVertex]
  push_cast
  congr 1
  rw [Fintype.sum_prod_type]
  have hthree :
      (∑ f : Fin t → Fin z, ∑ r : Fin 3, (hierarchicalNet z t).vertexClusteringCoeff (f, r)) =
        (∑ f : Fin t → Fin z, (hierarchicalNet z t).vertexClusteringCoeff (f, 0)) +
          (∑ f : Fin t → Fin z, (hierarchicalNet z t).vertexClusteringCoeff (f, 1)) +
          (∑ f : Fin t → Fin z, (hierarchicalNet z t).vertexClusteringCoeff (f, 2)) := by
    simp_rw [Fin.sum_univ_three]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  rw [hthree]
  have hhub_val :
      ∀ f : Fin t → Fin z,
        (hierarchicalNet z t).vertexClusteringCoeff (f, 0) =
          1 / ((2 * ((z : ℝ) - 1) ^ (clustHubSuffix f + 1) - 2) / ((z : ℝ) - 2) - 1) := fun f ↦ by
    have hh : isHub (f, (0 : Fin 3)) := rfl
    rw [vertexClusteringCoeff_hierarchicalNet_of_isHub hz hh,
      degree_of_isHub_eq_clustHubDeg hz hh, cast_clustHubDeg hz]
  have hbot_val :
      ∀ (r : Fin 3), r ≠ 0 → ∀ f : Fin t → Fin z,
        (hierarchicalNet z t).vertexClusteringCoeff (f, r) =
          2 / ((clustBottomSuffix f : ℝ) + 2) := fun r hr f ↦ by
    have hb : isBottom (f, r) := hr
    rw [vertexClusteringCoeff_hierarchicalNet_of_isBottom hz hb, degree_of_isBottom_eq hz hb]
    push_cast
    rfl
  simp_rw [hhub_val, hbot_val 1 (by decide), hbot_val 2 (by decide)]
  have hhub_fiber :
      (∑ f : Fin t → Fin z,
          1 / ((2 * ((z : ℝ) - 1) ^ (clustHubSuffix f + 1) - 2) / ((z : ℝ) - 2) - 1)) =
        1 / ((2 * ((z : ℝ) - 1) ^ (t + 1) - 2) / ((z : ℝ) - 2) - 1) +
          ∑ m ∈ Finset.range t,
            ((z : ℝ) - 1) * (z : ℝ) ^ (t - 1 - m) /
              ((2 * ((z : ℝ) - 1) ^ (m + 1) - 2) / ((z : ℝ) - 2) - 1) := by
    have hmap : ∀ f ∈ (Finset.univ : Finset (Fin t → Fin z)),
        clustHubSuffix f ∈ Finset.range (t + 1) :=
      fun f _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (trailingPredLen_le _ f))
    rw [← Finset.sum_fiberwise_of_maps_to hmap, Finset.sum_range_succ, add_comm]
    congr 1
    · have hconst :
          (∑ f ∈ Finset.univ.filter (fun f : Fin t → Fin z ↦ clustHubSuffix f = t),
            1 / ((2 * ((z : ℝ) - 1) ^ (clustHubSuffix f + 1) - 2) / ((z : ℝ) - 2) - 1)) =
          ∑ _f ∈ Finset.univ.filter (fun f : Fin t → Fin z ↦ clustHubSuffix f = t),
            1 / ((2 * ((z : ℝ) - 1) ^ (t + 1) - 2) / ((z : ℝ) - 2) - 1) :=
        Finset.sum_congr rfl fun f hf ↦ by rw [(Finset.mem_filter.mp hf).2]
      rw [hconst, Finset.sum_const, card_clustHubSuffix_eq_top (by omega) t, one_smul]
    · refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hconst :
          (∑ f ∈ Finset.univ.filter (fun f : Fin t → Fin z ↦ clustHubSuffix f = m),
            1 / ((2 * ((z : ℝ) - 1) ^ (clustHubSuffix f + 1) - 2) / ((z : ℝ) - 2) - 1)) =
          ∑ _f ∈ Finset.univ.filter (fun f : Fin t → Fin z ↦ clustHubSuffix f = m),
            1 / ((2 * ((z : ℝ) - 1) ^ (m + 1) - 2) / ((z : ℝ) - 2) - 1) :=
        Finset.sum_congr rfl fun f hf ↦ by rw [(Finset.mem_filter.mp hf).2]
      rw [hconst, Finset.sum_const, card_clustHubSuffix_eq (by omega) (Finset.mem_range.mp hm),
        nsmul_eq_mul]
      push_cast [show 1 ≤ z by omega]
      ring
  have hbot_fiber :
      (∑ f : Fin t → Fin z, (2 : ℝ) / ((clustBottomSuffix f : ℝ) + 2)) =
        ((z : ℝ) - 1) ^ t * (2 / ((t : ℝ) + 2)) +
          ∑ m ∈ Finset.range t,
            ((z : ℝ) - 1) ^ m * (z : ℝ) ^ (t - 1 - m) * (2 / ((m : ℝ) + 2)) := by
    have hmap : ∀ f ∈ (Finset.univ : Finset (Fin t → Fin z)),
        clustBottomSuffix f ∈ Finset.range (t + 1) :=
      fun f _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (trailingPredLen_le _ f))
    rw [← Finset.sum_fiberwise_of_maps_to hmap, Finset.sum_range_succ, add_comm]
    congr 1
    · have hconst :
          (∑ f ∈ Finset.univ.filter (fun f : Fin t → Fin z ↦ clustBottomSuffix f = t),
            (2 : ℝ) / ((clustBottomSuffix f : ℝ) + 2)) =
          ∑ _f ∈ Finset.univ.filter (fun f : Fin t → Fin z ↦ clustBottomSuffix f = t),
            (2 : ℝ) / ((t : ℝ) + 2) :=
        Finset.sum_congr rfl fun f hf ↦ by rw [(Finset.mem_filter.mp hf).2]
      rw [hconst, Finset.sum_const, card_clustBottomSuffix_eq_top (by omega) t, nsmul_eq_mul]
      push_cast [show 1 ≤ z by omega]
      rfl
    · refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hconst :
          (∑ f ∈ Finset.univ.filter (fun f : Fin t → Fin z ↦ clustBottomSuffix f = m),
            (2 : ℝ) / ((clustBottomSuffix f : ℝ) + 2)) =
          ∑ _f ∈ Finset.univ.filter (fun f : Fin t → Fin z ↦ clustBottomSuffix f = m),
            (2 : ℝ) / ((m : ℝ) + 2) :=
        Finset.sum_congr rfl fun f hf ↦ by rw [(Finset.mem_filter.mp hf).2]
      rw [hconst, Finset.sum_const, card_clustBottomSuffix_eq (by omega) (Finset.mem_range.mp hm),
        nsmul_eq_mul]
      push_cast [show 1 ≤ z by omega]
      rfl
  have hshift :
      (∑ j ∈ Finset.Icc 2 (t + 1),
          2 * ((z : ℝ) - 1) ^ (j - 2) * (z : ℝ) ^ (t + 1 - j) * (2 / (j : ℝ))) =
        2 * ∑ m ∈ Finset.range t,
          ((z : ℝ) - 1) ^ m * (z : ℝ) ^ (t - 1 - m) * (2 / ((m : ℝ) + 2)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun j _ ↦ j - 2)
      (fun j hj ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega))
      (fun j₁ hj₁ j₂ hj₂ h ↦ by
        have := Finset.mem_Icc.mp hj₁; have := Finset.mem_Icc.mp hj₂; omega)
      (fun m hm ↦ ⟨m + 2, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hm; omega⟩,
        by omega⟩)
      (fun j hj ↦ ?_)
    have hj' := Finset.mem_Icc.mp hj
    have hcast : ((j - 2 : ℕ) : ℝ) + 2 = (j : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel hj'.1
    rw [nat_sub_shift_two hj'.1 hj'.2, hcast]
    ring
  rw [hhub_fiber, hbot_fiber, hshift]
  ring

/-- At generation `t = 1`, the network local clustering coefficient of $G_1^z$ ($z > 2$) equals
$\frac{1}{3 z} \left(\frac{1}{2 z - 1} + (z - 1) + \frac{4 (z - 1)}{3} + 2\right)$. -/
theorem localClusteringCoeff_hierarchicalNet_one {z : ℕ} (hz : 2 < z) :
    (hierarchicalNet z 1).localClusteringCoeff =
      (1 / (2 * (z : ℝ) - 1) + ((z : ℝ) - 1) + 4 * ((z : ℝ) - 1) / 3 + 2) / (3 * (z : ℝ)) := by
  rw [localClusteringCoeff_hierarchicalNet_eq hz 1, Finset.sum_range_one,
    show Finset.Icc (2 : ℕ) 2 = {2} from rfl, Finset.sum_singleton]
  have hz2 : (z : ℝ) - 2 ≠ 0 := by
    have : (2 : ℝ) < (z : ℝ) := by exact_mod_cast hz
    linarith
  have hhub1 : (2 * ((z : ℝ) - 1) ^ (1 + 1) - 2) / ((z : ℝ) - 2) - 1 = 2 * (z : ℝ) - 1 := by
    field_simp [hz2]; ring
  have hhub0 : (2 * ((z : ℝ) - 1) ^ (0 + 1) - 2) / ((z : ℝ) - 2) - 1 = 1 := by
    field_simp [hz2]; ring
  rw [hhub1, hhub0]
  norm_num
  ring

/-- At block count `z = 3` and generation `t = 1`, the network local clustering coefficient of
$G_1^3$ equals `103 / 135`. -/
theorem localClusteringCoeff_hierarchicalNet_three_one :
    (hierarchicalNet 3 1).localClusteringCoeff = 103 / 135 := by
  rw [localClusteringCoeff_hierarchicalNet_one (by decide : 2 < 3)]
  norm_num

/-! ### Telescoping Step Difference, Monotonicity, and Uniform Positive Lower Bound -/

/-- Exact telescoping identity for the generation step difference
$\overline{C}(G_{t+1}^z) - \overline{C}(G_t^z)$ for all $z > 2$ and $t \in \mathbb{N}$. -/
theorem localClusteringCoeff_hierarchicalNet_succ_sub {z : ℕ} (hz : 2 < z) (t : ℕ) :
    (hierarchicalNet z (t + 1)).localClusteringCoeff -
        (hierarchicalNet z t).localClusteringCoeff =
      (1 / ((2 * ((z : ℝ) - 1) ^ (t + 2) - 2) / ((z : ℝ) - 2) - 1) -
        1 / ((2 * ((z : ℝ) - 1) ^ (t + 1) - 2) / ((z : ℝ) - 2) - 1) +
        4 * ((z : ℝ) - 1) ^ (t + 1) / ((t : ℝ) + 3) -
        4 * ((z : ℝ) - 1) ^ (t + 1) / ((t : ℝ) + 2)) /
        (3 * (z : ℝ) ^ (t + 1)) := by
  rw [localClusteringCoeff_hierarchicalNet_eq hz (t + 1),
    localClusteringCoeff_hierarchicalNet_eq hz t, Finset.sum_range_succ]
  have hz_pos : (0 : ℝ) < (z : ℝ) := by
    have : (2 : ℝ) < (z : ℝ) := by exact_mod_cast hz
    linarith
  have hhub_scale :
      (∑ m ∈ Finset.range t,
          ((z : ℝ) - 1) * (z : ℝ) ^ (t + 1 - 1 - m) /
            ((2 * ((z : ℝ) - 1) ^ (m + 1) - 2) / ((z : ℝ) - 2) - 1)) =
        (z : ℝ) * ∑ m ∈ Finset.range t,
          ((z : ℝ) - 1) * (z : ℝ) ^ (t - 1 - m) /
            ((2 * ((z : ℝ) - 1) ^ (m + 1) - 2) / ((z : ℝ) - 2) - 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmt : m < t := Finset.mem_range.mp hm
    have hexp : t + 1 - 1 - m = (t - 1 - m) + 1 := by omega
    rw [hexp, pow_succ]
    ring
  have hIcc_split : Finset.Icc 2 (t + 2) = insert (t + 2) (Finset.Icc 2 (t + 1)) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc_split, Finset.sum_insert (by simp)]
  have hbot_scale :
      (∑ j ∈ Finset.Icc 2 (t + 1),
          2 * ((z : ℝ) - 1) ^ (j - 2) * (z : ℝ) ^ (t + 1 + 1 - j) * (2 / (j : ℝ))) =
        (z : ℝ) * ∑ j ∈ Finset.Icc 2 (t + 1),
          2 * ((z : ℝ) - 1) ^ (j - 2) * (z : ℝ) ^ (t + 1 - j) * (2 / (j : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [nat_succ_sub_eq_succ (Finset.mem_Icc.mp hj).2, pow_succ]
    ring
  rw [hhub_scale, hbot_scale, Nat.add_sub_cancel, Nat.sub_self, Nat.add_sub_cancel t 2,
    Nat.sub_self, pow_zero, pow_succ]
  push_cast
  have hzt_ne : (z : ℝ) ^ t ≠ 0 := (pow_pos hz_pos t).ne'
  field_simp [hzt_ne, hz_pos.ne']
  ring

/-- For every block count $z > 2$, the network local clustering coefficient $\overline{C}(G_t^z)$
is strictly decreasing in the generation $t \in \mathbb{N}$. -/
theorem strictAnti_localClusteringCoeff_hierarchicalNet {z : ℕ} (hz : 2 < z) :
    StrictAnti (fun t : ℕ ↦ (hierarchicalNet z t).localClusteringCoeff) := by
  refine strictAnti_nat_of_succ_lt fun t ↦ ?_
  suffices hneg :
      (hierarchicalNet z (t + 1)).localClusteringCoeff -
        (hierarchicalNet z t).localClusteringCoeff < 0 by linarith
  rw [localClusteringCoeff_hierarchicalNet_succ_sub hz t]
  have hz_gt : (2 : ℝ) < (z : ℝ) := by exact_mod_cast hz
  have hz1_pos : (0 : ℝ) < (z : ℝ) - 1 := by linarith
  have hpow_lt : ((z : ℝ) - 1) ^ (t + 1) < ((z : ℝ) - 1) ^ (t + 2) := by
    rw [pow_succ ((z : ℝ) - 1) (t + 1)]
    exact lt_mul_of_one_lt_right (pow_pos hz1_pos _) (by linarith)
  have hd1_pos : (0 : ℝ) < (2 * ((z : ℝ) - 1) ^ (t + 1) - 2) / ((z : ℝ) - 2) - 1 := by
    rw [← cast_clustHubDeg hz t]
    have : (2 : ℝ) ≤ (clustHubDeg z t : ℝ) := by exact_mod_cast two_le_clustHubDeg hz t
    linarith
  have hd_lt :
      (2 * ((z : ℝ) - 1) ^ (t + 1) - 2) / ((z : ℝ) - 2) - 1 <
        (2 * ((z : ℝ) - 1) ^ (t + 2) - 2) / ((z : ℝ) - 2) - 1 := by
    have hdiv :
        (2 * ((z : ℝ) - 1) ^ (t + 1) - 2) / ((z : ℝ) - 2) <
          (2 * ((z : ℝ) - 1) ^ (t + 2) - 2) / ((z : ℝ) - 2) :=
      div_lt_div_of_pos_right (by linarith) (by linarith)
    linarith
  have hhub_lt := one_div_lt_one_div_of_lt hd1_pos hd_lt
  have hnum_pos : (0 : ℝ) < 4 * ((z : ℝ) - 1) ^ (t + 1) := mul_pos (by norm_num) (pow_pos hz1_pos _)
  have hbot_lt :
      4 * ((z : ℝ) - 1) ^ (t + 1) / ((t : ℝ) + 3) <
        4 * ((z : ℝ) - 1) ^ (t + 1) / ((t : ℝ) + 2) :=
    div_lt_div_of_pos_left hnum_pos (by positivity) (by linarith)
  exact div_neg_of_neg_of_pos (by linarith) (by positivity)

/-- Monotone-decreasing (`Antitone`) property of the network local clustering coefficient
$\overline{C}(G_t^z)$ in $t \in \mathbb{N}$ for every $z > 2$. -/
theorem antitone_localClusteringCoeff_hierarchicalNet {z : ℕ} (hz : 2 < z) :
    Antitone (fun t : ℕ ↦ (hierarchicalNet z t).localClusteringCoeff) :=
  (strictAnti_localClusteringCoeff_hierarchicalNet hz).antitone

/-- Explicit uniform positive lower bound on the network local clustering coefficient: for every
block count $z > 2$ and generation $t \in \mathbb{N}$,
$\frac{z + 1}{3 z} \le \overline{C}(G_t^z)$ (and hence $\frac{1}{3} < \overline{C}(G_t^z)$). -/
theorem le_localClusteringCoeff_hierarchicalNet {z : ℕ} (hz : 2 < z) (t : ℕ) :
    ((z : ℝ) + 1) / (3 * (z : ℝ)) ≤ (hierarchicalNet z t).localClusteringCoeff := by
  have hz_gt : (2 : ℝ) < (z : ℝ) := by exact_mod_cast hz
  have hz_pos : (0 : ℝ) < (z : ℝ) := by linarith
  have hz1_pos : (0 : ℝ) < (z : ℝ) - 1 := by linarith
  cases t with
  | zero =>
    rw [localClusteringCoeff_hierarchicalNet_zero]
    exact (div_le_one (by positivity)).mpr (by linarith)
  | succ t =>
    rw [localClusteringCoeff_hierarchicalNet_eq hz (t + 1)]
    have hhub_top_nonneg :
        (0 : ℝ) ≤ 1 / ((2 * ((z : ℝ) - 1) ^ (t + 2) - 2) / ((z : ℝ) - 2) - 1) := by
      rw [← cast_clustHubDeg hz (t + 1)]
      have : (2 : ℝ) ≤ (clustHubDeg z (t + 1) : ℝ) := by
        exact_mod_cast two_le_clustHubDeg hz (t + 1)
      exact one_div_nonneg.mpr (by linarith)
    have hhub_ge :
        ((z : ℝ) - 1) * (z : ℝ) ^ t ≤
          ∑ m ∈ Finset.range (t + 1),
            ((z : ℝ) - 1) * (z : ℝ) ^ (t + 1 - 1 - m) /
              ((2 * ((z : ℝ) - 1) ^ (m + 1) - 2) / ((z : ℝ) - 2) - 1) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.succ_pos t))]
      have h0_val :
          ((z : ℝ) - 1) * (z : ℝ) ^ (t + 1 - 1 - 0) /
            ((2 * ((z : ℝ) - 1) ^ (0 + 1) - 2) / ((z : ℝ) - 2) - 1) =
            ((z : ℝ) - 1) * (z : ℝ) ^ t := by
        rw [← cast_clustHubDeg hz 0, clustHubDeg_zero hz]; norm_num
      have hrest : (0 : ℝ) ≤ ∑ m ∈ (Finset.range (t + 1)).erase 0,
          ((z : ℝ) - 1) * (z : ℝ) ^ (t + 1 - 1 - m) /
            ((2 * ((z : ℝ) - 1) ^ (m + 1) - 2) / ((z : ℝ) - 2) - 1) :=
        Finset.sum_nonneg fun m _ ↦ by
          rw [← cast_clustHubDeg hz m]
          have : (2 : ℝ) ≤ (clustHubDeg z m : ℝ) := by exact_mod_cast two_le_clustHubDeg hz m
          exact div_nonneg (mul_nonneg hz1_pos.le (pow_nonneg hz_pos.le _)) (by linarith)
      linarith
    have hbot_last_nonneg :
        (0 : ℝ) ≤ 2 * ((z : ℝ) - 1) ^ (t + 1) * (2 / (((t + 1 : ℕ) : ℝ) + 2)) :=
      mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hz1_pos.le _)) (by positivity)
    have hbot_ge :
        2 * (z : ℝ) ^ t ≤
          ∑ j ∈ Finset.Icc 2 (t + 2),
            2 * ((z : ℝ) - 1) ^ (j - 2) * (z : ℝ) ^ (t + 2 - j) * (2 / (j : ℝ)) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩ : 2 ∈ _)]
      have h2_val :
          2 * ((z : ℝ) - 1) ^ ((2 : ℕ) - 2) * (z : ℝ) ^ (t + 2 - 2) *
            (2 / ((2 : ℕ) : ℝ)) = 2 * (z : ℝ) ^ t := by
        rw [Nat.sub_self, pow_zero, Nat.add_sub_cancel]; norm_num
      have hrest : (0 : ℝ) ≤ ∑ j ∈ (Finset.Icc 2 (t + 2)).erase 2,
          2 * ((z : ℝ) - 1) ^ (j - 2) * (z : ℝ) ^ (t + 2 - j) * (2 / (j : ℝ)) :=
        Finset.sum_nonneg fun j _ ↦
          mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hz1_pos.le _))
            (pow_nonneg hz_pos.le _)) (by positivity)
      linarith
    have hnum_ge :
        ((z : ℝ) + 1) * (z : ℝ) ^ t ≤
          1 / ((2 * ((z : ℝ) - 1) ^ (t + 2) - 2) / ((z : ℝ) - 2) - 1) +
            (∑ m ∈ Finset.range (t + 1),
              ((z : ℝ) - 1) * (z : ℝ) ^ (t + 1 - 1 - m) /
                ((2 * ((z : ℝ) - 1) ^ (m + 1) - 2) / ((z : ℝ) - 2) - 1)) +
            2 * ((z : ℝ) - 1) ^ (t + 1) * (2 / (((t + 1 : ℕ) : ℝ) + 2)) +
            (∑ j ∈ Finset.Icc 2 (t + 2),
              2 * ((z : ℝ) - 1) ^ (j - 2) * (z : ℝ) ^ (t + 2 - j) * (2 / (j : ℝ))) := by
      linarith
    have hdiv := div_le_div_of_nonneg_right hnum_ge
      (by positivity : (0 : ℝ) ≤ 3 * (z : ℝ) ^ (t + 1))
    have hlhs :
        ((z : ℝ) + 1) * (z : ℝ) ^ t / (3 * (z : ℝ) ^ (t + 1)) =
          ((z : ℝ) + 1) / (3 * (z : ℝ)) := by
      rw [pow_succ]
      have hzt_ne : (z : ℝ) ^ t ≠ 0 := (pow_pos hz_pos t).ne'
      field_simp [hzt_ne, hz_pos.ne']
    rwa [hlhs] at hdiv

/-- For every block count $z > 2$, there exists a strictly positive constant $c > 0$ bounding
$\overline{C}(G_t^z)$ from below uniformly across all generations $t \in \mathbb{N}$. -/
theorem exists_pos_lower_bound_localClusteringCoeff {z : ℕ} (hz : 2 < z) :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℕ, c ≤ (hierarchicalNet z t).localClusteringCoeff :=
  ⟨((z : ℝ) + 1) / (3 * (z : ℝ)), by positivity, le_localClusteringCoeff_hierarchicalNet hz⟩

/-! ### Exact Asymptotic Limit and Sharp $z = 3$ Bounds -/

/-- Exact large-generation limit of the network local clustering coefficient
$\lim_{t \to \infty} \overline{C}(G_t^z)$ for $z > 2$: the sum of the hub series
$\frac{z - 1}{3 z} \sum_{m = 0}^\infty \frac{z^{-m}}{k_m(z) - 1}$ and the logarithmic bottom
contribution $\frac{4 z}{3 (z - 1)^2} \left(\ln z - \frac{z - 1}{z}\right)$. -/
noncomputable def asymptoticLocalClusteringCoeff (z : ℕ) : ℝ :=
  (((z : ℝ) - 1) / (3 * (z : ℝ))) *
      (∑' m : ℕ, 1 / ((z : ℝ) ^ m *
        ((2 * ((z : ℝ) - 1) ^ (m + 1) - 2) / ((z : ℝ) - 2) - 1))) +
    (4 * (z : ℝ) / (3 * ((z : ℝ) - 1) ^ 2)) *
      (Real.log (z : ℝ) - ((z : ℝ) - 1) / (z : ℝ))

/-- Unfolding formula for `Papers.arxiv_2203_12361.asymptoticLocalClusteringCoeff`. -/
theorem asymptoticLocalClusteringCoeff_def (z : ℕ) :
    asymptoticLocalClusteringCoeff z =
      (((z : ℝ) - 1) / (3 * (z : ℝ))) *
          (∑' m : ℕ, 1 / ((z : ℝ) ^ m *
            ((2 * ((z : ℝ) - 1) ^ (m + 1) - 2) / ((z : ℝ) - 2) - 1))) +
        (4 * (z : ℝ) / (3 * ((z : ℝ) - 1) ^ 2)) *
          (Real.log (z : ℝ) - ((z : ℝ) - 1) / (z : ℝ)) :=
  rfl

private lemma summable_hub_clustering_series {z : ℕ} (hz : 2 < z) :
    Summable fun m : ℕ ↦
      1 / ((z : ℝ) ^ m * ((2 * ((z : ℝ) - 1) ^ (m + 1) - 2) / ((z : ℝ) - 2) - 1)) := by
  have hz_gt : (2 : ℝ) < (z : ℝ) := by exact_mod_cast hz
  have hz_pos : (0 : ℝ) < (z : ℝ) := by linarith
  have hgeom : Summable fun m : ℕ ↦ ((1 : ℝ) / (z : ℝ)) ^ m :=
    summable_geometric_of_lt_one (by positivity) ((div_lt_one hz_pos).mpr (by linarith))
  refine Summable.of_nonneg_of_le (fun m ↦ ?_) (fun m ↦ ?_) hgeom
  · rw [← cast_clustHubDeg hz m]
    have : (2 : ℝ) ≤ (clustHubDeg z m : ℝ) := by exact_mod_cast two_le_clustHubDeg hz m
    exact one_div_nonneg.mpr (mul_nonneg (by positivity) (by linarith))
  · rw [← cast_clustHubDeg hz m, one_div_pow]
    have : (2 : ℝ) ≤ (clustHubDeg z m : ℝ) := by exact_mod_cast two_le_clustHubDeg hz m
    have hge : (z : ℝ) ^ m * 1 ≤ (z : ℝ) ^ m * ((clustHubDeg z m : ℝ) - 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    rw [mul_one] at hge
    exact one_div_le_one_div_of_le (pow_pos hz_pos m) hge

private lemma localClusteringCoeff_asymptotic_decomp {z : ℕ} (hz : 2 < z) (t : ℕ) :
    (hierarchicalNet z t).localClusteringCoeff =
      1 / (3 * (z : ℝ) ^ t *
          ((2 * ((z : ℝ) - 1) ^ (t + 1) - 2) / ((z : ℝ) - 2) - 1)) +
        (((z : ℝ) - 1) / (3 * (z : ℝ))) *
          (∑ m ∈ Finset.range t,
            1 / ((z : ℝ) ^ m *
              ((2 * ((z : ℝ) - 1) ^ (m + 1) - 2) / ((z : ℝ) - 2) - 1))) +
        (4 / 3 : ℝ) * (((z : ℝ) - 1) / (z : ℝ)) ^ t * (1 / ((t : ℝ) + 2)) +
        (4 * (z : ℝ) / (3 * ((z : ℝ) - 1) ^ 2)) *
          ((∑ n ∈ Finset.range (t + 1),
            (((z : ℝ) - 1) / (z : ℝ)) ^ (n + 1) / ((n : ℝ) + 1)) -
            ((z : ℝ) - 1) / (z : ℝ)) := by
  have hz_gt : (2 : ℝ) < (z : ℝ) := by exact_mod_cast hz
  have hz_pos : (0 : ℝ) < (z : ℝ) := by linarith
  have hz1_pos : (0 : ℝ) < (z : ℝ) - 1 := by linarith
  cases t with
  | zero =>
    rw [localClusteringCoeff_hierarchicalNet_zero, Finset.sum_range_zero, Finset.sum_range_one,
      ← cast_clustHubDeg hz 0, clustHubDeg_zero hz]
    simp only [pow_zero, Nat.cast_zero, zero_add, mul_zero, add_zero, div_one]
    field_simp [hz1_pos.ne', hz_pos.ne']
    ring
  | succ t =>
    rw [localClusteringCoeff_hierarchicalNet_eq hz (t + 1), add_div, add_div, add_div, div_div]
    congr 1
    · congr 1
      · congr 1
        · ring
        · rw [Finset.sum_div, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          have hmt : m ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
          have hsub : t + 1 - 1 - m = t - m := by omega
          have hzt_split : (z : ℝ) ^ (t + 1) = (z : ℝ) ^ (t - m) * (z : ℝ) ^ m * (z : ℝ) := by
            rw [← pow_add, ← pow_succ]
            exact congrArg ((z : ℝ) ^ ·) (by omega)
          rw [hsub, hzt_split]
          have hzm_ne : (z : ℝ) ^ m ≠ 0 := (pow_pos hz_pos m).ne'
          have hztm_ne : (z : ℝ) ^ (t - m) ≠ 0 := (pow_pos hz_pos (t - m)).ne'
          field_simp [hzm_ne, hztm_ne, hz_pos.ne']
      · rw [div_pow]
        have hzt_ne : (z : ℝ) ^ (t + 1) ≠ 0 := (pow_pos hz_pos _).ne'
        field_simp [hzt_ne]
        ring
    · rw [Finset.sum_range_succ' (f := fun n ↦
        (((z : ℝ) - 1) / (z : ℝ)) ^ (n + 1) / ((n : ℝ) + 1))]
      simp only [Nat.cast_zero, zero_add, pow_one, div_one, add_sub_cancel_right]
      rw [Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_bij (fun j _ ↦ j - 2)
        (fun j hj ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega))
        (fun j₁ hj₁ j₂ hj₂ h ↦ by
          have := Finset.mem_Icc.mp hj₁; have := Finset.mem_Icc.mp hj₂; omega)
        (fun k hk ↦ ⟨k + 2, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩,
          by omega⟩)
        (fun j hj ↦ ?_)
      have hj' := Finset.mem_Icc.mp hj
      have hk1 : (j - 2) + 1 + 1 = j := by
        have := Nat.sub_add_cancel hj'.1; omega
      have hcast : ((j - 2 + 1 : ℕ) : ℝ) + 1 = (j : ℝ) := by exact_mod_cast hk1
      have hj_eq : (z : ℝ) ^ j = (z : ℝ) * (z : ℝ) ^ (j - 1) := by
        rw [← pow_succ']
        exact congrArg ((z : ℝ) ^ ·) (Nat.sub_add_cancel (by have := hj'.1; omega)).symm
      have hz1_eq : ((z : ℝ) - 1) ^ j = ((z : ℝ) - 1) ^ 2 * ((z : ℝ) - 1) ^ (j - 2) := by
        rw [← pow_add]
        exact congrArg (((z : ℝ) - 1) ^ ·)
          (Nat.add_comm 2 (j - 2) ▸ (Nat.sub_add_cancel hj'.1).symm)
      have hzt_split :
          (z : ℝ) ^ (t + 1) = (z : ℝ) ^ (t + 2 - j) * (z : ℝ) ^ (j - 1) := by
        rw [← pow_add]
        exact congrArg ((z : ℝ) ^ ·) (nat_succ_sub_split hj'.1 hj'.2)
      rw [hk1, hcast, div_pow, hj_eq, hz1_eq, hzt_split]
      have hzj_ne : (z : ℝ) ^ (j - 1) ≠ 0 := (pow_pos hz_pos _).ne'
      have hzt_ne : (z : ℝ) ^ (t + 2 - j) ≠ 0 := (pow_pos hz_pos _).ne'
      have hj_ne : (j : ℝ) ≠ 0 := by
        have : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj'.1
        linarith
      field_simp [hz_pos.ne', hz1_pos.ne', hzj_ne, hzt_ne, hj_ne]
      ring

/-- For every block count $z > 2$, the network local clustering coefficient $\overline{C}(G_t^z)$
converges to `Papers.arxiv_2203_12361.asymptoticLocalClusteringCoeff z` as $t \to \infty$. -/
theorem tendsto_localClusteringCoeff_hierarchicalNet {z : ℕ} (hz : 2 < z) :
    Filter.Tendsto (fun t : ℕ ↦ (hierarchicalNet z t).localClusteringCoeff)
      Filter.atTop (nhds (asymptoticLocalClusteringCoeff z)) := by
  have hz_gt : (2 : ℝ) < (z : ℝ) := by exact_mod_cast hz
  have hz_pos : (0 : ℝ) < (z : ℝ) := by linarith
  have hz1_pos : (0 : ℝ) < (z : ℝ) - 1 := by linarith
  simp_rw [localClusteringCoeff_asymptotic_decomp hz]
  have hterm1 :
      Filter.Tendsto
        (fun t : ℕ ↦ 1 / (3 * (z : ℝ) ^ t *
          ((2 * ((z : ℝ) - 1) ^ (t + 1) - 2) / ((z : ℝ) - 2) - 1)))
        Filter.atTop (nhds 0) := by
    refine squeeze_zero (fun t ↦ ?_) (fun t ↦ ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        ((div_lt_one hz_pos).mpr (by linarith)) :
          Filter.Tendsto (fun t : ℕ ↦ ((1 : ℝ) / (z : ℝ)) ^ t) Filter.atTop (nhds 0))
    · rw [← cast_clustHubDeg hz t]
      have : (2 : ℝ) ≤ (clustHubDeg z t : ℝ) := by exact_mod_cast two_le_clustHubDeg hz t
      exact one_div_nonneg.mpr (mul_nonneg (by positivity) (by linarith))
    · rw [← cast_clustHubDeg hz t, one_div_pow]
      have : (2 : ℝ) ≤ (clustHubDeg z t : ℝ) := by exact_mod_cast two_le_clustHubDeg hz t
      have hge : (z : ℝ) ^ t ≤ 3 * (z : ℝ) ^ t * ((clustHubDeg z t : ℝ) - 1) := by
        calc (z : ℝ) ^ t = (z : ℝ) ^ t * 1 := (mul_one _).symm
          _ ≤ (z : ℝ) ^ t * (3 * ((clustHubDeg z t : ℝ) - 1)) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = 3 * (z : ℝ) ^ t * ((clustHubDeg z t : ℝ) - 1) := by ring
      exact one_div_le_one_div_of_le (pow_pos hz_pos t) hge
  have hterm2 := ((summable_hub_clustering_series hz).hasSum.tendsto_sum_nat).const_mul
    (((z : ℝ) - 1) / (3 * (z : ℝ)))
  have hterm3 :
      Filter.Tendsto
        (fun t : ℕ ↦ (4 / 3 : ℝ) * (((z : ℝ) - 1) / (z : ℝ)) ^ t * (1 / ((t : ℝ) + 2)))
        Filter.atTop (nhds 0) := by
    have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hz1_pos.le hz_pos.le)
      ((div_lt_one hz_pos).mpr (by linarith))).const_mul (4 / 3 : ℝ)
    rw [mul_zero] at hpow
    refine squeeze_zero (fun _ ↦ mul_nonneg (mul_nonneg (by norm_num)
      (pow_nonneg (div_nonneg hz1_pos.le hz_pos.le) _)) (by positivity)) (fun t ↦ ?_) hpow
    have hle1 : 1 / ((t : ℝ) + 2) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    exact (mul_le_mul_of_nonneg_left hle1 (mul_nonneg (by norm_num)
      (pow_nonneg (div_nonneg hz1_pos.le hz_pos.le) _))).trans_eq (mul_one _)
  have hterm4 :
      Filter.Tendsto
        (fun t : ℕ ↦ (4 * (z : ℝ) / (3 * ((z : ℝ) - 1) ^ 2)) *
          ((∑ n ∈ Finset.range (t + 1),
            (((z : ℝ) - 1) / (z : ℝ)) ^ (n + 1) / ((n : ℝ) + 1)) -
            ((z : ℝ) - 1) / (z : ℝ)))
        Filter.atTop
        (nhds ((4 * (z : ℝ) / (3 * ((z : ℝ) - 1) ^ 2)) *
          (Real.log (z : ℝ) - ((z : ℝ) - 1) / (z : ℝ)))) := by
    let x : ℝ := ((z : ℝ) - 1) / (z : ℝ)
    have habs : |x| < 1 := by
      rw [abs_of_nonneg (div_nonneg hz1_pos.le hz_pos.le)]
      exact (div_lt_one hz_pos).mpr (by linarith)
    have hhasSum := Real.hasSum_pow_div_log_of_abs_lt_one habs
    have h1x : 1 - x = (z : ℝ)⁻¹ := by
      dsimp [x]; field_simp [hz_pos.ne']; ring
    rw [h1x, Real.log_inv, neg_neg] at hhasSum
    exact ((hhasSum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)).sub
      tendsto_const_nhds).const_mul _
  simpa [asymptoticLocalClusteringCoeff_def] using ((hterm1.add hterm2).add hterm3).add hterm4

/-- For every block count $z > 2$ and generation $t \in \mathbb{N}$, the asymptotic limit
`Papers.arxiv_2203_12361.asymptoticLocalClusteringCoeff z` is bounded above by
$\overline{C}(G_t^z)$. -/
theorem asymptoticLocalClusteringCoeff_le_localClusteringCoeff {z : ℕ} (hz : 2 < z) (t : ℕ) :
    asymptoticLocalClusteringCoeff z ≤ (hierarchicalNet z t).localClusteringCoeff :=
  (antitone_localClusteringCoeff_hierarchicalNet hz).le_of_tendsto
    (tendsto_localClusteringCoeff_hierarchicalNet hz) t

/-- Positive lower bound $\frac{z + 1}{3 z} \le L(z)$ on the asymptotic network clustering
coefficient for every $z > 2$. -/
theorem le_asymptoticLocalClusteringCoeff {z : ℕ} (hz : 2 < z) :
    ((z : ℝ) + 1) / (3 * (z : ℝ)) ≤ asymptoticLocalClusteringCoeff z :=
  ge_of_tendsto' (tendsto_localClusteringCoeff_hierarchicalNet hz)
    (le_localClusteringCoeff_hierarchicalNet hz)

/-- Existence of a strictly positive asymptotic limit $L > 0$ of $\overline{C}(G_t^z)$ as
$t \to \infty$ for every block count $z > 2$. -/
theorem exists_pos_tendsto_localClusteringCoeff {z : ℕ} (hz : 2 < z) :
    ∃ L : ℝ, 0 < L ∧
      Filter.Tendsto (fun t : ℕ ↦ (hierarchicalNet z t).localClusteringCoeff)
        Filter.atTop (nhds L) :=
  ⟨asymptoticLocalClusteringCoeff z,
    lt_of_lt_of_le (by positivity) (le_asymptoticLocalClusteringCoeff hz),
    tendsto_localClusteringCoeff_hierarchicalNet hz⟩

/-- Sharp analytical bounds on the $z = 3$ asymptotic clustering limit:
$0.671 < \lim_{t \to \infty} \overline{C}(G_t^3) < 0.672$
(in particular $\frac{3}{5} < \frac{2}{3} < \lim_{t \to \infty} \overline{C}(G_t^3)$). -/
theorem asymptoticLocalClusteringCoeff_three_bounds :
    (671 : ℝ) / 1000 < asymptoticLocalClusteringCoeff 3 ∧
      asymptoticLocalClusteringCoeff 3 < (672 : ℝ) / 1000 := by
  rw [asymptoticLocalClusteringCoeff_def]
  let f : ℕ → ℝ := fun m ↦
    1 / ((3 : ℝ) ^ m * ((2 * ((3 : ℝ) - 1) ^ (m + 1) - 2) / ((3 : ℝ) - 2) - 1))
  have hf_simp : ∀ m : ℕ, f m = 1 / ((3 : ℝ) ^ m * ((2 : ℝ) ^ (m + 2) - 3)) := fun m ↦ by
    dsimp [f]
    norm_num
    ring
  have hf_nonneg : ∀ m : ℕ, 0 ≤ f m := fun m ↦ by
    rw [hf_simp]
    have hpow : (4 : ℝ) ≤ (2 : ℝ) ^ (m + 2) := by
      calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
        _ ≤ (2 : ℝ) ^ (m + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
    exact one_div_nonneg.mpr (mul_nonneg (by positivity) (by linarith))
  have hsum : Summable f := summable_hub_clustering_series (by decide : 2 < 3)
  have hpartial : ∑ m ∈ Finset.range 4, f m = 54788 / 50895 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [hf_simp]
    norm_num
  have hlo_tsum : (54788 : ℝ) / 50895 ≤ ∑' m : ℕ, f m := by
    rw [← hpartial]
    exact hsum.sum_le_tsum (Finset.range 4) (fun m _ ↦ hf_nonneg m)
  have hrem_le : ∑' k : ℕ, f (k + 4) ≤ 1 / 2160 := by
    have hgeom : Summable fun k : ℕ ↦ (1 / 2592 : ℝ) * (1 / 6 : ℝ) ^ k :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hgeom_val : (∑' k : ℕ, (1 / 2592 : ℝ) * (1 / 6 : ℝ) ^ k) = 1 / 2160 := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
    rw [← hgeom_val]
    refine Summable.tsum_le_tsum (fun k ↦ ?_) (hsum.comp_injective (add_left_injective 4)) hgeom
    rw [hf_simp]
    have h2 : (2 : ℝ) ^ (k + 4 + 1) ≤ (2 : ℝ) ^ (k + 4 + 2) - 3 := by
      have hge : (32 : ℝ) ≤ (2 : ℝ) ^ (k + 5) := by
        calc (32 : ℝ) = (2 : ℝ) ^ 5 := by norm_num
          _ ≤ (2 : ℝ) ^ (k + 5) := pow_le_pow_right₀ (by norm_num) (by omega)
      rw [show (2 : ℝ) ^ (k + 4 + 2) = 2 * (2 : ℝ) ^ (k + 5) by ring]
      linarith
    have hden_ge :
        2592 * (6 : ℝ) ^ k ≤ (3 : ℝ) ^ (k + 4) * ((2 : ℝ) ^ (k + 4 + 2) - 3) := by
      calc (2592 : ℝ) * (6 : ℝ) ^ k
          = (3 : ℝ) ^ (k + 4) * (2 : ℝ) ^ (k + 4 + 1) := by
            rw [show (6 : ℝ) ^ k = (3 : ℝ) ^ k * (2 : ℝ) ^ k by rw [← mul_pow]; norm_num]; ring
        _ ≤ (3 : ℝ) ^ (k + 4) * ((2 : ℝ) ^ (k + 4 + 2) - 3) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
    rw [show (1 / 2592 : ℝ) * (1 / 6 : ℝ) ^ k = 1 / (2592 * (6 : ℝ) ^ k) by rw [one_div_pow]; ring]
    exact one_div_le_one_div_of_le (by positivity) hden_ge
  have hhi_tsum : (∑' m : ℕ, f m) ≤ 54788 / 50895 + 1 / 2160 := by
    rw [← hsum.sum_add_tsum_nat_add 4, hpartial]
    linarith
  have hlog_gt : (1.0986122885 : ℝ) < Real.log 3 := Real.log_three_gt_d9
  have hlog_lt : Real.log 3 < (1.0986122888 : ℝ) := Real.log_three_lt_d9
  change (671 : ℝ) / 1000 < _ * (∑' m : ℕ, f m) + _ ∧ _ * (∑' m : ℕ, f m) + _ < (672 : ℝ) / 1000
  push_cast
  norm_num only
  constructor <;> linarith

/-- For every generation $t \in \mathbb{N}$, the $z = 3$ network local clustering coefficient
satisfies $\frac{671}{1000} < \overline{C}(G_t^3)$ (and in particular
$\frac{2}{3} < \overline{C}(G_t^3)$). -/
theorem gt_671_div_1000_localClusteringCoeff_three (t : ℕ) :
    (671 : ℝ) / 1000 < (hierarchicalNet 3 t).localClusteringCoeff :=
  lt_of_lt_of_le asymptoticLocalClusteringCoeff_three_bounds.1
    (asymptoticLocalClusteringCoeff_le_localClusteringCoeff (by decide : 2 < 3) t)

/-! ### Section 3.4 Errata Counterexamples -/

/-- Counterexample to the printed generation-`1` network clustering sum at block count `z = 3`:
$\overline{C}(G_1^3) = \frac{103}{135}$, whereas the printed generation-`1` sum evaluates to
$\frac{3}{5}$. -/
theorem erratum_clustering_one_line286_ne :
    (hierarchicalNet 3 1).localClusteringCoeff ≠
      1 / (3 * (3 : ℝ)) *
        (1 / ((3 : ℝ) * (2 * (3 : ℝ) - 1)) + 2 * ((3 : ℝ) - 1) / 3 + (3 : ℝ) + 1) := by
  rw [localClusteringCoeff_hierarchicalNet_three_one]
  norm_num

/-- Counterexample showing that at block count `z = 3`, the printed generation-`1` clustering sum
$\frac{1}{3 z} \left(\frac{1}{z (2 z - 1)} + \frac{2 (z - 1)}{3} + z + 1\right) = \frac{3}{5}$ does
not equal the rational simplification $\frac{5 z + 4}{9 z^2 (2 z - 1)} = \frac{19}{405}$. -/
theorem erratum_clustering_one_algebra_line287_ne :
    1 / (3 * (3 : ℝ)) *
        (1 / ((3 : ℝ) * (2 * (3 : ℝ) - 1)) + 2 * ((3 : ℝ) - 1) / 3 + (3 : ℝ) + 1) ≠
      (5 * (3 : ℝ) + 4) / (9 * (3 : ℝ) ^ 2 * (2 * (3 : ℝ) - 1)) := by
  norm_num

/-- Counterexample to the printed general network clustering formula (using single-edge
neighborhood counts $n_u = 1$) at $(z, t) = (3, 1)$: $\overline{C}(G_1^3) = \frac{103}{135}$,
whereas the printed general formula evaluates to $\frac{3}{5}$. -/
theorem erratum_clustering_formula_eq_C_ne :
    (hierarchicalNet 3 1).localClusteringCoeff ≠
      1 / (3 * (3 : ℝ) ^ 1) *
        (2 * ((3 : ℝ) - 2) ^ 2 /
            ((2 * ((3 : ℝ) - 1) ^ 2 - 2) * (2 * ((3 : ℝ) - 1) ^ 2 - 3)) +
          4 * ((3 : ℝ) - 1) ^ 1 / ((1 + 2) * (1 + 1)) +
          (∑ i ∈ Finset.range 1,
            2 * ((3 : ℝ) - 1) * ((3 : ℝ) - 2) ^ 2 * (3 : ℝ) ^ i /
              ((2 * ((3 : ℝ) - 1) ^ (1 - i) - 2) * (2 * ((3 : ℝ) - 1) ^ (1 - i) - 3))) +
          (∑ j ∈ Finset.Icc (2 : ℕ) 2,
            4 * ((3 : ℝ) - 1) ^ (j - 2) * (3 : ℝ) ^ (1 + 1 - j) /
              ((j : ℝ) * ((j : ℝ) - 1)))) := by
  rw [localClusteringCoeff_hierarchicalNet_three_one, Finset.sum_range_one,
    show Finset.Icc (2 : ℕ) 2 = {2} from rfl, Finset.sum_singleton]
  norm_num

/-- Disproof of the numerical limit value $0.5279$ for $\overline{C}(G_t^3)$ as $t \to \infty$:
$\overline{C}(G_t^3)$ does not converge to $0.5279$ (its true limit satisfies
$0.671 < \lim_{t \to \infty} \overline{C}(G_t^3) < 0.672$). -/
theorem erratum_clustering_three_limit_ne :
    ¬Filter.Tendsto (fun t : ℕ ↦ (hierarchicalNet 3 t).localClusteringCoeff)
      Filter.atTop (nhds ((5279 : ℝ) / 10000)) := fun hlim ↦ by
  have heq := tendsto_nhds_unique (tendsto_localClusteringCoeff_hierarchicalNet (by decide : 2 < 3))
    hlim
  have hb := asymptoticLocalClusteringCoeff_three_bounds.1
  linarith

end Papers.arxiv_2203_12361
