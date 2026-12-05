module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rameez Raja, Samir Ahmad Wagay, "Some
   invariants related to threshold and chain graphs", arXiv:2211.12309,
   https://arxiv.org/abs/2211.12309. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_12309.Defs
public import PaperLib.Combinatorics.SimpleGraph.FaultTolerantMetric
public import PaperLib.Combinatorics.SimpleGraph.MetricDimensionExtremal
public import PaperLib.Combinatorics.SimpleGraph.TreeMetricDimension
import Mathlib.Tactic.FinCases

/-!
# Metric Dimension of Threshold and Chain Graphs via Binary Creation Codes (`arxiv-2211.12309`)

Formalization of `§2` (`Thm \ref{y}`, `Thm \ref{i}`, `Algorithm-(a)`, `Lem \ref{b}`, `Rem@360`,
and `Exm@367`) from Rameez Raja & Samir Ahmad Wagay, *Some invariants related to threshold and
chain graphs* (`arXiv:2211.12309`, 2022-11-22), together with Case 1 errata analyses for literal
typos in `Algorithm-(a)` Step-2/Step-3 and `Lem \ref{b}(iii)`.

## Main declarations

* `Papers.arxiv_2211_12309.metricDim_creationThresholdGraph_blockBinaryString`: exact metric
  dimension formula `algAThresh s t` for connected threshold graphs (corrected `Algorithm-(a)`).
* `Papers.arxiv_2211_12309.metricDim_creationThresholdGraph_gt_one`,
  `Papers.arxiv_2211_12309.metricDim_creationThresholdGraph_bounds`,
  `Papers.arxiv_2211_12309.metricDim_creationThresholdGraph_eq_lower`,
  `Papers.arxiv_2211_12309.metricDim_creationThresholdGraph_eq_upper_iff`: `Thm \ref{y}` and
  `Thm \ref{i}` (sharp bounds and extremality characterizations).
* `Papers.arxiv_2211_12309.alg_a_step2_typo_counterexample`,
  `Papers.arxiv_2211_12309.alg_a_step3_typo_counterexample`: Case 1 errata witnesses for
  literal typos in `Algorithm-(a)` Step-2 and Step-3.
* `Papers.arxiv_2211_12309.metricDim_creationChainGraph_blockBinaryString`,
  `Papers.arxiv_2211_12309.chain_metricDim_eq_threshold_or_sub_one`: exact metric dimension
  `betaChain s t` for connected chain graphs and `Rem@360` (`β(H) ∈ {β(G) - 1, β(G)}`).
* `Papers.arxiv_2211_12309.lem_b_clauses`,
  `Papers.arxiv_2211_12309.lem_b_iii_counterexample`,
  `Papers.arxiv_2211_12309.lem_b_iii_repaired`: `Lem \ref{b}` clauses `(i)`, `(ii)`, `(iv)`
  and Case 1 counterexample + sharp repair for `(iii)`.
* `Papers.arxiv_2211_12309.exm_367_part1`, `Papers.arxiv_2211_12309.exm_367_part2`: `Exm@367`.

## Source correspondence

* `main.tex`:
  * `main.tex:278-284` (`Thm \ref{y}`): `metricDim_creationThresholdGraph_gt_one`.
  * `main.tex:286-295` (`Thm \ref{i}`): `metricDim_creationThresholdGraph_bounds`,
    `metricDim_creationThresholdGraph_eq_lower`, `metricDim_creationThresholdGraph_eq_upper_iff`.
  * `main.tex:298-308` (`Algorithm-(a)`): `metricDim_creationThresholdGraph_blockBinaryString`,
    `alg_a_step2_typo_counterexample`, `alg_a_step3_typo_counterexample`.
  * `main.tex:315-359` (`Lem \ref{b}`): `lem_b_clauses`, `lem_b_iii_counterexample`,
    `lem_b_iii_repaired`.
  * `main.tex:360-363` (`Rem@360`): `metricDim_creationChainGraph_blockBinaryString`,
    `chain_metricDim_eq_threshold_or_sub_one`.
  * `main.tex:367-369` (`Exm@367`): `exm_367_part1`, `exm_367_part2`.

## Formalization Notes

* `Algorithm-(a)` Step-2 (`main.tex:303`) omits `s₁ > 1, t₁ = 1, s₂ = 1, t₂ = 1` (requiring
  `s₂ > 1` in both disjuncts), refuted by `alg_a_step2_typo_counterexample`.
* `Algorithm-(a)` Step-3 (`main.tex:304`) prints `α₂ + (s₃ + t₃ - 1)` instead of
  `α₂ + (s₄ + t₄ - 1)`, refuted by `alg_a_step3_typo_counterexample`.
* `Lem \ref{b}(iii)` (`main.tex:333-334`) claims `β(H₂) = α' + t₂` without excluding
  `s₁ = t₁ = 1`, refuted by `lem_b_iii_counterexample` and repaired in `lem_b_iii_repaired`.
  All errata hold under standard Lean axioms and are logged in `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2211_12309

open SimpleGraph

/-! ### 1. Metric Generator Characterization on Block Normal Forms -/

section Characterization

private def blockChainGraph {k : ℕ} (s t : Fin k → ℕ) : SimpleGraph (DoubleNestedVert s t) where
  Adj | .inl u, .inr w | .inr w, .inl u => u.1 ≤ w.1 | .inl _, .inl _ | .inr _, .inr _ => False
  symm := ⟨fun x y h ↦ by rcases x with _ | _ <;> rcases y with _ | _ <;> simp_all⟩
  loopless := ⟨fun x h ↦ by rcases x with _ | _ <;> simp_all⟩

@[simp] private lemma blockChainGraph_adj_inl_inr {k : ℕ} {s t : Fin k → ℕ}
    {u : Σ i : Fin k, Fin (s i)} {w : Σ j : Fin k, Fin (t j)} :
    (blockChainGraph s t).Adj (.inl u) (.inr w) ↔ u.1 ≤ w.1 := Iff.rfl

@[simp] private lemma blockChainGraph_adj_inr_inl {k : ℕ} {s t : Fin k → ℕ}
    {w : Σ j : Fin k, Fin (t j)} {u : Σ i : Fin k, Fin (s i)} :
    (blockChainGraph s t).Adj (.inr w) (.inl u) ↔ u.1 ≤ w.1 := Iff.rfl

@[simp] private lemma not_blockChainGraph_adj_inl_inl {k : ℕ} {s t : Fin k → ℕ}
    (u₁ u₂ : Σ i : Fin k, Fin (s i)) : ¬ (blockChainGraph s t).Adj (.inl u₁) (.inl u₂) := id

@[simp] private lemma not_blockChainGraph_adj_inr_inr {k : ℕ} {s t : Fin k → ℕ}
    (w₁ w₂ : Σ j : Fin k, Fin (t j)) : ¬ (blockChainGraph s t).Adj (.inr w₁) (.inr w₂) := id

private def blockChainIsoDoubleNested {k : ℕ} (s t : Fin k → ℕ) :
    blockChainGraph s t ≃g doubleNestedGraph s (t ∘ Fin.rev) where
  toFun | .inl u => .inl u | .inr ⟨j, b⟩ => .inr ⟨j.rev, cast (by simp) b⟩
  invFun | .inl u => .inl u | .inr ⟨j, b⟩ => .inr ⟨j.rev, cast (by simp) b⟩
  left_inv := fun
    | .inl _ => rfl
    | .inr ⟨j, _⟩ => by dsimp; congr 1; exact Sigma.ext (Fin.rev_rev j) (by simp)
  right_inv := fun
    | .inl _ => rfl
    | .inr ⟨j, _⟩ => by dsimp; congr 1; exact Sigma.ext (Fin.rev_rev j) (by simp)
  map_rel_iff' {x y} := by
    rcases x with u | ⟨j, _⟩ <;> rcases y with u' | ⟨j', _⟩ <;> simp only [Equiv.coe_fn_mk]
    · simp
    · simp only [doubleNestedGraph_adj_inl_inr, Fin.val_rev, blockChainGraph_adj_inl_inr]
      have := u.1.isLt; have := j'.isLt; rw [Fin.le_def]; omega
    · simp only [doubleNestedGraph_adj_inr_inl, Fin.val_rev, blockChainGraph_adj_inr_inl]
      have := u'.1.isLt; have := j.isLt; rw [Fin.le_def]; omega
    · simp

private lemma blockChainGraph_connected {k : ℕ} (hk : 1 ≤ k) {s t : Fin k → ℕ}
    (hs : ∀ i, 1 ≤ s i) (ht : ∀ j, 1 ≤ t j) : (blockChainGraph s t).Connected :=
  (blockChainIsoDoubleNested s t).symm.connected_iff.mp
    (connected_doubleNestedGraph hk hs (fun j ↦ ht j.rev))

private lemma blockThresholdGraph_dist_eq_two {k : ℕ} (hk : 1 ≤ k) {s t : Fin k → ℕ}
    (ht : ∀ j, 1 ≤ t j) {x y : DoubleNestedVert s t} (hxy : x ≠ y)
    (hnot : ¬ (blockThresholdGraph s t).Adj x y) : (blockThresholdGraph s t).dist x y = 2 := by
  rcases k with _ | m; · omega
  let w₀ : DoubleNestedVert s t := .inr ⟨Fin.last m, ⟨0, ht (Fin.last m)⟩⟩
  have hadj : ∀ z ≠ w₀, (blockThresholdGraph s t).Adj z w₀ := fun z hz ↦ by
    rcases z with ⟨i, _⟩ | w
    · exact blockThresholdGraph_adj_inl_inr.mpr (Fin.le_last i)
    · exact blockThresholdGraph_adj_inr_inr.mpr fun h ↦ hz (congrArg Sum.inr h)
  have hxw := hadj x fun h ↦ hnot (by subst h; exact (hadj y hxy.symm).symm)
  have hwy := (hadj y fun h ↦ hnot (by subst h; exact hadj x hxy)).symm
  have hlt := (blockThresholdGraph_connected hk ht).one_lt_dist_of_ne_of_not_adj hxy hnot
  have hle : (blockThresholdGraph s t).dist x y ≤ 2 :=
    dist_le (Walk.cons hxw (Walk.cons hwy .nil))
  omega

private lemma blockThresholdGraph_dist_ne_iff {k : ℕ} (hk : 1 ≤ k) {s t : Fin k → ℕ}
    (ht : ∀ j, 1 ≤ t j) {z x y : DoubleNestedVert s t} (hzx : z ≠ x) (hzy : z ≠ y) :
    (blockThresholdGraph s t).dist z x ≠ (blockThresholdGraph s t).dist z y ↔
      ((blockThresholdGraph s t).Adj z x ↔ ¬ (blockThresholdGraph s t).Adj z y) := by
  by_cases h1 : (blockThresholdGraph s t).Adj z x <;>
    by_cases h2 : (blockThresholdGraph s t).Adj z y <;>
    simp [dist_eq_one_iff_adj.mpr, blockThresholdGraph_dist_eq_two hk ht, h1, h2, hzx, hzy]

private def vertSide {k : ℕ} {s t : Fin k → ℕ} : DoubleNestedVert s t → Bool
  | .inl _ => false | .inr _ => true

private lemma blockChainGraph_dist_parity {k : ℕ} (hk : 1 ≤ k) {s t : Fin k → ℕ}
    (hs : ∀ i, 1 ≤ s i) (ht : ∀ j, 1 ≤ t j) (x y : DoubleNestedVert s t) :
    (blockChainGraph s t).dist x y % 2 = if vertSide x = vertSide y then 0 else 1 := by
  obtain ⟨p, hp⟩ := (blockChainGraph_connected hk hs ht).exists_walk_length_eq_dist x y
  suffices h : ∀ {a b : DoubleNestedVert s t} (q : (blockChainGraph s t).Walk a b),
      q.length % 2 = if vertSide a = vertSide b then 0 else 1 from hp ▸ h p
  intro a b q; induction q with
  | nil => simp
  | @cons u v w hadj _ ih =>
    rw [Walk.length_cons, Nat.add_mod, ih]
    rcases u with _ | _ <;> rcases v with _ | _ <;> try (simp at hadj; done)
    all_goals (rcases w with _ | _ <;> simp [vertSide])

private lemma blockChainGraph_dist_inl_inl {k : ℕ} (hk : 1 ≤ k) {s t : Fin k → ℕ}
    (hs : ∀ i, 1 ≤ s i) (ht : ∀ j, 1 ≤ t j)
    {u₁ u₂ : Σ i : Fin k, Fin (s i)} (hne : u₁ ≠ u₂) :
    (blockChainGraph s t).dist (.inl u₁) (.inl u₂) = 2 := by
  rcases k with _ | m; · omega
  have hle : (blockChainGraph s t).dist (.inl u₁) (.inl u₂) ≤ 2 := SimpleGraph.dist_le
    (Walk.cons (v := (Sum.inr ⟨Fin.last m, ⟨0, ht (Fin.last m)⟩⟩ : DoubleNestedVert s t))
      (blockChainGraph_adj_inl_inr.mpr (Fin.le_last u₁.1))
      (Walk.cons (blockChainGraph_adj_inr_inl.mpr (Fin.le_last u₂.1)) .nil))
  have hlt := (blockChainGraph_connected hk hs ht).one_lt_dist_of_ne_of_not_adj
    (fun h ↦ hne (Sum.inl.inj h)) (not_blockChainGraph_adj_inl_inl u₁ u₂)
  omega

private lemma blockChainGraph_dist_inr_inr {k : ℕ} (hk : 1 ≤ k) {s t : Fin k → ℕ}
    (hs : ∀ i, 1 ≤ s i) (ht : ∀ j, 1 ≤ t j)
    {w₁ w₂ : Σ j : Fin k, Fin (t j)} (hne : w₁ ≠ w₂) :
    (blockChainGraph s t).dist (.inr w₁) (.inr w₂) = 2 := by
  rcases k with _ | m; · omega
  have hle : (blockChainGraph s t).dist (.inr w₁) (.inr w₂) ≤ 2 := SimpleGraph.dist_le
    (Walk.cons (v := (Sum.inl ⟨0, ⟨0, hs 0⟩⟩ : DoubleNestedVert s t))
      (blockChainGraph_adj_inr_inl.mpr (Fin.zero_le w₁.1))
      (Walk.cons (blockChainGraph_adj_inl_inr.mpr (Fin.zero_le w₂.1)) .nil))
  have hlt := (blockChainGraph_connected hk hs ht).one_lt_dist_of_ne_of_not_adj
    (fun h ↦ hne (Sum.inr.inj h)) (not_blockChainGraph_adj_inr_inr w₁ w₂)
  omega

private lemma blockChainGraph_dist_inl_inr_eq {k : ℕ} (hk : 1 ≤ k) {s t : Fin k → ℕ}
    (hs : ∀ i, 1 ≤ s i) (ht : ∀ j, 1 ≤ t j)
    {u : Σ i : Fin k, Fin (s i)} {w : Σ j : Fin k, Fin (t j)} :
    (blockChainGraph s t).dist (.inl u) (.inr w) = if u.1 ≤ w.1 then 1 else 3 := by
  split_ifs with h
  · exact dist_eq_one_iff_adj.mpr h
  · rcases k with _ | m; · omega
    have hle : (blockChainGraph s t).dist (.inl u) (.inr w) ≤ 3 := SimpleGraph.dist_le
      (Walk.cons (v := (Sum.inr ⟨Fin.last m, ⟨0, ht (Fin.last m)⟩⟩ : DoubleNestedVert s t))
        (blockChainGraph_adj_inl_inr.mpr (Fin.le_last u.1))
        (Walk.cons (v := (Sum.inl ⟨0, ⟨0, hs 0⟩⟩ : DoubleNestedVert s t))
          (blockChainGraph_adj_inr_inl.mpr (Fin.zero_le _))
          (Walk.cons (blockChainGraph_adj_inl_inr.mpr (Fin.zero_le w.1)) .nil)))
    have hlt := (blockChainGraph_connected hk hs ht).one_lt_dist_of_ne_of_not_adj
      (u := .inl u) (v := .inr w) (by simp) (fun hadj ↦ h (blockChainGraph_adj_inl_inr.mp hadj))
    have hpar := blockChainGraph_dist_parity hk hs ht (.inl u) (.inr w)
    simp only [vertSide, Bool.false_eq_true, ↓reduceIte] at hpar; omega

private def CanMissLeft {k : ℕ} (t : Fin k → ℕ) (a b : Fin k → Bool) : Prop :=
  ∀ ⦃i₁ i₂ : Fin k⦄, i₁ < i₂ → a i₁ = true → a i₂ = true →
    ∃ m : Fin k, i₁ ≤ m ∧ m < i₂ ∧ (1 < t m ∨ b m = false)

private def CanMissRight {k : ℕ} (s : Fin k → ℕ) (a b : Fin k → Bool) : Prop :=
  ∀ ⦃j₁ j₂ : Fin k⦄, j₁ < j₂ → b j₁ = true → b j₂ = true →
    ∃ m : Fin k, j₁ < m ∧ m ≤ j₂ ∧ (1 < s m ∨ a m = false)

private def CanMissCross {k : ℕ} (s : Fin k → ℕ) (a b : Fin k → Bool) : Prop :=
  ∀ ⦃j : Fin k⦄, b j = true → ∃ p : Fin k, p ≤ j ∧ (1 < s p ∨ a p = false)

private def missCount {k : ℕ} (a b : Fin k → Bool) : ℕ :=
  ∑ i : Fin k, ((if a i then 1 else 0) + (if b i then 1 else 0))

private lemma one_lt_of_fin_ne {n : ℕ} {x y : Fin n} (h : x ≠ y) : 1 < n := by
  have := x.isLt; have := y.isLt; have := Fin.val_ne_of_ne h; omega

private lemma card_sdiff_eq_missCount {k : ℕ} {s t : Fin k → ℕ}
    {S : Finset (DoubleNestedVert s t)}
    (hL : ∀ i (x₁ x₂ : Fin (s i)), .inl ⟨i, x₁⟩ ∉ S → .inl ⟨i, x₂⟩ ∉ S → x₁ = x₂)
    (hR : ∀ j (y₁ y₂ : Fin (t j)), .inr ⟨j, y₁⟩ ∉ S → .inr ⟨j, y₂⟩ ∉ S → y₁ = y₂) :
    let M := Finset.univ \ S
    let a : Fin k → Bool := fun i ↦ decide (∃ x : Fin (s i), .inl ⟨i, x⟩ ∈ M)
    let b : Fin k → Bool := fun j ↦ decide (∃ y : Fin (t j), .inr ⟨j, y⟩ ∈ M)
    S.card = (∑ i : Fin k, (s i + t i)) - missCount a b := by
  classical
  intro M a b
  let f : DoubleNestedVert s t → Fin k ⊕ Fin k := Sum.elim (fun u ↦ .inl u.1) (fun w ↦ .inr w.1)
  have hinj : (M : Set (DoubleNestedVert s t)).InjOn f := fun u hu v hv huv ↦ by
    simp only [Finset.mem_coe, M, Finset.mem_sdiff, Finset.mem_univ, true_and] at hu hv
    rcases u with ⟨i₁, x₁⟩ | ⟨j₁, y₁⟩ <;> rcases v with ⟨i₂, x₂⟩ | ⟨j₂, y₂⟩ <;>
      try (simp [f] at huv; done)
    · simp only [f, Sum.elim_inl, Sum.inl.injEq] at huv; subst huv; rw [hL i₁ x₁ x₂ hu hv]
    · simp only [f, Sum.elim_inr, Sum.inr.injEq] at huv; subst huv; rw [hR j₁ y₁ y₂ hu hv]
  have himg : M.image f = Finset.univ.filter (fun z ↦ Sum.elim a b z = true) := by
    ext (i | j) <;> simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Sum.elim_inl, Sum.elim_inr, a, b, decide_eq_true_eq]
    · exact ⟨fun ⟨u, hm, he⟩ ↦ by
        rcases u with ⟨_, x'⟩ | _
        · simp only [f, Sum.elim_inl, Sum.inl.injEq] at he; subst he; exact ⟨x', hm⟩
        · simp [f] at he, fun ⟨x, hx⟩ ↦ ⟨.inl ⟨i, x⟩, hx, rfl⟩⟩
    · exact ⟨fun ⟨w, hm, he⟩ ↦ by
        rcases w with _ | ⟨_, y'⟩
        · simp [f] at he
        · simp only [f, Sum.elim_inr, Sum.inr.injEq] at he; subst he; exact ⟨y', hm⟩,
        fun ⟨y, hy⟩ ↦ ⟨.inr ⟨j, y⟩, hy, rfl⟩⟩
  have hM : M.card = missCount a b := by
    rw [← Finset.card_image_of_injOn hinj, himg, Finset.card_filter, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, missCount, Finset.sum_add_distrib]; congr!
  have hsum := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
  rw [Finset.card_univ, card_doubleNestedVert, ← Finset.sum_add_distrib] at hsum
  change M.card + S.card = _ at hsum; omega

private lemma canMiss_of_resolve {k : ℕ} {s t : Fin k → ℕ}
    {G : SimpleGraph (DoubleNestedVert s t)} {S : Finset (DoubleNestedVert s t)}
    (hres : ∀ ⦃x y : DoubleNestedVert s t⦄, x ≠ y → ∃ z ∈ S, G.dist z x ≠ G.dist z y)
    (hLL : ∀ (u₁ u₂ u₃ : Σ i : Fin k, Fin (s i)),
      u₁ ≠ u₂ → u₁ ≠ u₃ → G.dist (.inl u₁) (.inl u₂) = G.dist (.inl u₁) (.inl u₃))
    (hRR : ∀ (w₁ w₂ w₃ : Σ j : Fin k, Fin (t j)),
      w₁ ≠ w₂ → w₁ ≠ w₃ → G.dist (.inr w₁) (.inr w₂) = G.dist (.inr w₁) (.inr w₃))
    (hLR : ∀ (w : Σ j : Fin k, Fin (t j)) (u₁ u₂ : Σ i : Fin k, Fin (s i)),
      G.dist (.inr w) (.inl u₁) ≠ G.dist (.inr w) (.inl u₂) →
        (u₁.1 ≤ w.1 ∧ ¬ u₂.1 ≤ w.1) ∨ (u₂.1 ≤ w.1 ∧ ¬ u₁.1 ≤ w.1))
    (hRL : ∀ (u : Σ i : Fin k, Fin (s i)) (w₁ w₂ : Σ j : Fin k, Fin (t j)),
      G.dist (.inl u) (.inr w₁) ≠ G.dist (.inl u) (.inr w₂) →
        (u.1 ≤ w₁.1 ∧ ¬ u.1 ≤ w₂.1) ∨ (u.1 ≤ w₂.1 ∧ ¬ u.1 ≤ w₁.1)) :
    let M := Finset.univ \ S
    let a : Fin k → Bool := fun i ↦ decide (∃ x : Fin (s i), .inl ⟨i, x⟩ ∈ M)
    let b : Fin k → Bool := fun j ↦ decide (∃ y : Fin (t j), .inr ⟨j, y⟩ ∈ M)
    CanMissLeft t a b ∧ CanMissRight s a b := by
  intro M a b
  have ha_mem : ∀ m, a m ≠ false → ∃ x : Fin (s m), .inl ⟨m, x⟩ ∉ S := fun m hm ↦ by
    simpa [a, M] using Bool.eq_true_of_not_eq_false hm
  have hb_mem : ∀ m, b m ≠ false → ∃ y : Fin (t m), .inr ⟨m, y⟩ ∉ S := fun m hm ↦ by
    simpa [b, M] using Bool.eq_true_of_not_eq_false hm
  refine ⟨fun i₁ i₂ hi ha₁ ha₂ ↦ ?_, fun j₁ j₂ hj hb₁ hb₂ ↦ ?_⟩
  · obtain ⟨x₁, hx₁⟩ := ha_mem i₁ (by simp [ha₁]); obtain ⟨x₂, hx₂⟩ := ha_mem i₂ (by simp [ha₂])
    obtain ⟨z, hzS, hdist⟩ := hres (show (.inl ⟨i₁, x₁⟩ : DoubleNestedVert s t) ≠ .inl ⟨i₂, x₂⟩
      from fun h ↦ hi.ne (Sigma.ext_iff.mp (Sum.inl.inj h)).1)
    rcases z with u | ⟨m, y'⟩
    · exact absurd (hLL u ⟨i₁, x₁⟩ ⟨i₂, x₂⟩ (fun h ↦ hx₁ (h ▸ hzS)) (fun h ↦ hx₂ (h ▸ hzS)))
        hdist
    · rcases hLR ⟨m, y'⟩ ⟨i₁, x₁⟩ ⟨i₂, x₂⟩ hdist with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine ⟨m, h1, Fin.not_le.mp h2, ?_⟩
        by_cases hbm : b m = false; · exact Or.inr hbm
        obtain ⟨y₀, hy₀⟩ := hb_mem m hbm
        exact Or.inl (one_lt_of_fin_ne (x := y') (y := y₀) fun h ↦ hy₀ (h ▸ hzS))
      · exact absurd (Fin.le_trans hi.le h1) h2
  · obtain ⟨y₁, hy₁⟩ := hb_mem j₁ (by simp [hb₁]); obtain ⟨y₂, hy₂⟩ := hb_mem j₂ (by simp [hb₂])
    obtain ⟨z, hzS, hdist⟩ := hres (show (.inr ⟨j₁, y₁⟩ : DoubleNestedVert s t) ≠ .inr ⟨j₂, y₂⟩
      from fun h ↦ hj.ne (Sigma.ext_iff.mp (Sum.inr.inj h)).1)
    rcases z with ⟨m, x'⟩ | w
    · rcases hRL ⟨m, x'⟩ ⟨j₁, y₁⟩ ⟨j₂, y₂⟩ hdist with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact absurd (Fin.le_trans h1 hj.le) h2
      · refine ⟨m, Fin.not_le.mp h2, h1, ?_⟩
        by_cases ham : a m = false; · exact Or.inr ham
        obtain ⟨x₀, hx₀⟩ := ha_mem m ham
        exact Or.inl (one_lt_of_fin_ne (x := x') (y := x₀) fun h ↦ hx₀ (h ▸ hzS))
    · exact absurd (hRR w ⟨j₁, y₁⟩ ⟨j₂, y₂⟩ (fun h ↦ hy₁ (h ▸ hzS)) (fun h ↦ hy₂ (h ▸ hzS)))
        hdist

private lemma block_unique_miss {k : ℕ} {s t : Fin k → ℕ}
    {G : SimpleGraph (DoubleNestedVert s t)} {S : Finset (DoubleNestedVert s t)}
    (hS : G.IsMetricGenerator (S : Set (DoubleNestedVert s t)))
    (hLadj : ∀ i (x₁ x₂ : Fin (s i)) z, G.Adj (.inl ⟨i, x₁⟩) z ↔ G.Adj (.inl ⟨i, x₂⟩) z)
    (hRadj : ∀ j (y₁ y₂ : Fin (t j)) z, z ≠ .inr ⟨j, y₁⟩ → z ≠ .inr ⟨j, y₂⟩ →
      (G.Adj (.inr ⟨j, y₁⟩) z ↔ G.Adj (.inr ⟨j, y₂⟩) z)) :
    (∀ i (x₁ x₂ : Fin (s i)), .inl ⟨i, x₁⟩ ∉ S → .inl ⟨i, x₂⟩ ∉ S → x₁ = x₂) ∧
    (∀ j (y₁ y₂ : Fin (t j)), .inr ⟨j, y₁⟩ ∉ S → .inr ⟨j, y₂⟩ ∉ S → y₁ = y₂) := by
  refine ⟨fun i x₁ x₂ _ _ ↦ by_contra fun hne ↦ ?_, fun j y₁ y₂ _ _ ↦ by_contra fun hne ↦ ?_⟩
  · have ht : G.IsTwin (.inl ⟨i, x₁⟩) (.inl ⟨i, x₂⟩) := by
      rw [isTwin_iff_forall_adj_of_ne]
      exact ⟨fun h ↦ hne (Fin.ext (by cases Sum.inl.inj h; rfl)), fun z _ _ ↦ hLadj i x₁ x₂ z⟩
    obtain ⟨_, _, rfl | rfl⟩ := hS.inter_pair_nonempty_of_isTwin ht <;> contradiction
  · have ht : G.IsTwin (.inr ⟨j, y₁⟩) (.inr ⟨j, y₂⟩) := by
      rw [isTwin_iff_forall_adj_of_ne]
      exact ⟨fun h ↦ hne (Fin.ext (by cases Sum.inr.inj h; rfl)), hRadj j y₁ y₂⟩
    obtain ⟨_, _, rfl | rfl⟩ := hS.inter_pair_nonempty_of_isTwin ht <;> contradiction

private lemma generator_blockThresholdGraph_forward {k : ℕ} (hk : 1 ≤ k) {s t : Fin k → ℕ}
    (ht : ∀ j, 1 ≤ t j) {S : Finset (DoubleNestedVert s t)}
    (hS : (blockThresholdGraph s t).IsMetricGenerator (S : Set (DoubleNestedVert s t))) :
    let M := Finset.univ \ S
    let a : Fin k → Bool := fun i ↦ decide (∃ x : Fin (s i), .inl ⟨i, x⟩ ∈ M)
    let b : Fin k → Bool := fun j ↦ decide (∃ y : Fin (t j), .inr ⟨j, y⟩ ∈ M)
    S.card = (∑ i : Fin k, (s i + t i)) - missCount a b ∧
      CanMissLeft t a b ∧ CanMissRight s a b ∧ CanMissCross s a b := by
  intro M a b
  obtain ⟨hL, hR⟩ := block_unique_miss hS (fun _ _ _ z ↦ by rcases z with _ | _ <;> simp)
    fun j _ _ z h1 h2 ↦ by
      rcases z with _ | _; · simp
      simp only [blockThresholdGraph_adj_inr_inr, ne_eq]
      exact ⟨fun _ h ↦ h2 (congrArg Sum.inr h.symm), fun _ h ↦ h1 (congrArg Sum.inr h.symm)⟩
  rw [(blockThresholdGraph_connected hk ht).isMetricGenerator_iff_dist] at hS
  have hLR := canMiss_of_resolve hS
    (fun _ _ _ h1 h2 ↦ by simp only [blockThresholdGraph_dist_eq_two hk ht
      (fun h ↦ h1 (Sum.inl.inj h)) (by simp), blockThresholdGraph_dist_eq_two hk ht
      (fun h ↦ h2 (Sum.inl.inj h)) (by simp)])
    (fun _ _ _ h1 h2 ↦ by
      simp only [dist_eq_one_iff_adj.mpr (blockThresholdGraph_adj_inr_inr.mpr h1),
        dist_eq_one_iff_adj.mpr (blockThresholdGraph_adj_inr_inr.mpr h2)])
    (fun w u₁ u₂ hne ↦ by
      rw [blockThresholdGraph_dist_ne_iff hk ht (by simp) (by simp)] at hne
      by_cases h1 : u₁.1 ≤ w.1 <;> by_cases h2 : u₂.1 ≤ w.1 <;> simp_all)
    (fun u w₁ w₂ hne ↦ by
      rw [blockThresholdGraph_dist_ne_iff hk ht (by simp) (by simp)] at hne
      by_cases h1 : u.1 ≤ w₁.1 <;> by_cases h2 : u.1 ≤ w₂.1 <;> simp_all)
  refine ⟨card_sdiff_eq_missCount hL hR, hLR.1, hLR.2, fun j hbj ↦ ?_⟩
  obtain ⟨y, hy⟩ := by simpa [b, M] using hbj
  by_contra hnone; push Not at hnone
  have ha0 : a ⟨0, hk⟩ = true := by_contra fun h ↦
    (hnone ⟨0, hk⟩ (Fin.le_def.mpr (Nat.zero_le j.1))).2 (Bool.eq_false_of_not_eq_true h)
  obtain ⟨x₀, hx₀⟩ := by simpa [a, M] using ha0
  obtain ⟨z, hzS, hdist⟩ := hS (show (.inl ⟨⟨0, hk⟩, x₀⟩ : DoubleNestedVert s t) ≠
    .inr ⟨j, y⟩ by simp)
  have hz1 : z ≠ .inl ⟨⟨0, hk⟩, x₀⟩ := fun h ↦ hx₀ (h ▸ hzS)
  have hz2 : z ≠ .inr ⟨j, y⟩ := fun h ↦ hy (h ▸ hzS)
  rw [blockThresholdGraph_dist_ne_iff hk ht hz1 hz2] at hdist
  rcases z with ⟨p, x'⟩ | ⟨p, y'⟩
  · simp only [not_blockThresholdGraph_adj_inl_inl, blockThresholdGraph_adj_inl_inr,
      false_iff, not_not] at hdist
    by_cases hap : a p = false; · exact (hnone p hdist).2 hap
    obtain ⟨x'', hx''⟩ := by simpa [a, M] using Bool.eq_true_of_not_eq_false hap
    have hgt := one_lt_of_fin_ne (x := x') (y := x'') fun h ↦ hx'' (by subst h; exact hzS)
    have := (hnone p hdist).1; omega
  · have hne2 : (⟨p, y'⟩ : Σ j, Fin (t j)) ≠ ⟨j, y⟩ := fun h ↦ hz2 (congrArg Sum.inr h)
    simp only [blockThresholdGraph_adj_inr_inl, blockThresholdGraph_adj_inr_inr] at hdist
    exact absurd (hdist.mp (Fin.le_def.mpr (Nat.zero_le p.1))) (not_not.mpr hne2)

private lemma generator_blockChainGraph_forward {k : ℕ} (hk : 1 ≤ k) {s t : Fin k → ℕ}
    (hs : ∀ i, 1 ≤ s i) (ht : ∀ j, 1 ≤ t j) {S : Finset (DoubleNestedVert s t)}
    (hS : (blockChainGraph s t).IsMetricGenerator (S : Set (DoubleNestedVert s t))) :
    let M := Finset.univ \ S
    let a : Fin k → Bool := fun i ↦ decide (∃ x : Fin (s i), .inl ⟨i, x⟩ ∈ M)
    let b : Fin k → Bool := fun j ↦ decide (∃ y : Fin (t j), .inr ⟨j, y⟩ ∈ M)
    S.card = (∑ i : Fin k, (s i + t i)) - missCount a b ∧
      S.Nonempty ∧ CanMissLeft t a b ∧ CanMissRight s a b := by
  intro M a b
  obtain ⟨hL, hR⟩ := block_unique_miss hS (fun _ _ _ z ↦ by rcases z with _ | _ <;> simp)
    (fun _ _ _ z _ _ ↦ by rcases z with _ | _ <;> simp)
  rw [(blockChainGraph_connected hk hs ht).isMetricGenerator_iff_dist] at hS
  have hSne : S.Nonempty := by
    obtain ⟨z, hzS, _⟩ := hS (show (.inl ⟨⟨0, hk⟩, ⟨0, hs ⟨0, hk⟩⟩⟩ : DoubleNestedVert s t) ≠
      .inr ⟨⟨0, hk⟩, ⟨0, ht ⟨0, hk⟩⟩⟩ by simp)
    exact ⟨z, hzS⟩
  have hLR := canMiss_of_resolve hS
    (fun _ _ _ h1 h2 ↦ by
      rw [blockChainGraph_dist_inl_inl hk hs ht h1, blockChainGraph_dist_inl_inl hk hs ht h2])
    (fun _ _ _ h1 h2 ↦ by
      rw [blockChainGraph_dist_inr_inr hk hs ht h1, blockChainGraph_dist_inr_inr hk hs ht h2])
    (fun w u₁ u₂ hne ↦ by
      rw [SimpleGraph.dist_comm (G := blockChainGraph s t) (u := .inr w),
        SimpleGraph.dist_comm (G := blockChainGraph s t) (u := .inr w),
        blockChainGraph_dist_inl_inr_eq hk hs ht, blockChainGraph_dist_inl_inr_eq hk hs ht] at hne
      by_cases h1 : u₁.1 ≤ w.1 <;> by_cases h2 : u₂.1 ≤ w.1 <;> simp_all)
    (fun u w₁ w₂ hne ↦ by
      rw [blockChainGraph_dist_inl_inr_eq hk hs ht,
        blockChainGraph_dist_inl_inr_eq hk hs ht] at hne
      by_cases h1 : u.1 ≤ w₁.1 <;> by_cases h2 : u.1 ≤ w₂.1 <;> simp_all)
  exact ⟨card_sdiff_eq_missCount hL hR, hSne, hLR.1, hLR.2⟩

private def missEmbed {k : ℕ} {s t : Fin k → ℕ}
    (hs : ∀ i, 1 ≤ s i) (ht : ∀ j, 1 ≤ t j) : Fin k ⊕ Fin k ↪ DoubleNestedVert s t where
  toFun | .inl i => .inl ⟨i, ⟨0, hs i⟩⟩ | .inr j => .inr ⟨j, ⟨0, ht j⟩⟩
  inj' x y h := by
    rcases x with i₁ | j₁ <;> rcases y with i₂ | j₂ <;> try (simp at h; done)
    · exact congrArg Sum.inl (Sigma.ext_iff.mp (Sum.inl.inj h)).1
    · exact congrArg Sum.inr (Sigma.ext_iff.mp (Sum.inr.inj h)).1

private def missFinset {k : ℕ} {s t : Fin k → ℕ}
    (hs : ∀ i, 1 ≤ s i) (ht : ∀ j, 1 ≤ t j) (a b : Fin k → Bool) :
    Finset (DoubleNestedVert s t) :=
  (Finset.univ.filter (fun z : Fin k ⊕ Fin k ↦ Sum.elim a b z = true)).map (missEmbed hs ht)

private lemma card_compl_missFinset {k : ℕ} {s t : Fin k → ℕ}
    (hs : ∀ i, 1 ≤ s i) (ht : ∀ j, 1 ≤ t j) (a b : Fin k → Bool) :
    (Finset.univ \ missFinset hs ht a b).card = (∑ i : Fin k, (s i + t i)) - missCount a b := by
  have hM : (missFinset hs ht a b).card = missCount a b := by
    dsimp only [missFinset]; rw [Finset.card_map, Finset.card_filter, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, missCount, Finset.sum_add_distrib]; congr!
  have hsum := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (missFinset hs ht a b))
  rw [Finset.card_univ, card_doubleNestedVert, ← Finset.sum_add_distrib] at hsum; omega

private lemma mem_missFinset_inl_iff {k : ℕ} {s t : Fin k → ℕ}
    (hs : ∀ i, 1 ≤ s i) (ht : ∀ j, 1 ≤ t j) (a b : Fin k → Bool) (i : Fin k) (x : Fin (s i)) :
    .inl ⟨i, x⟩ ∈ missFinset hs ht a b ↔ a i = true ∧ x.1 = 0 := by
  simp only [missFinset, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun ⟨z, hz, heq⟩ ↦ ?_, fun ⟨hai, hx0⟩ ↦
    ⟨.inl i, hai, congrArg Sum.inl (Sigma.ext rfl (heq_of_eq (Fin.ext hx0.symm)))⟩⟩
  rcases z with i' | j'
  · obtain ⟨rfl, hx⟩ := Sigma.ext_iff.mp (Sum.inl.inj heq); exact ⟨hz, by cases eq_of_heq hx; rfl⟩
  · simp [missEmbed] at heq

private lemma mem_missFinset_inr_iff {k : ℕ} {s t : Fin k → ℕ}
    (hs : ∀ i, 1 ≤ s i) (ht : ∀ j, 1 ≤ t j) (a b : Fin k → Bool) (j : Fin k) (y : Fin (t j)) :
    .inr ⟨j, y⟩ ∈ missFinset hs ht a b ↔ b j = true ∧ y.1 = 0 := by
  simp only [missFinset, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun ⟨z, hz, heq⟩ ↦ ?_, fun ⟨hbj, hy0⟩ ↦
    ⟨.inr j, hbj, congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Fin.ext hy0.symm)))⟩⟩
  rcases z with i' | j'
  · simp [missEmbed] at heq
  · obtain ⟨rfl, hy⟩ := Sigma.ext_iff.mp (Sum.inr.inj heq); exact ⟨hz, by cases eq_of_heq hy; rfl⟩

private lemma exists_inl_not_mem_missFinset {k : ℕ} {s t : Fin k → ℕ}
    (hs : ∀ i, 1 ≤ s i) (ht : ∀ j, 1 ≤ t j) {a b : Fin k → Bool}
    {m : Fin k} (hm : 1 < s m ∨ a m = false) :
    ∃ x : Fin (s m), .inl ⟨m, x⟩ ∉ missFinset hs ht a b :=
  hm.elim (fun h ↦ ⟨⟨1, h⟩, by rw [mem_missFinset_inl_iff]; simp⟩)
    (fun h ↦ ⟨⟨0, hs m⟩, by rw [mem_missFinset_inl_iff, h]; simp⟩)

private lemma exists_inr_not_mem_missFinset {k : ℕ} {s t : Fin k → ℕ}
    (hs : ∀ i, 1 ≤ s i) (ht : ∀ j, 1 ≤ t j) {a b : Fin k → Bool}
    {m : Fin k} (hm : 1 < t m ∨ b m = false) :
    ∃ y : Fin (t m), .inr ⟨m, y⟩ ∉ missFinset hs ht a b :=
  hm.elim (fun h ↦ ⟨⟨1, h⟩, by rw [mem_missFinset_inr_iff]; simp⟩)
    (fun h ↦ ⟨⟨0, ht m⟩, by rw [mem_missFinset_inr_iff, h]; simp⟩)

private lemma resolve_same_side_of_canMiss {k : ℕ} {s t : Fin k → ℕ}
    (hs : ∀ i, 1 ≤ s i) (ht : ∀ j, 1 ≤ t j) {a b : Fin k → Bool}
    {G : SimpleGraph (DoubleNestedVert s t)}
    (hdist : ∀ (u : Σ i : Fin k, Fin (s i)) (w : Σ j : Fin k, Fin (t j)),
      (G.dist (.inr w) (.inl u) = 1 ↔ u.1 ≤ w.1) ∧ (G.dist (.inl u) (.inr w) = 1 ↔ u.1 ≤ w.1))
    (hL : CanMissLeft t a b) (hR : CanMissRight s a b) :
    let S := Finset.univ \ missFinset hs ht a b
    (∀ ⦃u₁ u₂ : Σ i : Fin k, Fin (s i)⦄,
      (Sum.inl u₁ : DoubleNestedVert s t) ≠ .inl u₂ → .inl u₁ ∉ S → .inl u₂ ∉ S →
        ∃ z ∈ S, G.dist z (.inl u₁) ≠ G.dist z (.inl u₂)) ∧
    (∀ ⦃w₁ w₂ : Σ j : Fin k, Fin (t j)⦄,
      (Sum.inr w₁ : DoubleNestedVert s t) ≠ .inr w₂ → .inr w₁ ∉ S → .inr w₂ ∉ S →
        ∃ z ∈ S, G.dist z (.inr w₁) ≠ G.dist z (.inr w₂)) := by
  intro S
  have h1 : ∀ (i₁ i₂ : Fin k) (x₁ : Fin (s i₁)) (x₂ : Fin (s i₂)), i₁ < i₂ →
      .inl ⟨i₁, x₁⟩ ∈ missFinset hs ht a b → .inl ⟨i₂, x₂⟩ ∈ missFinset hs ht a b →
      ∃ z ∈ S, G.dist z (.inl ⟨i₁, x₁⟩) ≠ G.dist z (.inl ⟨i₂, x₂⟩) := by
    intro i₁ i₂ x₁ x₂ hlt hm1 hm2; rw [mem_missFinset_inl_iff] at hm1 hm2
    obtain ⟨m, him1, him2, hm⟩ := hL hlt hm1.1 hm2.1
    obtain ⟨y, hy⟩ := exists_inr_not_mem_missFinset hs ht hm
    exact ⟨.inr ⟨m, y⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy⟩, fun heq ↦
      (Fin.not_le.mpr him2) ((hdist ⟨i₂, x₂⟩ ⟨m, y⟩).1.mp
        (heq ▸ (hdist ⟨i₁, x₁⟩ ⟨m, y⟩).1.mpr him1))⟩
  have h2 : ∀ (j₁ j₂ : Fin k) (y₁ : Fin (t j₁)) (y₂ : Fin (t j₂)), j₁ < j₂ →
      .inr ⟨j₁, y₁⟩ ∈ missFinset hs ht a b → .inr ⟨j₂, y₂⟩ ∈ missFinset hs ht a b →
      ∃ z ∈ S, G.dist z (.inr ⟨j₁, y₁⟩) ≠ G.dist z (.inr ⟨j₂, y₂⟩) := by
    intro j₁ j₂ y₁ y₂ hlt hm1 hm2; rw [mem_missFinset_inr_iff] at hm1 hm2
    obtain ⟨m, hjm1, hjm2, hm⟩ := hR hlt hm1.1 hm2.1
    obtain ⟨x, hx⟩ := exists_inl_not_mem_missFinset hs ht hm
    exact ⟨.inl ⟨m, x⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩, fun heq ↦
      (Fin.not_le.mpr hjm1) ((hdist ⟨m, x⟩ ⟨j₁, y₁⟩).2.mp
        (heq.symm ▸ (hdist ⟨m, x⟩ ⟨j₂, y₂⟩).2.mpr hjm2))⟩
  refine ⟨fun ⟨i₁, x₁⟩ ⟨i₂, x₂⟩ hne hu1 hu2 ↦ ?_, fun ⟨j₁, y₁⟩ ⟨j₂, y₂⟩ hne hw1 hw2 ↦ ?_⟩
  · simp only [S, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at hu1 hu2
    have hi : i₁ ≠ i₂ := fun h ↦ by
      subst h; rw [mem_missFinset_inl_iff] at hu1 hu2
      exact hne (congrArg Sum.inl (Sigma.ext rfl (heq_of_eq (Fin.ext (hu1.2.trans hu2.2.symm)))))
    exact (lt_or_gt_of_ne hi).elim (h1 i₁ i₂ x₁ x₂ · hu1 hu2) fun hgt ↦
      let ⟨z, hz, hn⟩ := h1 i₂ i₁ x₂ x₁ hgt hu2 hu1; ⟨z, hz, hn.symm⟩
  · simp only [S, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at hw1 hw2
    have hj : j₁ ≠ j₂ := fun h ↦ by
      subst h; rw [mem_missFinset_inr_iff] at hw1 hw2
      exact hne (congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Fin.ext (hw1.2.trans hw2.2.symm)))))
    exact (lt_or_gt_of_ne hj).elim (h2 j₁ j₂ y₁ y₂ · hw1 hw2) fun hgt ↦
      let ⟨z, hz, hn⟩ := h2 j₂ j₁ y₂ y₁ hgt hw2 hw1; ⟨z, hz, hn.symm⟩

private lemma resolve_of_parts {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    (S : Finset V)
    (hsplit : ∀ ⦃x y : V⦄, x ≠ y → x ∉ S → y ∉ S → ∃ z ∈ S, G.dist z x ≠ G.dist z y) :
    G.IsMetricGenerator (S : Set V) := by
  rw [hconn.isMetricGenerator_iff_dist]; intro u v huv
  by_cases hu : u ∈ S; · exact ⟨u, hu, by simp [(hconn.pos_dist_of_ne huv).ne]⟩
  by_cases hv : v ∈ S; · exact ⟨v, hv, by simp [(hconn.pos_dist_of_ne huv.symm).ne.symm]⟩
  exact hsplit huv hu hv

private lemma generator_blockThresholdGraph_backward {k : ℕ} (hk : 1 ≤ k) {s t : Fin k → ℕ}
    (hs : ∀ i, 1 ≤ s i) (ht : ∀ j, 1 ≤ t j) {a b : Fin k → Bool}
    (hL : CanMissLeft t a b) (hR : CanMissRight s a b) (hC : CanMissCross s a b) :
    (blockThresholdGraph s t).IsMetricGenerator
      ((Finset.univ \ missFinset hs ht a b : Finset (DoubleNestedVert s t)) :
        Set (DoubleNestedVert s t)) := by
  let S := Finset.univ \ missFinset hs ht a b
  have hsame := resolve_same_side_of_canMiss hs ht (G := blockThresholdGraph s t)
    (fun u w ↦ by simp [dist_eq_one_iff_adj]) hL hR
  have hcross : ∀ (u : Σ i, Fin (s i)) (j : Fin k) (y : Fin (t j)),
      .inl u ∉ S → .inr ⟨j, y⟩ ∉ S → ∃ z ∈ S,
        (blockThresholdGraph s t).dist z (.inl u) ≠
          (blockThresholdGraph s t).dist z (.inr ⟨j, y⟩) := fun u j y hu hv ↦ by
    simp only [S, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at hv
    obtain ⟨p, hpj, hp⟩ := hC ((mem_missFinset_inr_iff hs ht a b j y).mp hv).1
    obtain ⟨x, hx⟩ := exists_inl_not_mem_missFinset hs ht hp
    have hz1 : (.inl ⟨p, x⟩ : DoubleNestedVert s t) ≠ .inl u :=
      fun h ↦ hu (h ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩)
    refine ⟨.inl ⟨p, x⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩, ?_⟩
    rw [blockThresholdGraph_dist_ne_iff hk ht hz1 (by simp)]; simp [hpj]
  refine resolve_of_parts (blockThresholdGraph_connected hk ht) S fun x y hxy hx hy ↦ ?_
  rcases x with u | ⟨j₁, y₁⟩ <;> rcases y with u' | ⟨j₂, y₂⟩
  · exact hsame.1 hxy hx hy
  · exact hcross u j₂ y₂ hx hy
  · obtain ⟨z, hzS, hne⟩ := hcross u' j₁ y₁ hy hx; exact ⟨z, hzS, hne.symm⟩
  · exact hsame.2 hxy hx hy

private lemma generator_blockChainGraph_backward {k : ℕ} (hk : 1 ≤ k) {s t : Fin k → ℕ}
    (hs : ∀ i, 1 ≤ s i) (ht : ∀ j, 1 ≤ t j) {a b : Fin k → Bool}
    (hne : (Finset.univ \ missFinset hs ht a b).Nonempty)
    (hL : CanMissLeft t a b) (hR : CanMissRight s a b) :
    (blockChainGraph s t).IsMetricGenerator
      ((Finset.univ \ missFinset hs ht a b : Finset (DoubleNestedVert s t)) :
        Set (DoubleNestedVert s t)) := by
  let S := Finset.univ \ missFinset hs ht a b
  have hsame := resolve_same_side_of_canMiss hs ht (G := blockChainGraph s t)
    (fun u w ↦ by simp [dist_eq_one_iff_adj]) hL hR
  have hcross : ∀ (u : Σ i, Fin (s i)) (w : Σ j, Fin (t j)),
      ∃ z ∈ S, (blockChainGraph s t).dist z (.inl u) ≠
        (blockChainGraph s t).dist z (.inr w) := fun u w ↦ by
    obtain ⟨z, hzS⟩ := hne; refine ⟨z, hzS, fun hdist ↦ ?_⟩
    have h1 := blockChainGraph_dist_parity hk hs ht z (.inl u)
    have h2 := blockChainGraph_dist_parity hk hs ht z (.inr w)
    rw [hdist] at h1; rcases z with _ | _ <;> simp [vertSide] at h1 h2 <;> omega
  refine resolve_of_parts (blockChainGraph_connected hk hs ht) S fun x y hxy hx hy ↦ ?_
  rcases x with u | w <;> rcases y with u' | w'
  · exact hsame.1 hxy hx hy
  · exact hcross u w'
  · obtain ⟨z, hzS, hne⟩ := hcross u' w; exact ⟨z, hzS, hne.symm⟩
  · exact hsame.2 hxy hx hy

end Characterization

/-! ### 2. Prefix Dynamic Programming and Exact Metric Dimension Formulas -/

section DP

private def optMissState : List (ℕ × ℕ) → Bool → ℕ → Bool × ℕ
  | [], sr, acc => (sr, acc)
  | (s, t) :: rest, sr, acc =>
      if 1 < s then optMissState rest (decide (t = 1)) (acc + if sr then 1 else 2)
      else optMissState rest (sr && decide (t = 1)) (acc + 1)

@[simp] private lemma optMissState_nil (sr : Bool) (acc : ℕ) :
    optMissState [] sr acc = (sr, acc) := rfl

@[simp] private lemma optMissState_cons (s t : ℕ) (rest : List (ℕ × ℕ)) (sr : Bool) (acc : ℕ) :
    optMissState ((s, t) :: rest) sr acc =
      if 1 < s then optMissState rest (decide (t = 1)) (acc + if sr then 1 else 2)
      else optMissState rest (sr && decide (t = 1)) (acc + 1) := rfl

private lemma optMissState_append (l₁ l₂ : List (ℕ × ℕ)) (sr : Bool) (acc : ℕ) :
    optMissState (l₁ ++ l₂) sr acc =
      let p := optMissState l₁ sr acc; optMissState l₂ p.1 p.2 := by
  induction l₁ generalizing sr acc with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨s, t⟩; simp only [List.cons_append, optMissState_cons]
    split_ifs <;> exact ih _ _

private lemma mem_ofFn_pair {k : ℕ} {s t : Fin k → ℕ} {P : ℕ × ℕ → Prop}
    (h : ∀ i, P (s i, t i)) : ∀ p ∈ List.ofFn fun i : Fin k ↦ (s i, t i), P p := fun p hp ↦ by
  simp only [List.mem_ofFn] at hp; obtain ⟨i, rfl⟩ := hp; exact h i

private lemma optMissState_add_algAThreshState (l : List (ℕ × ℕ)) (sr : Bool) (m a : ℕ)
    (hl : ∀ p ∈ l, 1 ≤ p.1 ∧ 1 ≤ p.2) :
    (optMissState l sr m).1 = (algAThreshState l sr a).1 ∧
      (optMissState l sr m).2 + (algAThreshState l sr a).2 =
        m + a + (l.map fun p ↦ p.1 + p.2).sum := by
  induction l generalizing sr m a with
  | nil => simp
  | cons hd tl ih =>
    rcases hd with ⟨s, t⟩; obtain ⟨hs, ht⟩ := hl (s, t) List.mem_cons_self
    have htl : ∀ p ∈ tl, 1 ≤ p.1 ∧ 1 ≤ p.2 := fun p hp ↦ hl p (List.mem_cons_of_mem _ hp)
    simp only [optMissState_cons, algAThreshState_cons, List.map_cons, List.sum_cons]
    split_ifs <;> { obtain ⟨h1, h2⟩ := ih _ _ _ htl; exact ⟨h1, by omega⟩ }

private def prefixSR {k : ℕ} (s t : Fin k → ℕ) : ℕ → Bool
  | 0 => false
  | r + 1 => if hr : r < k then
      if 1 < s ⟨r, hr⟩ then decide (t ⟨r, hr⟩ = 1) else prefixSR s t r && decide (t ⟨r, hr⟩ = 1)
    else prefixSR s t r

private def prefixOptMiss {k : ℕ} (s t : Fin k → ℕ) : ℕ → ℕ
  | 0 => 0
  | r + 1 => if hr : r < k then
      prefixOptMiss s t r + if 1 < s ⟨r, hr⟩ then (if prefixSR s t r then 1 else 2) else 1
    else prefixOptMiss s t r

private lemma prefixState_eq_optMissState {k : ℕ} (s t : Fin k → ℕ) {r : ℕ} (hr : r ≤ k) :
    (prefixSR s t r, prefixOptMiss s t r) =
      optMissState ((List.ofFn fun i : Fin k ↦ (s i, t i)).take r) false 0 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have hlt : r < k := hr; let l := List.ofFn fun i : Fin k ↦ (s i, t i)
    have hlen : r < l.length := by rw [List.length_ofFn]; exact hlt
    rw [List.take_succ_eq_append_getElem hlen, optMissState_append, ← ih hlt.le,
      show l[r] = (s ⟨r, hlt⟩, t ⟨r, hlt⟩) by simp only [l, List.getElem_ofFn]]
    simp only [prefixSR, prefixOptMiss, hlt, dite_true, optMissState_cons, optMissState_nil]
    split_ifs <;> rfl

private lemma algAThresh_add_prefixOptMiss {k : ℕ} (s t : Fin k → ℕ)
    (hs : ∀ i, 1 ≤ s i) (ht : ∀ i, 1 ≤ t i) :
    prefixOptMiss s t k + algAThresh s t = ∑ i : Fin k, (s i + t i) := by
  let l := List.ofFn fun i : Fin k ↦ (s i, t i)
  have h1 := prefixState_eq_optMissState s t (le_refl k)
  rw [List.take_of_length_le (by rw [List.length_ofFn])] at h1
  have h2 := (optMissState_add_algAThreshState l false 0 0 (mem_ofFn_pair fun i ↦ ⟨hs i, ht i⟩)).2
  have hsum : (l.map fun p ↦ p.1 + p.2).sum = ∑ i : Fin k, (s i + t i) := by
    simp only [l, List.map_ofFn, List.sum_ofFn, Function.comp_apply]
  rw [← (congrArg Prod.snd h1 : prefixOptMiss s t k = _), hsum, ← algAThreshAux_eq_state_snd] at h2
  dsimp only [l] at h2; rw [algAThresh_def]; omega

private def prefixMiss {k : ℕ} (a b : Fin k → Bool) : ℕ → ℕ
  | 0 => 0
  | r + 1 => if hr : r < k then
      prefixMiss a b r + ((if a ⟨r, hr⟩ then 1 else 0) + (if b ⟨r, hr⟩ then 1 else 0))
    else prefixMiss a b r

private lemma prefixMiss_eq_missCount {k : ℕ} (a b : Fin k → Bool) :
    prefixMiss a b k = missCount a b := by
  let f : Fin k → ℕ := fun i ↦ (if a i then 1 else 0) + (if b i then 1 else 0)
  suffices h : ∀ r ≤ k, prefixMiss a b r = ∑ i : Fin k, if i.1 < r then f i else 0 by
    simpa [missCount, f] using h k (le_refl k)
  intro r hr; induction r with
  | zero => simp [prefixMiss]
  | succ r ih =>
    have hlt : r < k := hr
    have hpt : f ⟨r, hlt⟩ = ∑ i : Fin k, if i = ⟨r, hlt⟩ then f i else 0 := by simp
    simp only [prefixMiss, hlt, dite_true]; change prefixMiss a b r + f ⟨r, hlt⟩ = _
    rw [ih hlt.le, hpt, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h2 : i = ⟨r, hlt⟩; · subst h2; simp
    have hne : i.1 ≠ r := fun h ↦ h2 (Fin.ext h)
    by_cases h1 : i.1 < r <;> simp [h1, show i.1 < r + 1 ↔ i.1 < r by omega, h2]

private def pendA {k : ℕ} (t : Fin k → ℕ) (a b : Fin k → Bool) (r : ℕ) : Prop :=
  ∃ i₀ : Fin k, i₀.1 < r ∧ a i₀ = true ∧ ∀ m : Fin k, i₀ ≤ m → m.1 < r → t m = 1 ∧ b m = true

private def pendB {k : ℕ} (s : Fin k → ℕ) (a b : Fin k → Bool) (r : ℕ) : Prop :=
  ∃ j₀ : Fin k, j₀.1 < r ∧ b j₀ = true ∧ ∀ m : Fin k, j₀ < m → m.1 < r → s m = 1 ∧ a m = true

private def seenIS {k : ℕ} (s : Fin k → ℕ) (a : Fin k → Bool) (r : ℕ) : Prop :=
  ∃ p : Fin k, p.1 < r ∧ (1 < s p ∨ a p = false)

private lemma not_a_of_pendA {k : ℕ} {t : Fin k → ℕ} {a b : Fin k → Bool}
    (hL : CanMissLeft t a b) {r : ℕ} (hr : r < k) (hpA : pendA t a b r) : a ⟨r, hr⟩ = false := by
  obtain ⟨i₀, hi₀, ha₀, hm⟩ := hpA; by_contra ha
  obtain ⟨m, him, hmr, hgood⟩ :=
    hL (show i₀ < ⟨r, hr⟩ from hi₀) ha₀ (Bool.eq_true_of_not_eq_false ha)
  have hbad := hm m him hmr
  rcases hgood with ht1 | hb0 <;> [omega; exact absurd hb0 (by rw [hbad.2]; decide)]

private lemma pendA_succ {k : ℕ} {t : Fin k → ℕ} {a b : Fin k → Bool} {r : ℕ} (hr : r < k) :
    pendA t a b (r + 1) ↔
      (pendA t a b r ∨ a ⟨r, hr⟩ = true) ∧ (t ⟨r, hr⟩ = 1 ∧ b ⟨r, hr⟩ = true) := by
  refine ⟨fun ⟨i₀, hi₀, ha₀, hm⟩ ↦
    ⟨?_, hm ⟨r, hr⟩ (Nat.le_of_lt_succ hi₀) (Nat.lt_succ_self r)⟩, fun ⟨hp, hlast⟩ ↦ ?_⟩
  · by_cases heq : i₀.1 = r
    · exact Or.inr (by simpa [(Fin.ext heq : i₀ = ⟨r, hr⟩)] using ha₀)
    · exact Or.inl ⟨i₀, by omega, ha₀, fun m him hmr ↦ hm m him (Nat.lt_succ_of_lt hmr)⟩
  · rcases hp with ⟨i₀, hi₀, ha₀, hm⟩ | ha
    · exact ⟨i₀, Nat.lt_succ_of_lt hi₀, ha₀, fun m him hmr ↦
        (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hmr)).elim (hm m him) fun heq ↦ by
          simpa [(Fin.ext heq : m = ⟨r, hr⟩)] using hlast⟩
    · exact ⟨⟨r, hr⟩, Nat.lt_succ_self r, ha, fun m him hmr ↦ by
        simpa [(Fin.ext (le_antisymm (Nat.le_of_lt_succ hmr) him) : m = ⟨r, hr⟩)] using hlast⟩

private lemma not_b_of_pendB {k : ℕ} {s : Fin k → ℕ} {a b : Fin k → Bool}
    (hR : CanMissRight s a b) {r : ℕ} (hr : r < k) (hpB : pendB s a b r)
    (hsr : s ⟨r, hr⟩ = 1) (har : a ⟨r, hr⟩ = true) : b ⟨r, hr⟩ = false := by
  obtain ⟨j₀, hj₀, hb₀, hm⟩ := hpB; by_contra hb
  obtain ⟨m, hjm, hmr, hgood⟩ :=
    hR (show j₀ < ⟨r, hr⟩ from hj₀) hb₀ (Bool.eq_true_of_not_eq_false hb)
  rcases lt_or_eq_of_le hmr with hlt | rfl
  · have hbad := hm m hjm hlt
    rcases hgood with hs1 | ha0 <;> [omega; exact absurd ha0 (by rw [hbad.2]; decide)]
  · rcases hgood with hs1 | ha0 <;> [omega; exact absurd ha0 (by rw [har]; decide)]

private lemma pendB_succ {k : ℕ} {s : Fin k → ℕ} {a b : Fin k → Bool} {r : ℕ} (hr : r < k) :
    pendB s a b (r + 1) ↔
      b ⟨r, hr⟩ = true ∨ (pendB s a b r ∧ s ⟨r, hr⟩ = 1 ∧ a ⟨r, hr⟩ = true) := by
  refine ⟨fun ⟨j₀, hj₀, hb₀, hm⟩ ↦ ?_, ?_⟩
  · by_cases heq : j₀.1 = r
    · exact Or.inl (by simpa [(Fin.ext heq : j₀ = ⟨r, hr⟩)] using hb₀)
    · have hjr : j₀ < ⟨r, hr⟩ := by change j₀.1 < r; omega
      exact Or.inr ⟨⟨j₀, hjr, hb₀, fun m hjm hmr ↦ hm m hjm (Nat.lt_succ_of_lt hmr)⟩,
        hm ⟨r, hr⟩ hjr (Nat.lt_succ_self r)⟩
  · rintro (hb | ⟨⟨j₀, hj₀, hb₀, hm⟩, hlast⟩)
    · exact ⟨⟨r, hr⟩, Nat.lt_succ_self r, hb, fun m hjm hmr ↦ by
        have : r < m.1 := hjm; have : m.1 < r + 1 := hmr; omega⟩
    · exact ⟨j₀, Nat.lt_succ_of_lt hj₀, hb₀, fun m hjm hmr ↦
        (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hmr)).elim (hm m hjm) fun heq ↦ by
          simpa [(Fin.ext heq : m = ⟨r, hr⟩)] using hlast⟩

private lemma seenIS_succ {k : ℕ} {s : Fin k → ℕ} {a : Fin k → Bool} {r : ℕ} (hr : r < k) :
    seenIS s a (r + 1) ↔ seenIS s a r ∨ (1 < s ⟨r, hr⟩ ∨ a ⟨r, hr⟩ = false) := by
  refine ⟨fun ⟨p, hp, hg⟩ ↦ (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hp)).elim
    (fun hlt ↦ Or.inl ⟨p, hlt, hg⟩) fun heq ↦ Or.inr (by
      simpa [(Fin.ext heq : p = ⟨r, hr⟩)] using hg), ?_⟩
  rintro (⟨p, hp, hg⟩ | hg)
  · exact ⟨p, Nat.lt_succ_of_lt hp, hg⟩
  · exact ⟨⟨r, hr⟩, Nat.lt_succ_self r, hg⟩

private def DpInvariant {k : ℕ} (s t : Fin k → ℕ) (a b : Fin k → Bool) (off r : ℕ) : Prop :=
  prefixMiss a b r ≤ prefixOptMiss s t r + off ∧
  (prefixSR s t r = true → prefixMiss a b r = prefixOptMiss s t r + off → pendA t a b r) ∧
  (prefixSR s t r = false → (off = 0 → seenIS s a r) →
    prefixMiss a b r = prefixOptMiss s t r + off → pendA t a b r ∨ pendB s a b r)

private lemma dp_step {k : ℕ} {s t : Fin k → ℕ} {a b : Fin k → Bool}
    (hs : ∀ i, 1 ≤ s i) (hL : CanMissLeft t a b) (hR : CanMissRight s a b)
    {off r : ℕ} (hr : r < k)
    (hCross : off = 0 → prefixSR s t r = false → ¬ seenIS s a r →
      prefixMiss a b r = prefixOptMiss s t r → s ⟨r, hr⟩ = 1 → CanMissCross s a b)
    (hinv : DpInvariant s t a b off r) : DpInvariant s t a b off (r + 1) := by
  rcases hinv with ⟨hle, hsrT, hsrF⟩; have hsi := hs ⟨r, hr⟩
  set da : ℕ := if a ⟨r, hr⟩ then 1 else 0; set db : ℕ := if b ⟨r, hr⟩ then 1 else 0
  set dopt : ℕ := if 1 < s ⟨r, hr⟩ then (if prefixSR s t r then 1 else 2) else 1
  have hmiss : prefixMiss a b (r + 1) = prefixMiss a b r + (da + db) := by
    simp [prefixMiss, hr, da, db]
  have hopt : prefixOptMiss s t (r + 1) = prefixOptMiss s t r + dopt := by
    simp [prefixOptMiss, hr, dopt]
  have hsr_eq : prefixSR s t (r + 1) = if 1 < s ⟨r, hr⟩ then decide (t ⟨r, hr⟩ = 1)
      else prefixSR s t r && decide (t ⟨r, hr⟩ = 1) := by simp [prefixSR, hr]
  have hda_le : da ≤ 1 := by dsimp [da]; split_ifs <;> omega
  have hdb_le : db ≤ 1 := by dsimp [db]; split_ifs <;> omega
  have hdopt_ge : 1 ≤ dopt := by dsimp [dopt]; split_ifs <;> omega
  have hda1 : da = 1 → a ⟨r, hr⟩ = true := by dsimp [da]; split_ifs <;> simp_all
  have hdb1 : db = 1 → b ⟨r, hr⟩ = true := by dsimp [db]; split_ifs <;> simp_all
  have hs1_of : dopt = 1 → prefixSR s t r = false → s ⟨r, hr⟩ = 1 := fun hd hsr ↦ by
    by_contra hsne; have hs1 : 1 < s ⟨r, hr⟩ := by omega
    simp [dopt, hs1, hsr] at hd
  have hle' : prefixMiss a b (r + 1) ≤ prefixOptMiss s t (r + 1) + off := by
    rw [hmiss, hopt]; by_contra hgt; push Not at hgt
    have heq : prefixMiss a b r = prefixOptMiss s t r + off := by omega
    have ha1 := hda1 (by omega); have hb1 := hdb1 (by omega)
    cases hsr : prefixSR s t r
    · have hseq1 := hs1_of (by omega) hsr
      by_cases hseen : off = 0 → seenIS s a r
      · rcases hsrF hsr hseen heq with hpA | hpB
        · exact absurd (not_a_of_pendA hL hr hpA) (by simp [ha1])
        · exact absurd (not_b_of_pendB hR hr hpB hseq1 ha1) (by simp [hb1])
      · push Not at hseen; rcases hseen with ⟨rfl, hnseen⟩
        obtain ⟨p, hpj, hp⟩ := hCross rfl hsr hnseen (by simpa using heq) hseq1 hb1
        have hpa : p = ⟨r, hr⟩ := (lt_or_eq_of_le (show p.1 ≤ r from hpj)).elim
          (fun hlt' ↦ absurd ⟨p, hlt', hp⟩ hnseen) fun heqp ↦ Fin.ext heqp
        rw [hpa] at hp; rcases hp with hs1 | ha0 <;> [omega; simp [ha1] at ha0]
    · exact absurd (not_a_of_pendA hL hr (hsrT hsr heq)) (by simp [ha1])
  refine ⟨hle', fun hsr' heq' ↦ ?_, fun hsr' hseen' heq' ↦ ?_⟩
  · have ht1 : t ⟨r, hr⟩ = 1 := by
      rw [hsr_eq] at hsr'; split_ifs at hsr' <;> cases hsr : prefixSR s t r <;> simp_all
    rw [hmiss, hopt] at heq'
    have hprevT : (da = 0 ∨ db = 0) → prefixSR s t r = true ∧
        prefixMiss a b r = prefixOptMiss s t r + off ∧ da + db = 1 := fun _ ↦ by
      have hdopt1 : dopt = 1 := by omega
      cases hsr : prefixSR s t r
      · have hns : ¬ 1 < s ⟨r, hr⟩ := fun h ↦ by simp [dopt, h, hsr] at hdopt1
        rw [hsr_eq, ite_eq_right_iff.mpr (fun h ↦ absurd h hns), hsr] at hsr'; simp at hsr'
      · exact ⟨rfl, by omega, by omega⟩
    have hb1 : b ⟨r, hr⟩ = true := hdb1 (by
      by_contra hdb0; obtain ⟨hsr, heq, _⟩ := hprevT (Or.inr (by omega))
      exact absurd (not_a_of_pendA hL hr (hsrT hsr heq)) (by simp [hda1 (by omega)]))
    refine (pendA_succ hr).mpr ⟨?_, ht1, hb1⟩
    by_cases hda : da = 1; · exact Or.inr (hda1 hda)
    obtain ⟨hsr, heq, _⟩ := hprevT (Or.inl (by omega)); exact Or.inl (hsrT hsr heq)
  · by_cases hb : b ⟨r, hr⟩ = true; · exact Or.inr ((pendB_succ hr).mpr (Or.inl hb))
    have hdb0 : db = 0 := by simp [db, Bool.eq_false_of_not_eq_true hb]
    rw [hmiss, hopt, hdb0] at heq'
    have heq : prefixMiss a b r = prefixOptMiss s t r + off := by omega
    have ha1 := hda1 (by omega)
    cases hsr : prefixSR s t r
    · have hseq1 := hs1_of (by omega) hsr
      have hseen : off = 0 → seenIS s a r := fun hoff ↦ by
        have h' := hseen' hoff; rw [seenIS_succ hr] at h'
        rcases h' with h1 | (h2 | h3) <;> [exact h1; omega; exact absurd h3 (by simp [ha1])]
      rcases hsrF hsr hseen heq with hpA | hpB
      · exact absurd (not_a_of_pendA hL hr hpA) (by simp [ha1])
      · exact Or.inr ((pendB_succ hr).mpr (Or.inr ⟨hpB, hseq1, ha1⟩))
    · exact absurd (not_a_of_pendA hL hr (hsrT hsr heq)) (by simp [ha1])

private lemma dp_advance {k : ℕ} {s t : Fin k → ℕ} {a b : Fin k → Bool}
    (hs : ∀ i, 1 ≤ s i) (hL : CanMissLeft t a b) (hR : CanMissRight s a b)
    (off r₀ : ℕ) (hr₀ : r₀ ≤ k)
    (hCross : ∀ r (hr : r < k), r₀ ≤ r → off = 0 → prefixSR s t r = false → ¬ seenIS s a r →
      prefixMiss a b r = prefixOptMiss s t r → s ⟨r, hr⟩ = 1 → CanMissCross s a b)
    (hstart : DpInvariant s t a b off r₀) : DpInvariant s t a b off k := by
  have hall : ∀ d : ℕ, r₀ + d ≤ k → DpInvariant s t a b off (r₀ + d) := fun d ↦ by
    induction d with
    | zero => intro _; simpa using hstart
    | succ d ih =>
      intro hd; refine dp_step hs hL hR (show r₀ + d < k by omega) ?_ (ih (by omega))
      exact fun hoff hsr hn heq hs1 ↦
        hCross (r₀ + d) (by omega) (Nat.le_add_right r₀ d) hoff hsr hn heq hs1
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hr₀; simpa [← hd] using hall d (by omega)

private lemma dp_thresh_bound {k : ℕ} {s t : Fin k → ℕ} {a b : Fin k → Bool}
    (hs : ∀ i, 1 ≤ s i) (hL : CanMissLeft t a b) (hR : CanMissRight s a b)
    (hC : CanMissCross s a b) : missCount a b ≤ prefixOptMiss s t k := by
  have hstart : DpInvariant s t a b 0 0 :=
    ⟨by simp [prefixMiss, prefixOptMiss], fun h ↦ by simp [prefixSR] at h,
      fun _ hseen _ ↦ by exfalso; obtain ⟨p, hp, _⟩ := hseen rfl; omega⟩
  simpa [prefixMiss_eq_missCount] using
    (dp_advance hs hL hR 0 0 (Nat.zero_le k) (fun _ _ _ _ _ _ _ _ ↦ hC) hstart).1

private lemma dp_chain_bound_true {k : ℕ} {s t : Fin k → ℕ} {a b : Fin k → Bool}
    (hs : ∀ i, 1 ≤ s i) (hL : CanMissLeft t a b) (hR : CanMissRight s a b) :
    missCount a b ≤ prefixOptMiss s t k + 1 := by
  have hstart : DpInvariant s t a b 1 0 :=
    ⟨by simp [prefixMiss, prefixOptMiss], fun h ↦ by simp [prefixSR] at h,
      fun _ _ h ↦ by simp [prefixMiss, prefixOptMiss] at h⟩
  simpa [prefixMiss_eq_missCount] using
    (dp_advance hs hL hR 1 0 (Nat.zero_le k) (fun _ _ _ hoff ↦ by omega) hstart).1

private lemma dp_chain_bound_gt_one {k : ℕ} {s t : Fin k → ℕ} {a b : Fin k → Bool}
    (hs : ∀ i, 1 ≤ s i) (hL : CanMissLeft t a b) (hR : CanMissRight s a b)
    {i₀ : Fin k} (hi₀ : 1 < s i₀) (hpre : ∀ p : Fin k, p < i₀ → s p = 1 ∧ t p = 1) :
    missCount a b ≤ prefixOptMiss s t k := by
  have h2_eq : ∀ {n m : ℕ} {c d : Bool}, n ≤ m →
      n + ((if c then 1 else 0) + (if d then 1 else 0)) = m + 2 → c = true ∧ d = true :=
    fun {_ _ c d} _ _ ↦ by cases c <;> cases d <;> simp_all
  have h1_eq : ∀ d : Bool, (if d then 1 else 0) = 1 → d = true := fun d ↦ by cases d <;> simp
  have hpre_inv : ∀ r ≤ i₀.1, prefixSR s t r = false ∧ prefixOptMiss s t r = r ∧
      prefixMiss a b r ≤ r + 1 ∧ (prefixMiss a b r = r + 1 → pendA t a b r) := by
    intro r hr; induction r with
    | zero => simp [prefixSR, prefixOptMiss, prefixMiss]
    | succ r ih =>
      have hlt : r < i₀.1 := hr; have hlt_k : r < k := lt_trans hlt i₀.isLt
      obtain ⟨ihsr, ihopt, ihle, ihp⟩ := ih hlt.le; have hst := hpre ⟨r, hlt_k⟩ hlt
      refine ⟨by simp [prefixSR, hlt_k, hst.1, ihsr], by simp [prefixOptMiss, hlt_k, hst.1, ihopt],
        ?_, ?_⟩
      · rcases Nat.lt_or_eq_of_le ihle with _ | h2
        · simp only [prefixMiss, hlt_k, dite_true]
          cases a ⟨r, hlt_k⟩ <;> cases b ⟨r, hlt_k⟩ <;> simp <;> omega
        · have ha0 := not_a_of_pendA hL hlt_k (ihp h2)
          simp only [prefixMiss, hlt_k, dite_true, ha0, Bool.false_eq_true, ↓reduceIte]
          cases b ⟨r, hlt_k⟩ <;> simp <;> omega
      · intro heq; rcases Nat.lt_or_eq_of_le ihle with hlt_r | h2
        · simp only [prefixMiss, hlt_k, dite_true] at heq
          obtain ⟨ha1, hb1⟩ := h2_eq (Nat.lt_succ_iff.mp hlt_r) heq
          exact (pendA_succ hlt_k).mpr ⟨Or.inr ha1, hst.2, hb1⟩
        · have hpA := ihp h2; have ha0 := not_a_of_pendA hL hlt_k hpA
          simp only [prefixMiss, hlt_k, dite_true, ha0, Bool.false_eq_true, ↓reduceIte] at heq
          exact (pendA_succ hlt_k).mpr ⟨Or.inl hpA, hst.2, h1_eq (b ⟨r, hlt_k⟩) (by omega)⟩
  obtain ⟨hsr, hopt, hle, hp⟩ := hpre_inv i₀.1 (le_refl i₀.1)
  have hseen : seenIS s a (i₀.1 + 1) := ⟨i₀, Nat.lt_succ_self i₀.1, Or.inl hi₀⟩
  have hsr' : prefixSR s t (i₀.1 + 1) = decide (t i₀ = 1) := by simp [prefixSR, i₀.isLt, hi₀]
  have hopt' : prefixOptMiss s t (i₀.1 + 1) = i₀.1 + 2 := by
    simp [prefixOptMiss, i₀.isLt, hi₀, hsr, hopt]
  have hmiss' : prefixMiss a b (i₀.1 + 1) =
      prefixMiss a b i₀.1 + ((if a i₀ then 1 else 0) + (if b i₀ then 1 else 0)) := by
    simp [prefixMiss, i₀.isLt]
  have hstep : DpInvariant s t a b 0 (i₀.1 + 1) := by
    refine ⟨?_, fun hsr1 heq1 ↦ ?_, fun _ _ heq1 ↦ ?_⟩
    · rw [hmiss', hopt']
      rcases Nat.lt_or_eq_of_le hle with _ | h2
      · cases a i₀ <;> cases b i₀ <;> simp <;> omega
      · have ha0 := not_a_of_pendA hL i₀.isLt (hp h2)
        cases b i₀ <;> simp [ha0] <;> omega
    · rw [hsr'] at hsr1; rw [hmiss', hopt', Nat.add_zero] at heq1
      rcases Nat.lt_or_eq_of_le hle with hlt_r | h2
      · obtain ⟨ha1, hb1⟩ := h2_eq (Nat.lt_succ_iff.mp hlt_r) heq1
        exact (pendA_succ i₀.isLt).mpr ⟨Or.inr ha1, by simpa using hsr1, hb1⟩
      · have hpA := hp h2; have ha0 := not_a_of_pendA hL i₀.isLt hpA
        simp only [ha0, Bool.false_eq_true, ↓reduceIte] at heq1
        exact (pendA_succ i₀.isLt).mpr ⟨Or.inl hpA, by simpa using hsr1, h1_eq (b i₀) (by omega)⟩
    · refine Or.inr ((pendB_succ i₀.isLt).mpr (Or.inl (by_contra fun hb ↦ ?_)))
      rw [hmiss', hopt', Nat.add_zero, Bool.eq_false_of_not_eq_true hb] at heq1
      have h2 : prefixMiss a b i₀.1 = i₀.1 + 1 := by
        by_cases ha : a i₀ = true <;> simp [ha] at heq1 <;> omega
      have ha0 := not_a_of_pendA hL i₀.isLt (hp h2)
      simp [ha0] at heq1; omega
  have hfin := dp_advance hs hL hR 0 (i₀.1 + 1) i₀.isLt
    (fun r _ hr _ _ hnseen ↦ absurd
      (by obtain ⟨p, hp', hg⟩ := hseen; exact ⟨p, lt_of_lt_of_le hp' hr, hg⟩) hnseen) hstep
  simpa [prefixMiss_eq_missCount] using hfin.1

private lemma hasPrefixDiffAux_cases {k : ℕ} (s t : Fin k → ℕ)
    (hs : ∀ i, 1 ≤ s i) (ht : ∀ i, 1 ≤ t i) (allOne : Bool) :
    (hasPrefixDiffAux (List.ofFn fun i : Fin k ↦ (s i, t i)) allOne = true →
      ((∀ i, s i = 1 ∧ t i = 1) ∧ allOne = true) ∨
      (∃ i₀, s i₀ = 1 ∧ 1 < t i₀ ∧ ∀ p < i₀, s p = 1 ∧ t p = 1)) ∧
    (hasPrefixDiffAux (List.ofFn fun i : Fin k ↦ (s i, t i)) allOne = false →
      ((∀ i, s i = 1 ∧ t i = 1) ∧ allOne = false) ∨
      (∃ i₀, 1 < s i₀ ∧ ∀ p < i₀, s p = 1 ∧ t p = 1)) := by
  induction k with
  | zero =>
    simp only [List.ofFn_zero, hasPrefixDiffAux_nil]
    exact ⟨fun h ↦ Or.inl ⟨fun i ↦ Fin.elim0 i, h⟩, fun h ↦ Or.inl ⟨fun i ↦ Fin.elim0 i, h⟩⟩
  | succ m ih =>
    rw [List.ofFn_succ, hasPrefixDiffAux_cons]
    by_cases h0 : s 0 = 1 ∧ t 0 = 1
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h0 h)]
      obtain ⟨ihT, ihF⟩ := ih (s ·.succ) (t ·.succ) (hs ·.succ) (ht ·.succ)
      refine ⟨fun h ↦ (ihT h).elim (fun ⟨ha, h1⟩ ↦ Or.inl ⟨Fin.cases h0 ha, h1⟩)
        fun ⟨i₀, hs1, ht1, hp⟩ ↦ Or.inr ⟨i₀.succ, hs1, ht1,
          Fin.cases (fun _ ↦ h0) fun j hj ↦ hp j (Fin.succ_lt_succ_iff.mp hj)⟩,
        fun h ↦ (ihF h).elim (fun ⟨ha, h1⟩ ↦ Or.inl ⟨Fin.cases h0 ha, h1⟩)
          fun ⟨i₀, hs1, hp⟩ ↦ Or.inr ⟨i₀.succ, hs1,
            Fin.cases (fun _ ↦ h0) fun j hj ↦ hp j (Fin.succ_lt_succ_iff.mp hj)⟩⟩
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0)]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have hs0 : s 0 = 1 := by simpa using h
        have := ht 0; have : t 0 ≠ 1 := fun h1 ↦ h0 ⟨hs0, h1⟩
        exact Or.inr ⟨0, hs0, by omega, fun p hp ↦ absurd hp (Fin.not_lt_zero p)⟩
      · have hs0 : s 0 ≠ 1 := by simpa using h
        have := hs 0; exact Or.inr ⟨0, by omega, fun p hp ↦ absurd hp (Fin.not_lt_zero p)⟩

private lemma hasPrefixDiff_cases {k : ℕ} (hk : 1 ≤ k) {s t : Fin k → ℕ}
    (hs : ∀ i, 1 ≤ s i) (ht : ∀ i, 1 ≤ t i) :
    (hasPrefixDiff s t = true → s ⟨0, hk⟩ = 1 ∧
      ((2 ≤ k ∧ ∀ i : Fin k, s i = 1 ∧ t i = 1) ∨
        (∃ i₀ : Fin k, s i₀ = 1 ∧ 1 < t i₀ ∧ ∀ p : Fin k, p < i₀ → s p = 1 ∧ t p = 1))) ∧
    (hasPrefixDiff s t = false →
      (k = 1 ∧ s ⟨0, hk⟩ = 1 ∧ t ⟨0, hk⟩ = 1) ∨
        (∃ i₀ : Fin k, 1 < s i₀ ∧ ∀ p : Fin k, p < i₀ → s p = 1 ∧ t p = 1)) := by
  rcases k with _ | m; · omega
  have hdef : hasPrefixDiff s t = if s 0 = 1 ∧ t 0 = 1 then
      if (List.ofFn fun i : Fin m ↦ (s i.succ, t i.succ)).isEmpty then false
      else hasPrefixDiffAux (List.ofFn fun i : Fin m ↦ (s i.succ, t i.succ)) true
    else decide (s 0 = 1) := by rw [hasPrefixDiff_def, List.ofFn_succ]
  have haux := hasPrefixDiffAux_cases (s ·.succ) (t ·.succ) (hs ·.succ) (ht ·.succ) true
  refine ⟨fun htrue ↦ ?_, fun hfalse ↦ ?_⟩
  · rw [hdef] at htrue; split_ifs at htrue with h0 hempty
    · have hm0 : m ≠ 0 := fun h ↦ by subst h; simp at hempty
      rcases haux.1 htrue with ⟨hall, _⟩ | ⟨i₀, hs1, ht1, hp⟩
      · exact ⟨h0.1, Or.inl ⟨by omega, Fin.cases h0 hall⟩⟩
      · exact ⟨h0.1, Or.inr ⟨i₀.succ, hs1, ht1,
          Fin.cases (fun _ ↦ h0) fun j hj ↦ hp j (Fin.succ_lt_succ_iff.mp hj)⟩⟩
    · have hs0 : s 0 = 1 := by simpa using htrue
      have := ht 0; have : t 0 ≠ 1 := fun h1 ↦ h0 ⟨hs0, h1⟩
      exact ⟨hs0, Or.inr ⟨0, hs0, by omega, fun p hp ↦ absurd hp (Fin.not_lt_zero p)⟩⟩
  · rw [hdef] at hfalse; split_ifs at hfalse with h0 hempty
    · have hm0 : m = 0 := by cases m with | zero => rfl | succ _ => simp at hempty
      subst hm0; exact Or.inl ⟨rfl, h0⟩
    · rcases haux.2 hfalse with ⟨_, hf⟩ | ⟨i₀, hs1, hp⟩
      · simp at hf
      · exact Or.inr ⟨i₀.succ, hs1,
          Fin.cases (fun _ ↦ h0) fun j hj ↦ hp j (Fin.succ_lt_succ_iff.mp hj)⟩
    · have hs0 : s 0 ≠ 1 := by simpa using hfalse
      have := hs 0; exact Or.inr ⟨0, by omega, fun p hp ↦ absurd hp (Fin.not_lt_zero p)⟩

private lemma algAThreshAux_ge_add_length (l : List (ℕ × ℕ)) (sr : Bool) (acc : ℕ)
    (hl : ∀ p ∈ l, 1 ≤ p.1 ∧ 1 ≤ p.2) : acc + l.length ≤ algAThreshAux l sr acc := by
  induction l generalizing sr acc with
  | nil => simp
  | cons hd tl ih =>
    rcases hd with ⟨s, t⟩; obtain ⟨hs, ht⟩ := hl (s, t) List.mem_cons_self
    have htl : ∀ p ∈ tl, 1 ≤ p.1 ∧ 1 ≤ p.2 := fun p hp ↦ hl p (List.mem_cons_of_mem _ hp)
    rw [algAThreshAux_cons, List.length_cons]
    split_ifs
    · have := ih (decide (t = 1)) (acc + s + t - 1) htl; omega
    · have := ih (decide (t = 1)) (acc + s + t - 2) htl; omega
    · have := ih (sr && decide (t = 1)) (acc + t) htl; omega

private lemma algAThresh_pos {k : ℕ} (hk : 1 ≤ k) {s t : Fin k → ℕ}
    (hs : ∀ i, 1 ≤ s i) (ht : ∀ i, 1 ≤ t i) : 1 ≤ algAThresh s t := by
  rw [algAThresh_def]
  have h := algAThreshAux_ge_add_length _ false 0 (mem_ofFn_pair fun i ↦ ⟨hs i, ht i⟩)
  simp only [List.length_ofFn, Nat.zero_add] at h; exact hk.trans h

private lemma algAThresh_ge_two_of_hasPrefixDiff {k : ℕ} (hk : 1 ≤ k) {s t : Fin k → ℕ}
    (hs : ∀ i, 1 ≤ s i) (ht : ∀ i, 1 ≤ t i) (hp : hasPrefixDiff s t = true) :
    2 ≤ algAThresh s t := by
  rcases k with _ | _ | m; · omega
  · rw [hasPrefixDiff_def, List.ofFn_succ, List.ofFn_zero] at hp
    rw [algAThresh_def, List.ofFn_succ, List.ofFn_zero, algAThreshAux_cons]
    have ht0 := ht 0; by_cases h0 : s 0 = 1 <;> by_cases h1 : t 0 = 1 <;> simp_all; omega
  · rw [algAThresh_def]
    have h := algAThreshAux_ge_add_length _ false 0
      (mem_ofFn_pair (s := s) (t := t) fun i ↦ ⟨hs i, ht i⟩)
    simp only [List.length_ofFn, Nat.zero_add] at h; omega

private lemma witness_prefixSR_eq_true_of_t_one {k : ℕ} {s t : Fin k → ℕ}
    {i₁ i₂ : Fin k} (hlt : i₁ < i₂) (hs1 : 1 < s i₁)
    (htall : ∀ m : Fin k, i₁ ≤ m → m < i₂ → t m = 1) :
    ∀ r : ℕ, i₁.1 + 1 ≤ r → r ≤ i₂.1 → prefixSR s t r = true := by
  intro r hr1 hr2
  have hall : ∀ d : ℕ, i₁.1 + 1 + d ≤ i₂.1 → prefixSR s t (i₁.1 + 1 + d) = true := fun d ↦ by
    induction d with
    | zero => intro _; simp [prefixSR, i₁.isLt, hs1, htall i₁ (le_refl i₁) hlt]
    | succ d ih =>
      intro hd; have hlt_i2 : i₁.1 + 1 + d < i₂.1 := by omega
      have hlt_k : i₁.1 + 1 + d < k := lt_trans hlt_i2 i₂.isLt
      have ih' := ih (by omega)
      have htm : t ⟨i₁.1 + 1 + d, hlt_k⟩ = 1 :=
        htall _ (Fin.le_def.mpr (by dsimp; omega)) (Fin.lt_def.mpr hlt_i2)
      change prefixSR s t (i₁.1 + 1 + d + 1) = true
      simp only [prefixSR, hlt_k, dite_true]; split_ifs <;> simp [htm, ih']
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hr1; exact hall d hr2

private lemma witness_thresh_missCount {k : ℕ} (s t : Fin k → ℕ) :
    let a : Fin k → Bool := fun i ↦ decide (1 < s i) && !prefixSR s t i.1
    missCount a (fun _ ↦ true) = prefixOptMiss s t k := by
  intro a; rw [← prefixMiss_eq_missCount a]
  suffices h : ∀ r ≤ k, prefixMiss a (fun _ ↦ true) r = prefixOptMiss s t r from h k (le_refl k)
  intro r hr; induction r with
  | zero => rfl
  | succ r ih =>
    have hlt : r < k := hr; simp only [prefixMiss, prefixOptMiss, hlt, dite_true, ih hlt.le, a]
    by_cases hs1 : 1 < s ⟨r, hlt⟩ <;> by_cases hsr : prefixSR s t r = true <;>
      simp [hs1, hsr, Bool.eq_false_of_not_eq_true]

private lemma witness_thresh_valid {k : ℕ} {s t : Fin k → ℕ} (ht : ∀ i, 1 ≤ t i) :
    let a : Fin k → Bool := fun i ↦ decide (1 < s i) && !prefixSR s t i.1
    let b : Fin k → Bool := fun _ ↦ true
    CanMissLeft t a b ∧ CanMissRight s a b ∧ CanMissCross s a b := by
  intro a b; refine ⟨fun i₁ i₂ hlt ha₁ ha₂ ↦ ?_, fun j₁ j₂ hlt _ _ ↦ ?_, fun j _ ↦ ?_⟩
  · simp only [a, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at ha₁ ha₂
    by_contra hnone; push Not at hnone
    have htall : ∀ m, i₁ ≤ m → m < i₂ → t m = 1 := fun m hm1 hm2 ↦ by
      have := (hnone m hm1 hm2).1; have := ht m; omega
    exact absurd (witness_prefixSR_eq_true_of_t_one hlt ha₁.1 htall i₂.1 hlt (le_refl i₂.1))
      (by simp [ha₂.2])
  · refine ⟨j₂, hlt, le_refl j₂, ?_⟩
    by_cases hsj : 1 < s j₂ <;> [exact Or.inl hsj; exact Or.inr (by simp [a, hsj])]
  · refine ⟨j, le_refl j, ?_⟩
    by_cases hsj : 1 < s j <;> [exact Or.inl hsj; exact Or.inr (by simp [a, hsj])]

private lemma witness_chain_missCount {k : ℕ} (hk : 1 ≤ k) {s t : Fin k → ℕ}
    (hs : ∀ i, 1 ≤ s i) (ht : ∀ i, 1 ≤ t i) (hp : hasPrefixDiff s t = true) :
    let a' : Fin k → Bool :=
      fun i ↦ decide (i.1 = 0) || (decide (1 < s i) && !prefixSR s t i.1)
    missCount a' (fun _ ↦ true) = prefixOptMiss s t k + 1 := by
  intro a'; let a : Fin k → Bool := fun i ↦ decide (1 < s i) && !prefixSR s t i.1
  have hs0 : s ⟨0, hk⟩ = 1 := (hasPrefixDiff_cases hk hs ht).1 hp |>.1
  rw [← witness_thresh_missCount s t]; simp only [missCount]
  trans ∑ i : Fin k, (((if a i then 1 else 0) + (if (true : Bool) then 1 else 0)) +
      if i = ⟨0, hk⟩ then 1 else 0)
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi0 : i = ⟨0, hk⟩; · subst hi0; simp [a', a, hs0]
    · have h0' : i.1 ≠ 0 := fun h ↦ hi0 (Fin.ext h); simp [a', a, h0', hi0]
  · simp [a, Finset.sum_add_distrib]

private lemma witness_chain_valid {k : ℕ} (hk : 1 ≤ k) {s t : Fin k → ℕ}
    (hs : ∀ i, 1 ≤ s i) (ht : ∀ i, 1 ≤ t i) (hp : hasPrefixDiff s t = true) :
    let a' : Fin k → Bool :=
      fun i ↦ decide (i.1 = 0) || (decide (1 < s i) && !prefixSR s t i.1)
    let b' : Fin k → Bool := fun _ ↦ true
    CanMissLeft t a' b' ∧ CanMissRight s a' b' := by
  intro a' b'; refine ⟨fun i₁ i₂ hlt ha₁ ha₂ ↦ ?_, fun j₁ j₂ hlt _ _ ↦ ?_⟩
  · have hi2 : i₂.1 ≠ 0 := by have : i₁.1 < i₂.1 := hlt; omega
    simp only [a', hi2, decide_false, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true'] at ha₂
    by_cases hi1 : i₁.1 = 0
    · obtain ⟨_, hcase⟩ := (hasPrefixDiff_cases hk hs ht).1 hp
      rcases hcase with ⟨_, hall⟩ | ⟨i₀, _, ht₀, hpre⟩; · exact absurd (hall i₂).1 (by omega)
      · have hi₀ : i₀ < i₂ := by_contra fun hle ↦
          (lt_or_eq_of_le (Fin.not_lt.mp hle)).elim (fun h' ↦ absurd (hpre i₂ h').1 (by omega))
            (by rintro rfl; omega)
        exact ⟨i₀, by change i₁.1 ≤ i₀.1; omega, hi₀, Or.inl ht₀⟩
    · simp only [a', hi1, decide_false, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq,
        Bool.not_eq_true'] at ha₁
      by_contra hnone; push Not at hnone
      have htall : ∀ m, i₁ ≤ m → m < i₂ → t m = 1 := fun m hm1 hm2 ↦ by
        have := (hnone m hm1 hm2).1; have := ht m; omega
      exact absurd (witness_prefixSR_eq_true_of_t_one hlt ha₁.1 htall i₂.1 hlt (le_refl i₂.1))
        (by simp [ha₂.2])
  · have hj2 : j₂.1 ≠ 0 := by have : j₁.1 < j₂.1 := hlt; omega
    refine ⟨j₂, hlt, le_refl j₂, ?_⟩
    by_cases hsj : 1 < s j₂ <;> [exact Or.inl hsj; exact Or.inr (by simp [a', hj2, hsj])]

/-- Exact metric dimension of a connected binary creation threshold graph (`Algorithm-(a)`,
`main.tex:298-308`). -/
theorem metricDim_creationThresholdGraph_blockBinaryString {k : ℕ} (hk : 1 ≤ k)
    {s t : Fin k → ℕ} (hs : ∀ i, 1 ≤ s i) (ht : ∀ i, 1 ≤ t i) :
    (creationThresholdGraph (blockBinaryString s t)).metricDim = algAThresh s t := by
  rw [(creationThresholdGraphBlockIso s t).metricDim_eq]
  have hsum := algAThresh_add_prefixOptMiss s t hs ht
  refine le_antisymm ?_ ?_
  · let a : Fin k → Bool := fun i ↦ decide (1 < s i) && !prefixSR s t i.1
    obtain ⟨hL, hR, hC⟩ := witness_thresh_valid ht (s := s)
    have hle := metricDim_le_of_isMetricGenerator
      (generator_blockThresholdGraph_backward hk hs ht hL hR hC)
    rw [card_compl_missFinset hs ht a _, witness_thresh_missCount s t] at hle; omega
  · obtain ⟨S, hcard, hS⟩ := (blockThresholdGraph s t).exists_finset_card_eq_metricDim
    obtain ⟨hScard, hL, hR, hC⟩ := generator_blockThresholdGraph_forward hk ht hS
    have := dp_thresh_bound hs hL hR hC; omega

/-- Exact metric dimension of a connected binary creation chain graph (`Rem@360`,
`main.tex:360-363`). -/
theorem metricDim_creationChainGraph_blockBinaryString {k : ℕ} (hk : 1 ≤ k)
    {s t : Fin k → ℕ} (hs : ∀ i, 1 ≤ s i) (ht : ∀ i, 1 ≤ t i) :
    (creationChainGraph (blockBinaryString s t)).metricDim = betaChain s t := by
  rw [(creationChainGraphBlockIso s t).metricDim_eq,
    (blockChainIsoDoubleNested s t).symm.metricDim_eq, betaChain_def]
  have hsum := algAThresh_add_prefixOptMiss s t hs ht
  by_cases hp : hasPrefixDiff s t = true
  · simp only [hp, ↓reduceIte]; have hge2 := algAThresh_ge_two_of_hasPrefixDiff hk hs ht hp
    refine le_antisymm ?_ ?_
    · let a' : Fin k → Bool :=
        fun i ↦ decide (i.1 = 0) || (decide (1 < s i) && !prefixSR s t i.1)
      obtain ⟨hL, hR⟩ := witness_chain_valid hk hs ht hp
      have hcard' : (Finset.univ \ missFinset hs ht a' fun _ ↦ true).card = algAThresh s t - 1 := by
        rw [card_compl_missFinset hs ht a' _, witness_chain_missCount hk hs ht hp]; omega
      have hne : (Finset.univ \ missFinset hs ht a' fun _ ↦ true).Nonempty := by
        rw [← Finset.card_pos, hcard']; omega
      exact (metricDim_le_of_isMetricGenerator
        (generator_blockChainGraph_backward hk hs ht hne hL hR)).trans_eq hcard'
    · obtain ⟨S, hcard, hS⟩ := (blockChainGraph s t).exists_finset_card_eq_metricDim
      obtain ⟨hScard, _, hL, hR⟩ := generator_blockChainGraph_forward hk hs ht hS
      have := dp_chain_bound_true hs hL hR; omega
  · have hpf : hasPrefixDiff s t = false := Bool.eq_false_of_not_eq_true hp
    simp only [hpf, Bool.false_eq_true, ↓reduceIte, Nat.sub_zero]
    refine le_antisymm ?_ ?_
    · let a : Fin k → Bool := fun i ↦ decide (1 < s i) && !prefixSR s t i.1
      obtain ⟨hL, hR, _⟩ := witness_thresh_valid ht (s := s)
      have hcard' : (Finset.univ \ missFinset hs ht a fun _ ↦ true).card = algAThresh s t := by
        rw [card_compl_missFinset hs ht a _, witness_thresh_missCount s t]; omega
      have hne : (Finset.univ \ missFinset hs ht a fun _ ↦ true).Nonempty := by
        rw [← Finset.card_pos, hcard']; exact algAThresh_pos hk hs ht
      exact (metricDim_le_of_isMetricGenerator
        (generator_blockChainGraph_backward hk hs ht hne hL hR)).trans_eq hcard'
    · obtain ⟨S, hcard, hS⟩ := (blockChainGraph s t).exists_finset_card_eq_metricDim
      obtain ⟨hScard, hSne, hL, hR⟩ := generator_blockChainGraph_forward hk hs ht hS
      rcases (hasPrefixDiff_cases hk hs ht).2 hpf with ⟨hk1, hs0, ht0⟩ | ⟨i₀, hi₀, hpre⟩
      · subst hk1; change s 0 = 1 at hs0; change t 0 = 1 at ht0
        have halg : algAThresh s t = 1 := by
          rw [algAThresh_def, List.ofFn_succ, List.ofFn_zero, algAThreshAux_cons]; simp [hs0, ht0]
        have := Finset.card_pos.mpr hSne; omega
      · have := dp_chain_bound_gt_one hs hL hR hi₀ hpre; omega

end DP

/-! ### 3. Main Theorems, Case 1 Errata, and Examples (`main.tex:278-369`) -/

section MainResults

private lemma algAThreshAux_gt_one (l : List (ℕ × ℕ)) (acc : ℕ)
    (hl : ∀ p ∈ l, 1 < p.1 ∧ 1 < p.2) :
    algAThreshAux l false acc = acc + (l.map fun p ↦ p.1 + p.2 - 2).sum := by
  induction l generalizing acc with
  | nil => simp
  | cons hd tl ih =>
    rcases hd with ⟨s, t⟩; obtain ⟨hs, ht⟩ := hl (s, t) List.mem_cons_self
    have htl : ∀ p ∈ tl, 1 < p.1 ∧ 1 < p.2 := fun p hp ↦ hl p (List.mem_cons_of_mem _ hp)
    simp only [algAThreshAux_cons, List.map_cons, List.sum_cons, Bool.false_eq_true, ↓reduceIte]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hs h),
      show decide (t = 1) = false by simp [show t ≠ 1 by omega], ih _ htl]; omega

private lemma algAThreshAux_bounds (l : List (ℕ × ℕ)) (sr : Bool) (acc : ℕ)
    (hl : ∀ p ∈ l, 1 ≤ p.1 ∧ 1 ≤ p.2) :
    acc + (l.map fun p ↦ p.1 + p.2 - 2).sum ≤ algAThreshAux l sr acc ∧
      algAThreshAux l sr acc ≤ acc + (l.map fun p ↦ p.1 + p.2 - 1).sum := by
  induction l generalizing sr acc with
  | nil => simp
  | cons hd tl ih =>
    rcases hd with ⟨s, t⟩; obtain ⟨hs, ht⟩ := hl (s, t) List.mem_cons_self
    have htl : ∀ p ∈ tl, 1 ≤ p.1 ∧ 1 ≤ p.2 := fun p hp ↦ hl p (List.mem_cons_of_mem _ hp)
    simp only [algAThreshAux_cons, List.map_cons, List.sum_cons]
    split_ifs
    · obtain ⟨h1, h2⟩ := ih (decide (t = 1)) (acc + s + t - 1) htl; exact ⟨by omega, by omega⟩
    · obtain ⟨h1, h2⟩ := ih (decide (t = 1)) (acc + s + t - 2) htl; exact ⟨by omega, by omega⟩
    · obtain ⟨h1, h2⟩ := ih (sr && decide (t = 1)) (acc + t) htl; exact ⟨by omega, by omega⟩

private lemma algAThreshAux_lt_upper_of_exists_gt_one (l : List (ℕ × ℕ)) (acc : ℕ)
    (hl : ∀ p ∈ l, 1 ≤ p.1 ∧ 1 ≤ p.2) (hex : ∃ p ∈ l, 1 < p.1) :
    algAThreshAux l false acc < acc + (l.map fun p ↦ p.1 + p.2 - 1).sum := by
  induction l generalizing acc with
  | nil => simp at hex
  | cons hd tl ih =>
    rcases hd with ⟨s, t⟩; obtain ⟨hs, ht⟩ := hl (s, t) List.mem_cons_self
    have htl : ∀ p ∈ tl, 1 ≤ p.1 ∧ 1 ≤ p.2 := fun p hp ↦ hl p (List.mem_cons_of_mem _ hp)
    simp only [algAThreshAux_cons, List.map_cons, List.sum_cons, Bool.false_eq_true, ↓reduceIte,
      Bool.false_and]
    split_ifs with hlt
    · have := (algAThreshAux_bounds tl (decide (t = 1)) (acc + s + t - 2) htl).2; omega
    · obtain ⟨p, hp, hp1⟩ := hex
      have hex_tl : ∃ q ∈ tl, 1 < q.1 :=
        (List.mem_cons.mp hp).elim (fun h ↦ by subst h; exact absurd hp1 hlt) (⟨p, ·, hp1⟩)
      have := ih (acc + t) htl hex_tl; omega

private lemma algAThreshAux_eq_upper_of_all_one (l : List (ℕ × ℕ)) (sr : Bool) (acc : ℕ)
    (hl : ∀ p ∈ l, p.1 = 1 ∧ 1 ≤ p.2) :
    algAThreshAux l sr acc = acc + (l.map fun p ↦ p.1 + p.2 - 1).sum := by
  induction l generalizing sr acc with
  | nil => simp
  | cons hd tl ih =>
    rcases hd with ⟨s, t⟩; obtain ⟨hs, ht⟩ := hl (s, t) List.mem_cons_self
    have htl : ∀ p ∈ tl, p.1 = 1 ∧ 1 ≤ p.2 := fun p hp ↦ hl p (List.mem_cons_of_mem _ hp)
    rw [algAThreshAux_cons, ite_eq_right_iff.mpr (fun h ↦ by omega), ih _ _ htl]
    simp only [List.map_cons, List.sum_cons]; omega

/-- `Thm \ref{y}` (`main.tex:278-284`): if `1 < s i` and `1 < t i` for all `i`, then
`(creationThresholdGraph (blockBinaryString s t)).metricDim = ∑ i, (s i + t i - 2)`. -/
theorem metricDim_creationThresholdGraph_gt_one {k : ℕ} (hk : 1 ≤ k) {s t : Fin k → ℕ}
    (hs : ∀ i, 1 < s i) (ht : ∀ i, 1 < t i) :
    (creationThresholdGraph (blockBinaryString s t)).metricDim = ∑ i : Fin k, (s i + t i - 2) := by
  rw [metricDim_creationThresholdGraph_blockBinaryString hk (fun i ↦ (hs i).le)
      (fun i ↦ (ht i).le), algAThresh_def,
    algAThreshAux_gt_one _ 0 (mem_ofFn_pair fun i ↦ ⟨hs i, ht i⟩)]
  simp [List.map_ofFn, List.sum_ofFn]

/-- `Thm \ref{i}` bounds (`main.tex:286-295`): for all positive block sizes `1 ≤ s i, t i`,
`∑ i, (s i + t i - 2) ≤ β(G) ≤ ∑ i, (s i + t i - 1)`. -/
theorem metricDim_creationThresholdGraph_bounds {k : ℕ} (hk : 1 ≤ k) {s t : Fin k → ℕ}
    (hs : ∀ i, 1 ≤ s i) (ht : ∀ i, 1 ≤ t i) :
    (∑ i : Fin k, (s i + t i - 2)) ≤ (creationThresholdGraph (blockBinaryString s t)).metricDim ∧
      (creationThresholdGraph (blockBinaryString s t)).metricDim ≤
        ∑ i : Fin k, (s i + t i - 1) := by
  rw [metricDim_creationThresholdGraph_blockBinaryString hk hs ht, algAThresh_def]
  simpa [List.map_ofFn, List.sum_ofFn] using algAThreshAux_bounds _ false 0
    (mem_ofFn_pair fun i ↦ ⟨hs i, ht i⟩)

/-- `Thm \ref{i}` lower-bound equality (`main.tex:286-295`): if `1 < s i ∧ 1 < t i` for all `i`,
then `β(G) = ∑ i, (s i + t i - 2)`. -/
theorem metricDim_creationThresholdGraph_eq_lower {k : ℕ} (hk : 1 ≤ k) {s t : Fin k → ℕ}
    (hgt : ∀ i, 1 < s i ∧ 1 < t i) :
    (creationThresholdGraph (blockBinaryString s t)).metricDim = ∑ i : Fin k, (s i + t i - 2) :=
  metricDim_creationThresholdGraph_gt_one hk (fun i ↦ (hgt i).1) (fun i ↦ (hgt i).2)

/-- `Thm \ref{i}` upper-bound characterization (`main.tex:286-295`): under `1 ≤ k` and
`1 ≤ s i, t i`, `β(G) = ∑ i, (s i + t i - 1)` iff `s i = 1` for all `i`. -/
theorem metricDim_creationThresholdGraph_eq_upper_iff {k : ℕ} (hk : 1 ≤ k) {s t : Fin k → ℕ}
    (hs : ∀ i, 1 ≤ s i) (ht : ∀ i, 1 ≤ t i) :
    (creationThresholdGraph (blockBinaryString s t)).metricDim = ∑ i : Fin k, (s i + t i - 1) ↔
      ∀ i, s i = 1 := by
  rw [metricDim_creationThresholdGraph_blockBinaryString hk hs ht, algAThresh_def]
  refine ⟨fun heq i ↦ by_contra fun hne ↦ ?_, fun hs1 ↦ ?_⟩
  · have hlt := algAThreshAux_lt_upper_of_exists_gt_one _ 0 (mem_ofFn_pair fun j ↦ ⟨hs j, ht j⟩)
      ⟨(s i, t i), List.mem_ofFn.mpr ⟨i, rfl⟩, by have := hs i; omega⟩
    simp only [Nat.zero_add, List.map_ofFn, List.sum_ofFn] at hlt
    exact hlt.ne (by simpa using heq)
  · rw [algAThreshAux_eq_upper_of_all_one _ false 0 (mem_ofFn_pair fun i ↦ ⟨hs1 i, ht i⟩)]
    simp [List.map_ofFn, List.sum_ofFn]

/-- Case 1 counterexample to literal `Algorithm-(a)` Step-2 (`main.tex:303`): Step-2 requires
`s₂ > 1` in both disjuncts and omits `s₁ > 1, t₁ = 1, s₂ = 1, t₂ = 1`. On `s = ![2, 1, 2]`,
`t = ![1, 1, 2]`, `G₂` is not a star graph and literal Step-2 gives `4 ≠ 5 = algAThresh s t`. -/
theorem alg_a_step2_typo_counterexample :
    let s : Fin 3 → ℕ := ![2, 1, 2]
    let t : Fin 3 → ℕ := ![1, 1, 2]
    let alpha1 := (creationThresholdGraph (blockBinaryString ![2, 1] ![1, 1])).metricDim
    let literalStep2Cond : Prop :=
      (1 < s 1 ∧ t 1 = 1) ∨ (1 < s 1 ∧ t 0 = 1 ∧ s 0 = 1 ∧ t 1 = 1)
    let literalStep2Val :=
      if 1 < s 2 ∧ 1 ≤ t 2 then
        if (1 < s 1 ∧ t 1 = 1) ∨ (1 < s 1 ∧ t 0 = 1 ∧ s 0 = 1 ∧ t 1 = 1) then
          alpha1 + (s 2 + t 2 - 1)
        else alpha1 + (s 2 + t 2 - 2)
      else alpha1
    ¬ literalStep2Cond ∧
      (¬ ∃ (W : Type) (r : W),
        Nonempty (creationThresholdGraph (blockBinaryString ![2, 1] ![1, 1]) ≃g starGraph r)) ∧
      alpha1 = 2 ∧ literalStep2Val = 4 ∧
      (creationThresholdGraph (blockBinaryString s t)).metricDim = 5 ∧
      algAThresh s t = 5 ∧
      literalStep2Val ≠ (creationThresholdGraph (blockBinaryString s t)).metricDim := by
  intro s t alpha1 literalStep2Cond literalStep2Val
  have h1 : alpha1 = 2 := by
    dsimp only [alpha1]; rw [metricDim_creationThresholdGraph_blockBinaryString (by decide)
      (fun i ↦ by fin_cases i <;> decide) (fun i ↦ by fin_cases i <;> decide), algAThresh_two]
    decide
  have halg : algAThresh s t = 5 := by
    simp only [algAThresh_def, List.ofFn_succ, List.ofFn_zero, algAThreshAux_cons,
      algAThreshAux_nil, s, t, Fin.succ_zero_eq_one, Matrix.cons_val_zero, Matrix.cons_val_one]
    decide
  have h2 : (creationThresholdGraph (blockBinaryString s t)).metricDim = 5 := by
    rw [metricDim_creationThresholdGraph_blockBinaryString (by decide)
      (fun i ↦ by fin_cases i <;> decide) (fun i ↦ by fin_cases i <;> decide), halg]
  have hnotstar : ¬ ∃ (W : Type) (r : W), Nonempty
      (creationThresholdGraph (blockBinaryString ![2, 1] ![1, 1]) ≃g starGraph r) := by
    rintro ⟨W, r, ⟨e⟩⟩; let G := blockThresholdGraph ![2, 1] ![1, 1]
    let f := (creationThresholdGraphBlockIso ![2, 1] ![1, 1]).symm.trans e
    have f01 := f.map_rel_iff.mpr (show G.Adj (.inl ⟨0, ⟨0, by decide⟩⟩)
      (.inr ⟨0, ⟨0, by decide⟩⟩) by simp [G])
    have f02 := f.map_rel_iff.mpr (show G.Adj (.inl ⟨0, ⟨0, by decide⟩⟩)
      (.inr ⟨1, ⟨0, by decide⟩⟩) by simp [G])
    have f12 := f.map_rel_iff.mpr (show G.Adj (.inr ⟨0, ⟨0, by decide⟩⟩)
      (.inr ⟨1, ⟨0, by decide⟩⟩) by rw [blockThresholdGraph_adj_inr_inr]; simp [Sigma.ext_iff])
    simp only [starGraph_adj] at f01 f02 f12
    rcases f01 with ⟨h01n, h01 | h01⟩ <;> rcases f02 with ⟨h02n, h02 | h02⟩ <;>
      rcases f12 with ⟨h12n, h12 | h12⟩ <;> simp_all only [ne_eq, not_true_eq_false]
  refine ⟨by simp [literalStep2Cond, s], hnotstar, h1, by dsimp [literalStep2Val]; rw [h1]; decide,
    h2, halg, by dsimp [literalStep2Val]; rw [h1, h2]; decide⟩

/-- Case 1 counterexample to literal `Algorithm-(a)` Step-3 (`main.tex:304`): Step-3 prints
`α₂ + (s₃ + t₃ - 1)` instead of `α₂ + (s₄ + t₄ - 1)`. On `s = ![2, 1, 2, 3]`,
`t = ![1, 1, 1, 3]`, literal Step-3 gives `6 ≠ 9 = algAThresh s t`. -/
theorem alg_a_step3_typo_counterexample :
    let s : Fin 4 → ℕ := ![2, 1, 2, 3]
    let t : Fin 4 → ℕ := ![1, 1, 1, 3]
    let alpha2 :=
      (creationThresholdGraph (blockBinaryString ![2, 1, 2] ![1, 1, 1])).metricDim
    let literalStep3Val := alpha2 + (s 2 + t 2 - 1)
    1 < s 3 ∧ 1 ≤ t 3 ∧ 1 < s 2 ∧ t 2 = 1 ∧ alpha2 = 4 ∧ literalStep3Val = 6 ∧
      (creationThresholdGraph (blockBinaryString s t)).metricDim = 9 ∧
      algAThresh s t = 9 ∧
      literalStep3Val ≠ (creationThresholdGraph (blockBinaryString s t)).metricDim := by
  intro s t alpha2 literalStep3Val
  have ha2 : alpha2 = 4 := by
    dsimp only [alpha2]; rw [metricDim_creationThresholdGraph_blockBinaryString (by decide)
      (fun i ↦ by fin_cases i <;> decide) (fun i ↦ by fin_cases i <;> decide)]
    simp only [algAThresh_def, List.ofFn_succ, List.ofFn_zero, algAThreshAux_cons,
      algAThreshAux_nil, Fin.succ_zero_eq_one, Matrix.cons_val_zero, Matrix.cons_val_one]; decide
  have halg : algAThresh s t = 9 := by
    simp only [algAThresh_def, List.ofFn_succ, List.ofFn_zero, algAThreshAux_cons,
      algAThreshAux_nil, s, t, Fin.succ_zero_eq_one, Matrix.cons_val_zero, Matrix.cons_val_one]
    decide
  have hdim : (creationThresholdGraph (blockBinaryString s t)).metricDim = 9 := by
    rw [metricDim_creationThresholdGraph_blockBinaryString (by decide)
      (fun i ↦ by fin_cases i <;> decide) (fun i ↦ by fin_cases i <;> decide), halg]
  exact ⟨by decide, by decide, by decide, by decide, ha2,
    by simp [literalStep3Val, alpha2, ha2, s, t], hdim, halg, by
    simp [literalStep3Val, alpha2, ha2, hdim, s, t]⟩

/-- `Rem@360` (`main.tex:360-363`): for every connected block creation pair `(s, t)`,
`β(H) = β(G)` or `β(H) + 1 = β(G)`. -/
theorem chain_metricDim_eq_threshold_or_sub_one {k : ℕ} (hk : 1 ≤ k) {s t : Fin k → ℕ}
    (hs : ∀ i, 1 ≤ s i) (ht : ∀ i, 1 ≤ t i) :
    (creationChainGraph (blockBinaryString s t)).metricDim =
        (creationThresholdGraph (blockBinaryString s t)).metricDim ∨
      (creationChainGraph (blockBinaryString s t)).metricDim + 1 =
        (creationThresholdGraph (blockBinaryString s t)).metricDim := by
  rw [metricDim_creationChainGraph_blockBinaryString hk hs ht,
    metricDim_creationThresholdGraph_blockBinaryString hk hs ht, betaChain_def]
  have hpos := algAThresh_pos hk hs ht
  cases hasPrefixDiff s t with
  | false => left; simp | true => right; simp only [↓reduceIte]; omega

private lemma betaChain_one_and_two {s₁ t₁ s₂ t₂ : ℕ}
    (hs₁ : 1 ≤ s₁) (ht₁ : 1 ≤ t₁) (hs₂ : 1 ≤ s₂) (ht₂ : 1 ≤ t₂) :
    betaChain ![s₁] ![t₁] = (if 1 < s₁ then s₁ + t₁ - 2 else if t₁ = 1 then 1 else t₁ - 1) ∧
    betaChain ![s₁, s₂] ![t₁, t₂] =
      if 1 < s₁ then
        if 1 < s₂ then s₁ + t₁ - 2 + s₂ + t₂ - (if t₁ = 1 then 1 else 2) else s₁ + t₁ - 2 + t₂
      else if t₁ = 1 then
        if 1 < s₂ then 1 + s₂ + t₂ - 2 else t₂
      else (if 1 < s₂ then t₁ + s₂ + t₂ - 2 else t₁ + t₂) - 1 := by
  rw [betaChain_def, betaChain_def, algAThresh_one, algAThresh_two,
    hasPrefixDiff_one, hasPrefixDiff_two]
  have h1 : ∀ {n : ℕ}, 1 ≤ n → n = 1 ∨ (1 < n ∧ n ≠ 1) := fun h ↦
    (eq_or_lt_of_le h).imp Eq.symm fun h' ↦ ⟨h', Nat.ne_of_gt h'⟩
  rcases h1 hs₁ with rfl | ⟨hs1, hns1⟩ <;> rcases h1 ht₁ with rfl | ⟨ht1, hnt1⟩ <;>
    rcases h1 hs₂ with rfl | ⟨hs2, hns2⟩ <;> rcases h1 ht₂ with rfl | ⟨ht2, hnt2⟩ <;> simp_all

/-- `Lem \ref{b}` clauses `(i)`, `(ii)`, `(iv)` (`main.tex:315-359`): valid for all positive
integer block sizes `1 ≤ s₁, t₁, s₂, t₂`. -/
theorem lem_b_clauses {s₁ t₁ s₂ t₂ : ℕ}
    (hs₁ : 1 ≤ s₁) (ht₁ : 1 ≤ t₁) (hs₂ : 1 ≤ s₂) (ht₂ : 1 ≤ t₂) :
    let alpha' := (creationChainGraph (blockBinaryString ![s₁] ![t₁])).metricDim
    let beta2 := (creationChainGraph (blockBinaryString ![s₁, s₂] ![t₁, t₂])).metricDim
    ((1 < s₂ ∧ 1 < t₂) →
      beta2 = if 1 < s₁ ∧ t₁ = 1 then alpha' + (s₂ + t₂ - 1) else alpha' + (s₂ + t₂ - 2)) ∧
    ((1 < s₂ ∧ t₂ = 1) →
      beta2 = if 1 < s₁ ∧ t₁ = 1 then alpha' + s₂ else alpha' + (s₂ - 1)) ∧
    ((s₂ = 1 ∧ t₂ = 1) →
      beta2 = if s₁ = 1 ∧ t₁ = 1 then 1 else alpha' + 1) := by
  intro alpha' beta2; dsimp only [alpha', beta2]
  rw [metricDim_creationChainGraph_blockBinaryString (by decide) (s := ![s₁]) (t := ![t₁])
      (fun i ↦ by fin_cases i; exact hs₁) (fun i ↦ by fin_cases i; exact ht₁),
    metricDim_creationChainGraph_blockBinaryString (by decide) (s := ![s₁, s₂]) (t := ![t₁, t₂])
      (fun i ↦ by fin_cases i <;> assumption) (fun i ↦ by fin_cases i <;> assumption)]
  obtain ⟨hb1, hb2⟩ := betaChain_one_and_two hs₁ ht₁ hs₂ ht₂; rw [hb1, hb2]
  exact ⟨fun ⟨_, _⟩ ↦ by split_ifs <;> omega, fun ⟨_, _⟩ ↦ by split_ifs <;> omega,
    fun ⟨_, _⟩ ↦ by split_ifs <;> omega⟩

/-- Case 1 counterexample to literal `Lem \ref{b}(iii)` (`main.tex:333-334`): on
`0^1 1^1 0^1 1^2`, `β(H₁) = 1` and `β(H₂) = 2 ≠ 3 = α' + t₂`. -/
theorem lem_b_iii_counterexample :
    let s₁ := 1; let t₁ := 1; let s₂ := 1; let t₂ := 2
    let alpha' := (creationChainGraph (blockBinaryString ![s₁] ![t₁])).metricDim
    let beta2 := (creationChainGraph (blockBinaryString ![s₁, s₂] ![t₁, t₂])).metricDim
    1 ≤ s₁ ∧ 1 ≤ t₁ ∧ s₂ = 1 ∧ 1 < t₂ ∧
      alpha' = 1 ∧ beta2 = 2 ∧ alpha' + t₂ = 3 ∧ beta2 ≠ alpha' + t₂ := by
  intro s₁ t₁ s₂ t₂ alpha' beta2
  have ha' : alpha' = 1 := by
    dsimp only [alpha']; rw [metricDim_creationChainGraph_blockBinaryString (by decide)
      (fun i ↦ by fin_cases i; decide) (fun i ↦ by fin_cases i; decide),
      betaChain_def, algAThresh_one, hasPrefixDiff_one]; decide
  have hb2 : beta2 = 2 := by
    dsimp only [beta2]; rw [metricDim_creationChainGraph_blockBinaryString (by decide)
      (fun i ↦ by fin_cases i <;> decide) (fun i ↦ by fin_cases i <;> decide),
      betaChain_def, algAThresh_two, hasPrefixDiff_two]; decide
  exact ⟨by decide, by decide, rfl, by decide, ha', hb2, by omega, by omega⟩

/-- Sharp repair of `Lem \ref{b}(iii)` (`main.tex:333-334`): for `s₂ = 1, 1 < t₂`,
`β(H₂) = α' + t₂ - 1` when `s₁ = t₁ = 1` and `α' + t₂` otherwise. -/
theorem lem_b_iii_repaired {s₁ t₁ s₂ t₂ : ℕ}
    (hs₁ : 1 ≤ s₁) (ht₁ : 1 ≤ t₁) (hs₂ : s₂ = 1) (ht₂ : 1 < t₂) :
    let alpha' := (creationChainGraph (blockBinaryString ![s₁] ![t₁])).metricDim
    let beta2 := (creationChainGraph (blockBinaryString ![s₁, s₂] ![t₁, t₂])).metricDim
    beta2 = if s₁ = 1 ∧ t₁ = 1 then alpha' + t₂ - 1 else alpha' + t₂ := by
  intro alpha' beta2; dsimp only [alpha', beta2]; subst hs₂
  rw [metricDim_creationChainGraph_blockBinaryString (by decide) (s := ![s₁]) (t := ![t₁])
      (fun i ↦ by fin_cases i; exact hs₁) (fun i ↦ by fin_cases i; exact ht₁),
    metricDim_creationChainGraph_blockBinaryString (by decide) (s := ![s₁, 1]) (t := ![t₁, t₂])
      (fun i ↦ by fin_cases i <;> [exact hs₁; exact le_refl 1])
      (fun i ↦ by fin_cases i <;> [exact ht₁; exact ht₂.le])]
  obtain ⟨hb1, hb2⟩ := betaChain_one_and_two hs₁ ht₁ (le_refl 1) ht₂.le
  rw [hb1, hb2]; split_ifs <;> omega

/-- `Exm@367` part 1 (`main.tex:367-369`): for `0 1^2 0^3 1 0^2 1^2 0^3 1^4 0 1 0^3 1^4`,
`β(G) = 18` and `β(H) = 17`. -/
theorem exm_367_part1 :
    let s : Fin 6 → ℕ := ![1, 3, 2, 3, 1, 3]
    let t : Fin 6 → ℕ := ![2, 1, 2, 4, 1, 4]
    (creationThresholdGraph (blockBinaryString s t)).metricDim = 18 ∧
      (creationChainGraph (blockBinaryString s t)).metricDim = 17 := by
  intro s t
  rw [metricDim_creationThresholdGraph_blockBinaryString (by decide)
      (fun i ↦ by fin_cases i <;> decide) (fun i ↦ by fin_cases i <;> decide),
    metricDim_creationChainGraph_blockBinaryString (by decide)
      (fun i ↦ by fin_cases i <;> decide) (fun i ↦ by fin_cases i <;> decide),
    betaChain_def, algAThresh_def, hasPrefixDiff_def]
  simp only [List.ofFn_succ, List.ofFn_zero, algAThreshAux_cons, algAThreshAux_nil,
    hasPrefixDiffAux_cons, hasPrefixDiffAux_nil, List.isEmpty_cons, Fin.succ_zero_eq_one]; decide

private lemma algAThreshAux_t_one_sr_true (l : List (ℕ × ℕ)) (acc : ℕ)
    (hl : ∀ p ∈ l, 1 ≤ p.1 ∧ p.2 = 1) :
    algAThreshAux l true acc = acc + (l.map Prod.fst).sum := by
  induction l generalizing acc with
  | nil => simp
  | cons hd tl ih =>
    rcases hd with ⟨s, t⟩; obtain ⟨hs, ht⟩ := hl (s, t) List.mem_cons_self
    have htl : ∀ p ∈ tl, 1 ≤ p.1 ∧ p.2 = 1 := fun p hp ↦ hl p (List.mem_cons_of_mem _ hp)
    subst ht; rw [algAThreshAux_cons]; simp only [List.map_cons, List.sum_cons]
    split_ifs <;> simp only [decide_true, Bool.and_self, ih _ htl] <;> omega

/-- `Exm@367` part 2 (`main.tex:367-369`): for `0^{s₁} 1 0^{s₂} 1 ⋯ 0^{s₈} 1` with `2 ≤ s₀` and
`1 ≤ sᵢ`, `β(H) = β(G) = (∑ i, s i) - 1`. -/
theorem exm_367_part2 {s : Fin 8 → ℕ} (hs₀ : 2 ≤ s 0) (hs : ∀ i : Fin 8, 1 ≤ s i) :
    let t : Fin 8 → ℕ := fun _ ↦ 1
    (creationChainGraph (blockBinaryString s t)).metricDim =
        (creationThresholdGraph (blockBinaryString s t)).metricDim ∧
      (creationThresholdGraph (blockBinaryString s t)).metricDim = (∑ i : Fin 8, s i) - 1 := by
  intro t; have ht : ∀ i : Fin 8, 1 ≤ t i := fun _ ↦ le_refl 1
  rw [metricDim_creationChainGraph_blockBinaryString (by decide) hs ht,
    metricDim_creationThresholdGraph_blockBinaryString (by decide) hs ht, betaChain_def]
  have hdiff : hasPrefixDiff s t = false := by
    rw [hasPrefixDiff_def, List.ofFn_succ]; simp [show s 0 ≠ 1 by omega]
  have halg : algAThresh s t = (∑ i : Fin 8, s i) - 1 := by
    rw [algAThresh_def, List.ofFn_succ, algAThreshAux_cons, ite_eq_left_iff.mpr (fun h ↦ by omega)]
    have ht0 : t 0 = 1 := rfl
    simp only [ht0, decide_true, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    rw [algAThreshAux_t_one_sr_true _ _ (mem_ofFn_pair (s := fun i ↦ s i.succ)
        (t := fun i ↦ t i.succ) fun i ↦ ⟨hs i.succ, rfl⟩), List.map_ofFn, List.sum_ofFn]
    simp only [Function.comp_apply]
    have hsum : (∑ i : Fin 8, s i) = s 0 + ∑ i : Fin 7, s i.succ := Fin.sum_univ_succ s
    rw [hsum]; omega
  rw [hdiff, halg]; simp

end MainResults

end Papers.arxiv_2211_12309
