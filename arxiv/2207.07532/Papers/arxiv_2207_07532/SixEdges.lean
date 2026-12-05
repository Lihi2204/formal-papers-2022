module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xinbu Cheng and Zixiang Xu, "Local Rainbow Colorings for Various Graphs", arXiv:2207.07532,
https://arxiv.org/abs/2207.07532 (published in Electron. J. Combin., 2024,
https://doi.org/10.37236/11911). Original paper copyright (c) 2022-2024 the authors, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2207_07532.Defs

import Papers.arxiv_2207_07532.Matchings
import Papers.arxiv_2207_07532.PathsAndStars
import Papers.arxiv_2207_07532.SixEdgesStructural

/-!
# Local Rainbow Colorings for Graphs with at Least Six Edges

This file proves the polynomial lower bound $C(n, C_4) = \Omega(n^{1/3})$ for the 4-cycle and
combines the structural six-edge decomposition with the lower bounds for the six-graph family
$\mathcal{H}_6 = \{C_4,\, P_4,\, I_4,\, S_4,\, P_2 \sqcup P_2,\, P_2 \sqcup K_2 \sqcup K_2\}$
to show that $C(n, H)$ grows polynomially in $n$ for every finite simple graph $H$ with at least
six edges.

## Main declarations

* `Papers.arxiv_2207_07532.isBigO_rpow_localRainbowNumber_cycleGraph_four`:
  $n^{1/3} = O(C(n, C_4))$ as $n \to \infty$.
* `Papers.arxiv_2207_07532.isBigO_rpow_localRainbowNumber_pathGraph_three_sum_top_fin_two`:
  $n^{1/3} = O(C(n, (P_2 \sqcup K_2) \sqcup K_2))$ as $n \to \infty$.
* `Papers.arxiv_2207_07532.exists_pos_isBigO_rpow_localRainbowNumber_of_six_le_card_edgeFinset`:
  for any finite simple graph `H` with `6 ≤ H.edgeFinset.card`, there exists `b > 0` such that
  $n^b = O(C(n, H))$ as $n \to \infty$.
* `Papers.arxiv_2207_07532.exists_pos_isBigO_rpow_localRainbowNumber_of_six_le_ncard_edgeSet`:
  `Set.ncard` formulation assuming only `[Finite W]` and `6 ≤ H.edgeSet.ncard`.
* `Papers.arxiv_2207_07532.card_edgeFinset_cycleGraph_six`,
  `Papers.arxiv_2207_07532.exists_pos_isBigO_rpow_localRainbowNumber_cycleGraph_six`:
  intended-domain sanity checks evaluating `|E(C_6)| = 6` and obtaining a polynomial local rainbow
  lower bound for the 6-cycle $C_6 \notin \mathcal{H}_6$.

## Source correspondence

Formalizes Section 5 (, Proposition ) and Theorem 1.9 of Cheng and Xu, *Local Rainbow Colorings
for Various Graphs*,
`arXiv:2207.07532` (`main.tex`, lines 199–205 and 419–455).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2207_07532

open SimpleGraph

section FourCycle

private lemma not_hasLocalRainbowColoring_cycleGraph_four_of_bound {n k : ℕ}
    (hk : 1 ≤ k) (hkc : (k : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 3)) :
    ¬ HasLocalRainbowColoring (2 * n) (cycleGraph 4) k := by
  classical
  rintro ⟨f, hf⟩
  have h2k_le : 2 * (k : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 3) := by linarith
  have hpow3 : (2 * (k : ℝ)) ^ 3 ≤ ((n : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 :=
    pow_le_pow_left₀ (by positivity) h2k_le 3
  have hrpow3 : ((n : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = (n : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
    norm_num
  have h8k3_real : (8 : ℝ) * (k : ℝ) ^ 3 ≤ (n : ℝ) := by
    rw [hrpow3] at hpow3
    linarith [show (2 * (k : ℝ)) ^ 3 = 8 * (k : ℝ) ^ 3 by ring]
  have h8k3 : 8 * k ^ 3 ≤ n := by exact_mod_cast h8k3_real
  have hk3_ge1 : 1 ≤ k ^ 3 := Nat.pow_pos hk
  have hn_ge2 : 2 ≤ n := by omega
  have h3k3_lt_n : 3 * k ^ 3 < n := by omega
  have hk_le_k3 : k ≤ k ^ 3 := Nat.le_self_pow (by decide) k
  have h3k_le_n : 3 * k ≤ n := by omega
  obtain ⟨A, B, -, hB_card, hdisj, htriples⟩ := lemma_cliques hk h3k_le_n f
  have hB_off_ne : B.offDiag.Nonempty := by
    refine Finset.card_pos.mp ?_
    rw [Finset.offDiag_card, hB_card]
    have hn_sq : n + 1 ≤ n * n := by nlinarith
    omega
  let R : Fin (2 * n) → Fin (2 * n) × Fin (2 * n) → Prop :=
    fun a p ↦ ∃ (h₁ : a ≠ p.1) (h₂ : a ≠ p.2), (f a).get a p.1 h₁ = (f a).get a p.2 h₂
  obtain ⟨⟨b₁, b₂⟩, hb_mem, hA'_ge⟩ :=
    exists_snd_fiber_card_ge_real A B.offDiag R hB_off_ne htriples
  rcases Finset.mem_offDiag.mp hb_mem with ⟨hb₁B, hb₂B, hb₁₂⟩
  let A' : Finset (Fin (2 * n)) := A.filter fun a ↦ R a (b₁, b₂)
  have hn_rpos : (0 : ℝ) < (n : ℝ) := by positivity
  have hk_rpos : (0 : ℝ) < (k : ℝ) := by positivity
  have hBoff_pos : (0 : ℝ) < (B.offDiag.card : ℝ) := by exact_mod_cast hB_off_ne.card_pos
  have hBoff_le : (B.offDiag.card : ℝ) ≤ (n : ℝ) ^ 2 := by
    have hnat : B.offDiag.card ≤ n ^ 2 := by
      rw [Finset.offDiag_card, hB_card, sq]
      exact Nat.sub_le _ _
    exact_mod_cast hnat
  have hA'_bound : (n : ℝ) / (3 * (k : ℝ)) ≤ (A'.card : ℝ) := by
    have hdiv :
        ((n : ℝ) ^ 3 / (3 * (k : ℝ))) / (n : ℝ) ^ 2 ≤
          ((n : ℝ) ^ 3 / (3 * (k : ℝ))) / (B.offDiag.card : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hBoff_pos hBoff_le
    have heq : ((n : ℝ) ^ 3 / (3 * (k : ℝ))) / (n : ℝ) ^ 2 = (n : ℝ) / (3 * (k : ℝ)) := by
      field_simp [hn_rpos.ne', hk_rpos.ne']
    exact heq ▸ hdiv.trans hA'_ge
  have hk2_lt_A' : k ^ 2 < A'.card := by
    have h3k3_real : 3 * (k : ℝ) ^ 3 < (n : ℝ) := by exact_mod_cast h3k3_lt_n
    have hk2_lt : (k : ℝ) ^ 2 < (n : ℝ) / (3 * (k : ℝ)) := by
      rw [lt_div_iff₀ (by positivity)]
      linarith [show (k : ℝ) ^ 2 * (3 * (k : ℝ)) = 3 * (k : ℝ) ^ 3 by ring]
    exact_mod_cast hk2_lt.trans_le hA'_bound
  have ha_ne : ∀ a : {a : Fin (2 * n) // a ∈ A'}, b₁ ≠ a.1 ∧ b₂ ≠ a.1 := by
    intro a
    have haA : a.1 ∈ A := Finset.filter_subset _ A a.2
    exact ⟨fun h ↦ Finset.disjoint_left.mp hdisj haA (h ▸ hb₁B),
      fun h ↦ Finset.disjoint_left.mp hdisj haA (h ▸ hb₂B)⟩
  let g : {a : Fin (2 * n) // a ∈ A'} → Fin k × Fin k :=
    fun a ↦ ((f b₁).get b₁ a.1 (ha_ne a).1, (f b₂).get b₂ a.1 (ha_ne a).2)
  have hcard_lt : Fintype.card (Fin k × Fin k) < Fintype.card {a : Fin (2 * n) // a ∈ A'} := by
    simpa [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, sq] using hk2_lt_A'
  obtain ⟨⟨a₁, ha₁⟩, ⟨a₂, ha₂⟩, ha_sub, hg_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt g hcard_lt
  have ha₁₂ : a₁ ≠ a₂ := fun h ↦ ha_sub (Subtype.ext h)
  have hAB_ne : ∀ {a b : Fin (2 * n)}, a ∈ A → b ∈ B → a ≠ b :=
    fun ha hb h ↦ Finset.disjoint_left.mp hdisj ha (h ▸ hb)
  have ha₁A : a₁ ∈ A := Finset.filter_subset _ A ha₁
  have ha₂A : a₂ ∈ A := Finset.filter_subset _ A ha₂
  let φ : Fin 4 → Fin (2 * n) := ![a₁, b₁, a₂, b₂]
  have hφ_inj : Function.Injective φ := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp only [φ] at hij <;>
      first
      | rfl
      | exact (ha₁₂ hij).elim | exact (ha₁₂ hij.symm).elim
      | exact (hb₁₂ hij).elim | exact (hb₁₂ hij.symm).elim
      | exact (hAB_ne ha₁A hb₁B hij).elim | exact (hAB_ne ha₁A hb₁B hij.symm).elim
      | exact (hAB_ne ha₁A hb₂B hij).elim | exact (hAB_ne ha₁A hb₂B hij.symm).elim
      | exact (hAB_ne ha₂A hb₁B hij).elim | exact (hAB_ne ha₂A hb₁B hij.symm).elim
      | exact (hAB_ne ha₂A hb₂B hij).elim | exact (hAB_ne ha₂A hb₂B hij.symm).elim
  let T : (cycleGraph 4).Copy (⊤ : SimpleGraph (Fin (2 * n))) :=
    ⟨⟨φ, fun hadj ↦ hφ_inj.ne hadj.ne⟩, hφ_inj⟩
  have hg_pair := Prod.mk.inj hg_eq
  obtain ⟨h1a₁, h2a₁, ha₁_eq⟩ := (Finset.mem_filter.mp ha₁).2
  obtain ⟨h1a₂, h2a₂, ha₂_eq⟩ := (Finset.mem_filter.mp ha₂).2
  refine not_isLocalRainbowColoring_of_copy_adj T (fun w ↦ ?_) hf
  fin_cases w
  · refine ⟨0, 1, 0, 3, by decide, by decide, by decide, ?_⟩
    exact ha₁_eq
  · refine ⟨1, 0, 1, 2, by decide, by decide, by decide, ?_⟩
    exact hg_pair.1
  · refine ⟨2, 1, 2, 3, by decide, by decide, by decide, ?_⟩
    exact ha₂_eq
  · refine ⟨3, 0, 3, 2, by decide, by decide, by decide, ?_⟩
    exact hg_pair.2

/-- Lower bound on the local rainbow number of the 4-cycle $C_4$:
$n^{1/3} = O(C(n, C_4))$ as $n \to \infty$. -/
theorem isBigO_rpow_localRainbowNumber_cycleGraph_four :
    (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / 3)) =O[Filter.atTop]
      (fun n : ℕ ↦ (localRainbowNumber n (cycleGraph 4) : ℝ)) :=
  isBigO_rpow_localRainbowNumber_of_scaled (m := 2) (N₀ := 1) (by decide) (by norm_num)
    (by norm_num) fun _ _ _ hk hkc ↦ not_hasLocalRainbowColoring_cycleGraph_four_of_bound hk hkc

/-- Lower bound on the local rainbow number of `(pathGraph 3 ⊕g ⊤) ⊕g ⊤` representing
$P_2 \sqcup K_2 \sqcup K_2$: $n^{1/3} = O(C(n, (P_2 \sqcup K_2) \sqcup K_2))$ as $n \to \infty$. -/
theorem isBigO_rpow_localRainbowNumber_pathGraph_three_sum_top_fin_two :
    (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / 3)) =O[Filter.atTop]
      (fun n : ℕ ↦
        (localRainbowNumber n
          ((pathGraph 3 ⊕g (⊤ : SimpleGraph (Fin 2))) ⊕g
            (⊤ : SimpleGraph (Fin 2))) : ℝ)) :=
  (isBigO_rpow_localRainbowNumber_congr pathGraphThreeSumMatchingGraphTwoIso).mp
    isBigO_rpow_localRainbowNumber_pathGraph_three_sum_matchingGraph_two

end FourCycle

section SixEdges

private lemma exists_pos_isBigO_of_copy {V W : Type*} [Finite V] [Nonempty V] [Finite W]
    {F : SimpleGraph V} {H : SimpleGraph W} (φ : F.Copy H) {α : ℝ} (hα : 0 < α)
    (h : (fun n : ℕ ↦ (n : ℝ) ^ α) =O[Filter.atTop]
      (fun n : ℕ ↦ (localRainbowNumber n F : ℝ))) :
    ∃ b : ℝ, 0 < b ∧
      (fun n : ℕ ↦ (n : ℝ) ^ b) =O[Filter.atTop]
        (fun n : ℕ ↦ (localRainbowNumber n H : ℝ)) := by
  cases nonempty_fintype V
  cases nonempty_fintype W
  exact ⟨α / (Fintype.card W - Fintype.card V + 1 : ℕ), by positivity,
    isBigO_rpow_localRainbowNumber_of_copy φ hα h⟩

/-- Every finite simple graph `H` with at least `6` edges (`6 ≤ H.edgeFinset.card`) has
polynomial local rainbow number: there exists `b > 0` such that $n^b = O(C(n, H))$ as
$n \to \infty$. -/
theorem exists_pos_isBigO_rpow_localRainbowNumber_of_six_le_card_edgeFinset
    {W : Type*} [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (hcard : 6 ≤ H.edgeFinset.card) :
    ∃ b : ℝ, 0 < b ∧
      (fun n : ℕ ↦ (n : ℝ) ^ b) =O[Filter.atTop]
        (fun n : ℕ ↦ (localRainbowNumber n H : ℝ)) := by
  rcases exists_copy_family_six_edges hcard with h | h | h | h | h | h
  · obtain ⟨φ⟩ := h
    exact exists_pos_isBigO_of_copy φ (by positivity)
      isBigO_rpow_localRainbowNumber_cycleGraph_four
  · obtain ⟨φ⟩ := h
    exact exists_pos_isBigO_of_copy φ (by positivity)
      isBigO_rpow_localRainbowNumber_pathGraph_five
  · obtain ⟨φ⟩ := h
    exact exists_pos_isBigO_of_copy φ (by positivity)
      isBigO_rpow_localRainbowNumber_matchingGraph_four
  · obtain ⟨φ⟩ := h
    exact exists_pos_isBigO_of_copy φ (by positivity)
      isBigO_rpow_localRainbowNumber_starGraph_four
  · obtain ⟨φ⟩ := h
    exact exists_pos_isBigO_of_copy φ (by positivity)
      isBigO_rpow_localRainbowNumber_pathGraph_three_sum_self
  · obtain ⟨φ⟩ := h
    exact exists_pos_isBigO_of_copy φ (by positivity)
      isBigO_rpow_localRainbowNumber_pathGraph_three_sum_matchingGraph_two

/-- Every simple graph `H` on a finite vertex type `W` with at least `6` edges
(`6 ≤ H.edgeSet.ncard`) has polynomial local rainbow number: there exists `b > 0` such that
$n^b = O(C(n, H))$ as $n \to \infty$. -/
theorem exists_pos_isBigO_rpow_localRainbowNumber_of_six_le_ncard_edgeSet
    {W : Type*} [Finite W] {H : SimpleGraph W}
    (hcard : 6 ≤ H.edgeSet.ncard) :
    ∃ b : ℝ, 0 < b ∧
      (fun n : ℕ ↦ (n : ℝ) ^ b) =O[Filter.atTop]
        (fun n : ℕ ↦ (localRainbowNumber n H : ℝ)) := by
  cases nonempty_fintype W
  classical
  apply exists_pos_isBigO_rpow_localRainbowNumber_of_six_le_card_edgeFinset
  rwa [← H.coe_edgeFinset, Set.ncard_coe_finset] at hcard

end SixEdges

section SanityChecks

/-- The 6-cycle `cycleGraph 6` has exactly `6` edges. -/
theorem card_edgeFinset_cycleGraph_six : (cycleGraph 6).edgeFinset.card = 6 := by
  have hsum := (cycleGraph 6).sum_degrees_eq_twice_card_edges
  have hdeg : ∀ v : Fin 6, (cycleGraph 6).degree v = 2 :=
    fun v ↦ cycleGraph_degree_three_le (n := 3)
  simp [hdeg] at hsum
  omega

/-- Intended-domain non-vacuity check: the 6-cycle $C_6$ (a connected $2$-regular graph with
$6$ edges not belonging to $\mathcal{H}_6$) admits a polynomial local rainbow lower bound
$n^b = O(C(n, C_6))$ for some $b > 0$. -/
theorem exists_pos_isBigO_rpow_localRainbowNumber_cycleGraph_six :
    ∃ b : ℝ, 0 < b ∧
      (fun n : ℕ ↦ (n : ℝ) ^ b) =O[Filter.atTop]
        (fun n : ℕ ↦ (localRainbowNumber n (cycleGraph 6) : ℝ)) :=
  exists_pos_isBigO_rpow_localRainbowNumber_of_six_le_card_edgeFinset
    card_edgeFinset_cycleGraph_six.ge

end SanityChecks

end Papers.arxiv_2207_07532
