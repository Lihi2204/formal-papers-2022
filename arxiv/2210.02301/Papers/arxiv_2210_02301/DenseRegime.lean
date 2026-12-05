module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Bennett, Ryan Cushman, Andrzej
   Dudek, Elizabeth Sprangel, "A note on non-isomorphic edge-color classes in random graphs",
   arXiv:2210.02301, https://arxiv.org/abs/2210.02301, DOI:
   https://doi.org/10.1007/s00373-024-02861-x. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_02301.BoundedDegreeTrees
public import Papers.arxiv_2210_02301.Defs
public import Papers.arxiv_2210_02301.GreedyEmbedBounds
public import Papers.arxiv_2210_02301.GreedyEmbedProb
public import Papers.arxiv_2210_02301.GreedyEmbedProcess
public import Papers.arxiv_2210_02301.UpperBound

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Topology.Order.Basic
import TauCeti.Combinatorics.SimpleGraph.Measurable
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Dense and Not-Too-Sparse Regime (`GREEDY_EMBED` Analysis and Main Bounds)

This module formalizes the dense and not-too-sparse regime of `arXiv:2210.02301`:

- **Proposition 2.2** (`tendsto_greedyEmbed_prop_two_two`, with corollaries
  `tendsto_greedyEmbed_found_edges_prop1` and `tendsto_greedyEmbed_revealed_degree_prop2`):
  for `ε = 1 / 10000`, `C = 100000`, `C * log n / n ≤ p n`, `N n = ⌊ε * n ^ 2⌋₊` steps of
  `GREEDY_EMBED` on `G(n, p n)` with `t n = ⌊3 * log_2 n⌋₊` and any family of at least `n ^ 2`
  prefix-connected trees of maximum degree at most `3`:
  (i) asymptotically almost surely `(1 - δ) * ε * n ^ 2 * p n ≤ found.edgeSet.ncard ≤
  (1 + δ) * ε * n ^ 2 * p n` for every `δ > 0`, and
  (ii) asymptotically almost surely `cfg.failed = false` and every vertex `v` has
  `cfg.revealed.degree v ≤ 1000 * ε * n`.
- **Theorem 1.1** (`exists_const_dense_regime_bounds`): there exists an absolute constant `C > 0`
  such that whenever `C * log n / n ≤ p n ≤ 1 / log n` eventually, there exist constants `c, K > 0`
  with `c * (p n * n ^ 2 / log n) ≤ maxNonIsoColors G ≤ K * (p n * n ^ 2 * log (log n) / log n)`
  asymptotically almost surely under `SimpleGraph.binomialRandom (Fin n) (p n)`.

## Source correspondence

- `main.tex` (`arXiv:2210.02301`), Section 1 (lines 269–274) and
  Section 2.2 (lines 403–461): `tendsto_greedyEmbed_prop_two_two`,
  `tendsto_greedyEmbed_found_edges_prop1`, `tendsto_greedyEmbed_revealed_degree_prop2`,
  `exists_const_dense_regime_bounds`.

## Formalization Notes

None.

All proofs use standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2210_02301

open SimpleGraph MeasureTheory ProbabilityTheory Filter Topology

attribute [local instance 10] Classical.propDecidable

/-! ### 1. Deterministic Persistence of Non-Failure and Tree-Packing Lower Bound -/

section DeterministicConsequences

/-- If `goodStep L` holds throughout all `k ≤ N` prefix states of `GREEDY_EMBED` and
`1 + 2 * L + t < n`, then the algorithm never sets `failed := true` at any prefix step `k ≤ N`. -/
theorem greedyEmbedRunPrefix_failed_false_of_forall_goodStep {n t M N L : ℕ}
    (G : SimpleGraph (Fin n)) (T : Fin M → SimpleGraph (Fin t))
    (parent : Fin M → Fin (t - 1) → Fin t) (roots : Fin (N + 1) → Fin n)
    (perms : Fin N → Equiv.Perm (Fin n)) (ht : 2 ≤ t)
    (hparent : ∀ m : Fin M, ∀ c : Fin (t - 1), (parent m c).val ≤ c.val)
    (hadj : ∀ m : Fin M, ∀ i j : Fin t, i.val < j.val →
      ((T m).Adj i j ↔ ∃ _ : 0 < j.val, i = parent m ⟨j.val - 1, by omega⟩))
    (hcap : 1 + 2 * L + t < n)
    (hgood : ∀ k ≤ N, goodStep L (greedyEmbedRunPrefix G parent roots perms k)) :
    ∀ k ≤ N, (greedyEmbedRunPrefix G parent roots perms k).failed = false
  | 0, _ => by rw [greedyEmbedRunPrefix_zero, greedyEmbedInit_def]
  | k + 1, hk => by
    have hk_lt : k < N := hk
    have ih := greedyEmbedRunPrefix_failed_false_of_forall_goodStep G T parent roots perms ht
      hparent hadj hcap hgood k (Nat.le_of_succ_le hk)
    rw [greedyEmbedRunPrefix_succ G parent roots perms hk_lt]
    set cfg := greedyEmbedRunPrefix G parent roots perms k
    by_cases hrun : cfg.failed = false ∧ cfg.treeIdx < M ∧ 1 ≤ cfg.curFilled ∧ cfg.curFilled < t
    · set w := cfg.curMap (parent ⟨cfg.treeIdx, hrun.2.1⟩ ⟨cfg.curFilled - 1, by omega⟩)
      set avail := availCandidates w cfg.revealed cfg.curFilled cfg.curMap
      have hinv := greedyEmbedRunPrefix_curFilled_and_found G T parent roots perms ht hparent hadj
        (Nat.le_of_succ_le hk)
      have hgk := (goodStep_def L cfg).mp (hgood k (Nat.le_of_succ_le hk)) w
      have hdeg : cfg.revealed.degree w ≤ 2 * L := by
        have hd : cfg.revealed.degree w = cfg.revPlus w + cfg.revMinus w := hinv.2.1 w
        omega
      have hcard_ge := availCandidates_card_ge w cfg.revealed cfg.curFilled cfg.curMap
      have hpos : 0 < avail.card := by dsimp only [avail]; omega
      cases hpick : firstInPerm (perms ⟨k, hk_lt⟩) avail with
      | none =>
        have hempty := (firstInPerm_eq_none_iff (perms ⟨k, hk_lt⟩) avail).mp hpick
        rw [hempty, Finset.card_empty] at hpos; exact (Nat.lt_irrefl 0 hpos).elim
      | some v =>
        by_cases hG : G.Adj w v
        · rw [greedyEmbedStep_of_adj G parent roots (perms ⟨k, hk_lt⟩) hrun hpick hG]
          exact greedyEmbedOnFound_failed M roots cfg hrun.2.2.2 w v ih
        · rw [greedyEmbedStep_of_not_adj G parent roots (perms ⟨k, hk_lt⟩) hrun hpick hG]
          exact ih
    · rw [greedyEmbedStep_of_not_run G parent roots (perms ⟨k, hk_lt⟩) hrun]
      exact ih

/-- If `goodStep L` holds for all `k ≤ N` and `1 + 2 * L + t < n`, then the terminal configuration
of `GREEDY_EMBED` satisfies `failed = false`. -/
theorem greedyEmbedRun_failed_false_of_forall_goodStep {n t M N L : ℕ}
    (G : SimpleGraph (Fin n)) (T : Fin M → SimpleGraph (Fin t))
    (parent : Fin M → Fin (t - 1) → Fin t) (roots : Fin (N + 1) → Fin n)
    (perms : Fin N → Equiv.Perm (Fin n)) (ht : 2 ≤ t)
    (hparent : ∀ m : Fin M, ∀ c : Fin (t - 1), (parent m c).val ≤ c.val)
    (hadj : ∀ m : Fin M, ∀ i j : Fin t, i.val < j.val →
      ((T m).Adj i j ↔ ∃ _ : 0 < j.val, i = parent m ⟨j.val - 1, by omega⟩))
    (hcap : 1 + 2 * L + t < n)
    (hgood : ∀ k ≤ N, goodStep L (greedyEmbedRunPrefix G parent roots perms k)) :
    (greedyEmbedRun G parent roots perms).failed = false := by
  rw [greedyEmbedRun_def]
  exact greedyEmbedRunPrefix_failed_false_of_forall_goodStep G T parent roots perms ht hparent
    hadj hcap hgood N le_rfl

private lemma map_tree_ncard_edgeSet {n t : ℕ} (ht : 2 ≤ t) {T : SimpleGraph (Fin t)}
    (hT : T.IsTree) (emb : Fin t ↪ Fin n) :
    (T.map emb).edgeSet.ncard = t - 1 := by
  have hedge : (T.map emb).edgeSet = Sym2.map emb '' T.edgeSet := by
    ext e
    induction e using Sym2.inductionOn with
    | _ x y =>
      simp only [mem_edgeSet, map_adj, Set.mem_image, Sym2.exists]
      constructor
      · rintro ⟨a, b, hab, rfl, rfl⟩
        exact ⟨a, b, hab, rfl⟩
      · rintro ⟨a, b, hab, hEq⟩
        rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨a, b, hab, rfl, rfl⟩
        · exact ⟨b, a, hab.symm, rfl, rfl⟩
  rw [hedge, Set.ncard_image_of_injective _ (Sym2.map.injective emb.injective)]
  have hcard := (isTree_iff_connected_and_card.mp hT).2
  rw [← coe_edgeFinset, Set.ncard_coe_finset]
  have h1 : Nat.card T.edgeSet = T.edgeFinset.card := by
    rw [Nat.card_coe_set_eq, ← coe_edgeFinset, Set.ncard_coe_finset]
  rw [h1, Nat.card_eq_fintype_card, Fintype.card_fin] at hcard
  omega

private lemma map_tree_support_eq_range {n t : ℕ} (ht : 2 ≤ t) {T : SimpleGraph (Fin t)}
    (hT : T.IsTree) (emb : Fin t ↪ Fin n) :
    (T.map emb).support = Set.range emb := by
  ext v
  simp only [mem_support, map_adj, Set.mem_range]
  constructor
  · rintro ⟨_, a, _, _, rfl, _⟩; exact ⟨a, rfl⟩
  · rintro ⟨a, rfl⟩
    have hnt : Nontrivial (Fin t) := Fin.nontrivial_iff_two_le.mpr ht
    obtain ⟨b, hab⟩ := exists_ne a
    obtain ⟨p⟩ := hT.connected a b
    cases p with
    | nil => exact (hab rfl).elim
    | @cons _ c _ hac _ => exact ⟨emb c, a, c, hac, rfl, rfl⟩

private lemma map_tree_isEmpty_iso {n t : ℕ} (ht : 2 ≤ t) {T₁ T₂ : SimpleGraph (Fin t)}
    (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree) (hni : IsEmpty (T₁ ≃g T₂))
    (emb₁ emb₂ : Fin t ↪ Fin n) :
    IsEmpty ((T₁.map emb₁) ≃g (T₂.map emb₂)) := by
  refine ⟨fun φ ↦ ?_⟩
  have hsupp := (nonempty_iso_iff_nonempty_induce_support_iso (T₁.map emb₁) (T₂.map emb₂)).mp ⟨φ⟩
  obtain ⟨ψ⟩ := hsupp
  have hiso_of : ∀ (T : SimpleGraph (Fin t)) (hT : T.IsTree) (emb : Fin t ↪ Fin n),
      T ≃g (T.map emb).induce (T.map emb).support := fun T hT emb ↦
    let hsupp_eq := map_tree_support_eq_range ht hT emb
    let hmem : ∀ v : (T.map emb).support, v.1 ∈ Set.range emb := fun v ↦ hsupp_eq ▸ v.2
    { toEquiv :=
        { toFun := fun a ↦ ⟨emb a, hsupp_eq.symm ▸ Set.mem_range_self a⟩
          invFun := fun v ↦ (Set.mem_range.mp (hmem v)).choose
          left_inv := fun a ↦ emb.injective
            (Set.mem_range.mp (hmem ⟨emb a, hsupp_eq.symm ▸ Set.mem_range_self a⟩)).choose_spec
          right_inv := fun v ↦ Subtype.ext (Set.mem_range.mp (hmem v)).choose_spec }
      map_rel_iff' := fun {a b} ↦ by
        simp only [Equiv.coe_fn_mk, induce_adj, map_adj]
        constructor
        · rintro ⟨x, y, hxy, hx, hy⟩
          have hx' : x = a := emb.injective hx
          have hy' : y = b := emb.injective hy
          rwa [← hx', ← hy']
        · intro hab; exact ⟨a, b, hab, rfl, rfl⟩ }
  exact hni.false (((hiso_of T₁ hT₁ emb₁).trans ψ).trans (hiso_of T₂ hT₂ emb₂).symm)

/-- Greedy tree-packing lower bound on `maxNonIsoColors`: if `T : Fin M → SimpleGraph (Fin t)`
is a family of pairwise non-isomorphic prefix-connected trees on `t ≥ 2` vertices and the
`GREEDY_EMBED` run completes `cfg.treeIdx ≤ M` trees, then `cfg.treeIdx ≤ maxNonIsoColors G`. -/
theorem treeIdx_le_maxNonIsoColors_of_greedyEmbedRun {n t M N : ℕ} (G : SimpleGraph (Fin n))
    (T : Fin M → SimpleGraph (Fin t)) (parent : Fin M → Fin (t - 1) → Fin t)
    (roots : Fin (N + 1) → Fin n) (perms : Fin N → Equiv.Perm (Fin n)) (ht : 2 ≤ t)
    (hT : ∀ m : Fin M, (T m).IsTree)
    (hni : Pairwise fun m₁ m₂ : Fin M ↦ IsEmpty (T m₁ ≃g T m₂))
    (hparent : ∀ m : Fin M, ∀ c : Fin (t - 1), (parent m c).val ≤ c.val)
    (hadj : ∀ m : Fin M, ∀ i j : Fin t, i.val < j.val →
      ((T m).Adj i j ↔ ∃ _ : 0 < j.val, i = parent m ⟨j.val - 1, by omega⟩))
    (hleM : (greedyEmbedRun G parent roots perms).treeIdx ≤ M) :
    (greedyEmbedRun G parent roots perms).treeIdx ≤ maxNonIsoColors G := by
  set cfg := greedyEmbedRun G parent roots perms
  have hrf := greedyEmbedRun_revealed_and_found G T parent roots perms ht hparent hadj
  have hpack := greedyEmbedRun_embeddings_pack G T parent roots perms ht hparent hadj
  have hex : ∀ i : Fin cfg.treeIdx,
      ∃ emb : Fin t ↪ Fin n,
        cfg.embeddings i.val = some emb ∧ (T ⟨i.val, by omega⟩).map emb ≤ cfg.found :=
    fun i ↦ hpack.1 ⟨i.val, by omega⟩ i.isLt
  choose emb hemb_eq hemb_le using hex
  let H : Fin cfg.treeIdx → SimpleGraph (Fin n) := fun i ↦ (T ⟨i.val, by omega⟩).map (emb i)
  refine le_maxNonIsoColors_of_packing_eq_ncard_edgeSet (m := t - 1) (by omega) H
    (fun i ↦ (hemb_le i).trans (hrf.2.1.trans inf_le_left))
    (fun i ↦ map_tree_ncard_edgeSet ht (hT _) (emb i)) ?_ ?_
  · intro i j hij
    have hne : (⟨i.val, by omega⟩ : Fin M) ≠ ⟨j.val, by omega⟩ := fun hEq ↦
      hij (Fin.ext (by simpa using congrArg Fin.val hEq))
    exact hpack.2 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ hne i.isLt j.isLt (emb i) (emb j)
      (hemb_eq i) (hemb_eq j)
  · intro i j hij
    have hne : (⟨i.val, by omega⟩ : Fin M) ≠ ⟨j.val, by omega⟩ := fun hEq ↦
      hij (Fin.ext (by simpa using congrArg Fin.val hEq))
    exact map_tree_isEmpty_iso ht (hT _) (hT _) (hni hne) (emb i) (emb j)

end DeterministicConsequences

/-! ### 2. Canonical Dense-Regime Parameters and Asymptotic Estimates -/

section ParametersAndAsymptotics

/-- Step-fraction parameter `ε = 1 / 10000` for `GREEDY_EMBED` in the dense regime. -/
noncomputable def denseEps : ℝ := 1 / 10000

/-- Definitional unfolding of `denseEps`. -/
theorem denseEps_def : denseEps = 1 / 10000 := by rw [denseEps]

/-- Constant `C = 100000` in the lower density threshold `p ≥ C * log n / n`. -/
noncomputable def denseC : ℝ := 100000

/-- Definitional unfolding of `denseC`. -/
theorem denseC_def : denseC = 100000 := by rw [denseC]

/-- Tree order `t(n) = ⌊3 * log_2 n⌋₊`. -/
noncomputable def denseT (n : ℕ) : ℕ := ⌊3 * Real.logb 2 (n : ℝ)⌋₊

/-- Definitional unfolding of `denseT`. -/
theorem denseT_def (n : ℕ) : denseT n = ⌊3 * Real.logb 2 (n : ℝ)⌋₊ := by rw [denseT]

/-- Number of `GREEDY_EMBED` steps `N(n) = ⌊ε * n ^ 2⌋₊`. -/
noncomputable def denseN (n : ℕ) : ℕ := ⌊denseEps * (n : ℝ) ^ 2⌋₊

/-- Definitional unfolding of `denseN`. -/
theorem denseN_def (n : ℕ) : denseN n = ⌊denseEps * (n : ℝ) ^ 2⌋₊ := by rw [denseN]

/-- Per-vertex active/inactive reveal cap `L(n) = ⌊500 * ε * n⌋₊`. -/
noncomputable def denseL (n : ℕ) : ℕ := ⌊500 * denseEps * (n : ℝ)⌋₊

/-- Definitional unfolding of `denseL`. -/
theorem denseL_def (n : ℕ) : denseL n = ⌊500 * denseEps * (n : ℝ)⌋₊ := by rw [denseL]

/-- Root-truncation tree count `b(n, p) = ⌊2 * ε * n ^ 2 * p / (t(n) - 1)⌋₊ + 2`. -/
noncomputable def denseB (n : ℕ) (p : unitInterval) : ℕ :=
  ⌊2 * denseEps * (n : ℝ) ^ 2 * (p : ℝ) / ((denseT n - 1 : ℕ) : ℝ)⌋₊ + 2

/-- Definitional unfolding of `denseB`. -/
theorem denseB_def (n : ℕ) (p : unitInterval) :
    denseB n p = ⌊2 * denseEps * (n : ℝ) ^ 2 * (p : ℝ) / ((denseT n - 1 : ℕ) : ℝ)⌋₊ + 2 := by
  rw [denseB]

private lemma log_le_div_hundred {n : ℕ} (hn : 100 ≤ n) :
    Real.log (n : ℝ) ≤ (9 / 100 : ℝ) * (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h1 : Real.log ((n : ℝ) / 100) ≤ (n : ℝ) / 100 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div hn_pos.ne' (by norm_num)] at h1
  have hexp5 : (100 : ℝ) ≤ Real.exp 5 := by
    have he2 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hpow : (2.7 : ℝ) ^ (5 : ℕ) ≤ (Real.exp 1) ^ (5 : ℕ) :=
      pow_le_pow_left₀ (by norm_num) he2 5
    rw [← Real.exp_nat_mul] at hpow
    norm_num at hpow
    linarith
  have hlog100 : Real.log 100 ≤ 5 := by
    simpa [Real.log_exp] using Real.log_le_log (by norm_num) hexp5
  have hn100 : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith

private lemma log_le_div_thousand_eventually :
    ∀ᶠ n : ℕ in Filter.atTop, 1000 * Real.log (n : ℝ) ≤ (n : ℝ) := by
  have hlim : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (nhds 0) := by
    have h1 := Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) 0 1 one_ne_zero
    have h2 : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (nhds 0) := by
      simpa only [pow_one, one_mul, add_zero] using h1
    exact h2.comp tendsto_natCast_atTop_atTop
  have hev := (hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 1000))).and
    (eventually_atTop.mpr ⟨1, fun _ h ↦ h⟩)
  filter_upwards [hev] with n ⟨hlt, hn1⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hle : Real.log (n : ℝ) / (n : ℝ) ≤ 1 / 1000 := hlt.le
  have := (div_le_iff₀ hn_pos).mp hle
  linarith

private lemma eventually_dense_param_bounds :
    ∀ᶠ n : ℕ in Filter.atTop,
      100000 ≤ n ∧ (10 : ℝ) ≤ Real.log (n : ℝ) ∧ 1000 * Real.log (n : ℝ) ≤ (n : ℝ) ∧
      (5 / 2 : ℝ) * Real.log (n : ℝ) ≤ ((denseT n - 1 : ℕ) : ℝ) ∧
      (denseT n : ℝ) ≤ 5 * Real.log (n : ℝ) ∧ 2 ≤ denseT n ∧
      (denseN n : ℝ) ≤ denseEps * (n : ℝ) ^ 2 ∧
      denseEps * (n : ℝ) ^ 2 - 1 < (denseN n : ℝ) ∧
      (1 / 2 : ℝ) * denseEps * (n : ℝ) ^ 2 ≤ (denseN n : ℝ) ∧
      denseN n ≤ n.choose 2 ∧ denseN n < n ^ 2 ∧
      (denseL n : ℝ) ≤ 500 * denseEps * (n : ℝ) ∧
      500 * denseEps * (n : ℝ) - 1 < (denseL n : ℝ) ∧
      400 * denseEps * (n : ℝ) ≤ (denseL n : ℝ) ∧
      ((1 + 2 * denseL n + denseT n : ℕ) : ℝ) ≤ (1 / 9 : ℝ) * (n : ℝ) ∧
      1 + 2 * denseL n + denseT n < n := by
  have hn_big : ∀ᶠ n : ℕ in Filter.atTop, max (Nat.ceil (Real.exp 10)) 100000 ≤ n :=
    eventually_atTop.mpr ⟨_, fun _ h ↦ h⟩
  filter_upwards [eventually_floor_three_logb_two_bounds, log_le_div_thousand_eventually,
    hn_big] with n ht_bds hlog1000 hnb
  have hn_ge : 100000 ≤ n := le_trans (le_max_right _ _) hnb
  have hn_r : (100000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge
  have hn_exp : Real.exp 10 ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_left _ _) hnb)
  have hlog_ge10 : (10 : ℝ) ≤ Real.log (n : ℝ) := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 10) hn_exp
  have ht_lo : (5 / 2 : ℝ) * Real.log (n : ℝ) ≤ ((denseT n - 1 : ℕ) : ℝ) := ht_bds.1
  have ht_hi : (denseT n : ℝ) ≤ 5 * Real.log (n : ℝ) := ht_bds.2
  have ht2 : 2 ≤ denseT n := by
    have h1 : (2 : ℝ) ≤ ((denseT n - 1 : ℕ) : ℝ) := by linarith
    have h2 : 2 ≤ denseT n - 1 := by exact_mod_cast h1
    omega
  have hN_le : (denseN n : ℝ) ≤ denseEps * (n : ℝ) ^ 2 :=
    Nat.floor_le (by dsimp [denseEps]; positivity)
  have hN_gt : denseEps * (n : ℝ) ^ 2 - 1 < (denseN n : ℝ) := by
    dsimp only [denseN]; linarith [Nat.lt_floor_add_one (denseEps * (n : ℝ) ^ 2)]
  have hN_half : (1 / 2 : ℝ) * denseEps * (n : ℝ) ^ 2 ≤ (denseN n : ℝ) := by
    dsimp only [denseEps] at hN_gt ⊢; nlinarith
  have hN_choose : denseN n ≤ n.choose 2 := by
    have h1 : ((n.choose 2 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
      rw [Nat.choose_two_right, Nat.cast_div (Nat.even_mul_pred_self n).two_dvd (by norm_num),
        Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]; norm_num
    have h2 : (denseN n : ℝ) ≤ ((n.choose 2 : ℕ) : ℝ) := by
      rw [h1]; dsimp only [denseEps] at hN_le; nlinarith
    exact_mod_cast h2
  have hN_lt_sq : denseN n < n ^ 2 := by
    have h1 : (denseN n : ℝ) < ((n ^ 2 : ℕ) : ℝ) := by
      rw [Nat.cast_pow]; dsimp only [denseEps] at hN_le; nlinarith
    exact_mod_cast h1
  have hL_le : (denseL n : ℝ) ≤ 500 * denseEps * (n : ℝ) :=
    Nat.floor_le (by dsimp [denseEps]; positivity)
  have hL_gt : 500 * denseEps * (n : ℝ) - 1 < (denseL n : ℝ) := by
    dsimp only [denseL]; linarith [Nat.lt_floor_add_one (500 * denseEps * (n : ℝ))]
  have hL_400 : 400 * denseEps * (n : ℝ) ≤ (denseL n : ℝ) := by
    dsimp only [denseEps] at hL_gt ⊢; nlinarith
  have hcap_r : ((1 + 2 * denseL n + denseT n : ℕ) : ℝ) ≤ (1 / 9 : ℝ) * (n : ℝ) := by
    push_cast; dsimp only [denseEps] at hL_le; linarith
  have hcap : 1 + 2 * denseL n + denseT n < n := by
    have : ((1 + 2 * denseL n + denseT n : ℕ) : ℝ) < (n : ℝ) := by linarith
    exact_mod_cast this
  exact ⟨hn_ge, hlog_ge10, hlog1000, ht_lo, ht_hi, ht2, hN_le, hN_gt, hN_half, hN_choose,
    hN_lt_sq, hL_le, hL_gt, hL_400, hcap_r, hcap⟩

private lemma dense_goodStep_fail_tendsto_zero {p : ℕ → unitInterval}
    (hp : ∀ᶠ n : ℕ in Filter.atTop, denseC * Real.log (n : ℝ) / (n : ℝ) ≤ (p n : ℝ))
    (M : ℕ → ℕ) (T : ∀ n, Fin (M n) → SimpleGraph (Fin (denseT n)))
    (parent : ∀ n, Fin (M n) → Fin (denseT n - 1) → Fin (denseT n))
    (hparent : ∀ᶠ n : ℕ in Filter.atTop,
      ∀ m : Fin (M n), ∀ c : Fin (denseT n - 1), (parent n m c).val ≤ c.val)
    (hadj : ∀ᶠ n : ℕ in Filter.atTop,
      ∀ m : Fin (M n), ∀ i j : Fin (denseT n), i.val < j.val →
        ((T n m).Adj i j ↔ ∃ _ : 0 < j.val, i = parent n m ⟨j.val - 1, by omega⟩))
    (hdeg : ∀ᶠ n : ℕ in Filter.atTop,
      ∀ m : Fin (M n), ∀ u : Fin (denseT n), (T n m).degree u ≤ 3) :
    Tendsto
      (fun n : ℕ ↦
        (greedyEmbedMeasure n (denseN n) (p n)).real
          {ω | ¬ ∀ k ≤ denseN n,
            goodStep (denseL n) (greedyEmbedRunPrefix ω.1 (parent n) ω.2.1 ω.2.2 k)})
      atTop (nhds 0) := by
  have hub : ∀ᶠ n : ℕ in Filter.atTop,
      (greedyEmbedMeasure n (denseN n) (p n)).real
        {ω | ¬ ∀ k ≤ denseN n,
          goodStep (denseL n) (greedyEmbedRunPrefix ω.1 (parent n) ω.2.1 ω.2.2 k)} ≤
        Real.exp (-((n : ℝ))) + Real.exp (-(3 / 2 : ℝ) * Real.log (n : ℝ)) +
          Real.exp (2 - (9 / 1000 : ℝ) * (n : ℝ)) +
          Real.exp (-1900 * Real.log (n : ℝ)) +
          Real.exp (-4 * Real.log (n : ℝ)) := by
    filter_upwards [hp, eventually_dense_param_bounds, hparent, hadj, hdeg] with n hpn
      ⟨hn_ge, hlog_ge10, _, ht_lo, _, ht2, hN_le, hN_gt, hN_half, hN_choose, _, _, hL_gt,
        hL_400, hcap_r, hcap⟩ hpar had hd
    have : NeZero n := ⟨by omega⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hp0 : 0 ≤ (p n : ℝ) := unitInterval.nonneg _
    have hnp_ge : denseC * Real.log (n : ℝ) ≤ (n : ℝ) * (p n : ℝ) := by
      have := (div_le_iff₀ hn_pos).mp hpn; linarith
    have henp_ge : 10 * Real.log (n : ℝ) ≤ denseEps * (n : ℝ) * (p n : ℝ) := by
      dsimp only [denseEps, denseC] at hnp_ge ⊢; linarith
    have hmMin_ge : (8 / 9 : ℝ) * (n : ℝ) ≤ ((n - (1 + 2 * denseL n + denseT n) : ℕ) : ℝ) := by
      rw [Nat.cast_sub hcap.le]; linarith
    have hmMin_pos : (0 : ℝ) < ((n - (1 + 2 * denseL n + denseT n) : ℕ) : ℝ) := by linarith
    have ht1_pos : (0 : ℝ) < ((denseT n - 1 : ℕ) : ℝ) := by linarith
    have hq_nonneg :
        0 ≤ 2 * denseEps * (n : ℝ) ^ 2 * (p n : ℝ) / ((denseT n - 1 : ℕ) : ℝ) := by
      dsimp only [denseEps]; positivity
    have hb_le : (denseB n (p n) : ℝ) ≤
        2 * denseEps * (n : ℝ) ^ 2 * (p n : ℝ) / ((denseT n - 1 : ℕ) : ℝ) + 2 := by
      dsimp only [denseB]; rw [Nat.cast_add, Nat.cast_ofNat]; linarith [Nat.floor_le hq_nonneg]
    have hb_gt : 2 * denseEps * (n : ℝ) ^ 2 * (p n : ℝ) / ((denseT n - 1 : ℕ) : ℝ) <
        (denseB n (p n) : ℝ) := by
      dsimp only [denseB]; rw [Nat.cast_add, Nat.cast_ofNat]
      linarith [Nat.lt_floor_add_one
        (2 * denseEps * (n : ℝ) ^ 2 * (p n : ℝ) / ((denseT n - 1 : ℕ) : ℝ))]
    have hb_le_N : denseB n (p n) ≤ denseN n + 1 := by
      have hp1 : (p n : ℝ) ≤ 1 := unitInterval.le_one (p n)
      have hdiv_le : 2 * denseEps * (n : ℝ) ^ 2 * (p n : ℝ) / ((denseT n - 1 : ℕ) : ℝ) ≤
          2 * denseEps * (n : ℝ) ^ 2 / 25 := by
        calc
          2 * denseEps * (n : ℝ) ^ 2 * (p n : ℝ) / ((denseT n - 1 : ℕ) : ℝ)
              ≤ 2 * denseEps * (n : ℝ) ^ 2 * 1 / 25 :=
                div_le_div₀ (by dsimp [denseEps]; positivity)
                  (mul_le_mul_of_nonneg_left hp1 (by dsimp [denseEps]; positivity))
                  (by norm_num) (by linarith)
          _ = 2 * denseEps * (n : ℝ) ^ 2 / 25 := by ring
      have : (100000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge
      have hcast : (denseB n (p n) : ℝ) ≤ ((denseN n + 1 : ℕ) : ℝ) := by
        rw [Nat.cast_add, Nat.cast_one]
        dsimp only [denseEps] at hdiv_le hN_gt hb_le; nlinarith
      exact_mod_cast hcast
    have hb_mul : (3 / 2 : ℝ) * ((denseN n : ℝ) * (p n : ℝ)) <
        (denseB n (p n) : ℝ) * ((denseT n - 1 : ℕ) : ℝ) := by
      have h1 : 2 * denseEps * (n : ℝ) ^ 2 * (p n : ℝ) <
          (denseB n (p n) : ℝ) * ((denseT n - 1 : ℕ) : ℝ) := (div_lt_iff₀ ht1_pos).mp hb_gt
      have h2 : (denseN n : ℝ) * (p n : ℝ) ≤ denseEps * (n : ℝ) ^ 2 * (p n : ℝ) :=
        mul_le_mul_of_nonneg_right hN_le hp0
      have h3 : 0 ≤ denseEps * (n : ℝ) ^ 2 * (p n : ℝ) := by dsimp [denseEps]; positivity
      linarith
    set R_hit : ℝ := 2 * denseEps * (n : ℝ) * (p n : ℝ)
    set R_root : ℝ := denseEps * (n : ℝ) * (p n : ℝ)
    have hR0 : 0 ≤ R_root := by dsimp [R_root, denseEps]; positivity
    have hR_root : 2 * Real.exp 1 * ((denseB n (p n) : ℝ) * (n : ℝ)⁻¹) ≤ R_root := by
      have hexp1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have hbn : (denseB n (p n) : ℝ) * (n : ℝ)⁻¹ ≤
          2 * denseEps * (n : ℝ) * (p n : ℝ) / ((denseT n - 1 : ℕ) : ℝ) + 2 * (n : ℝ)⁻¹ := by
        refine (mul_le_mul_of_nonneg_right hb_le (inv_nonneg.mpr hn_pos.le)).trans_eq ?_
        field_simp [hn_pos.ne']
      have hterm1 : 2 * denseEps * (n : ℝ) * (p n : ℝ) / ((denseT n - 1 : ℕ) : ℝ) ≤
          2 * R_root / 25 := by
        have h1 : 2 * denseEps * (n : ℝ) * (p n : ℝ) = 2 * R_root := by dsimp [R_root]; ring
        rw [h1]
        exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
      have hinv1 : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ n))
      have hbn_le : (denseB n (p n) : ℝ) * (n : ℝ)⁻¹ ≤ 2 * R_root / 25 + 2 := by linarith
      have hR100 : 100 ≤ R_root := by dsimp [R_root]; linarith
      nlinarith [mul_le_mul_of_nonneg_right hbn_le (show (0 : ℝ) ≤ 2 * Real.exp 1 by positivity)]
    have hmain := measureReal_not_forall_goodStep_le (L := denseL n) (R_hit := R_hit)
      (R_root := R_root) (p n) (T n) (parent n) ht2 hpar had hd hN_choose hcap hb_le_N hb_mul
      hR_root
    refine hmain.trans ?_
    have hterm_pad : Real.exp (-((denseN n : ℝ) * (p n : ℝ)) / 12) ≤ Real.exp (-(n : ℝ)) := by
      refine Real.exp_le_exp.mpr ?_
      have h1 : 5 * (n : ℝ) * Real.log (n : ℝ) ≤ (denseN n : ℝ) * (p n : ℝ) := by
        calc
          5 * (n : ℝ) * Real.log (n : ℝ)
              = (1 / 2 : ℝ) * (n : ℝ) * (10 * Real.log (n : ℝ)) := by ring
          _ ≤ (1 / 2 : ℝ) * (n : ℝ) * (denseEps * (n : ℝ) * (p n : ℝ)) :=
                mul_le_mul_of_nonneg_left henp_ge (by positivity)
          _ = ((1 / 2 : ℝ) * denseEps * (n : ℝ) ^ 2) * (p n : ℝ) := by ring
          _ ≤ (denseN n : ℝ) * (p n : ℝ) := mul_le_mul_of_nonneg_right hN_half hp0
      have h12 : 12 * (n : ℝ) ≤ 5 * (n : ℝ) * Real.log (n : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hlog_ge10 (show (0 : ℝ) ≤ 5 * (n : ℝ) by positivity)
        linarith only [hmul, hn_pos]
      linarith only [h1, h12]
    have hterm_hit : (n : ℝ) * Real.exp ((denseN n : ℝ) * (p n : ℝ) /
        ((n - (1 + 2 * denseL n + denseT n) : ℕ) : ℝ) - Real.log 2 * R_hit) ≤
        Real.exp (-(3 / 2 : ℝ) * Real.log (n : ℝ)) := by
      conv_lhs => rw [← Real.exp_log hn_pos, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hfrac : (denseN n : ℝ) * (p n : ℝ) / ((n - (1 + 2 * denseL n + denseT n) : ℕ) : ℝ) ≤
          (9 / 8 : ℝ) * R_root := by
        rw [div_le_iff₀ hmMin_pos]
        calc
          (denseN n : ℝ) * (p n : ℝ) ≤ denseEps * (n : ℝ) ^ 2 * (p n : ℝ) :=
            mul_le_mul_of_nonneg_right hN_le hp0
          _ = (9 / 8 : ℝ) * R_root * ((8 / 9 : ℝ) * (n : ℝ)) := by dsimp [R_root]; ring
          _ ≤ (9 / 8 : ℝ) * R_root * ((n - (1 + 2 * denseL n + denseT n) : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left hmMin_ge (by positivity)
      have hlog2 : (11 / 16 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
      have hmul_log2 : (11 / 8 : ℝ) * R_root ≤ Real.log 2 * R_hit := by
        have hRh : R_hit = 2 * R_root := by dsimp [R_hit, R_root]; ring
        rw [hRh]
        have hm := mul_le_mul_of_nonneg_right hlog2 (show (0 : ℝ) ≤ 2 * R_root by positivity)
        linarith only [hm]
      have hRr : 10 * Real.log (n : ℝ) ≤ R_root := henp_ge
      linarith only [hfrac, hmul_log2, hRr]
    have hterm_min : (n : ℝ) * Real.exp ((denseN n : ℝ) * (Real.exp 2 - 1) /
        ((n - (1 + 2 * denseL n + denseT n) : ℕ) : ℝ) - 2 * (denseL n : ℝ)) ≤
        Real.exp (2 - (9 / 1000 : ℝ) * (n : ℝ)) := by
      conv_lhs => rw [← Real.exp_log hn_pos, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hexp2 : Real.exp 2 - 1 ≤ 8 := by
        have h1 : Real.exp 1 ≤ 3 := by linarith only [Real.exp_one_lt_d9]
        have h2 : Real.exp 2 = (Real.exp 1) ^ (2 : ℕ) := by rw [← Real.exp_nat_mul]; norm_num
        rw [h2]
        have hsq := pow_le_pow_left₀ (Real.exp_pos 1).le h1 2
        linarith only [hsq]
      have hfrac : (denseN n : ℝ) * (Real.exp 2 - 1) /
          ((n - (1 + 2 * denseL n + denseT n) : ℕ) : ℝ) ≤ 9 * denseEps * (n : ℝ) := by
        rw [div_le_iff₀ hmMin_pos]
        calc
          (denseN n : ℝ) * (Real.exp 2 - 1) ≤ denseEps * (n : ℝ) ^ 2 * 8 :=
            mul_le_mul hN_le hexp2 (sub_nonneg.mpr (Real.one_le_exp (by norm_num)))
              (by dsimp [denseEps]; positivity)
          _ = 9 * denseEps * (n : ℝ) * ((8 / 9 : ℝ) * (n : ℝ)) := by ring
          _ ≤ 9 * denseEps * (n : ℝ) * ((n - (1 + 2 * denseL n + denseT n) : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left hmMin_ge (by dsimp [denseEps]; positivity)
      have hlogn := log_le_div_hundred (by omega : 100 ≤ n)
      dsimp only [denseEps] at hfrac hL_gt
      linarith only [hfrac, hL_gt, hlogn]
    have hterm_plu : (n : ℝ) * Real.exp (3 * (R_root + R_hit) - ((p n : ℝ) / 2) * (denseL n : ℝ)) ≤
        Real.exp (-1900 * Real.log (n : ℝ)) := by
      conv_lhs => rw [← Real.exp_log hn_pos, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have h3 : 3 * (R_root + R_hit) = 9 * R_root := by dsimp [R_root, R_hit]; ring
      have hpL : 200 * R_root ≤ ((p n : ℝ) / 2) * (denseL n : ℝ) := by
        calc
          200 * R_root = ((p n : ℝ) / 2) * (400 * denseEps * (n : ℝ)) := by dsimp [R_root]; ring
          _ ≤ ((p n : ℝ) / 2) * (denseL n : ℝ) := mul_le_mul_of_nonneg_left hL_400 (by positivity)
      have hRr : 10 * Real.log (n : ℝ) ≤ R_root := henp_ge
      linarith only [h3, hpL, hRr, hlog_ge10]
    have hterm_roo : (n : ℝ) * (2 : ℝ) ^ (-R_root) ≤ Real.exp (-4 * Real.log (n : ℝ)) := by
      conv_lhs => rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
        ← Real.exp_log hn_pos, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
      have hmul := mul_le_mul_of_nonneg_right hlog2 hR0
      have hRr : 10 * Real.log (n : ℝ) ≤ R_root := henp_ge
      linarith only [hmul, hRr]
    linarith only [hterm_pad, hterm_hit, hterm_min, hterm_plu, hterm_roo]
  have h0 : Tendsto
      (fun n : ℕ ↦
        Real.exp (-((n : ℝ))) + Real.exp (-(3 / 2 : ℝ) * Real.log (n : ℝ)) +
          Real.exp (2 - (9 / 1000 : ℝ) * (n : ℝ)) +
          Real.exp (-1900 * Real.log (n : ℝ)) +
          Real.exp (-4 * Real.log (n : ℝ))) atTop (nhds 0) := by
    have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have ht1 : Tendsto (fun n : ℕ ↦ Real.exp (-((n : ℝ)))) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
    have ht2 : Tendsto (fun n : ℕ ↦ Real.exp (-(3 / 2 : ℝ) * Real.log (n : ℝ))) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by norm_num) hlog_top)
    have ht3 : Tendsto (fun n : ℕ ↦ Real.exp (2 - (9 / 1000 : ℝ) * (n : ℝ))) atTop (nhds 0) := by
      have hneg : Tendsto (fun n : ℕ ↦ 2 - (9 / 1000 : ℝ) * (n : ℝ)) atTop atBot :=
        (tendsto_atBot_add_const_left atTop (2 : ℝ)
          (Tendsto.const_mul_atTop_of_neg (by norm_num : (-(9 / 1000 : ℝ)) < 0)
            tendsto_natCast_atTop_atTop)).congr fun n ↦ by ring
      exact Real.tendsto_exp_atBot.comp hneg
    have ht4 : Tendsto (fun n : ℕ ↦ Real.exp (-1900 * Real.log (n : ℝ))) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by norm_num) hlog_top)
    have ht5 : Tendsto (fun n : ℕ ↦ Real.exp (-4 * Real.log (n : ℝ))) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by norm_num) hlog_top)
    simpa only [add_zero] using (((ht1.add ht2).add ht3).add ht4).add ht5
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) hub

end ParametersAndAsymptotics

/-! ### 3. Proposition 2.2 (`prop1` and `prop2`) -/

section PropositionTwoTwo

/-- Concentration of found edges and revealed-degree control for `GREEDY_EMBED` in the dense
regime: for `ε = 1 / 10000`, `C = 100000`, `C * log n / n ≤ p n` eventually,
`N(n) = ⌊ε * n ^ 2⌋₊` steps on `G(n, p n)` with `t(n) = ⌊3 * log_2 n⌋₊` and any sequence of
families of `M(n) ≥ n ^ 2` prefix-connected trees of maximum degree at most `3`, and any `δ > 0`,
asymptotically almost surely under `greedyEmbedMeasure n (denseN n) (p n)`:
`(1 - δ) * ε * n ^ 2 * p n ≤ cfg.found.edgeSet.ncard ≤ (1 + δ) * ε * n ^ 2 * p n`,
`cfg.failed = false`, and `cfg.revealed.degree v ≤ 1000 * ε * n` for every vertex `v : Fin n`. -/
theorem tendsto_greedyEmbed_prop_two_two {p : ℕ → unitInterval}
    (hp : ∀ᶠ n : ℕ in Filter.atTop, denseC * Real.log (n : ℝ) / (n : ℝ) ≤ (p n : ℝ))
    (M : ℕ → ℕ) (hM : ∀ᶠ n : ℕ in Filter.atTop, n ^ 2 ≤ M n)
    (T : ∀ n, Fin (M n) → SimpleGraph (Fin (denseT n)))
    (parent : ∀ n, Fin (M n) → Fin (denseT n - 1) → Fin (denseT n))
    (hparent : ∀ᶠ n : ℕ in Filter.atTop,
      ∀ m : Fin (M n), ∀ c : Fin (denseT n - 1), (parent n m c).val ≤ c.val)
    (hadj : ∀ᶠ n : ℕ in Filter.atTop,
      ∀ m : Fin (M n), ∀ i j : Fin (denseT n), i.val < j.val →
        ((T n m).Adj i j ↔ ∃ _ : 0 < j.val, i = parent n m ⟨j.val - 1, by omega⟩))
    (hdeg : ∀ᶠ n : ℕ in Filter.atTop,
      ∀ m : Fin (M n), ∀ u : Fin (denseT n), (T n m).degree u ≤ 3)
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto
      (fun n : ℕ ↦
        (greedyEmbedMeasure n (denseN n) (p n)).real
          {ω | let cfg := greedyEmbedRun ω.1 (parent n) ω.2.1 ω.2.2
            (1 - δ) * denseEps * (n : ℝ) ^ 2 * (p n : ℝ) ≤ (cfg.found.edgeSet.ncard : ℝ) ∧
            (cfg.found.edgeSet.ncard : ℝ) ≤ (1 + δ) * denseEps * (n : ℝ) ^ 2 * (p n : ℝ) ∧
            cfg.failed = false ∧
            ∀ v : Fin n, (cfg.revealed.degree v : ℝ) ≤ 1000 * denseEps * (n : ℝ)})
      atTop (nhds 1) := by
  set δ' : ℝ := min (δ / 2) (1 / 2)
  have hδ'_pos : 0 < δ' := lt_min (half_pos hδ) (by norm_num)
  have hδ'_lt1 : δ' < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hδ'_le : δ' ≤ δ / 2 := min_le_left _ _
  have hgood_fail := dense_goodStep_fail_tendsto_zero hp M T parent hparent hadj hdeg
  have hn_d_ev : ∀ᶠ n : ℕ in Filter.atTop, Nat.ceil (4 / (δ' * denseEps)) ≤ n :=
    eventually_atTop.mpr ⟨_, fun _ h ↦ h⟩
  have hlower_ev : ∀ᶠ n : ℕ in Filter.atTop,
      1 - ((greedyEmbedMeasure n (denseN n) (p n)).real
            {ω | ¬ ∀ k ≤ denseN n,
              goodStep (denseL n) (greedyEmbedRunPrefix ω.1 (parent n) ω.2.1 ω.2.2 k)} +
          Real.exp (-((n : ℝ)) * δ' ^ 2 / 3) + Real.exp (-((n : ℝ)) * δ' ^ 2 / 2)) ≤
        (greedyEmbedMeasure n (denseN n) (p n)).real
          {ω | let cfg := greedyEmbedRun ω.1 (parent n) ω.2.1 ω.2.2
            (1 - δ) * denseEps * (n : ℝ) ^ 2 * (p n : ℝ) ≤ (cfg.found.edgeSet.ncard : ℝ) ∧
            (cfg.found.edgeSet.ncard : ℝ) ≤ (1 + δ) * denseEps * (n : ℝ) ^ 2 * (p n : ℝ) ∧
            cfg.failed = false ∧
            ∀ v : Fin n, (cfg.revealed.degree v : ℝ) ≤ 1000 * denseEps * (n : ℝ)} := by
    filter_upwards [hp, hM, eventually_dense_param_bounds, hn_d_ev, hparent, hadj] with n hpn hMn
      ⟨hn_ge, hlog_ge10, _, _, _, ht2, hN_le, hN_gt, hN_half, hN_choose, hN_lt_sq, hL_le, _, _,
        _, hcap⟩ hnd hpar had
    have hn_d : 4 / (δ' * denseEps) ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hnd)
    have : NeZero n := ⟨by omega⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hp0 : 0 ≤ (p n : ℝ) := unitInterval.nonneg _
    have hN_lt_M : denseN n < M n := hN_lt_sq.trans_le hMn
    let Ω := SimpleGraph (Fin n) × (Fin (denseN n + 1) → Fin n) ×
      (Fin (denseN n) → Equiv.Perm (Fin n))
    set μ : Measure Ω := greedyEmbedMeasure n (denseN n) (p n)
    set E_ok : Set Ω :=
      {ω | let cfg := greedyEmbedRun ω.1 (parent n) ω.2.1 ω.2.2
        (1 - δ) * denseEps * (n : ℝ) ^ 2 * (p n : ℝ) ≤ (cfg.found.edgeSet.ncard : ℝ) ∧
        (cfg.found.edgeSet.ncard : ℝ) ≤ (1 + δ) * denseEps * (n : ℝ) ^ 2 * (p n : ℝ) ∧
        cfg.failed = false ∧
        ∀ v : Fin n, (cfg.revealed.degree v : ℝ) ≤ 1000 * denseEps * (n : ℝ)}
    set B1 : Set Ω := {ω | ¬ ∀ k ≤ denseN n,
      goodStep (denseL n) (greedyEmbedRunPrefix ω.1 (parent n) ω.2.1 ω.2.2 k)}
    set B2 : Set Ω := {ω | (1 + δ') * ((denseN n : ℝ) * (p n : ℝ)) ≤
      (paddedFoundCount ω.1 (parent n) ω.2.1 ω.2.2 : ℝ)}
    set B3 : Set Ω := {ω | (paddedFoundCount ω.1 (parent n) ω.2.1 ω.2.2 : ℝ) ≤
      (1 - δ') * ((denseN n : ℝ) * (p n : ℝ))}
    have hsub : E_okᶜ ⊆ B1 ∪ B2 ∪ B3 := by
      intro ω hω
      by_contra hnot
      simp only [Set.mem_union, not_or] at hnot
      obtain ⟨⟨h1, h2⟩, h3⟩ := hnot
      simp only [B1, B2, B3, Set.mem_ofPred_eq, not_not, not_le] at h1 h2 h3
      have hfail := greedyEmbedRun_failed_false_of_forall_goodStep ω.1 (T n) (parent n) ω.2.1 ω.2.2
        ht2 hpar had hcap h1
      have hrf := greedyEmbedRun_revealed_and_found ω.1 (T n) (parent n) ω.2.1 ω.2.2 ht2 hpar had
      have htree_lt : (greedyEmbedRun ω.1 (parent n) ω.2.1 ω.2.2).treeIdx < M n := by
        have hfound_le : (greedyEmbedRun ω.1 (parent n) ω.2.1 ω.2.2).found.edgeSet.ncard ≤
            (greedyEmbedRun ω.1 (parent n) ω.2.1 ω.2.2).revealed.edgeSet.ncard :=
          Set.ncard_le_ncard (SimpleGraph.edgeSet_mono (hrf.2.1.trans inf_le_right))
            (Set.toFinite _)
        have h1' : (greedyEmbedRun ω.1 (parent n) ω.2.1 ω.2.2).treeIdx ≤
            (greedyEmbedRun ω.1 (parent n) ω.2.1 ω.2.2).treeIdx * (denseT n - 1) :=
          Nat.le_mul_of_pos_right _ (by omega)
        exact (h1'.trans (hrf.2.2.2.trans (hfound_le.trans hrf.1))).trans_lt hN_lt_M
      have hpad_eq := (greedyEmbedRun_found_le_paddedFoundCount ω.1 (T n) (parent n) ω.2.1 ω.2.2
        ht2 hpar had hN_choose).2.2 ⟨hfail, htree_lt⟩
      have hgoodN := (goodStep_def (denseL n) _).mp (h1 (denseN n) le_rfl)
      rw [← greedyEmbedRun_def] at hgoodN
      have hdeg_le : ∀ v : Fin n,
          ((greedyEmbedRun ω.1 (parent n) ω.2.1 ω.2.2).revealed.degree v : ℝ) ≤
            1000 * denseEps * (n : ℝ) := fun v ↦ by
        have hd_eq := hrf.2.2.1 v
        have hsum : (greedyEmbedRun ω.1 (parent n) ω.2.1 ω.2.2).revealed.degree v ≤
            2 * denseL n := by have := hgoodN v; omega
        have hcast : ((greedyEmbedRun ω.1 (parent n) ω.2.1 ω.2.2).revealed.degree v : ℝ) ≤
            2 * (denseL n : ℝ) := by exact_mod_cast hsum
        linarith
      have hfound_hi : ((greedyEmbedRun ω.1 (parent n) ω.2.1 ω.2.2).found.edgeSet.ncard : ℝ) ≤
          (1 + δ) * denseEps * (n : ℝ) ^ 2 * (p n : ℝ) := by
        rw [← hpad_eq.2]
        have hN_mul : (denseN n : ℝ) * (p n : ℝ) ≤ denseEps * (n : ℝ) ^ 2 * (p n : ℝ) :=
          mul_le_mul_of_nonneg_right hN_le hp0
        have : (1 + δ') * ((denseN n : ℝ) * (p n : ℝ)) ≤
            (1 + δ) * (denseEps * (n : ℝ) ^ 2 * (p n : ℝ)) :=
          mul_le_mul (by linarith) hN_mul (by positivity) (by positivity)
        linarith
      have hfound_lo : (1 - δ) * denseEps * (n : ℝ) ^ 2 * (p n : ℝ) ≤
          ((greedyEmbedRun ω.1 (parent n) ω.2.1 ω.2.2).found.edgeSet.ncard : ℝ) := by
        rw [← hpad_eq.2]
        have h1_le : 1 ≤ (δ' / 2) * denseEps * (n : ℝ) ^ 2 := by
          have h4 : 4 ≤ (n : ℝ) * (δ' * denseEps) :=
            (div_le_iff₀ (by dsimp [denseEps]; positivity)).mp hn_d
          have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
          nlinarith
        have hN_ge : (1 - δ' / 2) * (denseEps * (n : ℝ) ^ 2) ≤ (denseN n : ℝ) := by linarith
        have hcoef : 1 - δ ≤ (1 - δ') * (1 - δ' / 2) := by nlinarith [sq_nonneg δ']
        have hstep : (1 - δ) * (denseEps * (n : ℝ) ^ 2 * (p n : ℝ)) ≤
            (1 - δ') * ((denseN n : ℝ) * (p n : ℝ)) := by
          calc
            (1 - δ) * (denseEps * (n : ℝ) ^ 2 * (p n : ℝ))
                ≤ ((1 - δ') * (1 - δ' / 2)) * (denseEps * (n : ℝ) ^ 2 * (p n : ℝ)) :=
                  mul_le_mul_of_nonneg_right hcoef (by dsimp [denseEps]; positivity)
            _ = (1 - δ') * (((1 - δ' / 2) * (denseEps * (n : ℝ) ^ 2)) * (p n : ℝ)) := by ring
            _ ≤ (1 - δ') * ((denseN n : ℝ) * (p n : ℝ)) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hN_ge hp0) (by linarith)
        linarith
      exact hω ⟨hfound_lo, hfound_hi, hfail, hdeg_le⟩
    have hlaw := hasLaw_found_edges_adaptive_binomial (p n) (T n) (parent n) ht2 hpar had hN_choose
    have hch := (chernoff_binomial_bounds hlaw).1 δ' hδ'_pos hδ'_lt1
    have hNp_ge : (n : ℝ) ≤ (denseN n : ℝ) * (p n : ℝ) := by
      have hnp_ge : denseC * Real.log (n : ℝ) ≤ (n : ℝ) * (p n : ℝ) := by
        have := (div_le_iff₀ hn_pos).mp hpn; linarith
      calc
        (n : ℝ) ≤ (1 / 2 : ℝ) * denseEps * denseC * Real.log (n : ℝ) * (n : ℝ) := by
          dsimp only [denseEps, denseC]; nlinarith
        _ = ((1 / 2 : ℝ) * denseEps * (n : ℝ)) * (denseC * Real.log (n : ℝ)) := by ring
        _ ≤ ((1 / 2 : ℝ) * denseEps * (n : ℝ)) * ((n : ℝ) * (p n : ℝ)) :=
          mul_le_mul_of_nonneg_left hnp_ge (by dsimp [denseEps]; positivity)
        _ = ((1 / 2 : ℝ) * denseEps * (n : ℝ) ^ 2) * (p n : ℝ) := by ring
        _ ≤ (denseN n : ℝ) * (p n : ℝ) := mul_le_mul_of_nonneg_right hN_half hp0
    have hB2 : μ.real B2 ≤ Real.exp (-((n : ℝ)) * δ' ^ 2 / 3) :=
      hch.1.trans (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg δ']))
    have hB3 : μ.real B3 ≤ Real.exp (-((n : ℝ)) * δ' ^ 2 / 2) :=
      hch.2.trans (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg δ']))
    have hcompl : μ.real E_ok = 1 - μ.real E_okᶜ := by
      rw [probReal_compl_eq_one_sub (Set.toFinite E_ok).measurableSet]; ring
    have hu1 := measureReal_union_le (μ := μ) (B1 ∪ B2) B3
    have hu2 := measureReal_union_le (μ := μ) B1 B2
    have hmono := measureReal_mono (μ := μ) hsub
    linarith
  have ht_low : Tendsto
      (fun n : ℕ ↦
        1 - ((greedyEmbedMeasure n (denseN n) (p n)).real
              {ω | ¬ ∀ k ≤ denseN n,
                goodStep (denseL n) (greedyEmbedRunPrefix ω.1 (parent n) ω.2.1 ω.2.2 k)} +
            Real.exp (-((n : ℝ)) * δ' ^ 2 / 3) + Real.exp (-((n : ℝ)) * δ' ^ 2 / 2)))
      atTop (nhds 1) := by
    have he2 : Tendsto (fun n : ℕ ↦ Real.exp (-((n : ℝ)) * δ' ^ 2 / 3)) atTop (nhds 0) := by
      have hneg : Tendsto (fun n : ℕ ↦ -((n : ℝ)) * δ' ^ 2 / 3) atTop atBot :=
        (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr (by positivity) : -(δ' ^ 2 / 3) < 0)
          tendsto_natCast_atTop_atTop).congr fun n ↦ by ring
      exact Real.tendsto_exp_atBot.comp hneg
    have he3 : Tendsto (fun n : ℕ ↦ Real.exp (-((n : ℝ)) * δ' ^ 2 / 2)) atTop (nhds 0) := by
      have hneg : Tendsto (fun n : ℕ ↦ -((n : ℝ)) * δ' ^ 2 / 2) atTop atBot :=
        (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr (by positivity) : -(δ' ^ 2 / 2) < 0)
          tendsto_natCast_atTop_atTop).congr fun n ↦ by ring
      exact Real.tendsto_exp_atBot.comp hneg
    simpa only [add_zero, sub_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub ((hgood_fail.add he2).add he3)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' ht_low tendsto_const_nhds hlower_ev
    (eventually_atTop.mpr ⟨1, fun n hn ↦ by
      have : NeZero n := ⟨by omega⟩; exact measureReal_le_one⟩)

/-- Asymptotically almost surely `GREEDY_EMBED` finds `(1 + o(1)) * ε * n ^ 2 * p` edges in
`G(n, p)` after `⌊ε * n ^ 2⌋₊` steps. -/
theorem tendsto_greedyEmbed_found_edges_prop1 {p : ℕ → unitInterval}
    (hp : ∀ᶠ n : ℕ in Filter.atTop, denseC * Real.log (n : ℝ) / (n : ℝ) ≤ (p n : ℝ))
    (M : ℕ → ℕ) (hM : ∀ᶠ n : ℕ in Filter.atTop, n ^ 2 ≤ M n)
    (T : ∀ n, Fin (M n) → SimpleGraph (Fin (denseT n)))
    (parent : ∀ n, Fin (M n) → Fin (denseT n - 1) → Fin (denseT n))
    (hparent : ∀ᶠ n : ℕ in Filter.atTop,
      ∀ m : Fin (M n), ∀ c : Fin (denseT n - 1), (parent n m c).val ≤ c.val)
    (hadj : ∀ᶠ n : ℕ in Filter.atTop,
      ∀ m : Fin (M n), ∀ i j : Fin (denseT n), i.val < j.val →
        ((T n m).Adj i j ↔ ∃ _ : 0 < j.val, i = parent n m ⟨j.val - 1, by omega⟩))
    (hdeg : ∀ᶠ n : ℕ in Filter.atTop,
      ∀ m : Fin (M n), ∀ u : Fin (denseT n), (T n m).degree u ≤ 3)
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto
      (fun n : ℕ ↦
        (greedyEmbedMeasure n (denseN n) (p n)).real
          {ω | let cfg := greedyEmbedRun ω.1 (parent n) ω.2.1 ω.2.2
            (1 - δ) * denseEps * (n : ℝ) ^ 2 * (p n : ℝ) ≤ (cfg.found.edgeSet.ncard : ℝ) ∧
            (cfg.found.edgeSet.ncard : ℝ) ≤ (1 + δ) * denseEps * (n : ℝ) ^ 2 * (p n : ℝ)})
      atTop (nhds 1) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_greedyEmbed_prop_two_two hp M hM T parent hparent hadj hdeg hδ)
    tendsto_const_nhds
    (eventually_atTop.mpr ⟨1, fun n hn ↦ by
      have : NeZero n := ⟨by omega⟩; exact measureReal_mono fun _ h ↦ ⟨h.1, h.2.1⟩⟩)
    (eventually_atTop.mpr ⟨1, fun n hn ↦ by
      have : NeZero n := ⟨by omega⟩; exact measureReal_le_one⟩)

/-- Asymptotically almost surely `GREEDY_EMBED` does not fail and every vertex `v` has revealed
degree at most `1000 * ε * n` after `⌊ε * n ^ 2⌋₊` steps. -/
theorem tendsto_greedyEmbed_revealed_degree_prop2 {p : ℕ → unitInterval}
    (hp : ∀ᶠ n : ℕ in Filter.atTop, denseC * Real.log (n : ℝ) / (n : ℝ) ≤ (p n : ℝ))
    (M : ℕ → ℕ) (hM : ∀ᶠ n : ℕ in Filter.atTop, n ^ 2 ≤ M n)
    (T : ∀ n, Fin (M n) → SimpleGraph (Fin (denseT n)))
    (parent : ∀ n, Fin (M n) → Fin (denseT n - 1) → Fin (denseT n))
    (hparent : ∀ᶠ n : ℕ in Filter.atTop,
      ∀ m : Fin (M n), ∀ c : Fin (denseT n - 1), (parent n m c).val ≤ c.val)
    (hadj : ∀ᶠ n : ℕ in Filter.atTop,
      ∀ m : Fin (M n), ∀ i j : Fin (denseT n), i.val < j.val →
        ((T n m).Adj i j ↔ ∃ _ : 0 < j.val, i = parent n m ⟨j.val - 1, by omega⟩))
    (hdeg : ∀ᶠ n : ℕ in Filter.atTop,
      ∀ m : Fin (M n), ∀ u : Fin (denseT n), (T n m).degree u ≤ 3) :
    Tendsto
      (fun n : ℕ ↦
        (greedyEmbedMeasure n (denseN n) (p n)).real
          {ω | let cfg := greedyEmbedRun ω.1 (parent n) ω.2.1 ω.2.2
            cfg.failed = false ∧
            ∀ v : Fin n, (cfg.revealed.degree v : ℝ) ≤ 1000 * denseEps * (n : ℝ)})
      atTop (nhds 1) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_greedyEmbed_prop_two_two hp M hM T parent hparent hadj hdeg
      (by norm_num : (0 : ℝ) < 1))
    tendsto_const_nhds
    (eventually_atTop.mpr ⟨1, fun n hn ↦ by
      have : NeZero n := ⟨by omega⟩; exact measureReal_mono fun _ h ↦ h.2.2⟩)
    (eventually_atTop.mpr ⟨1, fun n hn ↦ by
      have : NeZero n := ⟨by omega⟩; exact measureReal_le_one⟩)

end PropositionTwoTwo

/-! ### 4. Theorem 1.1: Dense and Not-Too-Sparse Regime Bounds on `maxNonIsoColors` -/

section TheoremOneOne

private lemma eventually_exists_prefix_connected_nonIso_trees :
    ∀ᶠ n : ℕ in Filter.atTop,
      2 ≤ denseT n ∧
      ∃ (T : Fin (n ^ 2) → SimpleGraph (Fin (denseT n)))
        (parent : Fin (n ^ 2) → Fin (denseT n - 1) → Fin (denseT n)),
        (∀ m : Fin (n ^ 2), (T m).IsTree ∧ ∀ u : Fin (denseT n), (T m).degree u ≤ 3) ∧
        Pairwise (fun m₁ m₂ : Fin (n ^ 2) ↦ IsEmpty (T m₁ ≃g T m₂)) ∧
        (∀ m : Fin (n ^ 2), ∀ c : Fin (denseT n - 1), (parent m c).val ≤ c.val) ∧
        ∀ m : Fin (n ^ 2), ∀ i j : Fin (denseT n), i.val < j.val →
          ((T m).Adj i j ↔ ∃ _ : 0 < j.val, i = parent m ⟨j.val - 1, by omega⟩) := by
  filter_upwards [eventually_exists_nonIso_trees_card_ge_sq] with n hn
  rcases hn with ⟨ht2, 𝒯, hT_prop, hT_pair, hcard⟩
  refine ⟨ht2, ?_⟩
  let e : Fin (n ^ 2) ↪ 𝒯 :=
    (Fin.castLEOrderEmb hcard).toEmbedding.trans 𝒯.equivFin.symm.toEmbedding
  have hord : ∀ m : Fin (n ^ 2),
      ∃ (u : Fin (denseT n) ≃ Fin (denseT n)) (par : Fin (denseT n - 1) → Fin (denseT n)),
        (∀ c : Fin (denseT n - 1), (par c).val ≤ c.val) ∧
        ∀ i j : Fin (denseT n), i.val < j.val →
          (((e m).1.comap u).Adj i j ↔ ∃ _ : 0 < j.val, i = par ⟨j.val - 1, by omega⟩) :=
    fun m ↦ exists_prefix_connected_equiv_of_isTree (Nat.one_le_of_lt ht2) (hT_prop _ (e m).2).1
  choose u par hpar hadj using hord
  let T : Fin (n ^ 2) → SimpleGraph (Fin (denseT n)) := fun m ↦ (e m).1.comap (u m)
  let hiso : ∀ m : Fin (n ^ 2), T m ≃g (e m).1 := fun m ↦ ⟨u m, fun {_ _} ↦ Iff.rfl⟩
  refine ⟨T, par, fun m ↦ ⟨(hiso m).isTree_iff.mpr (hT_prop _ (e m).2).1, fun v ↦ ?_⟩, ?_, hpar,
    hadj⟩
  · rw [← (hiso m).degree_eq v]; exact (hT_prop _ (e m).2).2 (u m v)
  · intro m₁ m₂ hne
    have hval_ne : (e m₁).1 ≠ (e m₂).1 := fun hEq ↦ hne (e.injective (Subtype.ext hEq))
    have hni := hT_pair (e m₁).2 (e m₂).2 hval_ne
    exact ⟨fun φ ↦ hni.false (((hiso m₁).symm.trans φ).trans (hiso m₂))⟩

private lemma tendsto_lower_bound_dense_binomialRandom {p : ℕ → unitInterval}
    (hp : ∀ᶠ n : ℕ in Filter.atTop, denseC * Real.log (n : ℝ) / (n : ℝ) ≤ (p n : ℝ)) :
    Tendsto
      (fun n : ℕ ↦
        (SimpleGraph.binomialRandom (Fin n) (p n)).real
          {G : SimpleGraph (Fin n) |
            (1 / 200000 : ℝ) * ((p n : ℝ) * (n : ℝ) ^ 2 / Real.log (n : ℝ)) ≤
              (maxNonIsoColors G : ℝ)})
      atTop (nhds 1) := by
  have hex := eventually_exists_prefix_connected_nonIso_trees
  let P : ℕ → Prop := fun n ↦
    ∃ (T₀ : Fin (n ^ 2) → SimpleGraph (Fin (denseT n)))
      (par₀ : Fin (n ^ 2) → Fin (denseT n - 1) → Fin (denseT n)),
      (∀ m, (T₀ m).IsTree ∧ ∀ u, (T₀ m).degree u ≤ 3) ∧
      Pairwise (fun m₁ m₂ ↦ IsEmpty (T₀ m₁ ≃g T₀ m₂)) ∧
      (∀ m c, (par₀ m c).val ≤ c.val) ∧
      ∀ m i j, i.val < j.val →
        ((T₀ m).Adj i j ↔ ∃ _ : 0 < j.val, i = par₀ m ⟨j.val - 1, by omega⟩)
  let T : ∀ n, Fin (n ^ 2) → SimpleGraph (Fin (denseT n)) :=
    fun n ↦ if h : P n then h.choose else fun _ ↦ ⊥
  let parent : ∀ n, Fin (n ^ 2) → Fin (denseT n - 1) → Fin (denseT n) :=
    fun n ↦ if h : P n then h.choose_spec.choose else fun _ c ↦ ⟨0, by have := c.isLt; omega⟩
  have hspec : ∀ᶠ n : ℕ in Filter.atTop,
      2 ≤ denseT n ∧
      (∀ m : Fin (n ^ 2), (T n m).IsTree ∧ ∀ u : Fin (denseT n), (T n m).degree u ≤ 3) ∧
      Pairwise (fun m₁ m₂ : Fin (n ^ 2) ↦ IsEmpty (T n m₁ ≃g T n m₂)) ∧
      (∀ m : Fin (n ^ 2), ∀ c : Fin (denseT n - 1), (parent n m c).val ≤ c.val) ∧
      ∀ m : Fin (n ^ 2), ∀ i j : Fin (denseT n), i.val < j.val →
        ((T n m).Adj i j ↔ ∃ _ : 0 < j.val, i = parent n m ⟨j.val - 1, by omega⟩) := by
    filter_upwards [hex] with n ⟨ht2, h⟩
    have hP : P n := h
    refine ⟨ht2, ?_⟩
    have hT_eq : T n = hP.choose := dite_eq_left hP
    have hp_eq : parent n = hP.choose_spec.choose := dite_eq_left hP
    rw [hT_eq, hp_eq]
    exact hP.choose_spec.choose_spec
  have hprop := tendsto_greedyEmbed_prop_two_two hp (fun n ↦ n ^ 2)
    (Eventually.of_forall fun _ ↦ le_rfl) T parent
    (hspec.mono fun _ h ↦ h.2.2.2.1) (hspec.mono fun _ h ↦ h.2.2.2.2)
    (hspec.mono fun _ h m u ↦ (h.2.1 m).2 u) (by norm_num : (0 : ℝ) < 1 / 2)
  have hle_ev : ∀ᶠ n : ℕ in Filter.atTop,
      (greedyEmbedMeasure n (denseN n) (p n)).real
          {ω | let cfg := greedyEmbedRun ω.1 (parent n) ω.2.1 ω.2.2
            (1 - (1 / 2 : ℝ)) * denseEps * (n : ℝ) ^ 2 * (p n : ℝ) ≤
              (cfg.found.edgeSet.ncard : ℝ) ∧
            (cfg.found.edgeSet.ncard : ℝ) ≤
              (1 + (1 / 2 : ℝ)) * denseEps * (n : ℝ) ^ 2 * (p n : ℝ) ∧
            cfg.failed = false ∧
            ∀ v : Fin n, (cfg.revealed.degree v : ℝ) ≤ 1000 * denseEps * (n : ℝ)} ≤
        (SimpleGraph.binomialRandom (Fin n) (p n)).real
          {G : SimpleGraph (Fin n) |
            (1 / 200000 : ℝ) * ((p n : ℝ) * (n : ℝ) ^ 2 / Real.log (n : ℝ)) ≤
              (maxNonIsoColors G : ℝ)} := by
    filter_upwards [hp, hspec, eventually_dense_param_bounds] with
      n hpn ⟨ht2, hT_tr, hni, hpar, had⟩ ⟨hn_ge, hlog_ge10, _, _, ht_hi, _, _, _, _, _, hN_lt_sq,
        _, _, _, _, _⟩
    have : NeZero n := ⟨by omega⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
    have hlaw := hasLaw_fst_greedyEmbedMeasure n (denseN n) (p n)
    set A : Set (SimpleGraph (Fin n)) :=
      {G | (1 / 200000 : ℝ) * ((p n : ℝ) * (n : ℝ) ^ 2 / Real.log (n : ℝ)) ≤
        (maxNonIsoColors G : ℝ)}
    have hmeas_eq : (SimpleGraph.binomialRandom (Fin n) (p n)).real A =
        (greedyEmbedMeasure n (denseN n) (p n)).real {ω | ω.1 ∈ A} := by
      symm
      exact hlaw.measureReal_eq (p := fun G ↦ G ∈ A) (Set.toFinite A).measurableSet
    rw [hmeas_eq]
    refine measureReal_mono fun ω hω ↦ ?_
    set cfg := greedyEmbedRun ω.1 (parent n) ω.2.1 ω.2.2
    have hrf := greedyEmbedRun_revealed_and_found ω.1 (T n) (parent n) ω.2.1 ω.2.2 ht2 hpar had
    have htree_lt : cfg.treeIdx < n ^ 2 := by
      have hfound_le : cfg.found.edgeSet.ncard ≤ cfg.revealed.edgeSet.ncard :=
        Set.ncard_le_ncard (SimpleGraph.edgeSet_mono (hrf.2.1.trans inf_le_right)) (Set.toFinite _)
      have h1 : cfg.treeIdx ≤ cfg.treeIdx * (denseT n - 1) :=
        Nat.le_mul_of_pos_right _ (by omega)
      exact (h1.trans (hrf.2.2.2.trans (hfound_le.trans hrf.1))).trans_lt hN_lt_sq
    have htau_ge : (cfg.treeIdx : ℝ) ≤ (maxNonIsoColors ω.1 : ℝ) := by
      exact_mod_cast treeIdx_le_maxNonIsoColors_of_greedyEmbedRun ω.1 (T n) (parent n) ω.2.1 ω.2.2
        ht2 (fun m ↦ (hT_tr m).1) hni hpar had htree_lt.le
    have hfound_lt := greedyEmbedRun_found_ncard_lt ω.1 (T n) (parent n) ω.2.1 ω.2.2 ht2 hpar had
      htree_lt
    have hfound_lt_r : (cfg.found.edgeSet.ncard : ℝ) ≤
        ((cfg.treeIdx : ℝ) + 1) * (5 * Real.log (n : ℝ)) := by
      have h1 : (cfg.found.edgeSet.ncard : ℝ) ≤
          ((cfg.treeIdx + 1 : ℕ) : ℝ) * ((denseT n - 1 : ℕ) : ℝ) := by exact_mod_cast hfound_lt.le
      have ht1_le : ((denseT n - 1 : ℕ) : ℝ) ≤ 5 * Real.log (n : ℝ) := by
        have : (denseT n - 1 : ℕ) ≤ denseT n := Nat.sub_le _ _
        have : ((denseT n - 1 : ℕ) : ℝ) ≤ (denseT n : ℝ) := by exact_mod_cast this
        linarith
      rw [Nat.cast_add, Nat.cast_one] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left ht1_le (by positivity))
    have hratio : (1 / 100000 : ℝ) * ((p n : ℝ) * (n : ℝ) ^ 2 / Real.log (n : ℝ)) ≤
        (cfg.treeIdx : ℝ) + 1 := by
      have hdiv : (1 - (1 / 2 : ℝ)) * denseEps * (n : ℝ) ^ 2 * (p n : ℝ) /
          (5 * Real.log (n : ℝ)) ≤ (cfg.treeIdx : ℝ) + 1 :=
        (div_le_iff₀ (by positivity)).mpr (hω.1.trans hfound_lt_r)
      refine le_trans (le_of_eq ?_) hdiv
      dsimp only [denseEps]; field_simp [hlog_pos.ne']; ring
    have hbig : (2 : ℝ) ≤ (1 / 100000 : ℝ) * ((p n : ℝ) * (n : ℝ) ^ 2 / Real.log (n : ℝ)) := by
      have hnp : denseC * Real.log (n : ℝ) ≤ (n : ℝ) * (p n : ℝ) := by
        have := (div_le_iff₀ hn_pos).mp hpn; linarith
      have h1 : denseC * (n : ℝ) ≤ (p n : ℝ) * (n : ℝ) ^ 2 / Real.log (n : ℝ) := by
        rw [le_div_iff₀ hlog_pos]
        calc
          denseC * (n : ℝ) * Real.log (n : ℝ) = (denseC * Real.log (n : ℝ)) * (n : ℝ) := by ring
          _ ≤ ((n : ℝ) * (p n : ℝ)) * (n : ℝ) := mul_le_mul_of_nonneg_right hnp hn_pos.le
          _ = (p n : ℝ) * (n : ℝ) ^ 2 := by ring
      have : (100000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge
      dsimp only [denseC] at h1; linarith
    change (1 / 200000 : ℝ) * ((p n : ℝ) * (n : ℝ) ^ 2 / Real.log (n : ℝ)) ≤
      (maxNonIsoColors ω.1 : ℝ)
    linarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hprop tendsto_const_nhds hle_ev
    (Eventually.of_forall fun _ ↦ measureReal_le_one)

/-- Dense and not-too-sparse regime bounds for `maxNonIsoColors`: there exists an absolute
constant `C > 0` such that for any probability sequence `p : ℕ → unitInterval` eventually
satisfying `C * log n / n ≤ p n ≤ 1 / log n`, there exist constants `c > 0` and `K > 0` such
that asymptotically almost surely under `SimpleGraph.binomialRandom (Fin n) (p n)`,
`c * (p n * n ^ 2 / log n) ≤ maxNonIsoColors G ≤ K * (p n * n ^ 2 * log (log n) / log n)`. -/
theorem exists_const_dense_regime_bounds :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ → unitInterval),
        (∀ᶠ n : ℕ in Filter.atTop,
          C * Real.log (n : ℝ) / (n : ℝ) ≤ (p n : ℝ) ∧ (p n : ℝ) ≤ 1 / Real.log (n : ℝ)) →
        ∃ c K : ℝ, 0 < c ∧ 0 < K ∧
          Tendsto
            (fun n : ℕ ↦
              (SimpleGraph.binomialRandom (Fin n) (p n)).real
                {G : SimpleGraph (Fin n) |
                  c * ((p n : ℝ) * (n : ℝ) ^ 2 / Real.log (n : ℝ)) ≤ (maxNonIsoColors G : ℝ) ∧
                    (maxNonIsoColors G : ℝ) ≤
                      K * ((p n : ℝ) * (n : ℝ) ^ 2 * Real.log (Real.log (n : ℝ)) /
                        Real.log (n : ℝ))})
            atTop (nhds 1) := by
  refine ⟨denseC, by dsimp [denseC]; norm_num, fun p hp ↦ ?_⟩
  have hp_lo : ∀ᶠ n : ℕ in Filter.atTop, denseC * Real.log (n : ℝ) / (n : ℝ) ≤ (p n : ℝ) :=
    hp.mono fun _ h ↦ h.1
  have hp_div : ∀ᶠ n : ℕ in Filter.atTop, denseC / (n : ℝ) ≤ (p n : ℝ) := by
    filter_upwards [hp_lo, eventually_atTop.mpr ⟨3, fun _ h ↦ h⟩] with n hpn hn3
    have hlog1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
      have hexp1 : Real.exp 1 ≤ (n : ℝ) := by
        have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
        linarith [Real.exp_one_lt_d9]
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hexp1
    have hdiv : denseC / (n : ℝ) ≤ denseC * Real.log (n : ℝ) / (n : ℝ) :=
      div_le_div_of_nonneg_right (by dsimp [denseC]; linarith) (Nat.cast_nonneg n)
    exact hdiv.trans hpn
  obtain ⟨K, hK_pos, hupper⟩ :=
    tendsto_upper_bound_asymptotic_binomialRandom (by dsimp [denseC]; norm_num) hp_div
  have hlower := tendsto_lower_bound_dense_binomialRandom hp_lo
  refine ⟨1 / 200000, K, by norm_num, hK_pos, ?_⟩
  have hcomb : ∀ᶠ n : ℕ in Filter.atTop,
      (SimpleGraph.binomialRandom (Fin n) (p n)).real
          {G | (1 / 200000 : ℝ) * ((p n : ℝ) * (n : ℝ) ^ 2 / Real.log (n : ℝ)) ≤
            (maxNonIsoColors G : ℝ)} +
        (SimpleGraph.binomialRandom (Fin n) (p n)).real
          {G | (maxNonIsoColors G : ℝ) ≤
            K * ((p n : ℝ) * (n : ℝ) ^ 2 * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))} - 1 ≤
        (SimpleGraph.binomialRandom (Fin n) (p n)).real
          {G | (1 / 200000 : ℝ) * ((p n : ℝ) * (n : ℝ) ^ 2 / Real.log (n : ℝ)) ≤
              (maxNonIsoColors G : ℝ) ∧
            (maxNonIsoColors G : ℝ) ≤
              K * ((p n : ℝ) * (n : ℝ) ^ 2 * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))} := by
    refine Eventually.of_forall fun n ↦ ?_
    set μ := SimpleGraph.binomialRandom (Fin n) (p n)
    set A : Set (SimpleGraph (Fin n)) :=
      {G | (1 / 200000 : ℝ) * ((p n : ℝ) * (n : ℝ) ^ 2 / Real.log (n : ℝ)) ≤
        (maxNonIsoColors G : ℝ)}
    set B : Set (SimpleGraph (Fin n)) :=
      {G | (maxNonIsoColors G : ℝ) ≤
        K * ((p n : ℝ) * (n : ℝ) ^ 2 * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))}
    have hAB : (A ∩ B)ᶜ = Aᶜ ∪ Bᶜ := Set.compl_inter A B
    have h1 := probReal_compl_eq_one_sub (μ := μ) (Set.toFinite (A ∩ B)).measurableSet
    have h2 := probReal_compl_eq_one_sub (μ := μ) (Set.toFinite A).measurableSet
    have h3 := probReal_compl_eq_one_sub (μ := μ) (Set.toFinite B).measurableSet
    have hu := measureReal_union_le (μ := μ) Aᶜ Bᶜ
    rw [← hAB] at hu
    change μ.real A + μ.real B - 1 ≤ μ.real (A ∩ B)
    linarith
  have ht_sub : Tendsto
      (fun n : ℕ ↦
        (SimpleGraph.binomialRandom (Fin n) (p n)).real
            {G | (1 / 200000 : ℝ) * ((p n : ℝ) * (n : ℝ) ^ 2 / Real.log (n : ℝ)) ≤
              (maxNonIsoColors G : ℝ)} +
          (SimpleGraph.binomialRandom (Fin n) (p n)).real
            {G | (maxNonIsoColors G : ℝ) ≤
              K * ((p n : ℝ) * (n : ℝ) ^ 2 * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))} - 1)
      atTop (nhds 1) := by
    simpa only [show (1 : ℝ) + 1 - 1 = 1 by norm_num] using
      (hlower.add hupper).sub (tendsto_const_nhds (x := (1 : ℝ)))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' ht_sub tendsto_const_nhds hcomb
    (Eventually.of_forall fun _ ↦ measureReal_le_one)

end TheoremOneOne

end Papers.arxiv_2210_02301
