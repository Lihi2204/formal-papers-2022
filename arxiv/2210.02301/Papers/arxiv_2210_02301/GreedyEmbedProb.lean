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

public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.HasLaw
public import Papers.arxiv_2210_02301.GreedyEmbedProcess

import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Inhomogeneous
import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Combinatorics.SimpleGraph.Measurable
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Deferred-Decisions Probability Space for `GREEDY_EMBED`

This module formalizes the deferred-decisions probability space `greedyEmbedMeasure` for
`GREEDY_EMBED` on `G(Fin n, p)` from Section 2.2 of `arXiv:2210.02301`:

- `greedyEmbedMeasure`: product measure of `G(Fin n, p)` with uniform random roots and
  per-step candidate-ordering permutations.
- `hasLaw_fst_greedyEmbedMeasure`: exact `G(Fin n, p)` first marginal.
- `hasLaw_rootPicks_binomial`, `measureReal_rootPicks_ge_le_binomial`: exact `Bin(b, 1 / n)` law
  and tail bound for random root picks.
- `paddedFoundCount`, `greedyEmbedRun_found_le_paddedFoundCount`,
  `hasLaw_found_edges_adaptive_binomial`: exact adaptive `Bin(N, p)` law for the padded
  found-edge count.

## Source correspondence

- `main.tex` (`arXiv:2210.02301`), Section 2.2 (lines 403–430):
  `greedyEmbedMeasure`, `hasLaw_rootPicks_binomial`, `hasLaw_found_edges_adaptive_binomial`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_02301

open MeasureTheory ProbabilityTheory SimpleGraph Set
open scoped ENNReal Finset ProbabilityTheory unitInterval Papers.arxiv_2210_02301

attribute [local instance 10] Classical.propDecidable

/-! ### 3. Deferred-Decisions Probability Space and Adaptive Binomial Laws -/

section ProbabilitySpace

private lemma measurable_of_finite {α β : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] (f : α → β) : Measurable f :=
  fun _ _ ↦ (Set.toFinite _).measurableSet

private lemma measureReal_eq_integral_ite {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) (p : α → Prop) [DecidablePred p] :
    μ.real {x | p x} = ∫ x, (if p x then (1 : ℝ) else 0) ∂μ := by
  have hind : Set.indicator {x : α | p x} (1 : α → ℝ) = fun x ↦ if p x then 1 else 0 := by
    ext x; simp [Set.indicator_apply]
  rw [← hind, integral_indicator_one (Set.toFinite _).measurableSet]

private noncomputable def stepPairOpt {n t M : ℕ} (parent : Fin M → Fin (t - 1) → Fin t)
    (perm : Equiv.Perm (Fin n)) (cfg : GreedyEmbedConfig n t) : Option (Sym2 (Fin n)) :=
  if hrun : cfg.failed = false ∧ cfg.treeIdx < M ∧ 1 ≤ cfg.curFilled ∧ cfg.curFilled < t then
    let w := cfg.curMap (parent ⟨cfg.treeIdx, hrun.2.1⟩ ⟨cfg.curFilled - 1, by omega⟩)
    (firstInPerm perm (availCandidates w cfg.revealed cfg.curFilled cfg.curMap)).map (s(w, ·))
  else none

private lemma stepPairOpt_props {n t M : ℕ} {parent : Fin M → Fin (t - 1) → Fin t}
    {perm : Equiv.Perm (Fin n)} {cfg : GreedyEmbedConfig n t} {e : Sym2 (Fin n)}
    (he : stepPairOpt parent perm cfg = some e) :
    ¬ e.IsDiag ∧ e ∉ cfg.revealed.edgeSet := by
  rw [stepPairOpt] at he
  split_ifs at he with hrun
  rcases Option.map_eq_some_iff.mp he with ⟨v, hv, rfl⟩
  obtain ⟨hvw, hnrev, _⟩ := mem_availCandidates.mp (mem_of_firstInPerm_eq_some hv)
  exact ⟨by simp [hvw.symm], by simpa [mem_edgeSet] using hnrev⟩

private lemma greedyEmbedStep_revealed_le {n t M N : ℕ} (G : SimpleGraph (Fin n))
    (parent : Fin M → Fin (t - 1) → Fin t) (roots : Fin (N + 1) → Fin n)
    (perm : Equiv.Perm (Fin n)) (cfg : GreedyEmbedConfig n t) :
    cfg.revealed ≤ (greedyEmbedStep G parent roots perm cfg).revealed := by
  by_cases hrun : cfg.failed = false ∧ cfg.treeIdx < M ∧ 1 ≤ cfg.curFilled ∧ cfg.curFilled < t
  · cases hpick : firstInPerm perm _ with
    | none => rw [greedyEmbedStep_of_none G parent roots perm hrun hpick]
    | some v =>
      let w := cfg.curMap (parent ⟨cfg.treeIdx, hrun.2.1⟩ ⟨cfg.curFilled - 1, by omega⟩)
      by_cases hG : G.Adj w v
      · rw [greedyEmbedStep_of_adj G parent roots perm hrun hpick hG, greedyEmbedOnFound_revealed]
        exact le_sup_left
      · rw [greedyEmbedStep_of_not_adj G parent roots perm hrun hpick hG]; exact le_sup_left
  · rw [greedyEmbedStep_of_not_run G parent roots perm hrun]

private lemma update_add_one_bounds {α : Type*} [DecidableEq α] (f : α → ℕ) (a u : α) :
    f u ≤ Function.update f a (f a + 1) u ∧ Function.update f a (f a + 1) u ≤ f u + 1 := by
  by_cases h : u = a <;> simp [h]

private lemma greedyEmbedStep_monotone {n t M N : ℕ} (G : SimpleGraph (Fin n))
    (parent : Fin M → Fin (t - 1) → Fin t) (roots : Fin (N + 1) → Fin n)
    (perm : Equiv.Perm (Fin n)) (cfg : GreedyEmbedConfig n t) :
    let cfg' := greedyEmbedStep G parent roots perm cfg
    (∀ u, cfg.revPlus u ≤ cfg'.revPlus u ∧ cfg'.revPlus u ≤ cfg.revPlus u + 1) ∧
    (∀ u, cfg.revMinus u ≤ cfg'.revMinus u ∧ cfg'.revMinus u ≤ cfg.revMinus u + 1) ∧
    (∀ u, cfg.activeHits u ≤ cfg'.activeHits u ∧ cfg'.activeHits u ≤ cfg.activeHits u + 1) ∧
    (∀ u, cfg.foundPlus u ≤ cfg'.foundPlus u) ∧
    (∀ u, cfg.rootPicks u ≤ cfg'.rootPicks u) ∧
    (cfg.failed = true → cfg'.failed = true) := by
  by_cases hrun : cfg.failed = false ∧ cfg.treeIdx < M ∧ 1 ≤ cfg.curFilled ∧ cfg.curFilled < t
  · cases hpick : firstInPerm perm _ with
    | none =>
      rw [greedyEmbedStep_of_none G parent roots perm hrun hpick]
      exact ⟨fun _ ↦ ⟨le_rfl, Nat.le_succ _⟩, fun _ ↦ ⟨le_rfl, Nat.le_succ _⟩,
        fun _ ↦ ⟨le_rfl, Nat.le_succ _⟩, fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ ↦ rfl⟩
    | some v =>
      let w := cfg.curMap (parent ⟨cfg.treeIdx, hrun.2.1⟩ ⟨cfg.curFilled - 1, by omega⟩)
      by_cases hG : G.Adj w v
      · rw [greedyEmbedStep_of_adj G parent roots perm hrun hpick hG]
        have hf : cfg.failed = true → False := fun h ↦ by simp [h] at hrun
        refine ⟨fun u ↦ ?_, fun u ↦ ?_, fun u ↦ ?_, fun u ↦ ?_, fun u ↦ ?_, fun h ↦ (hf h).elim⟩
        · rw [greedyEmbedOnFound_revPlus]; exact update_add_one_bounds _ _ u
        · rw [greedyEmbedOnFound_revMinus]; exact update_add_one_bounds _ _ u
        · rw [greedyEmbedOnFound_activeHits]; exact update_add_one_bounds _ _ u
        · rw [greedyEmbedOnFound_foundPlus]; exact (update_add_one_bounds _ _ u).1
        · exact greedyEmbedOnFound_rootPicks_le M roots cfg hrun.2.2.2 w v u
      · rw [greedyEmbedStep_of_not_adj G parent roots perm hrun hpick hG]
        exact ⟨fun u ↦ update_add_one_bounds _ _ u, fun u ↦ update_add_one_bounds _ _ u,
          fun _ ↦ ⟨le_rfl, Nat.le_succ _⟩, fun _ ↦ le_rfl, fun _ ↦ le_rfl, id⟩
  · rw [greedyEmbedStep_of_not_run G parent roots perm hrun]
    exact ⟨fun _ ↦ ⟨le_rfl, Nat.le_succ _⟩, fun _ ↦ ⟨le_rfl, Nat.le_succ _⟩,
      fun _ ↦ ⟨le_rfl, Nat.le_succ _⟩, fun _ ↦ le_rfl, fun _ ↦ le_rfl, id⟩

private lemma greedyEmbedRunPrefix_revealed_mono {n t M N : ℕ} (G : SimpleGraph (Fin n))
    (parent : Fin M → Fin (t - 1) → Fin t) (roots : Fin (N + 1) → Fin n)
    (perms : Fin N → Equiv.Perm (Fin n)) {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ N) :
    (greedyEmbedRunPrefix G parent roots perms j).revealed ≤
      (greedyEmbedRunPrefix G parent roots perms k).revealed := by
  induction k with
  | zero =>
    obtain rfl : j = 0 := by omega
    exact le_rfl
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hjk with rfl | hlt
    · exact le_rfl
    · rw [greedyEmbedRunPrefix_succ G parent roots perms hk]
      exact (ih (Nat.lt_succ_iff.mp hlt) (Nat.le_of_succ_le hk)).trans
        (greedyEmbedStep_revealed_le G parent roots _ _)

private lemma greedyEmbedStep_pair_mem_revealed {n t M N : ℕ} (G : SimpleGraph (Fin n))
    (parent : Fin M → Fin (t - 1) → Fin t) (roots : Fin (N + 1) → Fin n)
    (perm : Equiv.Perm (Fin n)) (cfg : GreedyEmbedConfig n t) {e : Sym2 (Fin n)}
    (he : stepPairOpt parent perm cfg = some e) :
    e ∈ (greedyEmbedStep G parent roots perm cfg).revealed.edgeSet := by
  rw [stepPairOpt] at he; split_ifs at he with hrun
  rcases Option.map_eq_some_iff.mp he with ⟨v, hv, rfl⟩
  have hvw := (mem_availCandidates.mp (mem_of_firstInPerm_eq_some hv)).1
  let w := cfg.curMap (parent ⟨cfg.treeIdx, hrun.2.1⟩ ⟨cfg.curFilled - 1, by omega⟩)
  by_cases hG : G.Adj w v
  · rw [greedyEmbedStep_of_adj G parent roots perm hrun hv hG, greedyEmbedOnFound_revealed]
    exact (adj_sup_fromEdgeSet_singleton cfg.revealed hvw.symm).mpr (Or.inr rfl)
  · rw [greedyEmbedStep_of_not_adj G parent roots perm hrun hv hG]
    exact (adj_sup_fromEdgeSet_singleton cfg.revealed hvw.symm).mpr (Or.inr rfl)

private lemma greedyEmbedRunPrefix_eq_of_agree {n t M N : ℕ} (G₁ G₂ : SimpleGraph (Fin n))
    (parent : Fin M → Fin (t - 1) → Fin t) (roots : Fin (N + 1) → Fin n)
    (perms₁ perms₂ : Fin N → Equiv.Perm (Fin n)) {k : ℕ} (hk : k ≤ N)
    (hp : ∀ j : Fin N, j.val < k → perms₁ j = perms₂ j)
    (hG : ∀ e ∈ (greedyEmbedRunPrefix G₁ parent roots perms₁ k).revealed.edgeSet,
      e ∈ G₁.edgeSet ↔ e ∈ G₂.edgeSet) :
    ∀ m ≤ k, greedyEmbedRunPrefix G₁ parent roots perms₁ m =
      greedyEmbedRunPrefix G₂ parent roots perms₂ m := by
  intro m hm
  induction m with
  | zero => simp
  | succ m ih =>
    have hm_lt : m < N := lt_of_lt_of_le hm hk
    have hm_cfg := ih (Nat.le_of_succ_le hm)
    rw [greedyEmbedRunPrefix_succ G₁ parent roots perms₁ hm_lt,
      greedyEmbedRunPrefix_succ G₂ parent roots perms₂ hm_lt, hm_cfg, hp ⟨m, hm_lt⟩ hm]
    set cfg := greedyEmbedRunPrefix G₂ parent roots perms₂ m
    by_cases hrun : cfg.failed = false ∧ cfg.treeIdx < M ∧ 1 ≤ cfg.curFilled ∧ cfg.curFilled < t
    · cases hpick : firstInPerm (perms₂ ⟨m, hm_lt⟩) _ with
      | none =>
        rw [greedyEmbedStep_of_none G₁ _ _ _ hrun hpick,
          greedyEmbedStep_of_none G₂ _ _ _ hrun hpick]
      | some v =>
        set w := cfg.curMap (parent ⟨cfg.treeIdx, hrun.2.1⟩ ⟨cfg.curFilled - 1, by omega⟩)
        have hstep_opt : stepPairOpt parent (perms₁ ⟨m, hm_lt⟩)
            (greedyEmbedRunPrefix G₁ parent roots perms₁ m) = some s(w, v) := by
          rw [hm_cfg, hp ⟨m, hm_lt⟩ hm, stepPairOpt]
          simp only [hrun, and_self, ↓reduceDIte]; dsimp only [w]; rw [hpick]; rfl
        have hmem := greedyEmbedStep_pair_mem_revealed G₁ parent roots (perms₁ ⟨m, hm_lt⟩)
          (greedyEmbedRunPrefix G₁ parent roots perms₁ m) hstep_opt
        rw [← greedyEmbedRunPrefix_succ G₁ parent roots perms₁ hm_lt] at hmem
        have hadj_iff : G₁.Adj w v ↔ G₂.Adj w v := by
          simpa only [mem_edgeSet] using
            hG s(w, v) (greedyEmbedRunPrefix_revealed_mono G₁ parent roots perms₁ hm hk hmem)
        by_cases hG1 : G₁.Adj w v
        · rw [greedyEmbedStep_of_adj G₁ _ _ _ hrun hpick hG1,
            greedyEmbedStep_of_adj G₂ _ _ _ hrun hpick (hadj_iff.mp hG1)]
        · rw [greedyEmbedStep_of_not_adj G₁ _ _ _ hrun hpick hG1,
            greedyEmbedStep_of_not_adj G₂ _ _ _ hrun hpick fun h ↦ hG1 (hadj_iff.mpr h)]
    · rw [greedyEmbedStep_of_not_run G₁ _ _ _ hrun, greedyEmbedStep_of_not_run G₂ _ _ _ hrun]

/-- Deferred-decisions product probability space on
`SimpleGraph (Fin n) × (Fin (N + 1) → Fin n) × (Fin N → Equiv.Perm (Fin n))`:
an Erdős–Rényi random graph `G(Fin n, p)`, `N + 1` independent uniform root choices, and `N`
independent uniform vertex-ordering permutations. -/
noncomputable def greedyEmbedMeasure (n N : ℕ) (p : unitInterval) :
    Measure (SimpleGraph (Fin n) × (Fin (N + 1) → Fin n) × (Fin N → Equiv.Perm (Fin n))) :=
  G(Fin n, p).prod
    ((Measure.pi fun _ : Fin (N + 1) ↦ uniformOn (Set.univ : Set (Fin n))).prod
      (Measure.pi fun _ : Fin N ↦ uniformOn (Set.univ : Set (Equiv.Perm (Fin n)))))

/-- Definitional unfolding of `greedyEmbedMeasure`. -/
theorem greedyEmbedMeasure_def (n N : ℕ) (p : unitInterval) :
    greedyEmbedMeasure n N p =
      G(Fin n, p).prod
        ((Measure.pi fun _ : Fin (N + 1) ↦ uniformOn (Set.univ : Set (Fin n))).prod
          (Measure.pi fun _ : Fin N ↦ uniformOn (Set.univ : Set (Equiv.Perm (Fin n))))) := by
  rw [greedyEmbedMeasure]

instance instIsProbabilityMeasureGreedyEmbedMeasure (n N : ℕ) [NeZero n] (p : unitInterval) :
    IsProbabilityMeasure (greedyEmbedMeasure n N p) := by
  rw [greedyEmbedMeasure_def]; infer_instance

/-- The graph coordinate under `greedyEmbedMeasure n N p` has exact law `G(Fin n, p)`. -/
theorem hasLaw_fst_greedyEmbedMeasure (n N : ℕ) [NeZero n] (p : unitInterval) :
    HasLaw (Prod.fst : SimpleGraph (Fin n) × (Fin (N + 1) → Fin n) ×
      (Fin N → Equiv.Perm (Fin n)) → SimpleGraph (Fin n)) G(Fin n, p)
      (greedyEmbedMeasure n N p) where
  aemeasurable := measurable_fst.aemeasurable
  map_eq := by rw [← Measure.fst, greedyEmbedMeasure_def, Measure.fst_prod]

/-- Root selection probability `1 / n` in `unitInterval` when `NeZero n`. -/
noncomputable def rootProb (n : ℕ) [NeZero n] : unitInterval :=
  ⟨(n : ℝ)⁻¹, inv_nonneg.mpr (Nat.cast_nonneg n),
    inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne n)))⟩

@[simp]
theorem coe_rootProb (n : ℕ) [NeZero n] : (rootProb n : ℝ) = (n : ℝ)⁻¹ := by rw [rootProb]

private lemma map_indicator_uniformOn_univ {n : ℕ} [NeZero n] (v : Fin n) :
    (uniformOn (Set.univ : Set (Fin n))).map (fun u : Fin n ↦ if u = v then (1 : ℕ) else 0) =
      Ber((1 : ℕ), 0, rootProb n) := by
  refine Measure.ext_of_measureReal_singleton fun k ↦ ?_
  rw [map_measureReal_apply (measurable_of_finite _) (measurableSet_singleton k)]
  have hpre : ((fun u : Fin n ↦ if u = v then (1 : ℕ) else 0) ⁻¹' {k}) =
      ((Finset.univ.filter fun u : Fin n ↦ (if u = v then (1 : ℕ) else 0) = k) :
        Set (Fin n)) := by ext u; simp
  rw [hpre, Finset.uniformOn_univ_real_finset, Fintype.card_fin,
    bernoulliMeasure_real_apply _ (measurableSet_singleton k)]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  rcases k with _ | _ | k
  · have hfilt : (Finset.univ.filter fun u : Fin n ↦ (if u = v then (1 : ℕ) else 0) = 0) =
        Finset.univ.erase v := by ext u; by_cases huv : u = v <;> simp [Finset.mem_erase, huv]
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (Nat.pos_of_ne_zero (NeZero.ne n)), Nat.cast_one, sub_div, div_self hn_pos.ne',
      one_div]
    simp [unitInterval.symm, rootProb]
  · have hfilt : (Finset.univ.filter fun u : Fin n ↦ (if u = v then (1 : ℕ) else 0) = 1) =
        {v} := by ext u; by_cases huv : u = v <;> simp [huv]
    rw [hfilt, Finset.card_singleton, Nat.cast_one, one_div]; simp [rootProb]
  · have hfilt : (Finset.univ.filter fun u : Fin n ↦ (if u = v then (1 : ℕ) else 0) = k + 2) =
        ∅ := by ext u; by_cases huv : u = v <;> simp [huv]
    rw [hfilt, Finset.card_empty, Nat.cast_zero, zero_div]; simp

/-- For any `b ≤ N + 1` and fixed vertex `v`, the number of times `v` appears among the first `b`
root choices `roots 0, ..., roots (b - 1)` has exact binomial law `Bin(b, 1 / n)`. -/
theorem hasLaw_rootPicks_binomial {n N b : ℕ} [NeZero n] (p : unitInterval) (hb : b ≤ N + 1)
    (v : Fin n) :
    HasLaw (fun ω : SimpleGraph (Fin n) × (Fin (N + 1) → Fin n) ×
        (Fin N → Equiv.Perm (Fin n)) ↦
      ∑ i : Fin b, if ω.2.1 ⟨i.val, by omega⟩ = v then 1 else 0)
      Bin(b, rootProb n) (greedyEmbedMeasure n N p) where
  aemeasurable := (Measurable.of_discrete).aemeasurable
  map_eq := by
    let f₁ : SimpleGraph (Fin n) × (Fin (N + 1) → Fin n) × (Fin N → Equiv.Perm (Fin n)) →
        (Fin (N + 1) → Fin n) := Prod.fst ∘ Prod.snd
    let emb : Fin b ↪ Fin (N + 1) :=
      ⟨fun i ↦ ⟨i.val, by omega⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
    let f₃ : (Fin b → Fin n) → (Fin b → ℕ) := fun r i ↦ if r i = v then 1 else 0
    have hm₁ : MeasurePreserving f₁ (greedyEmbedMeasure n N p)
        (Measure.pi fun _ : Fin (N + 1) ↦ uniformOn (Set.univ : Set (Fin n))) :=
      ⟨measurable_fst.comp measurable_snd, by
        rw [← Measure.map_map measurable_fst measurable_snd, ← Measure.snd, greedyEmbedMeasure_def,
          Measure.snd_prod, ← Measure.fst, Measure.fst_prod]⟩
    have hm₂ := TauCeti.measurePreserving_pi_comp_embedding
      (fun _ : Fin (N + 1) ↦ uniformOn (Set.univ : Set (Fin n))) emb
    have hmap₃ : (Measure.pi fun _ : Fin b ↦ uniformOn (Set.univ : Set (Fin n))).map f₃ =
        Measure.pi fun _ : Fin b ↦ Ber((1 : ℕ), 0, rootProb n) := by
      rw [Measure.pi_map_pi (f := fun (_ : Fin b) (u : Fin n) ↦ if u = v then (1 : ℕ) else 0)
        fun _ ↦ (measurable_of_finite _).aemeasurable]
      congr 1; funext _; exact map_indicator_uniformOn_univ v
    have hlaw₄ := hasLaw_sum_pi_bernoulliMeasure (Fin b) (rootProb n)
    rw [Fintype.card_fin] at hlaw₄
    change ((greedyEmbedMeasure n N p).map
      ((fun x : Fin b → ℕ ↦ ∑ i : Fin b, x i) ∘ f₃ ∘ (fun r i ↦ r (emb i)) ∘ f₁)) = _
    rw [← Measure.map_map (Measurable.of_discrete) (measurable_of_finite _),
      ← Measure.map_map (measurable_of_finite _) (measurable_of_finite _),
      ← Measure.map_map (measurable_of_finite _) (measurable_fst.comp measurable_snd),
      hm₁.map_eq, hm₂.map_eq, hmap₃, hlaw₄.map_eq]

/-- Truncated stochastic upper bound for `rootPicks v` under `greedyEmbedMeasure n N p`: whenever
`treeIdx < b` (or `treeIdx = M ≤ b`), the probability that `R ≤ rootPicks v` is at most the
`Bin(b, 1 / n)` upper-tail probability. -/
theorem measureReal_rootPicks_ge_le_binomial {n t M N b : ℕ} [NeZero n] (p : unitInterval)
    (T : Fin M → SimpleGraph (Fin t)) (parent : Fin M → Fin (t - 1) → Fin t)
    (ht : 2 ≤ t) (hparent : ∀ m : Fin M, ∀ c : Fin (t - 1), (parent m c).val ≤ c.val)
    (hadj : ∀ m : Fin M, ∀ i j : Fin t, i.val < j.val →
      ((T m).Adj i j ↔ ∃ _ : 0 < j.val, i = parent m ⟨j.val - 1, by omega⟩))
    (hb : b ≤ N + 1) (v : Fin n) (R : ℝ) :
    (greedyEmbedMeasure n N p).real {ω |
        let cfg := greedyEmbedRun ω.1 parent ω.2.1 ω.2.2
        (cfg.treeIdx < b ∨ (cfg.treeIdx = M ∧ M ≤ b)) ∧ R ≤ (cfg.rootPicks v : ℝ)} ≤
      Bin(b, rootProb n).real {k : ℕ | R ≤ (k : ℝ)} := by
  have hlaw := hasLaw_rootPicks_binomial (N := N) p hb v
  rw [← hlaw.measureReal_eq (p := fun k : ℕ ↦ R ≤ (k : ℝ))
    (DiscreteMeasurableSpace.forall_measurableSet _)]
  exact measureReal_mono fun ω hω ↦ hω.2.trans (Nat.cast_le.mpr
    (greedyEmbedRun_rootPicks_le_count ω.1 T parent ω.2.1 ω.2.2 ht hparent hadj hb hω.1 v))

private noncomputable def deleteEdge {n : ℕ} (G : SimpleGraph (Fin n)) (e : Sym2 (Fin n)) :
    SimpleGraph (Fin n) := SimpleGraph.fromEdgeSet (G.edgeSet \ {e})

private noncomputable def insertEdge {n : ℕ} (G : SimpleGraph (Fin n)) (e : Sym2 (Fin n)) :
    SimpleGraph (Fin n) := SimpleGraph.fromEdgeSet (insert e G.edgeSet)

private noncomputable def toggleEdge {n : ℕ} (G : SimpleGraph (Fin n)) (e : Sym2 (Fin n)) :
    SimpleGraph (Fin n) := SimpleGraph.fromEdgeSet (symmDiff G.edgeSet {e})

private lemma edgeSet_deleteEdge {n : ℕ} (G : SimpleGraph (Fin n)) (e : Sym2 (Fin n)) :
    (deleteEdge G e).edgeSet = G.edgeSet \ {e} := by
  ext e'; induction e' using Sym2.inductionOn with
  | _ x y => simp [deleteEdge, SimpleGraph.mem_edgeSet]

private lemma edgeSet_insertEdge {n : ℕ} (G : SimpleGraph (Fin n)) {e : Sym2 (Fin n)}
    (hnd : ¬ e.IsDiag) : (insertEdge G e).edgeSet = insert e G.edgeSet := by
  ext e'; induction e' using Sym2.inductionOn with
  | _ x y =>
    simp only [insertEdge, mem_edgeSet, fromEdgeSet_adj, Set.mem_insert_iff, ne_eq]
    refine ⟨And.left, fun h ↦ ⟨h, fun hxy ↦ ?_⟩⟩
    subst hxy
    rcases h with he | hG
    · exact hnd (by rw [← he]; simp)
    · exact hG.ne rfl

private lemma edgeSet_toggleEdge {n : ℕ} (G : SimpleGraph (Fin n)) {e : Sym2 (Fin n)}
    (hnd : ¬ e.IsDiag) : (toggleEdge G e).edgeSet = symmDiff G.edgeSet {e} := by
  ext e'; induction e' using Sym2.inductionOn with
  | _ x y =>
    simp only [toggleEdge, mem_edgeSet, fromEdgeSet_adj, Set.mem_symmDiff, Set.mem_singleton_iff,
      ne_eq]
    refine ⟨And.left, fun h ↦ ⟨h, fun hxy ↦ ?_⟩⟩
    subst hxy
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact h1.ne rfl
    · exact hnd (by rw [← h1]; simp)

private lemma toggleEdge_self {n : ℕ} (G : SimpleGraph (Fin n)) {e : Sym2 (Fin n)}
    (hnd : ¬ e.IsDiag) : toggleEdge (toggleEdge G e) e = G := by
  apply edgeSet_injective
  rw [edgeSet_toggleEdge _ hnd, edgeSet_toggleEdge _ hnd, symmDiff_symmDiff_cancel_right]

private lemma delete_insert_of_toggle {n : ℕ} (G : SimpleGraph (Fin n)) {e : Sym2 (Fin n)}
    (hnd : ¬ e.IsDiag) :
    deleteEdge (toggleEdge G e) e = deleteEdge G e ∧
      insertEdge (toggleEdge G e) e = insertEdge G e := by
  constructor <;> apply edgeSet_injective
  · rw [edgeSet_deleteEdge, edgeSet_deleteEdge, edgeSet_toggleEdge _ hnd]
    ext x; simp [symmDiff_def]; tauto
  · rw [edgeSet_insertEdge _ hnd, edgeSet_insertEdge _ hnd, edgeSet_toggleEdge _ hnd]
    ext x; simp [symmDiff_def]; tauto

private lemma graph_eq_of_edge_mem {n : ℕ} (G : SimpleGraph (Fin n)) {e : Sym2 (Fin n)}
    (hnd : ¬ e.IsDiag) :
    (e ∈ G.edgeSet → G = insertEdge G e ∧ toggleEdge G e = deleteEdge G e) ∧
    (e ∉ G.edgeSet → G = deleteEdge G e ∧ toggleEdge G e = insertEdge G e) := by
  refine ⟨fun hm ↦ ⟨edgeSet_injective ?_, edgeSet_injective ?_⟩,
    fun hnm ↦ ⟨edgeSet_injective ?_, edgeSet_injective ?_⟩⟩
  · rw [edgeSet_insertEdge _ hnd]; ext x; simp [hm]
  · rw [edgeSet_toggleEdge _ hnd, edgeSet_deleteEdge]; ext x; simp [symmDiff_def, hm]
  · rw [edgeSet_deleteEdge]; ext x; simp [hnm]
  · rw [edgeSet_toggleEdge _ hnd, edgeSet_insertEdge _ hnd]; ext x; simp [symmDiff_def, hnm]

private lemma expect_toggle_eq {n : ℕ} (p : unitInterval)
    (optPair : SimpleGraph (Fin n) → Option (Sym2 (Fin n)))
    (hnd : ∀ G e, optPair G = some e → ¬ e.IsDiag)
    (hinv : ∀ G e, optPair G = some e → optPair (toggleEdge G e) = some e)
    (f : SimpleGraph (Fin n) → ℝ) :
    ∫ G, f G ∂G(Fin n, p) =
      ∫ G, (match optPair G with
        | none => f G
        | some e => (p : ℝ) * f (insertEdge G e) + (1 - (p : ℝ)) * f (deleteEdge G e))
        ∂G(Fin n, p) := by
  let τ : SimpleGraph (Fin n) → SimpleGraph (Fin n) := fun G ↦
    match optPair G with | none => G | some e => toggleEdge G e
  have hτ_inv : Function.Involutive τ := fun G ↦ by
    cases hop : optPair G with
    | none => simp only [τ, hop]
    | some e =>
      have h1 : τ G = toggleEdge G e := by dsimp only [τ]; rw [hop]
      rw [h1]; dsimp only [τ]; rw [hinv G e hop]; exact toggleEdge_self G (hnd G e hop)
  let g : SimpleGraph (Fin n) → ℝ := fun G ↦
    match optPair G with
    | none => f G
    | some e => (p : ℝ) * f (insertEdge G e) + (1 - (p : ℝ)) * f (deleteEdge G e)
  rw [← inhomogeneousRandomMeasure_const_eq_binomialRandom,
    integral_inhomogeneousRandomMeasure, integral_inhomogeneousRandomMeasure]
  let w : SimpleGraph (Fin n) → ℝ := fun G ↦ inhomogeneousWeight (fun _ ↦ p) G
  have hsum_inv : ∑ G : SimpleGraph (Fin n), w (τ G) * f (τ G) =
      ∑ G : SimpleGraph (Fin n), w G * f G := Fintype.sum_equiv hτ_inv.toPerm _ _ fun _ ↦ rfl
  have hpair : ∀ G : SimpleGraph (Fin n),
      w G * f G + w (τ G) * f (τ G) = w G * g G + w (τ G) * g (τ G) := fun G ↦ by
    cases hop : optPair G with
    | none =>
      have hτG : τ G = G := by dsimp only [τ]; rw [hop]
      have hgG : g G = f G := by dsimp only [g]; rw [hop]
      rw [hτG, hgG]
    | some e =>
      have he_nd := hnd G e hop
      have hτG : τ G = toggleEdge G e := by dsimp only [τ]; rw [hop]
      have hgG : g G = (p : ℝ) * f (insertEdge G e) + (1 - (p : ℝ)) * f (deleteEdge G e) := by
        dsimp only [g]; rw [hop]
      have hgτ : g (toggleEdge G e) =
          (p : ℝ) * f (insertEdge (toggleEdge G e) e) +
            (1 - (p : ℝ)) * f (deleteEdge (toggleEdge G e) e) := by
        dsimp only [g]; rw [hinv G e hop]
      have hdi := delete_insert_of_toggle G he_nd
      rw [hτG, hgG, hgτ, hdi.1, hdi.2]
      set W : ℝ := ∏ e' ∈ (nonDiagSym2Finset (Fin n)).erase e,
        if e' ∈ G.edgeSet then (p : ℝ) else 1 - (p : ℝ)
      have he_mem : e ∈ nonDiagSym2Finset (Fin n) := mem_nonDiagSym2Finset_iff.mpr he_nd
      have hwG : w G = (if e ∈ G.edgeSet then (p : ℝ) else 1 - (p : ℝ)) * W := by
        dsimp only [w]; rw [inhomogeneousWeight_def, ← Finset.mul_prod_erase _ _ he_mem]
      have hwτ : w (toggleEdge G e) =
          (if e ∈ (toggleEdge G e).edgeSet then (p : ℝ) else 1 - (p : ℝ)) * W := by
        dsimp only [w]; rw [inhomogeneousWeight_def, ← Finset.mul_prod_erase _ _ he_mem]
        congr 1; refine Finset.prod_congr rfl fun e' he' ↦ ?_
        have hne : e' ≠ e := (Finset.mem_erase.mp he').1
        have heff : e' ∈ (toggleEdge G e).edgeSet ↔ e' ∈ G.edgeSet := by
          rw [edgeSet_toggleEdge _ he_nd]; simp [symmDiff_def, hne]
        simp only [heff]
      have hmem_τ : e ∈ (toggleEdge G e).edgeSet ↔ e ∉ G.edgeSet := by
        rw [edgeSet_toggleEdge _ he_nd]; simp [symmDiff_def]
      by_cases heG : e ∈ G.edgeSet
      · obtain ⟨hG1, hG0⟩ := (graph_eq_of_edge_mem G he_nd).1 heG
        have hnot : e ∉ (toggleEdge G e).edgeSet := fun h ↦ hmem_τ.mp h heG
        rw [hwG, hwτ, congrArg f hG1, congrArg f hG0]; simp only [heG, hnot, ↓reduceIte]; ring
      · obtain ⟨hG0, hG1⟩ := (graph_eq_of_edge_mem G he_nd).2 heG
        have hyes : e ∈ (toggleEdge G e).edgeSet := hmem_τ.mpr heG
        rw [hwG, hwτ, congrArg f hG0, congrArg f hG1]; simp only [heG, hyes, ↓reduceIte]; ring
  have hsum_g : ∑ G : SimpleGraph (Fin n), w (τ G) * g (τ G) =
      ∑ G : SimpleGraph (Fin n), w G * g G := Fintype.sum_equiv hτ_inv.toPerm _ _ fun _ ↦ rfl
  have h2 : 2 * ∑ G : SimpleGraph (Fin n), w G * f G =
      2 * ∑ G : SimpleGraph (Fin n), w G * g G := by
    calc
      2 * ∑ G : SimpleGraph (Fin n), w G * f G
          = ∑ G, w G * f G + ∑ G, w (τ G) * f (τ G) := by rw [hsum_inv, two_mul]
      _ = ∑ G, (w G * f G + w (τ G) * f (τ G)) := (Finset.sum_add_distrib).symm
      _ = ∑ G, (w G * g G + w (τ G) * g (τ G)) := Finset.sum_congr rfl fun G _ ↦ hpair G
      _ = ∑ G, w G * g G + ∑ G, w (τ G) * g (τ G) := Finset.sum_add_distrib
      _ = 2 * ∑ G : SimpleGraph (Fin n), w G * g G := by rw [hsum_g, two_mul]
  linarith

private noncomputable def fallbackEdgeOpt {n : ℕ} (used : Finset (Sym2 (Fin n))) :
    Option (Sym2 (Fin n)) :=
  if h : (nonDiagSym2Finset (Fin n) \ used).Nonempty then some h.choose else none

private noncomputable def paddedStepPair {n t M : ℕ} (parent : Fin M → Fin (t - 1) → Fin t)
    (perm : Equiv.Perm (Fin n)) (cfg : GreedyEmbedConfig n t) (used : Finset (Sym2 (Fin n))) :
    Option (Sym2 (Fin n)) :=
  match stepPairOpt parent perm cfg with
  | some e => if e ∈ used then fallbackEdgeOpt used else some e
  | none => fallbackEdgeOpt used

private noncomputable def paddedState {n t M N : ℕ} (G : SimpleGraph (Fin n))
    (parent : Fin M → Fin (t - 1) → Fin t) (roots : Fin (N + 1) → Fin n)
    (perms : Fin N → Equiv.Perm (Fin n)) : ℕ → Finset (Sym2 (Fin n)) × ℕ
  | 0 => (∅, 0)
  | k + 1 =>
    let st := paddedState G parent roots perms k
    if hk : k < N then
      let cfg := greedyEmbedRunPrefix G parent roots perms k
      match paddedStepPair parent (perms ⟨k, hk⟩) cfg st.1 with
      | some e => (insert e st.1, st.2 + if e ∈ G.edgeSet then 1 else 0)
      | none => st
    else st

private lemma paddedState_succ_of_some {n t M N : ℕ} (G : SimpleGraph (Fin n))
    (parent : Fin M → Fin (t - 1) → Fin t) (roots : Fin (N + 1) → Fin n)
    (perms : Fin N → Equiv.Perm (Fin n)) {k : ℕ} (hk : k < N) {e : Sym2 (Fin n)}
    (he : paddedStepPair parent (perms ⟨k, hk⟩) (greedyEmbedRunPrefix G parent roots perms k)
      (paddedState G parent roots perms k).1 = some e) :
    paddedState G parent roots perms (k + 1) =
      (insert e (paddedState G parent roots perms k).1,
        (paddedState G parent roots perms k).2 + if e ∈ G.edgeSet then 1 else 0) := by
  rw [paddedState]; simp only [hk, ↓reduceDIte, he]

/-- Padded `N`-step found-edge count, continuing with unused non-diagonal pairs after `GREEDY_EMBED`
halts so that when `N ≤ n.choose 2` the count has exact law `Bin(N, p)`. -/
noncomputable def paddedFoundCount {n t M N : ℕ} (G : SimpleGraph (Fin n))
    (parent : Fin M → Fin (t - 1) → Fin t) (roots : Fin (N + 1) → Fin n)
    (perms : Fin N → Equiv.Perm (Fin n)) : ℕ :=
  (paddedState G parent roots perms N).2

private lemma revealed_ncard_eq_or_inactive {n t M N : ℕ} (G : SimpleGraph (Fin n))
    (parent : Fin M → Fin (t - 1) → Fin t) (roots : Fin (N + 1) → Fin n)
    (perms : Fin N → Equiv.Perm (Fin n)) :
    ∀ k ≤ N,
      let cfg := greedyEmbedRunPrefix G parent roots perms k
      cfg.revealed.edgeSet.ncard = k ∨
        ¬ (cfg.failed = false ∧ cfg.treeIdx < M ∧ 1 ≤ cfg.curFilled ∧ cfg.curFilled < t)
  | 0, _ => Or.inl (by simp [greedyEmbedRunPrefix_zero, greedyEmbedInit_def])
  | k + 1, hk => by
    have hk_lt : k < N := hk
    rcases revealed_ncard_eq_or_inactive G parent roots perms k (Nat.le_of_succ_le hk) with
      hcard | hinact
    · set cfg := greedyEmbedRunPrefix G parent roots perms k
      rw [greedyEmbedRunPrefix_succ G parent roots perms hk_lt]
      by_cases hrun : cfg.failed = false ∧ cfg.treeIdx < M ∧ 1 ≤ cfg.curFilled ∧ cfg.curFilled < t
      · cases hpick : firstInPerm (perms ⟨k, hk_lt⟩) _ with
        | none => rw [greedyEmbedStep_of_none G parent roots _ hrun hpick]; exact Or.inr (by simp)
        | some v =>
          set w := cfg.curMap (parent ⟨cfg.treeIdx, hrun.2.1⟩ ⟨cfg.curFilled - 1, by omega⟩)
          have hv := mem_availCandidates.mp (mem_of_firstInPerm_eq_some hpick)
          have hnc : (cfg.revealed ⊔ SimpleGraph.fromEdgeSet {s(w, v)}).edgeSet.ncard = k + 1 := by
            rw [ncard_edgeSet_sup_fromEdgeSet_singleton cfg.revealed hv.1.symm hv.2.1, hcard]
          by_cases hG : G.Adj w v
          · dsimp only
            rw [greedyEmbedStep_of_adj G parent roots _ hrun hpick hG, greedyEmbedOnFound_revealed]
            exact Or.inl hnc
          · dsimp only
            rw [greedyEmbedStep_of_not_adj G parent roots _ hrun hpick hG]; exact Or.inl hnc
      · rw [greedyEmbedStep_of_not_run G parent roots _ hrun]; exact Or.inr hrun
    · rw [greedyEmbedRunPrefix_succ G parent roots perms hk_lt,
        greedyEmbedStep_of_not_run G parent roots _ hinact]
      exact Or.inr hinact

private structure PaddedInv {n t M N : ℕ} (G : SimpleGraph (Fin n))
    (parent : Fin M → Fin (t - 1) → Fin t) (roots : Fin (N + 1) → Fin n)
    (perms : Fin N → Equiv.Perm (Fin n)) (k : ℕ) : Prop where
  used_sub : (paddedState G parent roots perms k).1 ⊆ nonDiagSym2Finset (Fin n)
  used_card : (paddedState G parent roots perms k).1.card = k
  rev_sub : (greedyEmbedRunPrefix G parent roots perms k).revealed.edgeSet ⊆
    ((paddedState G parent roots perms k).1 : Set (Sym2 (Fin n)))
  found_le : (greedyEmbedRunPrefix G parent roots perms k).found.edgeSet.ncard ≤
    (paddedState G parent roots perms k).2
  active_eq :
    (greedyEmbedRunPrefix G parent roots perms k).revealed.edgeSet.ncard = k →
    ((paddedState G parent roots perms k).1 : Set (Sym2 (Fin n))) =
      (greedyEmbedRunPrefix G parent roots perms k).revealed.edgeSet ∧
    (paddedState G parent roots perms k).2 =
      (greedyEmbedRunPrefix G parent roots perms k).found.edgeSet.ncard

private lemma paddedStepPair_some_of_lt {n t M : ℕ} {parent : Fin M → Fin (t - 1) → Fin t}
    {perm : Equiv.Perm (Fin n)} {cfg : GreedyEmbedConfig n t} {used : Finset (Sym2 (Fin n))}
    (hused_sub : used ⊆ nonDiagSym2Finset (Fin n)) (hlt : used.card < n.choose 2) :
    ∃ e, paddedStepPair parent perm cfg used = some e ∧ ¬ e.IsDiag ∧ e ∉ used := by
  have hne : (nonDiagSym2Finset (Fin n) \ used).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_eq_left.mpr hused_sub,
      card_nonDiagSym2Finset, Fintype.card_fin]
    omega
  have hfb : fallbackEdgeOpt used = some hne.choose := by
    rw [fallbackEdgeOpt]; simp only [hne, ↓reduceDIte]
  have hfb_mem := Finset.mem_sdiff.mp hne.choose_spec
  rw [paddedStepPair]
  cases hopt : stepPairOpt parent perm cfg with
  | none => exact ⟨_, hfb, mem_nonDiagSym2Finset_iff.mp hfb_mem.1, hfb_mem.2⟩
  | some e =>
    by_cases heu : e ∈ used
    · simp only [heu, ↓reduceIte]; exact ⟨_, hfb, mem_nonDiagSym2Finset_iff.mp hfb_mem.1, hfb_mem.2⟩
    · simp only [heu, ↓reduceIte]; exact ⟨e, rfl, (stepPairOpt_props hopt).1, heu⟩

private lemma paddedInv_of_le {n t M N : ℕ} (G : SimpleGraph (Fin n))
    (T : Fin M → SimpleGraph (Fin t)) (parent : Fin M → Fin (t - 1) → Fin t)
    (roots : Fin (N + 1) → Fin n) (perms : Fin N → Equiv.Perm (Fin n))
    (ht : 2 ≤ t) (hparent : ∀ m : Fin M, ∀ c : Fin (t - 1), (parent m c).val ≤ c.val)
    (hadj : ∀ m : Fin M, ∀ i j : Fin t, i.val < j.val →
      ((T m).Adj i j ↔ ∃ _ : 0 < j.val, i = parent m ⟨j.val - 1, by omega⟩))
    (hN : N ≤ n.choose 2) :
    ∀ k ≤ N, PaddedInv G parent roots perms k
  | 0, _ =>
    { used_sub := Finset.empty_subset _
      used_card := rfl
      rev_sub := fun e he ↦ by simp [greedyEmbedRunPrefix_zero, greedyEmbedInit_def] at he
      found_le := by simp [greedyEmbedRunPrefix_zero, greedyEmbedInit_def]
      active_eq := fun _ ↦ by
        simp [paddedState, greedyEmbedRunPrefix_zero, greedyEmbedInit_def] }
  | k + 1, hk => by
    have hk_lt : k < N := hk
    have ih := paddedInv_of_le G T parent roots perms ht hparent hadj hN k (Nat.le_of_succ_le hk)
    obtain ⟨e, he_eq, he_nd, he_nused⟩ := paddedStepPair_some_of_lt (parent := parent)
      (perm := perms ⟨k, hk_lt⟩) (cfg := greedyEmbedRunPrefix G parent roots perms k)
      ih.used_sub (by rw [ih.used_card]; omega)
    have hst := paddedState_succ_of_some G parent roots perms hk_lt he_eq
    have hinv_k :=
      greedyEmbedRunPrefix_curFilled_and_found G T parent roots perms ht hparent hadj
        (Nat.le_of_succ_le hk)
    have h_or := revealed_ncard_eq_or_inactive G parent roots perms k (Nat.le_of_succ_le hk)
    have hsub : (paddedState G parent roots perms (k + 1)).1 ⊆ nonDiagSym2Finset (Fin n) := by
      rw [hst]
      exact Finset.insert_subset_iff.mpr ⟨mem_nonDiagSym2Finset_iff.mpr he_nd, ih.used_sub⟩
    have hcard_eq : (paddedState G parent roots perms (k + 1)).1.card = k + 1 := by
      rw [hst, Finset.card_insert_of_notMem he_nused, ih.used_card]
    let cfg := greedyEmbedRunPrefix G parent roots perms k
    by_cases hrun : cfg.failed = false ∧ cfg.treeIdx < M ∧ 1 ≤ cfg.curFilled ∧ cfg.curFilled < t
    · have hact_k : cfg.revealed.edgeSet.ncard = k := h_or.elim id fun h ↦ (h hrun).elim
      let w := cfg.curMap (parent ⟨cfg.treeIdx, hrun.2.1⟩ ⟨cfg.curFilled - 1, by omega⟩)
      cases hpick : firstInPerm (perms ⟨k, hk_lt⟩)
          (availCandidates w cfg.revealed cfg.curFilled cfg.curMap) with
      | none =>
        have hstep : greedyEmbedRunPrefix G parent roots perms (k + 1) =
            { cfg with failed := true } := by
          rw [greedyEmbedRunPrefix_succ G parent roots perms hk_lt]
          exact greedyEmbedStep_of_none G parent roots _ hrun hpick
        refine ⟨hsub, hcard_eq, hstep ▸ hst ▸ ih.rev_sub.trans (by simp),
          hstep ▸ hst ▸ ih.found_le.trans (Nat.le_add_right _ _), fun hc ↦ ?_⟩
        rw [hstep] at hc; have := hinv_k.2.2.2; dsimp only at hc; omega
      | some v =>
        have hv := mem_availCandidates.mp (mem_of_firstInPerm_eq_some hpick)
        have hopt : stepPairOpt parent (perms ⟨k, hk_lt⟩) cfg = some s(w, v) := by
          rw [stepPairOpt]; simp only [hrun, and_self, ↓reduceDIte]; dsimp only [w]; rw [hpick]; rfl
        have hswv_nused : s(w, v) ∉ (paddedState G parent roots perms k).1 := fun hm ↦
          (stepPairOpt_props hopt).2 ((ih.active_eq hact_k).1 ▸ hm)
        have he_swv : e = s(w, v) := by
          rw [paddedStepPair, hopt] at he_eq
          simp only [hswv_nused, ↓reduceIte, Option.some.injEq] at he_eq; exact he_eq.symm
        obtain ⟨h_eq1, h_eq2⟩ := ih.active_eq hact_k
        have hsub_sup : (cfg.revealed ⊔ SimpleGraph.fromEdgeSet {s(w, v)}).edgeSet ⊆
            ((insert e (paddedState G parent roots perms k).1 : Finset _) :
              Set (Sym2 (Fin n))) := by
          intro u hu
          rw [edgeSet_sup_fromEdgeSet_singleton cfg.revealed hv.1.symm, Set.mem_insert_iff] at hu
          rw [Finset.coe_insert, Set.mem_insert_iff]
          exact hu.imp (fun h ↦ h.trans he_swv.symm) (fun h ↦ ih.rev_sub h)
        have hins_eq : ((insert e (paddedState G parent roots perms k).1 : Finset _) :
            Set (Sym2 (Fin n))) = (cfg.revealed ⊔ SimpleGraph.fromEdgeSet {s(w, v)}).edgeSet := by
          rw [Finset.coe_insert, h_eq1,
            edgeSet_sup_fromEdgeSet_singleton cfg.revealed hv.1.symm, he_swv]
        have hnf_found : ¬ cfg.found.Adj w v := fun hf ↦ hv.2.1 (hinv_k.1 hf).2
        have hnc_found : (cfg.found ⊔ SimpleGraph.fromEdgeSet {s(w, v)}).edgeSet.ncard =
            cfg.found.edgeSet.ncard + 1 :=
          ncard_edgeSet_sup_fromEdgeSet_singleton cfg.found hv.1.symm hnf_found
        by_cases hG : G.Adj w v
        · have heG : e ∈ G.edgeSet := by rw [he_swv, mem_edgeSet]; exact hG
          have hstep : greedyEmbedRunPrefix G parent roots perms (k + 1) =
              greedyEmbedOnFound M roots cfg hrun.2.2.2 w v := by
            rw [greedyEmbedRunPrefix_succ G parent roots perms hk_lt]
            exact greedyEmbedStep_of_adj G parent roots _ hrun hpick hG
          refine ⟨hsub, hcard_eq, ?_, ?_, fun _ ↦ ?_⟩
          · rw [hstep, hst, greedyEmbedOnFound_revealed]; exact hsub_sup
          · rw [hstep, hst, greedyEmbedOnFound_found, hnc_found]
            dsimp only [cfg]; simp only [heG, ↓reduceIte]; exact Nat.add_le_add_right ih.found_le 1
          · rw [hstep, hst, greedyEmbedOnFound_revealed, greedyEmbedOnFound_found, hnc_found]
            exact ⟨hins_eq, by dsimp only [cfg]; simp [heG, h_eq2]⟩
        · have hneG : e ∉ G.edgeSet := by rw [he_swv, mem_edgeSet]; exact hG
          have hstep : greedyEmbedRunPrefix G parent roots perms (k + 1) =
              { cfg with
                revealed := cfg.revealed ⊔ SimpleGraph.fromEdgeSet {s(w, v)}
                revPlus := Function.update cfg.revPlus w (cfg.revPlus w + 1)
                revMinus := Function.update cfg.revMinus v (cfg.revMinus v + 1) } := by
            rw [greedyEmbedRunPrefix_succ G parent roots perms hk_lt]
            exact greedyEmbedStep_of_not_adj G parent roots _ hrun hpick hG
          refine ⟨hsub, hcard_eq, hstep ▸ hst ▸ hsub_sup, ?_, fun _ ↦ ?_⟩
          · rw [hstep, hst]; dsimp only [cfg]; simp only [hneG, ↓reduceIte, add_zero]
            exact ih.found_le
          · rw [hstep, hst]; exact ⟨hins_eq, by dsimp only [cfg]; simp [hneG, h_eq2]⟩
    · have hstep : greedyEmbedRunPrefix G parent roots perms (k + 1) = cfg := by
        rw [greedyEmbedRunPrefix_succ G parent roots perms hk_lt]
        exact greedyEmbedStep_of_not_run G parent roots _ hrun
      refine ⟨hsub, hcard_eq, hstep ▸ hst ▸ ih.rev_sub.trans (by simp),
        hstep ▸ hst ▸ ih.found_le.trans (Nat.le_add_right _ _), fun hc ↦ ?_⟩
      rw [hstep] at hc; dsimp only [cfg] at hc; have := hinv_k.2.2.2; omega

/-- The actual found-edge count `(greedyEmbedRun ...).found.edgeSet.ncard` is always at most
`paddedFoundCount`, with equality whenever all `N` steps revealed distinct pairs (in particular
whenever `¬ cfg.failed ∧ cfg.treeIdx < M`). -/
theorem greedyEmbedRun_found_le_paddedFoundCount {n t M N : ℕ} (G : SimpleGraph (Fin n))
    (T : Fin M → SimpleGraph (Fin t)) (parent : Fin M → Fin (t - 1) → Fin t)
    (roots : Fin (N + 1) → Fin n) (perms : Fin N → Equiv.Perm (Fin n)) (ht : 2 ≤ t)
    (hparent : ∀ m : Fin M, ∀ c : Fin (t - 1), (parent m c).val ≤ c.val)
    (hadj : ∀ m : Fin M, ∀ i j : Fin t, i.val < j.val →
      ((T m).Adj i j ↔ ∃ _ : 0 < j.val, i = parent m ⟨j.val - 1, by omega⟩))
    (hN : N ≤ n.choose 2) :
    let cfg := greedyEmbedRun G parent roots perms
    cfg.found.edgeSet.ncard ≤ paddedFoundCount G parent roots perms ∧
    (cfg.revealed.edgeSet.ncard = N →
      paddedFoundCount G parent roots perms = cfg.found.edgeSet.ncard) ∧
    (cfg.failed = false ∧ cfg.treeIdx < M →
      cfg.revealed.edgeSet.ncard = N ∧
      paddedFoundCount G parent roots perms = cfg.found.edgeSet.ncard) := by
  have hpi := paddedInv_of_le G T parent roots perms ht hparent hadj hN N le_rfl
  have hinv :=
    greedyEmbedRunPrefix_curFilled_and_found G T parent roots perms ht hparent hadj le_rfl
  have h_or := revealed_ncard_eq_or_inactive G parent roots perms N le_rfl
  rw [greedyEmbedRun_def, paddedFoundCount]
  refine ⟨hpi.found_le, fun hnc ↦ (hpi.active_eq hnc).2, fun ⟨hf, hM⟩ ↦ ?_⟩
  have hcf := hinv.2.2.1 hM
  have hnc : (greedyEmbedRunPrefix G parent roots perms N).revealed.edgeSet.ncard = N :=
    h_or.elim id fun h ↦ (h ⟨hf, hM, hcf.1, hcf.2⟩).elim
  exact ⟨hnc, (hpi.active_eq hnc).2⟩

private lemma paddedState_mono {n t M N : ℕ} (G : SimpleGraph (Fin n))
    (parent : Fin M → Fin (t - 1) → Fin t) (roots : Fin (N + 1) → Fin n)
    (perms : Fin N → Equiv.Perm (Fin n)) {j k : ℕ} (hjk : j ≤ k) :
    (paddedState G parent roots perms j).1 ⊆ (paddedState G parent roots perms k).1 := by
  induction k with
  | zero =>
    obtain rfl : j = 0 := by omega
    exact Finset.Subset.rfl
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hjk with rfl | hlt
    · exact Finset.Subset.rfl
    · have ih' := ih (Nat.lt_succ_iff.mp hlt)
      rw [paddedState]
      by_cases hk : k < N
      · simp only [hk, ↓reduceDIte]
        cases paddedStepPair _ _ _ _
        · exact ih'
        · exact ih'.trans (Finset.subset_insert _ _)
      · simp only [hk, ↓reduceDIte]; exact ih'

private lemma paddedState_eq_of_agree {n t M N : ℕ} (G₁ G₂ : SimpleGraph (Fin n))
    (T : Fin M → SimpleGraph (Fin t)) (parent : Fin M → Fin (t - 1) → Fin t)
    (roots : Fin (N + 1) → Fin n) (perms : Fin N → Equiv.Perm (Fin n))
    (ht : 2 ≤ t) (hparent : ∀ m : Fin M, ∀ c : Fin (t - 1), (parent m c).val ≤ c.val)
    (hadj : ∀ m : Fin M, ∀ i j : Fin t, i.val < j.val →
      ((T m).Adj i j ↔ ∃ _ : 0 < j.val, i = parent m ⟨j.val - 1, by omega⟩))
    (hN : N ≤ n.choose 2) {k : ℕ} (hk : k ≤ N)
    (hG : ∀ e ∈ (paddedState G₁ parent roots perms k).1, e ∈ G₁.edgeSet ↔ e ∈ G₂.edgeSet) :
    ∀ m ≤ k, paddedState G₁ parent roots perms m = paddedState G₂ parent roots perms m ∧
      greedyEmbedRunPrefix G₁ parent roots perms m =
        greedyEmbedRunPrefix G₂ parent roots perms m := by
  intro m hm
  have hpi := paddedInv_of_le G₁ T parent roots perms ht hparent hadj hN
  have hcfg_eq : ∀ r ≤ k, greedyEmbedRunPrefix G₁ parent roots perms r =
      greedyEmbedRunPrefix G₂ parent roots perms r := fun r hr ↦
    greedyEmbedRunPrefix_eq_of_agree G₁ G₂ parent roots perms perms (hr.trans hk)
      (fun _ _ ↦ rfl) (fun e he ↦ hG e (paddedState_mono G₁ parent roots perms hr
        ((hpi r (hr.trans hk)).rev_sub he))) r le_rfl
  refine ⟨?_, hcfg_eq m hm⟩
  induction m with
  | zero => simp [paddedState]
  | succ m ih =>
    have hm_le : m ≤ k := Nat.le_of_succ_le hm
    have hm_lt : m < N := lt_of_lt_of_le hm hk
    obtain ⟨e, he_eq, _, _⟩ := paddedStepPair_some_of_lt (parent := parent)
      (perm := perms ⟨m, hm_lt⟩) (cfg := greedyEmbedRunPrefix G₁ parent roots perms m)
      (hpi m (hm_le.trans hk)).used_sub (by rw [(hpi m (hm_le.trans hk)).used_card]; omega)
    have he_eq₂ : paddedStepPair parent (perms ⟨m, hm_lt⟩)
        (greedyEmbedRunPrefix G₂ parent roots perms m) (paddedState G₂ parent roots perms m).1 =
        some e := by rw [← hcfg_eq m hm_le, ← ih hm_le]; exact he_eq
    rw [paddedState_succ_of_some G₁ parent roots perms hm_lt he_eq,
      paddedState_succ_of_some G₂ parent roots perms hm_lt he_eq₂, ih hm_le]
    have he_mem_k : e ∈ (paddedState G₁ parent roots perms k).1 :=
      paddedState_mono G₁ parent roots perms hm
        (by rw [paddedState_succ_of_some G₁ parent roots perms hm_lt he_eq]; simp)
    simp only [hG e he_mem_k]

private lemma padded_prob_eq_binomial {n t M N : ℕ} (p : unitInterval)
    (T : Fin M → SimpleGraph (Fin t)) (parent : Fin M → Fin (t - 1) → Fin t)
    (roots : Fin (N + 1) → Fin n) (perms : Fin N → Equiv.Perm (Fin n))
    (ht : 2 ≤ t) (hparent : ∀ m : Fin M, ∀ c : Fin (t - 1), (parent m c).val ≤ c.val)
    (hadj : ∀ m : Fin M, ∀ i j : Fin t, i.val < j.val →
      ((T m).Adj i j ↔ ∃ _ : 0 < j.val, i = parent m ⟨j.val - 1, by omega⟩))
    (hN : N ≤ n.choose 2) :
    ∀ k ≤ N, ∀ j : ℕ,
      (G(Fin n, p)).real {G | (paddedState G parent roots perms k).2 = j} = Bin(k, p).real {j}
  | 0, _, j => by
    have hset : {G : SimpleGraph (Fin n) | (paddedState G parent roots perms 0).2 = j} =
        if 0 = j then Set.univ else ∅ := by ext G; simp [paddedState]
    rw [hset, binomial_zero]
    rcases eq_or_ne 0 j with rfl | hne <;> simp [*]
  | k + 1, hk, j => by
    have hk_lt : k < N := hk
    have ih := padded_prob_eq_binomial p T parent roots perms ht hparent hadj hN k
      (Nat.le_of_succ_le hk)
    have hpi := fun G ↦ paddedInv_of_le G T parent roots perms ht hparent hadj hN k
      (Nat.le_of_succ_le hk)
    let optPair : SimpleGraph (Fin n) → Option (Sym2 (Fin n)) := fun G ↦
      paddedStepPair parent (perms ⟨k, hk_lt⟩) (greedyEmbedRunPrefix G parent roots perms k)
        (paddedState G parent roots perms k).1
    have hopt_some : ∀ G, ∃ e, optPair G = some e ∧ ¬ e.IsDiag ∧
        e ∉ (paddedState G parent roots perms k).1 := fun G ↦
      paddedStepPair_some_of_lt (hpi G).used_sub (by rw [(hpi G).used_card]; omega)
    have h_agree : ∀ G₁ G₂ e, optPair G₁ = some e →
        (∀ x ∈ (paddedState G₁ parent roots perms k).1, x ∈ G₁.edgeSet ↔ x ∈ G₂.edgeSet) →
        optPair G₂ = some e ∧
          (paddedState G₂ parent roots perms k).2 = (paddedState G₁ parent roots perms k).2 := by
      intro G₁ G₂ e he_eq hG
      obtain ⟨hst, hcfg⟩ := paddedState_eq_of_agree G₁ G₂ T parent roots perms ht hparent hadj hN
        (Nat.le_of_succ_le hk) hG k le_rfl
      change paddedStepPair parent (perms ⟨k, hk_lt⟩)
        (greedyEmbedRunPrefix G₂ parent roots perms k) (paddedState G₂ parent roots perms k).1 =
          some e ∧ _
      rw [← hcfg, ← hst]; exact ⟨he_eq, rfl⟩
    have hinv : ∀ G e, optPair G = some e → optPair (toggleEdge G e) = some e := by
      intro G e he_eq
      obtain ⟨e', he', he_nd, he_nused⟩ := hopt_some G
      obtain rfl : e' = e := Option.some.inj (he'.symm.trans he_eq)
      refine (h_agree G (toggleEdge G e') e' he_eq fun x hx ↦ ?_).1
      rw [edgeSet_toggleEdge _ he_nd]
      simp [symmDiff_def, show x ≠ e' from fun h ↦ he_nused (h ▸ hx)]
    let f : SimpleGraph (Fin n) → ℝ := fun G ↦
      if (paddedState G parent roots perms (k + 1)).2 = j then 1 else 0
    rw [measureReal_eq_integral_ite]
    change (∫ G, f G ∂G(Fin n, p)) = _
    rw [expect_toggle_eq p optPair (fun G e he ↦ by
      obtain ⟨e', he', he_nd, _⟩ := hopt_some G
      obtain rfl : e' = e := Option.some.inj (he'.symm.trans he); exact he_nd) hinv f]
    have hg : ∀ G, (match optPair G with
        | none => f G
        | some e => (p : ℝ) * f (insertEdge G e) + (1 - (p : ℝ)) * f (deleteEdge G e)) =
        (p : ℝ) * (if (paddedState G parent roots perms k).2 + 1 = j then 1 else 0) +
          (1 - (p : ℝ)) * (if (paddedState G parent roots perms k).2 = j then 1 else 0) := by
      intro G
      obtain ⟨e, he_eq, he_nd, he_nused⟩ := hopt_some G
      rw [he_eq]
      have h_ins := h_agree G (insertEdge G e) e he_eq fun x hx ↦ by
        rw [edgeSet_insertEdge _ he_nd]; simp [show x ≠ e from fun h ↦ he_nused (h ▸ hx)]
      have h_del := h_agree G (deleteEdge G e) e he_eq fun x hx ↦ by
        rw [edgeSet_deleteEdge]; simp [show x ≠ e from fun h ↦ he_nused (h ▸ hx)]
      have hst_ins : (paddedState (insertEdge G e) parent roots perms (k + 1)).2 =
          (paddedState G parent roots perms k).2 + 1 := by
        rw [paddedState_succ_of_some (insertEdge G e) parent roots perms hk_lt h_ins.1, h_ins.2]
        simp [edgeSet_insertEdge _ he_nd]
      have hst_del : (paddedState (deleteEdge G e) parent roots perms (k + 1)).2 =
          (paddedState G parent roots perms k).2 := by
        rw [paddedState_succ_of_some (deleteEdge G e) parent roots perms hk_lt h_del.1, h_del.2]
        simp [edgeSet_deleteEdge]
      simp [f, hst_ins, hst_del]
    simp_rw [hg]
    rw [integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul,
      integral_const_mul]
    have hint_eq : ∀ r : ℕ,
        (∫ G : SimpleGraph (Fin n),
            (if (paddedState G parent roots perms k).2 = r then (1 : ℝ) else 0) ∂G(Fin n, p)) =
          Bin(k, p).real {r} := fun r ↦ by
      rw [← measureReal_eq_integral_ite, ih r]
    rcases j with _ | m
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, integral_zero, mul_zero,
        zero_add]
      rw [hint_eq 0, binomial_real_zero, binomial_real_zero, pow_succ']
    · have hsucc_eq : (fun G : SimpleGraph (Fin n) ↦
          if (paddedState G parent roots perms k).2 + 1 = m + 1 then (1 : ℝ) else 0) =
          fun G ↦ if (paddedState G parent roots perms k).2 = m then 1 else 0 := by ext G; simp
      rw [hsucc_eq, hint_eq m, hint_eq (m + 1),
        binomial_real_singleton, binomial_real_singleton, binomial_real_singleton]
      rcases lt_trichotomy k m with hlt | rfl | hgt
      · simp [Nat.choose_eq_zero_of_lt hlt, Nat.choose_eq_zero_of_lt (by omega : k < m + 1),
          Nat.choose_eq_zero_of_lt (by omega : k + 1 < m + 1)]
      · simp [Nat.choose_self]; ring
      · have hch : ((k + 1).choose (m + 1) : ℝ) = (k.choose m : ℝ) + (k.choose (m + 1) : ℝ) := by
          exact_mod_cast Nat.choose_succ_succ k m
        have hexp1 : k - m = (k - (m + 1)) + 1 := by omega
        have hexp2 : k + 1 - (m + 1) = k - m := by omega
        rw [hch, hexp2, hexp1, pow_succ (1 - (p : ℝ)) (k - (m + 1))]; ring

/-- **Adaptive binomial law for `paddedFoundCount`**: whenever `N ≤ n.choose 2` and `[NeZero n]`,
the padded `N`-step found-edge count under `greedyEmbedMeasure n N p` has exact law `Bin(N, p)`.
-/
theorem hasLaw_found_edges_adaptive_binomial {n t M N : ℕ} [NeZero n] (p : unitInterval)
    (T : Fin M → SimpleGraph (Fin t)) (parent : Fin M → Fin (t - 1) → Fin t) (ht : 2 ≤ t)
    (hparent : ∀ m : Fin M, ∀ c : Fin (t - 1), (parent m c).val ≤ c.val)
    (hadj : ∀ m : Fin M, ∀ i j : Fin t, i.val < j.val →
      ((T m).Adj i j ↔ ∃ _ : 0 < j.val, i = parent m ⟨j.val - 1, by omega⟩))
    (hN : N ≤ n.choose 2) :
    HasLaw (fun ω : SimpleGraph (Fin n) × (Fin (N + 1) → Fin n) ×
        (Fin N → Equiv.Perm (Fin n)) ↦
      paddedFoundCount ω.1 parent ω.2.1 ω.2.2) Bin(N, p) (greedyEmbedMeasure n N p) where
  aemeasurable := (Measurable.of_discrete).aemeasurable
  map_eq := by
    refine Measure.ext_of_measureReal_singleton fun j ↦ ?_
    have hpre : ((fun ω : SimpleGraph (Fin n) × (Fin (N + 1) → Fin n) ×
        (Fin N → Equiv.Perm (Fin n)) ↦ paddedFoundCount ω.1 parent ω.2.1 ω.2.2) ⁻¹' {j}) =
        {ω | paddedFoundCount ω.1 parent ω.2.1 ω.2.2 = j} := rfl
    rw [map_measureReal_apply (Measurable.of_discrete) (measurableSet_singleton j), hpre,
      measureReal_eq_integral_ite, greedyEmbedMeasure_def,
      integral_prod_symm _ Integrable.of_finite]
    have hinner : ∀ rp : (Fin (N + 1) → Fin n) × (Fin N → Equiv.Perm (Fin n)),
        (∫ G, (if paddedFoundCount G parent rp.1 rp.2 = j then (1 : ℝ) else 0) ∂G(Fin n, p)) =
          Bin(N, p).real {j} := fun ⟨roots, perms⟩ ↦ by
      change (∫ G,
        if paddedFoundCount G parent roots perms = j then (1 : ℝ) else 0 ∂G(Fin n, p)) = _
      rw [← measureReal_eq_integral_ite]
      exact padded_prob_eq_binomial p T parent roots perms ht hparent hadj hN N le_rfl j
    simp_rw [hinner]
    rw [integral_const, smul_eq_mul, probReal_univ, one_mul]

end ProbabilitySpace

end Papers.arxiv_2210_02301
