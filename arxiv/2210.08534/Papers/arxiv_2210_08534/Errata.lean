module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tolson Bell, Alan Frieze, "Rainbow powers
   of a Hamilton cycle in G n,p", arXiv:2210.08534v2, https://arxiv.org/abs/2210.08534v2, DOI:
   https://doi.org/10.1002/jgt.23054. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_08534.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Zify
import TauCeti.Data.Fin.Basic

/-!
# Cycle-Power Subgraph-Counting and Overlap Errata

Rigorous counterexamples on `cyclePowerHypergraph` instances and sharp repaired bounds for the two
discrepancies in Section 3 (`\label{appen}`, lines 436–450 of
`main.tex`, `arXiv:2210.08534`), proved under standard Lean axioms:

1. **Active-component subgraph bound (`erratum_prop2_counterexample`,
   `erratum_prop2_sharp_repair`)**: Line 437 bounds the number of $t$-edge subgraphs
   $T \subseteq S \in \mathcal{H}$ with $c$ active components by $(4 k e)^t \binom{2t}{c}$. At
   $n = 25, k = 1, t = 1, c = 1$ ($1 \le 25 / 3$), $C_{25}$ has $25$ single-edge subgraphs with $1$
   active component while $8 e < 25$; replacing $\binom{2t}{c}$ with $\binom{n}{c}$ holds for all
   $k \ge 1$, $n \ge 2 k + 1$, $S \in \mathcal{H}$, and $t, c \in \mathbb{N}$.
2. **Single-edge overlap and `ConditionP1` on $C_n^k$ (`erratum_cyclePower_t1_overlap_lower_bound`,
   `erratum_cyclePower_conditionP1_counterexample`, `erratum_cyclePower_total_overlap_eq`)**:
   Substituting $\binom{n}{c}$ yields $n^0 = 1$ at $c = t$, so lines 445–450 do not establish
   `ConditionP1` with $\kappa = \Omega(n^{1/k})$ at $t = 1$. By a 2-opt switching and second-moment
   argument, $f_{1, S} \ge \frac{1}{15} |\mathcal{H}|$ for $k = 1$ and all $n \ge 25$ (refuting
   `ConditionP1` whenever $15 K_0 < \kappa$), while for all $k \ge 1$ and $n \ge 2 k + 1$,
   $\sum_{t=1}^{kn} t \, f_{t, S} = \frac{2 k^2 n}{n - 1} |\mathcal{H}|$.

## Main declarations

- `Papers.«arxiv-2210.08534».erratum_prop2_counterexample`
- `Papers.«arxiv-2210.08534».erratum_prop2_sharp_repair`
- `Papers.«arxiv-2210.08534».erratum_cyclePower_t1_overlap_lower_bound`
- `Papers.«arxiv-2210.08534».erratum_cyclePower_conditionP1_counterexample`
- `Papers.«arxiv-2210.08534».erratum_cyclePower_total_overlap_eq`

## Source correspondence

Section 3 (`Powers of Hamilton cycles`, Proposition 2 and lines 436–450) of
`main.tex` (`arXiv:2210.08534v2`), documenting both Section 3 discrepancies, formalizing
counterexamples on canonical `cyclePowerHypergraph` instances, and proving the sharp repaired
bounds; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2210_08534

open Finset

/-! ### 1. Private Helpers on `cyclePowerGraph` and `cyclePowerHypergraph` -/

section CyclePowerHelpers

private lemma cyclePowerGraph_adj_iff_fin {n k : ℕ} [NeZero n] (hn : 2 * k + 1 ≤ n) {x y : Fin n} :
    (SimpleGraph.cyclePowerGraph n k).Adj x y ↔
      ∃ s : ℕ, ∃ hs : s ∈ Finset.Icc 1 k,
        y = x + ⟨s, by have := Finset.mem_Icc.mp hs; omega⟩ ∨
          x = y + ⟨s, by have := Finset.mem_Icc.mp hs; omega⟩ := by
  rw [SimpleGraph.cyclePowerGraph_adj]
  refine ⟨fun ⟨_, s, hs, hmod⟩ ↦ ⟨s, hs, ?_⟩, fun ⟨s, hs, h⟩ ↦ ?_⟩
  · rcases hmod with h1 | h2
    · left; ext; simp only [Fin.val_add]; change y.1 % n = (x.1 + s) % n at h1
      rwa [Nat.mod_eq_of_lt y.2] at h1
    · right; ext; simp only [Fin.val_add]; change x.1 % n = (y.1 + s) % n at h2
      rwa [Nat.mod_eq_of_lt x.2] at h2
  · have hle := Finset.mem_Icc.mp hs
    refine ⟨fun hxy ↦ ?_, s, hs, ?_⟩
    · subst hxy
      rcases h with h1 | h1
      · have hsub := congrArg (fun z : Fin n ↦ (z - x).1) h1
        simp only [sub_self, add_sub_cancel_left] at hsub
        have : 0 = s := hsub; omega
      · have hsub := congrArg (fun z : Fin n ↦ (z - x).1) h1
        simp only [sub_self, add_sub_cancel_left] at hsub
        have : 0 = s := hsub; omega
    · rcases h with rfl | rfl
      · left; change (x.1 + s) % n % n = (x.1 + s) % n; rw [Nat.mod_mod]
      · right; change (y.1 + s) % n % n = (y.1 + s) % n; rw [Nat.mod_mod]

private lemma cyclePowerGraph_adj_one_iff {n : ℕ} [NeZero n] (hn : 3 ≤ n) {x y : Fin n} :
    (SimpleGraph.cyclePowerGraph n 1).Adj x y ↔ y = x + 1 ∨ x = y + 1 := by
  rw [cyclePowerGraph_adj_iff_fin (by omega)]
  have h1 : (⟨1, by omega⟩ : Fin n) = (1 : Fin n) := Fin.ext (Fin.val_one_of_two_le (by omega)).symm
  refine ⟨fun ⟨s, hs, h⟩ ↦ ?_, fun h ↦ ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩, h1 ▸ h⟩⟩
  have hs1 : s = 1 := by have := Finset.mem_Icc.mp hs; omega
  subst hs1; simpa [h1] using h

private lemma cyclePowerGraph_degree {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k + 1 ≤ n) (v : Fin n) :
    (SimpleGraph.cyclePowerGraph n k).degree v = 2 * k := by
  have : NeZero n := ⟨by omega⟩
  let step (p : Bool × Fin k) : Fin n :=
    if p.1 then v - ⟨p.2.1 + 1, by have := p.2.2; omega⟩
    else v + ⟨p.2.1 + 1, by have := p.2.2; omega⟩
  have hinj : Function.Injective step := by
    rintro ⟨b₁, j₁⟩ ⟨b₂, j₂⟩ heq; have := j₁.2; have := j₂.2
    cases b₁ <;> cases b₂ <;> simp only [step, Bool.false_eq_true, ↓reduceIte] at heq
    · congr 1; apply Fin.ext
      have := congrArg Fin.val (add_left_cancel heq); dsimp at this; omega
    · exfalso
      have heq' : v + (⟨j₁.1 + 1, by omega⟩ : Fin n) = v + -⟨j₂.1 + 1, by omega⟩ := by
        simpa [sub_eq_add_neg] using heq
      have hsum : (⟨j₁.1 + 1, by omega⟩ : Fin n) + ⟨j₂.1 + 1, by omega⟩ = 0 :=
        eq_neg_iff_add_eq_zero.mp (add_left_cancel heq')
      have hv := congrArg Fin.val hsum; simp only [Fin.val_add, Fin.val_zero] at hv
      rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
    · exfalso
      have heq' : v + (⟨j₂.1 + 1, by omega⟩ : Fin n) = v + -⟨j₁.1 + 1, by omega⟩ := by
        simpa [sub_eq_add_neg] using heq.symm
      have hsum : (⟨j₂.1 + 1, by omega⟩ : Fin n) + ⟨j₁.1 + 1, by omega⟩ = 0 :=
        eq_neg_iff_add_eq_zero.mp (add_left_cancel heq')
      have hv := congrArg Fin.val hsum; simp only [Fin.val_add, Fin.val_zero] at hv
      rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
    · congr 1; apply Fin.ext
      have := congrArg Fin.val (sub_right_inj.mp heq); dsimp at this; omega
  have himg : (Finset.univ : Finset (Bool × Fin k)).image step =
      (SimpleGraph.cyclePowerGraph n k).neighborFinset v := by
    ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and, SimpleGraph.mem_neighborFinset,
      cyclePowerGraph_adj_iff_fin hn]
    refine ⟨fun ⟨⟨b, j⟩, hy⟩ ↦ ?_, fun ⟨s, hs, h⟩ ↦ ?_⟩
    · subst hy; refine ⟨j.1 + 1, Finset.mem_Icc.mpr ⟨by omega, by have := j.2; omega⟩, ?_⟩
      cases b <;> simp [step]
    · have := Finset.mem_Icc.mp hs; let j₀ : Fin k := ⟨s - 1, by omega⟩
      have hs1 : (⟨j₀.1 + 1, by have := j₀.2; omega⟩ : Fin n) = ⟨s, by omega⟩ := by
        ext; dsimp [j₀]; omega
      rcases h with rfl | rfl
      · exact ⟨(false, j₀), by simp [step, hs1]⟩
      · exact ⟨(true, j₀), by simp [step, hs1]⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← himg, Finset.card_image_of_injective _ hinj,
    Finset.card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]

private lemma card_cyclePowerGraph_edgeFinset {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k + 1 ≤ n) :
    (SimpleGraph.cyclePowerGraph n k).edgeFinset.card = k * n := by
  have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges (SimpleGraph.cyclePowerGraph n k)
  have hdeg : ∑ v : Fin n, (SimpleGraph.cyclePowerGraph n k).degree v = n * (2 * k) := by
    simp [cyclePowerGraph_degree hk hn]
  linarith [show n * (2 * k) = 2 * (k * n) by ring]

private def sym2Perm {n : ℕ} (π : Equiv.Perm (Fin n)) : Equiv.Perm (Sym2 (Fin n)) where
  toFun := Sym2.map π
  invFun := Sym2.map π.symm
  left_inv e := by simp [Sym2.map_map]
  right_inv e := by simp [Sym2.map_map]

private lemma map_sym2Perm_symm_cancel {n : ℕ} (π : Equiv.Perm (Fin n))
    (B : Finset (Sym2 (Fin n))) :
    (B.map (sym2Perm π).toEmbedding).map (sym2Perm π.symm).toEmbedding = B := by
  ext e; simp [sym2Perm, Sym2.map_map]

private lemma edgeFinset_map_perm {n : ℕ} (G : SimpleGraph (Fin n)) [Fintype G.edgeSet]
    (σ : Equiv.Perm (Fin n)) [Fintype (G.map σ.toEmbedding).edgeSet] :
    (G.map σ.toEmbedding).edgeFinset = G.edgeFinset.map (sym2Perm σ).toEmbedding := by
  ext e; induction e using Sym2.ind with | _ u v =>
  simp only [SimpleGraph.mem_edgeFinset, Finset.mem_map, Equiv.coe_toEmbedding]
  rw [SimpleGraph.mem_edgeSet]
  refine ⟨fun ⟨_, x, y, hxy, hx, hy⟩ ↦ ⟨s(x, y), hxy, by simp [sym2Perm, hx, hy]⟩, ?_⟩
  rintro ⟨e', he', heq⟩; induction e' using Sym2.ind with | _ x y =>
  have hxy : G.Adj x y := by rw [SimpleGraph.mem_edgeSet] at he'; exact he'
  rcases Sym2.eq_iff.mp (heq : s(σ x, σ y) = s(u, v)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨σ.injective.ne hxy.ne, x, y, hxy, rfl, rfl⟩
  · exact ⟨σ.injective.ne hxy.symm.ne, y, x, hxy.symm, rfl, rfl⟩

private lemma map_sym2Perm_edgeFinset {n k : ℕ} (σ π : Equiv.Perm (Fin n)) :
    (((SimpleGraph.cyclePowerGraph n k).map σ.toEmbedding).edgeFinset).map
        (sym2Perm π).toEmbedding =
      ((SimpleGraph.cyclePowerGraph n k).map (σ.trans π).toEmbedding).edgeFinset := by
  rw [edgeFinset_map_perm, edgeFinset_map_perm, Finset.map_map]
  congr 1; ext e; induction e using Sym2.ind with | _ a b => rfl

private lemma sym2Perm_mem_familyAutGroup {n k : ℕ} (π : Equiv.Perm (Fin n)) :
    sym2Perm π ∈
      BooleanFunction.familyAutGroup (cyclePowerHypergraph n k : Set (Finset (Sym2 (Fin n)))) := by
  intro B; simp only [Finset.mem_coe, mem_cyclePowerHypergraph_iff]
  refine ⟨fun ⟨σ, hσ⟩ ↦ ⟨σ.trans π.symm, ?_⟩, fun ⟨σ, hσ⟩ ↦ ?_⟩
  · have hmap := congrArg (Finset.map (sym2Perm π.symm).toEmbedding) hσ
    rwa [map_sym2Perm_edgeFinset, map_sym2Perm_symm_cancel] at hmap
  · subst hσ; exact ⟨σ.trans π, (map_sym2Perm_edgeFinset σ π).symm⟩

private lemma edgeFinset_mem_cyclePowerHypergraph (n k : ℕ) :
    (SimpleGraph.cyclePowerGraph n k).edgeFinset ∈ cyclePowerHypergraph n k := by
  rw [mem_cyclePowerHypergraph_iff]; refine ⟨Equiv.refl (Fin n), ?_⟩
  rw [edgeFinset_map_perm]; ext e; simp [sym2Perm]

end CyclePowerHelpers

/-! ### 2. Erratum 1: Subgraph Component Count (`\binom{2t}{c}` vs. `\binom{n}{c}`) -/

section ErratumProp2

/-- Counterexample to the `\binom{2t}{c}` bound on active-component subgraphs: for `n = 25`,
`k = 1`, `t = 1`, `c = 1` (`1 ≤ 25 / 3`), `S = E(C_{25})` belongs to `cyclePowerHypergraph 25 1`
and has `25` single-edge subgraphs with `1` active connected component, strictly exceeding
`(4 * 1 * e)^1 * \binom{2}{1} = 8 e < 25`. -/
theorem erratum_prop2_counterexample :
    let S := (SimpleGraph.cyclePowerGraph 25 1).edgeFinset
    S ∈ cyclePowerHypergraph 25 1 ∧
      1 ≤ 25 / (3 * 1) ∧
      (4 * (1 : ℝ) * Real.exp 1) ^ 1 * ((2 * 1).choose 1 : ℝ) <
        (((S.powersetCard 1).filter
          (fun T ↦ SimpleGraph.activeComponentCount T = 1)).card : ℝ) := by
  intro S; refine ⟨edgeFinset_mem_cyclePowerHypergraph 25 1, by omega, ?_⟩
  have hS_card : S.card = 25 := by
    simpa [S] using card_cyclePowerGraph_edgeFinset (n := 25) (k := 1) le_rfl (by omega)
  have hfilt : (S.powersetCard 1).filter (fun T ↦ SimpleGraph.activeComponentCount T = 1) =
      S.powersetCard 1 := by
    rw [Finset.filter_eq_self]; intro T hT
    obtain ⟨hTS, hTcard⟩ := Finset.mem_powersetCard.mp hT
    have hle1 := SimpleGraph.one_le_activeComponentCount (Finset.card_pos.mp (by omega)) fun e he ↦
      (SimpleGraph.cyclePowerGraph 25 1).not_isDiag_of_mem_edgeFinset (hTS he)
    have hle2 := hTcard ▸ SimpleGraph.activeComponentCount_le_card T
    omega
  rw [hfilt, Finset.card_powersetCard, hS_card, Nat.choose_one_right]
  norm_num; linarith [Real.exp_one_lt_three]

/-- Sharp repaired active-component subgraph bound for `cyclePowerHypergraph n k`: replacing
`\binom{2t}{c}` with `\binom{n}{c}` bounds the number of `t`-edge subgraphs `T ⊆ S` with `c`
active components by `(4 k e)^t \binom{n}{c}` for all `k ≥ 1`, `n ≥ 2 k + 1`, and
`S ∈ cyclePowerHypergraph n k`. -/
theorem erratum_prop2_sharp_repair {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k + 1 ≤ n)
    {S : Finset (Sym2 (Fin n))} (hS : S ∈ cyclePowerHypergraph n k) (t c : ℕ) :
    (((S.powersetCard t).filter (fun T ↦ SimpleGraph.activeComponentCount T = c)).card : ℝ) ≤
      (4 * (k : ℝ) * Real.exp 1) ^ t * (n.choose c : ℝ) := by
  obtain ⟨σ, rfl⟩ := mem_cyclePowerHypergraph_iff.mp hS
  let G := (SimpleGraph.cyclePowerGraph n k).map σ.toEmbedding
  have hΔ : ∀ v : Fin n, G.degree v ≤ 2 * k := fun v ↦ by
    rw [← σ.apply_symm_apply v, ← Equiv.coe_toEmbedding, SimpleGraph.degree_map_apply,
      cyclePowerGraph_degree hk hn]
  refine (SimpleGraph.card_subgraph_components_le_real G hΔ t c).trans_eq ?_
  rw [Fintype.card_fin]; push_cast; ring

end ErratumProp2

/-! ### 3. Erratum 2 (Part A): Exact First Moment of Overlap on `cyclePowerHypergraph n k` -/

section ErratumTotalOverlap

private lemma exists_perm_map_sym2 {n : ℕ} {e₁ e₂ : Sym2 (Fin n)}
    (he₁ : ¬ e₁.IsDiag) (he₂ : ¬ e₂.IsDiag) :
    ∃ π : Equiv.Perm (Fin n), sym2Perm π e₁ = e₂ := by
  induction e₁ using Sym2.ind with | _ u₁ v₁ =>
  induction e₂ using Sym2.ind with | _ u₂ v₂ =>
  have huv₁ : u₁ ≠ v₁ := by simpa [Sym2.mk_isDiag_iff] using he₁
  have huv₂ : u₂ ≠ v₂ := by simpa [Sym2.mk_isDiag_iff] using he₂
  let τ₁ := Equiv.swap u₁ u₂; let τ₂ := Equiv.swap (τ₁ v₁) v₂
  have hne : τ₁ v₁ ≠ u₂ := fun h ↦ huv₁ (τ₁.injective (by simpa [τ₁] using h.symm))
  refine ⟨τ₁.trans τ₂, ?_⟩
  change s(τ₂ (τ₁ u₁), τ₂ (τ₁ v₁)) = s(u₂, v₂)
  rw [show τ₁ u₁ = u₂ from Equiv.swap_apply_left u₁ u₂,
    Equiv.swap_apply_of_ne_of_ne hne.symm huv₂, Equiv.swap_apply_left (τ₁ v₁) v₂]

private lemma card_filter_mem_eq_of_not_isDiag {n k : ℕ} {e₁ e₂ : Sym2 (Fin n)}
    (he₁ : ¬ e₁.IsDiag) (he₂ : ¬ e₂.IsDiag) :
    ((cyclePowerHypergraph n k).filter (fun B ↦ e₁ ∈ B)).card =
      ((cyclePowerHypergraph n k).filter (fun B ↦ e₂ ∈ B)).card := by
  obtain ⟨π, hπ⟩ := exists_perm_map_sym2 he₁ he₂
  have haut := sym2Perm_mem_familyAutGroup (n := n) (k := k) π
  refine Finset.card_bij (fun B _ ↦ B.map (sym2Perm π).toEmbedding) ?_ ?_ ?_
  · intro B hB; simp only [Finset.mem_filter] at hB ⊢
    exact ⟨(haut B).mpr hB.1, hπ ▸ Finset.mem_map_of_mem _ hB.2⟩
  · intro B₁ _ B₂ _ heq
    have hmap := congrArg (Finset.map (sym2Perm π.symm).toEmbedding) heq
    rwa [map_sym2Perm_symm_cancel, map_sym2Perm_symm_cancel] at hmap
  · intro B hB; simp only [Finset.mem_filter] at hB
    have hcan := map_sym2Perm_symm_cancel π.symm B
    refine ⟨B.map (sym2Perm π.symm).toEmbedding, Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨(haut _).mp (hcan.symm ▸ hB.1), ?_⟩), hcan⟩
    have hmem := Finset.mem_map_of_mem (sym2Perm π.symm).toEmbedding (hπ ▸ hB.2)
    have hcan_e : (sym2Perm π.symm) ((sym2Perm π) e₁) = e₁ := by simp [sym2Perm, Sym2.map_map]
    exact hcan_e ▸ hmem

private lemma card_nonDiag_sym2 (n : ℕ) :
    ((Finset.univ : Finset (Sym2 (Fin n))).filter (fun e ↦ ¬ e.IsDiag)).card =
      n * (n - 1) / 2 := by
  have heq : (Finset.univ : Finset (Sym2 (Fin n))).filter (fun e ↦ ¬ e.IsDiag) =
      (⊤ : SimpleGraph (Fin n)).edgeFinset := by
    ext e; induction e using Sym2.ind with | _ u v => simp [Sym2.mk_isDiag_iff]
  have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges (⊤ : SimpleGraph (Fin n))
  have htop : ∀ v : Fin n, (⊤ : SimpleGraph (Fin n)).degree v = n - 1 := fun v ↦ by
    rw [← SimpleGraph.card_neighborFinset_eq_degree,
      show (⊤ : SimpleGraph (Fin n)).neighborFinset v = Finset.univ.erase v by ext; simp [eq_comm],
      Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
  have hdeg : ∑ v : Fin n, (⊤ : SimpleGraph (Fin n)).degree v = n * (n - 1) := by simp [htop]
  rw [heq]; omega

private lemma total_overlap_nat_eq {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k + 1 ≤ n)
    {S : Finset (Sym2 (Fin n))} (hS : S ∈ cyclePowerHypergraph n k) :
    (n - 1) * (∑ t ∈ Finset.Icc 1 (k * n), t * overlapCount (cyclePowerHypergraph n k) S t) =
      2 * k ^ 2 * n * (cyclePowerHypergraph n k).card := by
  let ℋ := cyclePowerHypergraph n k
  have hcard_edge : ∀ B ∈ ℋ, B.card = k * n := fun B hB ↦ by
    obtain ⟨σ, rfl⟩ := mem_cyclePowerHypergraph_iff.mp hB
    rw [edgeFinset_map_perm, Finset.card_map, card_cyclePowerGraph_edgeFinset hk hn]
  have hS_nondiag : ∀ e ∈ S, ¬ e.IsDiag := by
    obtain ⟨σ, rfl⟩ := mem_cyclePowerHypergraph_iff.mp hS
    exact fun e he ↦
      ((SimpleGraph.cyclePowerGraph n k).map σ.toEmbedding).not_isDiag_of_mem_edgeFinset he
  have hlhs : ∑ t ∈ Finset.Icc 1 (k * n), t * overlapCount ℋ S t = ∑ B ∈ ℋ, (B ∩ S).card := by
    have hpart := Finset.sum_fiberwise_of_maps_to (s := ℋ) (t := Finset.range (k * n + 1))
      (g := fun B ↦ (B ∩ S).card) (f := fun B ↦ (B ∩ S).card) fun B _ ↦ Finset.mem_range.mpr
        (by have := Finset.card_le_card (Finset.inter_subset_right : B ∩ S ⊆ S)
            have := hcard_edge S hS; omega)
    have hrange : ∑ t ∈ Finset.range (k * n + 1), t * overlapCount ℋ S t =
        ∑ B ∈ ℋ, (B ∩ S).card := by
      rw [← hpart]; refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [Finset.sum_congr rfl (fun x hx ↦ (Finset.mem_filter.mp hx).2), Finset.sum_const,
        smul_eq_mul, mul_comm, overlapCount_def]
    rw [show Finset.range (k * n + 1) = insert 0 (Finset.Icc 1 (k * n)) by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
      Finset.sum_insert (by simp)] at hrange
    simpa using hrange
  have hdouble_S : ∑ B ∈ ℋ, (B ∩ S).card = ∑ e ∈ S, (ℋ.filter (fun B ↦ e ∈ B)).card := by
    simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun B _ ↦ by simp [Finset.sum_ite_mem, Finset.inter_comm]
  let Eall := (Finset.univ : Finset (Sym2 (Fin n))).filter (fun e ↦ ¬ e.IsDiag)
  have hdouble_all : ∑ e ∈ Eall, (ℋ.filter (fun B ↦ e ∈ B)).card = ℋ.card * (k * n) := by
    have h1 : ∑ e ∈ Eall, (ℋ.filter (fun B ↦ e ∈ B)).card = ∑ B ∈ ℋ, B.card := by
      simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun B hB ↦ ?_
      obtain ⟨σ, rfl⟩ := mem_cyclePowerHypergraph_iff.mp hB
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr fun e he ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ e,
          ((SimpleGraph.cyclePowerGraph n k).map σ.toEmbedding).not_isDiag_of_mem_edgeFinset he⟩]
    rw [h1, Finset.sum_congr rfl hcard_edge, Finset.sum_const, smul_eq_mul]
  let e₀ : Sym2 (Fin n) := s(⟨0, by omega⟩, ⟨1, by omega⟩)
  have he₀ : ¬ e₀.IsDiag := by simp [e₀, Sym2.mk_isDiag_iff]
  let deg₀ := (ℋ.filter (fun B ↦ e₀ ∈ B)).card
  have hall_eq : Eall.card * deg₀ = ℋ.card * (k * n) := by
    rw [← hdouble_all, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun e he ↦
      (card_filter_mem_eq_of_not_isDiag (k := k) (Finset.mem_filter.mp he).2 he₀).symm
  have hS_eq : ∑ e ∈ S, (ℋ.filter (fun B ↦ e ∈ B)).card = (k * n) * deg₀ := by
    rw [← hcard_edge S hS, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun e he ↦
      card_filter_mem_eq_of_not_isDiag (k := k) (hS_nondiag e he) he₀
  have heven : 2 ∣ n * (n - 1) := by
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨m * (m + m - 1), by ring⟩
    · refine ⟨(2 * m + 1) * m, ?_⟩; rw [show 2 * m + 1 - 1 = 2 * m by omega]; ring
  rw [hlhs, hdouble_S, hS_eq]
  have h2 : (n * (n - 1)) * deg₀ = 2 * (ℋ.card * (k * n)) := by
    have := congrArg (2 * ·) hall_eq
    rwa [card_nonDiag_sym2 n, ← mul_assoc, Nat.mul_div_cancel' heven] at this
  calc (n - 1) * (k * n * deg₀) = k * ((n * (n - 1)) * deg₀) := by ring
    _ = k * (2 * (ℋ.card * (k * n))) := by rw [h2]
    _ = 2 * k ^ 2 * n * ℋ.card := by ring

/-- Exact total-overlap identity for `cyclePowerHypergraph n k`: for every `k ≥ 1`,
`n ≥ 2 k + 1`, and `S ∈ cyclePowerHypergraph n k`, the first moment of intersection size
`∑_{t = 1}^{kn} t * f_{t, S}` equals `(2 k^2 n / (n - 1)) * |ℋ|`. -/
theorem erratum_cyclePower_total_overlap_eq {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k + 1 ≤ n)
    {S : Finset (Sym2 (Fin n))} (hS : S ∈ cyclePowerHypergraph n k) :
    ∑ t ∈ Finset.Icc 1 (k * n),
      (t : ℝ) * (overlapCount (cyclePowerHypergraph n k) S t : ℝ) =
      (2 * (k : ℝ) ^ 2 * (n : ℝ) / ((n : ℝ) - 1)) *
        ((cyclePowerHypergraph n k).card : ℝ) := by
  have hrel := congrArg (Nat.cast (R := ℝ)) (total_overlap_nat_eq hk hn hS)
  push_cast [Nat.cast_sub (show 1 ≤ n by omega)] at hrel
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 3 ≤ n by omega)
    linarith
  rw [div_mul_eq_mul_div, eq_div_iff hn1.ne', mul_comm, hrel]

end ErratumTotalOverlap

/-! ### 4. Erratum 2 (Part B): Constant Fraction of Single-Edge Overlaps for `k = 1` -/

section ErratumSingleEdgeOverlap

private lemma fin_val_sub_of_le {n : ℕ} {a b : Fin n} (h : b.1 ≤ a.1) :
    (a - b).1 = a.1 - b.1 := by
  have h1 := Fin.intCast_val_sub_eq_sub_add_ite a b
  have hle : b ≤ a := Fin.le_iff_val_le_val.mpr h
  split_ifs at h1
  omega

private lemma fin_val_neg_one {n : ℕ} [NeZero n] (hn : 2 ≤ n) : (-(1 : Fin n)).1 = n - 1 := by
  have h1 := Fin.intCast_val_sub_eq_sub_add_ite (0 : Fin n) (1 : Fin n)
  have hv1 : (1 : Fin n).1 = 1 := Fin.val_one_of_two_le hn
  have hnle : ¬ (1 : Fin n) ≤ 0 := by rw [Fin.le_iff_val_le_val, hv1, Fin.val_zero]; omega
  rw [zero_sub] at h1
  split_ifs at h1
  rw [Fin.val_zero, hv1] at h1; omega

private def adjC {n : ℕ} [NeZero n] (u v : Fin n) : Prop := v = u + 1 ∨ u = v + 1

private instance instDecidableAdjC {n : ℕ} [NeZero n] (u v : Fin n) : Decidable (adjC u v) :=
  inferInstanceAs (Decidable (v = u + 1 ∨ u = v + 1))

private lemma adjC_irrefl {n : ℕ} [NeZero n] (hn : 3 ≤ n) (u : Fin n) : ¬ adjC u u := by
  rintro (h | h) <;> exact TauCeti.add_one_ne_self (by omega) u h.symm

private def ov {n : ℕ} [NeZero n] (σ : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ adjC (σ i) (σ (i + 1))).card

private lemma ov_eq_inter_card {n : ℕ} [NeZero n] (hn : 3 ≤ n) (σ : Equiv.Perm (Fin n)) :
    ov σ = (((SimpleGraph.cyclePowerGraph n 1).map σ.toEmbedding).edgeFinset ∩
      (SimpleGraph.cyclePowerGraph n 1).edgeFinset).card := by
  let G₀ := SimpleGraph.cyclePowerGraph n 1
  refine Finset.card_bij (fun i _ ↦ s(σ i, σ (i + 1))) ?_ ?_ ?_
  · intro i hi
    have hadj : adjC (σ i) (σ (i + 1)) := (Finset.mem_filter.mp hi).2
    have h0 : G₀.Adj i (i + 1) := (cyclePowerGraph_adj_one_iff hn).mpr (Or.inl rfl)
    refine Finset.mem_inter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr ?_,
      SimpleGraph.mem_edgeFinset.mpr ((cyclePowerGraph_adj_one_iff hn).mpr hadj)⟩
    exact ⟨σ.injective.ne h0.ne, i, i + 1, h0, rfl, rfl⟩
  · intro i _ j _ heq
    rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact σ.injective h1
    · exfalso; exact TauCeti.add_one_add_one_ne_self hn i
        ((σ.injective h2).symm ▸ (σ.injective h1).symm)
  · intro e he; induction e using Sym2.ind with | _ u v =>
    obtain ⟨he₁, he₀⟩ := Finset.mem_inter.mp he
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he₁ he₀
    obtain ⟨_, x, y, hxy, rfl, rfl⟩ := he₁
    have hσ : adjC (σ x) (σ y) := (cyclePowerGraph_adj_one_iff hn).mp he₀
    rcases (cyclePowerGraph_adj_one_iff hn).mp hxy with rfl | rfl
    · exact ⟨x, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ⟩), rfl⟩
    · exact ⟨y, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ.symm⟩),
        Sym2.eq_swap⟩

private lemma card_perm_fiber_eq {n : ℕ} (A : Finset (Finset (Sym2 (Fin n))))
    (hA : A ⊆ cyclePowerHypergraph n 1) :
    let edgeOf (σ : Equiv.Perm (Fin n)) :=
      ((SimpleGraph.cyclePowerGraph n 1).map σ.toEmbedding).edgeFinset
    let F := ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
      (fun σ ↦ edgeOf σ = (SimpleGraph.cyclePowerGraph n 1).edgeFinset)).card
    ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun σ ↦ edgeOf σ ∈ A)).card =
      F * A.card := by
  intro edgeOf F
  have hfib : ∀ B ∈ A, ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
      (fun σ ↦ edgeOf σ = B)).card = F := fun B hB ↦ by
    obtain ⟨σ₀, rfl⟩ := mem_cyclePowerHypergraph_iff.mp (hA hB)
    refine Finset.card_bij (fun σ _ ↦ σ.trans σ₀.symm) ?_ ?_ ?_
    · intro σ hσ; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have heq := congrArg (Finset.map (sym2Perm σ₀.symm).toEmbedding) (Finset.mem_filter.mp hσ).2
      change (((SimpleGraph.cyclePowerGraph n 1).map σ.toEmbedding).edgeFinset).map _ = _ at heq
      rw [map_sym2Perm_edgeFinset, edgeFinset_map_perm _ σ₀, map_sym2Perm_symm_cancel] at heq
      exact heq
    · intro σ₁ _ σ₂ _ heq; ext x
      exact Fin.val_eq_of_eq (σ₀.symm.injective (DFunLike.congr_fun heq x))
    · intro τ hτ; refine ⟨τ.trans σ₀, Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, ?_⟩), by ext x; simp⟩
      have hτ' : ((SimpleGraph.cyclePowerGraph n 1).map τ.toEmbedding).edgeFinset =
          (SimpleGraph.cyclePowerGraph n 1).edgeFinset := (Finset.mem_filter.mp hτ).2
      change ((SimpleGraph.cyclePowerGraph n 1).map (τ.trans σ₀).toEmbedding).edgeFinset = _
      rw [← map_sym2Perm_edgeFinset, hτ', ← edgeFinset_map_perm]
  have hpart := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Equiv.Perm (Fin n)))
    |>.filter (fun σ ↦ edgeOf σ ∈ A)) (t := A) (f := edgeOf) fun σ hσ ↦ (Finset.mem_filter.mp hσ).2
  rw [hpart]; conv_lhs =>
    arg 2; ext B
    rw [Finset.filter_filter]
  have hcongr : ∀ B ∈ A, ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
      (fun σ ↦ edgeOf σ ∈ A ∧ edgeOf σ = B)).card = F := fun B hB ↦ by
    rw [← hfib B hB]; congr 1; ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hB, h⟩⟩
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul, mul_comm]

private lemma card_perm_filter_eq_le {n : ℕ} (s : Finset (Fin n)) (g : Fin n → Fin n) :
    ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun σ ↦ ∀ x ∈ s, σ x = g x)).card ≤
      (n - s.card).factorial := by
  classical
  let T := (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun σ ↦ ∀ x ∈ s, σ x = g x)
  change T.card ≤ _
  rcases T.eq_empty_or_nonempty with hemp | ⟨σ₀, hσ₀⟩
  · rw [hemp]; simp
  · have hσ₀_eq := (Finset.mem_filter.mp hσ₀).2
    let toSub (σ : Equiv.Perm (Fin n)) : Equiv.Perm {x : Fin n // x ∉ s} :=
      if h : ∀ x ∈ s, (σ.trans σ₀.symm) x = x then
        { toFun := fun x ↦ ⟨(σ.trans σ₀.symm) x.1, fun hm ↦
            x.2 ((σ.trans σ₀.symm).injective (h _ hm).symm ▸ hm)⟩
          invFun := fun x ↦ ⟨(σ.trans σ₀.symm).symm x.1, fun hm ↦
            x.2 ((σ.trans σ₀.symm).symm.injective (by simpa using h _ hm) ▸ hm)⟩
          left_inv := fun x ↦ by ext; simp
          right_inv := fun x ↦ by ext; simp }
      else 1
    have hinj : Set.InjOn toSub (T : Set (Equiv.Perm (Fin n))) := fun σ₁ h₁ σ₂ h₂ heq ↦ by
      have hfix₁ : ∀ x ∈ s, (σ₁.trans σ₀.symm) x = x := fun x hx ↦ by
        change σ₀.symm (σ₁ x) = x
        rw [(Finset.mem_filter.mp h₁).2 x hx, ← hσ₀_eq x hx, Equiv.symm_apply_apply]
      have hfix₂ : ∀ x ∈ s, (σ₂.trans σ₀.symm) x = x := fun x hx ↦ by
        change σ₀.symm (σ₂ x) = x
        rw [(Finset.mem_filter.mp h₂).2 x hx, ← hσ₀_eq x hx, Equiv.symm_apply_apply]
      ext x; by_cases hx : x ∈ s
      · rw [(Finset.mem_filter.mp h₁).2 x hx, (Finset.mem_filter.mp h₂).2 x hx]
      · have hv₁ : (toSub σ₁ ⟨x, hx⟩).1 = σ₀.symm (σ₁ x) := by
          dsimp only [toSub]; split_ifs; rfl
        have hv₂ : (toSub σ₂ ⟨x, hx⟩).1 = σ₀.symm (σ₂ x) := by
          dsimp only [toSub]; split_ifs; rfl
        have hv : σ₀.symm (σ₁ x) = σ₀.symm (σ₂ x) := by
          rw [← hv₁, ← hv₂, heq]
        exact Fin.val_eq_of_eq (σ₀.symm.injective hv)
    calc T.card ≤ (Finset.univ : Finset (Equiv.Perm {x : Fin n // x ∉ s})).card :=
          Finset.card_le_card_of_injOn toSub (fun _ _ ↦ Finset.mem_univ _) hinj
      _ = (Fintype.card {x : Fin n // x ∉ s}).factorial := by
          rw [Finset.card_univ, Fintype.card_perm]
      _ = (n - s.card).factorial := by
          rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]

private def stepFin {n : ℕ} [NeZero n] (a : Fin n) (b : Bool) : Fin n :=
  if b then a + 1 else a - 1

private lemma sum_ov_mul_pred_le {n : ℕ} [NeZero n] (hn : 5 ≤ n) :
    ∑ σ : Equiv.Perm (Fin n), ov σ * (ov σ - 1) ≤ (4 * n ^ 3 + 8 * n ^ 2) * (n - 3).factorial := by
  classical
  have h1 : ∑ σ : Equiv.Perm (Fin n), ov σ * (ov σ - 1) =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
        ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
          (fun σ ↦ adjC (σ i) (σ (i + 1)) ∧ adjC (σ j) (σ (j + 1)))).card := by
    have hpair : ∀ σ : Equiv.Perm (Fin n), ov σ * (ov σ - 1) =
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
          if adjC (σ i) (σ (i + 1)) ∧ adjC (σ j) (σ (j + 1)) then 1 else 0 := fun σ ↦ by
      let S := Finset.univ.filter fun i : Fin n ↦ adjC (σ i) (σ (i + 1))
      calc ov σ * (ov σ - 1) = ∑ i ∈ S, (S.erase i).card := by
            rw [Finset.sum_congr rfl fun i hi ↦ Finset.card_erase_of_mem hi, Finset.sum_const,
              smul_eq_mul]; rfl
        _ = ∑ i : Fin n, if adjC (σ i) (σ (i + 1)) then (S.erase i).card else 0 := by
            simp [S, Finset.sum_filter]
        _ = ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
              if adjC (σ i) (σ (i + 1)) ∧ adjC (σ j) (σ (j + 1)) then 1 else 0 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            by_cases hi : adjC (σ i) (σ (i + 1))
            · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi h), ← Finset.sum_filter,
                show S.erase i = (Finset.univ.erase i).filter
                  (fun j ↦ adjC (σ i) (σ (i + 1)) ∧ adjC (σ j) (σ (j + 1))) by
                  ext j; simp [S, hi, Finset.mem_erase, and_comm]]
              simp
            · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi)]
              symm; exact Finset.sum_eq_zero fun j _ ↦
                ite_eq_right_iff.mpr fun h ↦ absurd h.1 hi
    simp_rw [hpair, Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
  rw [h1]
  have hadj_ex : ∀ {u v : Fin n}, adjC u v → ∃ b : Bool, v = stepFin u b := fun h ↦ by
    rcases h with rfl | rfl
    · exact ⟨true, rfl⟩
    · exact ⟨false, by simp [stepFin]⟩
  have hbound_adj : ∀ i : Fin n,
      ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
        (fun σ ↦ adjC (σ i) (σ (i + 1)) ∧ adjC (σ (i + 1)) (σ (i + 1 + 1)))).card ≤
      4 * n * (n - 3).factorial := fun i ↦ by
    let S : Finset (Fin n) := {i, i + 1, i + 1 + 1}
    have hne1 : i + 1 ≠ i := TauCeti.add_one_ne_self (by omega) i
    have hne2 : i + 1 + 1 ≠ i := TauCeti.add_one_add_one_ne_self (by omega) i
    have hne3 : i + 1 + 1 ≠ i + 1 := TauCeti.add_one_ne_self (by omega) (i + 1)
    have hScard : S.card = 3 := by
      simp [S, Finset.card_insert_of_notMem, hne1.symm, hne2.symm, hne3.symm]
    let vals := (Finset.univ : Finset (Fin n × Bool × Bool))
    let g (p : Fin n × Bool × Bool) (x : Fin n) : Fin n :=
      if x = i then p.1 else if x = i + 1 then stepFin p.1 p.2.1
      else stepFin (stepFin p.1 p.2.1) p.2.2
    have hcov : (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
        adjC (σ i) (σ (i + 1)) ∧ adjC (σ (i + 1)) (σ (i + 1 + 1))) ⊆
        vals.biUnion (fun p ↦ Finset.univ.filter (fun σ ↦ ∀ x ∈ S, σ x = g p x)) := by
      intro σ hσ; obtain ⟨ha1, ha2⟩ := (Finset.mem_filter.mp hσ).2
      obtain ⟨b₁, hb₁⟩ := hadj_ex ha1; obtain ⟨b₂, hb₂⟩ := hadj_ex ha2
      refine Finset.mem_biUnion.mpr ⟨(σ i, b₁, b₂), Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx ↦ ?_⟩⟩
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · simp [g]
      · simp [g, hne1, hb₁]
      · simp [g, hne2, hne3, hb₁, hb₂]
    calc _ ≤ ∑ p ∈ vals, ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
            (fun σ ↦ ∀ x ∈ S, σ x = g p x)).card :=
          (Finset.card_le_card hcov).trans Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ vals, (n - 3).factorial := Finset.sum_le_sum fun p _ ↦
          hScard ▸ card_perm_filter_eq_le S (g p)
      _ = 4 * n * (n - 3).factorial := by
          rw [Finset.sum_const, smul_eq_mul,
            show vals.card = n * (2 * 2) by
              simp [vals, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]]
          ring
  have hbound_disj : ∀ i j : Fin n, j ≠ i → j ≠ i + 1 → i ≠ j + 1 →
      ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
        (fun σ ↦ adjC (σ i) (σ (i + 1)) ∧ adjC (σ j) (σ (j + 1)))).card ≤
      4 * n ^ 2 * (n - 4).factorial := fun i j hji hj1 hi1 ↦ by
    let S : Finset (Fin n) := {i, i + 1, j, j + 1}
    have hne_i : i ≠ i + 1 := (TauCeti.add_one_ne_self (by omega) i).symm
    have hne_j : j ≠ j + 1 := (TauCeti.add_one_ne_self (by omega) j).symm
    have hne_ij1 : i + 1 ≠ j + 1 := fun h ↦ hji (add_right_cancel h).symm
    have hScard : S.card = 4 := by
      simp [S, Finset.card_insert_of_notMem, hne_i, hne_j, hji.symm, hi1, hj1.symm, hne_ij1]
    let vals := (Finset.univ : Finset ((Fin n × Bool) × (Fin n × Bool)))
    let g (p : (Fin n × Bool) × (Fin n × Bool)) (x : Fin n) : Fin n :=
      if x = i then p.1.1 else if x = i + 1 then stepFin p.1.1 p.1.2
      else if x = j then p.2.1 else stepFin p.2.1 p.2.2
    have hcov : (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
        adjC (σ i) (σ (i + 1)) ∧ adjC (σ j) (σ (j + 1))) ⊆
        vals.biUnion (fun p ↦ Finset.univ.filter (fun σ ↦ ∀ x ∈ S, σ x = g p x)) := by
      intro σ hσ; obtain ⟨ha1, ha2⟩ := (Finset.mem_filter.mp hσ).2
      obtain ⟨b₁, hb₁⟩ := hadj_ex ha1; obtain ⟨b₂, hb₂⟩ := hadj_ex ha2
      refine Finset.mem_biUnion.mpr ⟨((σ i, b₁), (σ j, b₂)), Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx ↦ ?_⟩⟩
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · simp [g]
      · simp [g, hne_i.symm, hb₁]
      · simp [g, hji, hj1]
      · simp [g, hi1.symm, hne_ij1.symm, hne_j.symm, hb₂]
    calc _ ≤ ∑ p ∈ vals, ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
            (fun σ ↦ ∀ x ∈ S, σ x = g p x)).card :=
          (Finset.card_le_card hcov).trans Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ vals, (n - 4).factorial := Finset.sum_le_sum fun p _ ↦
          hScard ▸ card_perm_filter_eq_le S (g p)
      _ = 4 * n ^ 2 * (n - 4).factorial := by
          rw [Finset.sum_const, smul_eq_mul,
            show vals.card = n * 2 * (n * 2) by
              simp [vals, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]]
          ring
  have hfac3 : (n - 3).factorial = (n - 3) * (n - 4).factorial := by
    cases h : n - 3 with
    | zero => omega
    | succ m => rw [Nat.factorial_succ, show m = n - 4 by omega]
  have hrow : ∀ i : Fin n, ∑ j ∈ Finset.univ.erase i,
      ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
        (fun σ ↦ adjC (σ i) (σ (i + 1)) ∧ adjC (σ j) (σ (j + 1)))).card ≤
      (4 * n ^ 2 + 8 * n) * (n - 3).factorial := fun i ↦ by
    have hne1 : i + 1 ∈ Finset.univ.erase i := Finset.mem_erase.mpr
      ⟨TauCeti.add_one_ne_self (by omega) i, Finset.mem_univ _⟩
    have hne2 : i - 1 ∈ (Finset.univ.erase i).erase (i + 1) := Finset.mem_erase.mpr
      ⟨(TauCeti.add_one_ne_sub_one (by omega) i).symm, Finset.mem_erase.mpr
        ⟨TauCeti.sub_one_ne_self (by omega) i, Finset.mem_univ _⟩⟩
    let R := ((Finset.univ.erase i).erase (i + 1)).erase (i - 1)
    have hRcard : R.card = n - 3 := by
      rw [Finset.card_erase_of_mem hne2, Finset.card_erase_of_mem hne1,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
    rw [← Finset.add_sum_erase _ _ hne1, ← Finset.add_sum_erase _ _ hne2]
    have hterm1 := hbound_adj i
    have hterm2 : ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
        (fun σ ↦ adjC (σ i) (σ (i + 1)) ∧ adjC (σ (i - 1)) (σ (i - 1 + 1)))).card ≤
        4 * n * (n - 3).factorial := by
      have := hbound_adj (i - 1)
      have heq : (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
          adjC (σ i) (σ (i + 1)) ∧ adjC (σ (i - 1)) (σ (i - 1 + 1))) =
          (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
          adjC (σ (i - 1)) (σ (i - 1 + 1)) ∧ adjC (σ (i - 1 + 1)) (σ (i - 1 + 1 + 1))) := by
        ext σ; simp [sub_add_cancel, and_comm]
      rw [heq]; exact this
    have hterm3 : ∑ j ∈ R, ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
        (fun σ ↦ adjC (σ i) (σ (i + 1)) ∧ adjC (σ j) (σ (j + 1)))).card ≤
        (n - 3) * (4 * n ^ 2 * (n - 4).factorial) := by
      calc _ ≤ ∑ _j ∈ R, 4 * n ^ 2 * (n - 4).factorial := Finset.sum_le_sum fun j hj ↦ by
            have h3 := Finset.mem_erase.mp hj
            have h2 := Finset.mem_erase.mp h3.2
            have h1' := Finset.mem_erase.mp h2.2
            exact hbound_disj i j h1'.1 h2.1 (fun heq ↦ h3.1 (eq_sub_of_add_eq heq.symm))
        _ = (n - 3) * (4 * n ^ 2 * (n - 4).factorial) := by
            rw [Finset.sum_const, hRcard, smul_eq_mul]
    have : (n - 3) * (4 * n ^ 2 * (n - 4).factorial) = 4 * n ^ 2 * (n - 3).factorial := by
      rw [hfac3]; ring
    linarith
  calc _ ≤ ∑ _i : Fin n, (4 * n ^ 2 + 8 * n) * (n - 3).factorial :=
        Finset.sum_le_sum fun i _ ↦ hrow i
    _ = (4 * n ^ 3 + 8 * n ^ 2) * (n - 3).factorial := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring

private def revArc {n : ℕ} [NeZero n] (a b : Fin n) : Equiv.Perm (Fin n) where
  toFun x := if (x - a).1 ≤ (b - a).1 then a + b - x else x
  invFun x := if (x - a).1 ≤ (b - a).1 then a + b - x else x
  left_inv x := by
    dsimp only; by_cases h1 : (x - a).1 ≤ (b - a).1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h]
      have h2 : (a + b - x - a).1 ≤ (b - a).1 := by
        have hsub : a + b - x - a = (b - a) - (x - a) := by abel
        rw [hsub, fin_val_sub_of_le h1]; omega
      rw [ite_eq_left_iff.mpr fun h ↦ absurd h2 h]; abel
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_right_iff.mpr fun h ↦ absurd h h1]
  right_inv x := by
    dsimp only; by_cases h1 : (x - a).1 ≤ (b - a).1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h]
      have h2 : (a + b - x - a).1 ≤ (b - a).1 := by
        have hsub : a + b - x - a = (b - a) - (x - a) := by abel
        rw [hsub, fin_val_sub_of_le h1]; omega
      rw [ite_eq_left_iff.mpr fun h ↦ absurd h2 h]; abel
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_right_iff.mpr fun h ↦ absurd h h1]

private lemma revArc_apply_self {n : ℕ} [NeZero n] (a b x : Fin n) :
    revArc a b (revArc a b x) = x := (revArc a b).left_inv x

private lemma revArc_switching_ov {n : ℕ} [NeZero n] (hn : 5 ≤ n) (σ : Equiv.Perm (Fin n))
    {i j : Fin n} (hji : j ≠ i) (hi_adj : adjC (σ i) (σ (i + 1)))
    (hj_nadj : ¬ adjC (σ j) (σ (j + 1))) (hij_nadj : ¬ adjC (σ i) (σ j))
    (hi1j1_nadj : ¬ adjC (σ (i + 1)) (σ (j + 1))) :
    ov ((revArc (i + 1) j).trans σ) + 1 = ov σ := by
  let f := revArc (i + 1) j; let τ := f.trans σ
  have h1val : (1 : Fin n).1 = 1 := Fin.val_one_of_two_le (by omega)
  have hn1val : (-(1 : Fin n)).1 = n - 1 := fin_val_neg_one (by omega)
  have hd_lt : (j - (i + 1)).1 < n - 1 := by
    have hlt := (j - (i + 1)).2
    have hne : (j - (i + 1)).1 ≠ n - 1 := fun h ↦ hji (by
      have hneg : j - (i + 1) = -(1 : Fin n) := Fin.ext (h.trans hn1val.symm)
      simpa [sub_eq_add_neg, add_assoc] using congrArg (· + (i + 1)) hneg)
    omega
  have hf_i : f i = i := by
    have hvi : (i - (i + 1)).1 = n - 1 := by
      have : i - (i + 1) = -(1 : Fin n) := by abel
      rw [this, hn1val]
    simp only [f, revArc, Equiv.coe_fn_mk, hvi]; split_ifs <;> [omega; rfl]
  have hf_i1 : f (i + 1) = j := by
    simp only [f, revArc, Equiv.coe_fn_mk, sub_self, Fin.val_zero, Nat.zero_le, ↓reduceIte]; abel
  have hf_j : f j = i + 1 := by
    simp only [f, revArc, Equiv.coe_fn_mk, le_rfl, ↓reduceIte]; abel
  have hf_j1 : f (j + 1) = j + 1 := by
    have hvj1 : (j + 1 - (i + 1)).1 = (j - (i + 1)).1 + 1 := by
      have : j + 1 - (i + 1) = (j - (i + 1)) + 1 := by abel
      rw [this, Fin.val_add, h1val, Nat.mod_eq_of_lt (by omega)]
    simp only [f, revArc, Equiv.coe_fn_mk, hvj1]; split_ifs <;> [omega; rfl]
  have hτ_i : ¬ adjC (τ i) (τ (i + 1)) := by
    simpa [τ, Equiv.trans_apply, hf_i, hf_i1] using hij_nadj
  have hτ_j : ¬ adjC (τ j) (τ (j + 1)) := by
    simpa [τ, Equiv.trans_apply, hf_j, hf_j1] using hi1j1_nadj
  let Sσ := Finset.univ.filter fun k : Fin n ↦ adjC (σ k) (σ (k + 1))
  let Sτ := Finset.univ.filter fun k : Fin n ↦ adjC (τ k) (τ (k + 1))
  have hcard : Sτ.card = (Sσ.erase i).card := by
    let mapIdx (k : Fin n) : Fin n :=
      if (k - (i + 1)).1 < (j - (i + 1)).1 then f (k + 1) else k
    have hinv : ∀ k : Fin n, mapIdx (mapIdx k) = k := fun k ↦ by
      dsimp only [mapIdx]
      by_cases h1 : (k - (i + 1)).1 < (j - (i + 1)).1
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h]
        have hk1_le : (k + 1 - (i + 1)).1 ≤ (j - (i + 1)).1 := by
          have : k + 1 - (i + 1) = (k - (i + 1)) + 1 := by abel
          rw [this, Fin.val_add, h1val, Nat.mod_eq_of_lt (by omega)]; omega
        have hsub : f (k + 1) - (i + 1) = (j - (i + 1)) - (k + 1 - (i + 1)) := by
          simp only [f, revArc, Equiv.coe_fn_mk, hk1_le, ↓reduceIte]; abel
        have hk1v : (k + 1 - (i + 1)).1 = (k - (i + 1)).1 + 1 := by
          have : k + 1 - (i + 1) = (k - (i + 1)) + 1 := by abel
          rw [this, Fin.val_add, h1val, Nat.mod_eq_of_lt (by omega)]
        have h2 : (f (k + 1) - (i + 1)).1 < (j - (i + 1)).1 := by
          rw [hsub, fin_val_sub_of_le hk1_le, hk1v]; omega
        rw [ite_eq_left_iff.mpr fun h ↦ absurd h2 h]
        have hst : f (k + 1) + 1 = f k := by
          simp only [f, revArc, Equiv.coe_fn_mk, h1.le, hk1_le, ↓reduceIte]; abel
        rw [hst, revArc_apply_self]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_right_iff.mpr fun h ↦ absurd h h1]
    refine Finset.card_bij (fun k _ ↦ mapIdx k) ?_ ?_ ?_
    · intro k hk
      have hkt : adjC (τ k) (τ (k + 1)) := (Finset.mem_filter.mp hk).2
      have hki : k ≠ i := fun h ↦ hτ_i (h ▸ hkt)
      have hkj : k ≠ j := fun h ↦ hτ_j (h ▸ hkt)
      have hne_i : mapIdx k ≠ i := by
        dsimp only [mapIdx]; split_ifs with hlt
        · intro heq; have hki1 : k + 1 = i := f.injective (heq.trans hf_i.symm)
          have hk1 : k = i - 1 := eq_sub_of_add_eq hki1
          have hsub : k - (i + 1) = -(1 : Fin n) - 1 := by rw [hk1]; abel
          have h1_le : (1 : Fin n).1 ≤ (-(1 : Fin n)).1 := by rw [h1val, hn1val]; omega
          have hv1 : (k - (i + 1)).1 = n - 2 := by
            rw [hsub, fin_val_sub_of_le h1_le, hn1val, h1val]; omega
          omega
        · exact hki
      refine Finset.mem_erase.mpr ⟨hne_i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      dsimp only [mapIdx]; split_ifs with hlt
      · have hk_le : (k - (i + 1)).1 ≤ (j - (i + 1)).1 := hlt.le
        have hk1_le : (k + 1 - (i + 1)).1 ≤ (j - (i + 1)).1 := by
          have : k + 1 - (i + 1) = (k - (i + 1)) + 1 := by abel
          rw [this, Fin.val_add, h1val, Nat.mod_eq_of_lt (by omega)]; omega
        have hfk : f k = i + 1 + j - k := by
          dsimp only [f, revArc, Equiv.coe_fn_mk]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hk_le h]
        have hfk1 : f (k + 1) = i + 1 + j - (k + 1) := by
          dsimp only [f, revArc, Equiv.coe_fn_mk]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hk1_le h]
        have hfk_eq : f (k + 1) + 1 = f k := by rw [hfk, hfk1]; abel
        rw [hfk_eq]; exact hkt.symm
      · have hgt : (j - (i + 1)).1 < (k - (i + 1)).1 := by
          have hne : (k - (i + 1)).1 ≠ (j - (i + 1)).1 := fun h ↦ hkj (by
            have : k - (i + 1) = j - (i + 1) := Fin.ext h
            simpa using congrArg (· + (i + 1)) this)
          omega
        have hk_nle : ¬ (k - (i + 1)).1 ≤ (j - (i + 1)).1 := not_le.mpr hgt
        have hk_lt_n1 : (k - (i + 1)).1 < n - 1 := by
          have hlt2 := (k - (i + 1)).2
          have hne : (k - (i + 1)).1 ≠ n - 1 := fun h ↦ hki (by
            have hneg : k - (i + 1) = -(1 : Fin n) := Fin.ext (h.trans hn1val.symm)
            simpa [sub_eq_add_neg, add_assoc] using congrArg (· + (i + 1)) hneg)
          omega
        have hk1_nle : ¬ (k + 1 - (i + 1)).1 ≤ (j - (i + 1)).1 := by
          have : k + 1 - (i + 1) = (k - (i + 1)) + 1 := by abel
          rw [this, Fin.val_add, h1val, Nat.mod_eq_of_lt (by omega)]; omega
        have hfk : f k = k := by
          dsimp only [f, revArc, Equiv.coe_fn_mk]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk_nle]
        have hfk1 : f (k + 1) = k + 1 := by
          dsimp only [f, revArc, Equiv.coe_fn_mk]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk1_nle]
        dsimp only [τ, Equiv.trans_apply] at hkt ⊢; rw [hfk, hfk1] at hkt; exact hkt
    · intro k₁ _ k₂ _ heq; rw [← hinv k₁, ← hinv k₂, heq]
    · intro m hm
      obtain ⟨hmi, hmS⟩ := Finset.mem_erase.mp hm
      have hmadj : adjC (σ m) (σ (m + 1)) := (Finset.mem_filter.mp hmS).2
      have hmj : m ≠ j := fun h ↦ hj_nadj (h ▸ hmadj)
      refine ⟨mapIdx m, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩),
        hinv m⟩
      dsimp only [mapIdx]; split_ifs with hlt
      · have hm1_le : (m + 1 - (i + 1)).1 ≤ (j - (i + 1)).1 := by
          have : m + 1 - (i + 1) = (m - (i + 1)) + 1 := by abel
          rw [this, Fin.val_add, h1val, Nat.mod_eq_of_lt (by omega)]; omega
        have hfm : f m = i + 1 + j - m := by
          dsimp only [f, revArc, Equiv.coe_fn_mk]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt.le h]
        have hfm1 : f (m + 1) = i + 1 + j - (m + 1) := by
          dsimp only [f, revArc, Equiv.coe_fn_mk]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hm1_le h]
        have hst : f (m + 1) + 1 = f m := by rw [hfm, hfm1]; abel
        dsimp only [τ, Equiv.trans_apply]
        rw [hst, show f (f (m + 1)) = m + 1 from revArc_apply_self _ _ _,
          show f (f m) = m from revArc_apply_self _ _ _]
        exact hmadj.symm
      · have hgt : (j - (i + 1)).1 < (m - (i + 1)).1 := by
          have hne : (m - (i + 1)).1 ≠ (j - (i + 1)).1 := fun h ↦ hmj (by
            have : m - (i + 1) = j - (i + 1) := Fin.ext h
            simpa using congrArg (· + (i + 1)) this)
          omega
        have hm_lt_n1 : (m - (i + 1)).1 < n - 1 := by
          have hlt2 := (m - (i + 1)).2
          have hne : (m - (i + 1)).1 ≠ n - 1 := fun h ↦ hmi (by
            have hneg : m - (i + 1) = -(1 : Fin n) := Fin.ext (h.trans hn1val.symm)
            simpa [sub_eq_add_neg, add_assoc] using congrArg (· + (i + 1)) hneg)
          omega
        have hm1_nle : ¬ (m + 1 - (i + 1)).1 ≤ (j - (i + 1)).1 := by
          have : m + 1 - (i + 1) = (m - (i + 1)) + 1 := by abel
          rw [this, Fin.val_add, h1val, Nat.mod_eq_of_lt (by omega)]; omega
        have hfm : f m = m := by
          dsimp only [f, revArc, Equiv.coe_fn_mk]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hgt)]
        have hfm1 : f (m + 1) = m + 1 := by
          dsimp only [f, revArc, Equiv.coe_fn_mk]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm1_nle]
        dsimp only [τ, Equiv.trans_apply]; rw [hfm, hfm1]; exact hmadj
  change Sτ.card + 1 = Sσ.card
  have hiS : i ∈ Sσ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_adj⟩
  rw [hcard, Finset.card_erase_of_mem hiS]
  have := Finset.card_pos.mpr ⟨i, hiS⟩
  omega

private lemma switching_step {n t : ℕ} [NeZero n] (hn : 5 ≤ n) (_ht : 2 ≤ t) :
    let P (m : ℕ) := (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun σ ↦ ov σ = m)
    t * (n - t - 4) * (P t).card ≤ 2 * n * (P (t - 1)).card := by
  intro P
  let isValid (σ : Equiv.Perm (Fin n)) (i j : Fin n) : Prop :=
    j ≠ i ∧ adjC (σ i) (σ (i + 1)) ∧ ¬ adjC (σ j) (σ (j + 1)) ∧
      ¬ adjC (σ i) (σ j) ∧ ¬ adjC (σ (i + 1)) (σ (j + 1))
  let E := (P t ×ˢ ((Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n)))).filter
    fun x ↦ isValid x.1 x.2.1 x.2.2
  have hn1val : (-(1 : Fin n)).1 = n - 1 := fin_val_neg_one (by omega)
  have hlb : t * (n - t - 4) * (P t).card ≤ E.card := by
    have hcardE : E.card = ∑ σ ∈ P t, ((Finset.univ.filter fun i : Fin n ↦
        adjC (σ i) (σ (i + 1))).sum fun i ↦
          (Finset.univ.filter fun j : Fin n ↦ isValid σ i j).card) := by
      simp only [E, Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs with hi
      · rfl
      · exact Finset.sum_eq_zero fun j _ ↦
          show (if isValid σ i j then (1 : ℕ) else 0) = 0 from
            ite_eq_right_iff.mpr fun hv ↦ absurd hv.2.1 hi
    rw [hcardE]
    calc t * (n - t - 4) * (P t).card
        = ∑ _σ ∈ P t, t * (n - t - 4) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun σ hσ ↦ ?_
    have hov : ov σ = t := (Finset.mem_filter.mp hσ).2
    have hinner : ∀ i : Fin n, adjC (σ i) (σ (i + 1)) →
        n - t - 4 ≤ (Finset.univ.filter fun j : Fin n ↦ isValid σ i j).card := fun i hi ↦ by
      let bad : Finset (Fin n) :=
        (Finset.univ.filter fun j ↦ adjC (σ j) (σ (j + 1))) ∪
          {σ.symm (σ i + 1), σ.symm (σ i - 1),
           σ.symm (σ (i + 1) + 1) - 1, σ.symm (σ (i + 1) - 1) - 1}
      have hbad_le : bad.card ≤ t + 4 := by
        have h4 : ({σ.symm (σ i + 1), σ.symm (σ i - 1),
            σ.symm (σ (i + 1) + 1) - 1, σ.symm (σ (i + 1) - 1) - 1} : Finset (Fin n)).card ≤ 4 :=
          (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
            ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right
              (Finset.card_insert_le _ _) 1)) 1)
        have hu := Finset.card_union_le
          (Finset.univ.filter fun j : Fin n ↦ adjC (σ j) (σ (j + 1)))
          {σ.symm (σ i + 1), σ.symm (σ i - 1),
           σ.symm (σ (i + 1) + 1) - 1, σ.symm (σ (i + 1) - 1) - 1}
        have hfil : (Finset.univ.filter fun j : Fin n ↦ adjC (σ j) (σ (j + 1))).card = t := hov
        change bad.card ≤ (Finset.univ.filter fun j : Fin n ↦ adjC (σ j) (σ (j + 1))).card +
          _ at hu
        omega
      have hsub : Finset.univ \ bad ⊆ Finset.univ.filter fun j : Fin n ↦ isValid σ i j :=
          fun j hj ↦ by
        have hnb := (Finset.mem_sdiff.mp hj).2
        simp only [bad, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton, not_or] at hnb
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hji ↦ hnb.1 (hji ▸ hi), hi, hnb.1,
          fun hadj ↦ ?_, fun hadj ↦ ?_⟩
        · rcases hadj with h | h
          · exact hnb.2.1 (by rw [← h, Equiv.symm_apply_apply])
          · exact hnb.2.2.1 (by rw [show σ i - 1 = σ j from (eq_sub_of_add_eq h.symm).symm,
              Equiv.symm_apply_apply])
        · rcases hadj with h | h
          · exact hnb.2.2.2.1 (by rw [← h, Equiv.symm_apply_apply, add_sub_cancel_right])
          · exact hnb.2.2.2.2 (by
              rw [show σ (i + 1) - 1 = σ (j + 1) from (eq_sub_of_add_eq h.symm).symm,
                Equiv.symm_apply_apply, add_sub_cancel_right])
      have hsd := Finset.card_le_card hsub
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
        at hsd
      omega
    calc t * (n - t - 4) = ∑ _i ∈ Finset.univ.filter (fun i : Fin n ↦ adjC (σ i) (σ (i + 1))),
            (n - t - 4) := by rw [Finset.sum_const, smul_eq_mul]; change _ = ov σ * _; rw [hov]
      _ ≤ _ := Finset.sum_le_sum fun i hi ↦ hinner i (Finset.mem_filter.mp hi).2
  have hub : E.card ≤ 2 * n * (P (t - 1)).card := by
    let target := P (t - 1) ×ˢ ((Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset Bool))
    let fwd (x : Equiv.Perm (Fin n) × Fin n × Fin n) :
        Equiv.Perm (Fin n) × Fin n × Bool :=
      ((revArc (x.2.1 + 1) x.2.2).trans x.1, x.2.1, decide (x.1 (x.2.1 + 1) = x.1 x.2.1 + 1))
    have hmaps : Set.MapsTo fwd (E : Set _) (target : Set _) := by
      rintro ⟨σ, i, j⟩ hx
      obtain ⟨hdom, hv⟩ := Finset.mem_filter.mp hx
      have hσt : ov σ = t := (Finset.mem_filter.mp (Finset.mem_product.mp hdom).1).2
      have hov' := revArc_switching_ov hn σ (i := i) (j := j)
        hv.1 hv.2.1 hv.2.2.1 hv.2.2.2.1 hv.2.2.2.2
      have hov_fwd : ov (fwd (σ, i, j)).1 = t - 1 :=
        Nat.eq_sub_of_add_eq (by simpa [fwd, hσt] using hov')
      exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hov_fwd⟩, Finset.mem_univ _⟩)
    have hinj : Set.InjOn fwd (E : Set _) := by
      rintro ⟨σ₁, i₁, j₁⟩ hx₁ ⟨σ₂, i₂, j₂⟩ hx₂ heq
      dsimp only [fwd] at heq
      obtain ⟨hτ, hpair⟩ := Prod.mk.inj heq
      obtain ⟨rfl, hb⟩ := Prod.mk.inj hpair
      have hv₁ : isValid σ₁ i₁ j₁ := (Finset.mem_filter.mp hx₁).2
      have hv₂ : isValid σ₂ i₁ j₂ := (Finset.mem_filter.mp hx₂).2
      have hfi : ∀ j, j ≠ i₁ → revArc (i₁ + 1) j i₁ = i₁ := fun j hj ↦ by
        have hvi : (i₁ - (i₁ + 1)).1 = n - 1 := by
          have : i₁ - (i₁ + 1) = -(1 : Fin n) := by abel
          rw [this, hn1val]
        have hlt : (j - (i₁ + 1)).1 < n - 1 := by
          have := (j - (i₁ + 1)).2
          have hne : (j - (i₁ + 1)).1 ≠ n - 1 := fun h ↦ hj (by
            have hneg : j - (i₁ + 1) = -(1 : Fin n) := Fin.ext (h.trans hn1val.symm)
            simpa [sub_eq_add_neg, add_assoc] using congrArg (· + (i₁ + 1)) hneg)
          omega
        simp only [revArc, Equiv.coe_fn_mk, hvi]; split_ifs <;> [omega; rfl]
      have hfj : ∀ j, revArc (i₁ + 1) j j = i₁ + 1 := fun j ↦ by
        simp only [revArc, Equiv.coe_fn_mk, le_rfl, ↓reduceIte]; abel
      have hσi : σ₁ i₁ = σ₂ i₁ := by
        have h := DFunLike.congr_fun hτ i₁
        simpa [Equiv.trans_apply, hfi j₁ hv₁.1, hfi j₂ hv₂.1] using h
      have hσi1 : σ₁ (i₁ + 1) = σ₂ (i₁ + 1) := by
        by_cases h1 : σ₁ (i₁ + 1) = σ₁ i₁ + 1
        · have h2 : σ₂ (i₁ + 1) = σ₂ i₁ + 1 :=
            of_decide_eq_true (hb.symm.trans (decide_eq_true h1))
          rw [h1, h2, hσi]
        · have h1' : σ₁ (i₁ + 1) = σ₁ i₁ - 1 := by
            rcases hv₁.2.1 with h | h
            · exact absurd h h1
            · exact eq_sub_of_add_eq h.symm
          have h2 : ¬ σ₂ (i₁ + 1) = σ₂ i₁ + 1 := fun hc ↦
            h1 (of_decide_eq_true (hb.trans (decide_eq_true hc)))
          have h2' : σ₂ (i₁ + 1) = σ₂ i₁ - 1 := by
            rcases hv₂.2.1 with h | h
            · exact absurd h h2
            · exact eq_sub_of_add_eq h.symm
          rw [h1', h2', hσi]
      have hj_eq : j₁ = j₂ := by
        have h1 : ((revArc (i₁ + 1) j₁).trans σ₁) j₁ = σ₁ (i₁ + 1) := by
          simp [Equiv.trans_apply, hfj]
        have h2 : ((revArc (i₁ + 1) j₂).trans σ₂) j₂ = σ₂ (i₁ + 1) := by
          simp [Equiv.trans_apply, hfj]
        exact ((revArc (i₁ + 1) j₂).trans σ₂).injective
          (by rw [h2, ← hσi1, ← h1, ← hτ])
      subst hj_eq
      have hσ_eq : σ₁ = σ₂ := Equiv.ext fun x ↦ by
        have h := DFunLike.congr_fun hτ (revArc (i₁ + 1) j₁ x)
        simpa [Equiv.trans_apply, revArc_apply_self] using h
      subst hσ_eq; rfl
    calc E.card ≤ target.card := Finset.card_le_card_of_injOn fwd hmaps hinj
      _ = 2 * n * (P (t - 1)).card := by
          simp [target, Finset.card_product, Fintype.card_fin]; ring
  exact hlb.trans hub

/-- Constant-fraction single-edge overlap lower bound for `cyclePowerHypergraph n 1`: for every
`n ≥ 25` and every `S ∈ cyclePowerHypergraph n 1`, at least `1 / 15` of all Hamilton cycles in
`cyclePowerHypergraph n 1` intersect `S` in a single edge (`|B ∩ S| = 1`). -/
theorem erratum_cyclePower_t1_overlap_lower_bound {n : ℕ} (hn : 25 ≤ n)
    {S : Finset (Sym2 (Fin n))} (hS : S ∈ cyclePowerHypergraph n 1) :
    (1 / 15 : ℝ) * ((cyclePowerHypergraph n 1).card : ℝ) ≤
      (overlapCount (cyclePowerHypergraph n 1) S 1 : ℝ) := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨σ, rfl⟩ := mem_cyclePowerHypergraph_iff.mp hS
  let S₀ := (SimpleGraph.cyclePowerGraph n 1).edgeFinset
  rw [edgeFinset_map_perm, overlapCount_map_perm (sym2Perm_mem_familyAutGroup σ)]
  let edgeOf (τ : Equiv.Perm (Fin n)) :=
    ((SimpleGraph.cyclePowerGraph n 1).map τ.toEmbedding).edgeFinset
  let F := ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun τ ↦ edgeOf τ = S₀)).card
  let P (t : ℕ) := (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun τ ↦ ov τ = t)
  have hF_pos : 0 < F := Finset.card_pos.mpr ⟨Equiv.refl _, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, by
      change ((SimpleGraph.cyclePowerGraph n 1).map (Equiv.refl (Fin n)).toEmbedding).edgeFinset =
        S₀
      rw [edgeFinset_map_perm]; ext e; simp [sym2Perm, S₀]⟩⟩
  have hP_card : ∀ t, (P t).card = F * overlapCount (cyclePowerHypergraph n 1) S₀ t := fun t ↦ by
    have hA := card_perm_fiber_eq (n := n)
      ((cyclePowerHypergraph n 1).filter fun B ↦ (B ∩ S₀).card = t) (Finset.filter_subset _ _)
    rw [overlapCount_def, ← hA]; congr 1; ext τ
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [ov_eq_inter_card (by omega)]
    exact ⟨fun h ↦ ⟨mem_cyclePowerHypergraph_iff.mpr ⟨τ, rfl⟩, h⟩, fun h ↦ h.2⟩
  have hH_card : n.factorial = F * (cyclePowerHypergraph n 1).card := by
    have hA := card_perm_fiber_eq (n := n) (cyclePowerHypergraph n 1) Subset.rfl
    rw [← hA, show (Finset.univ.filter fun τ : Equiv.Perm (Fin n) ↦
        edgeOf τ ∈ cyclePowerHypergraph n 1) = Finset.univ by
      ext τ; simp [mem_cyclePowerHypergraph_iff, edgeOf], Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin]
  have hm1 : 2 * n.factorial ≤ ∑ τ : Equiv.Perm (Fin n), ov τ := by
    have htot := total_overlap_nat_eq (n := n) (k := 1) le_rfl (by omega)
      (edgeFinset_mem_cyclePowerHypergraph n 1)
    rw [one_mul] at htot
    change (n - 1) * ∑ t ∈ Finset.Icc 1 n, t * overlapCount (cyclePowerHypergraph n 1) S₀ t =
      2 * 1 ^ 2 * n * (cyclePowerHypergraph n 1).card at htot
    have hsum_ov : ∑ τ : Equiv.Perm (Fin n), ov τ =
        F * ∑ t ∈ Finset.Icc 1 n, t * overlapCount (cyclePowerHypergraph n 1) S₀ t := by
      have hpart := Finset.sum_fiberwise_of_maps_to
        (s := (Finset.univ : Finset (Equiv.Perm (Fin n))))
        (t := Finset.range (n + 1)) (g := ov) (f := ov) fun τ _ ↦ Finset.mem_range.mpr (by
          have hle := Finset.card_le_univ
            (Finset.univ.filter fun i : Fin n ↦ adjC (τ i) (τ (i + 1)))
          rw [Fintype.card_fin] at hle
          exact Nat.lt_succ_of_le hle)
      rw [← hpart, show Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) by
        ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
        Finset.sum_insert (by simp), Finset.mul_sum]
      have h0 : ∑ x ∈ Finset.univ.filter (fun τ : Equiv.Perm (Fin n) ↦ ov τ = 0), ov x = 0 :=
        Finset.sum_eq_zero fun x hx ↦ (Finset.mem_filter.mp hx).2
      rw [h0, zero_add]; refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [Finset.sum_congr rfl fun x hx ↦ (Finset.mem_filter.mp hx).2, Finset.sum_const,
        smul_eq_mul]
      change (P t).card * t = _; rw [hP_card t]; ring
    have hmul : (n - 1) * ∑ τ : Equiv.Perm (Fin n), ov τ = 2 * n * n.factorial := by
      rw [hsum_ov, hH_card]
      calc (n - 1) * (F * ∑ t ∈ Finset.Icc 1 n, t * overlapCount (cyclePowerHypergraph n 1) S₀ t)
          = F * ((n - 1) * ∑ t ∈ Finset.Icc 1 n,
              t * overlapCount (cyclePowerHypergraph n 1) S₀ t) := by ring
        _ = F * (2 * 1 ^ 2 * n * (cyclePowerHypergraph n 1).card) := by rw [htot]
        _ = 2 * n * (F * (cyclePowerHypergraph n 1).card) := by ring
    have : 2 * (n - 1) * n.factorial ≤ (n - 1) * ∑ τ : Equiv.Perm (Fin n), ov τ := by
      rw [hmul]; exact Nat.mul_le_mul_right _ (by omega)
    exact Nat.le_of_mul_le_mul_left (by linarith) (show 0 < n - 1 by omega)
  have hm2 : ∑ τ : Equiv.Perm (Fin n), ov τ * (ov τ - 1) ≤ 5 * n.factorial := by
    have hfac : n.factorial = n * (n - 1) * (n - 2) * (n - 3).factorial := by
      have h1 : n.factorial = n * (n - 1).factorial := by
        cases n with | zero => omega | succ m => simp [Nat.factorial_succ]
      have h2 : (n - 1).factorial = (n - 1) * (n - 2).factorial := by
        cases h : n - 1 with
        | zero => omega
        | succ m => rw [Nat.factorial_succ, show m = n - 2 by omega]
      have h3 : (n - 2).factorial = (n - 2) * (n - 3).factorial := by
        cases h : n - 2 with
        | zero => omega
        | succ m => rw [Nat.factorial_succ, show m = n - 3 by omega]
      rw [h1, h2, h3]; ring
    have hpoly : 4 * n ^ 3 + 8 * n ^ 2 ≤ 5 * (n * (n - 1) * (n - 2)) := by
      zify [show 1 ≤ n by omega, show 2 ≤ n by omega]; nlinarith
    exact (sum_ov_mul_pred_le (by omega)).trans (by rw [hfac]; nlinarith)
  have htrunc :
      3 * n.factorial ≤ 4 * ((P 1).card + 2 * (P 2).card + 3 * (P 3).card + 4 * (P 4).card) := by
    have htail : ∀ τ : Equiv.Perm (Fin n),
        4 * ov τ ≤ ov τ * (ov τ - 1) +
          4 * ((if ov τ = 1 then 1 else 0) + (if ov τ = 2 then 2 else 0) +
               (if ov τ = 3 then 3 else 0) + (if ov τ = 4 then 4 else 0)) := fun τ ↦ by
      rcases lt_or_ge (ov τ) 5 with hlt | hge
      · interval_cases (ov τ) <;> decide
      · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hge
        have : 4 * ov τ ≤ ov τ * (ov τ - 1) := by
          rw [hd, show 5 + d - 1 = 4 + d by omega]; nlinarith
        omega
    have hsum := Finset.sum_le_sum fun τ (_ : τ ∈ Finset.univ) ↦ htail τ
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    have hite : ∀ m c : ℕ, ∑ τ : Equiv.Perm (Fin n), (if ov τ = m then c else 0) =
        c * (P m).card := fun m c ↦ by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
        mul_comm]
    rw [hite 1 1, hite 2 2, hite 3 3, hite 4 4, one_mul] at hsum
    linarith
  have hs2 : 2 * (n - 6) * (P 2).card ≤ 2 * n * (P 1).card :=
    switching_step (n := n) (t := 2) (by omega) le_rfl
  have hs3 : 3 * (n - 7) * (P 3).card ≤ 2 * n * (P 2).card :=
    switching_step (n := n) (t := 3) (by omega) (by omega)
  have hs4 : 4 * (n - 8) * (P 4).card ≤ 2 * n * (P 3).card :=
    switching_step (n := n) (t := 4) (by omega) (by omega)
  have hr2 : 19 * (P 2).card ≤ 25 * (P 1).card := by
    have h1 : 19 * n ≤ 25 * (n - 6) := by omega
    have h2 : 2 * n * (19 * (P 2).card) ≤ 2 * n * (25 * (P 1).card) := by
      calc 2 * n * (19 * (P 2).card) = 2 * (19 * n) * (P 2).card := by ring
        _ ≤ 2 * (25 * (n - 6)) * (P 2).card :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 h1)
        _ = 25 * (2 * (n - 6) * (P 2).card) := by ring
        _ ≤ 25 * (2 * n * (P 1).card) := Nat.mul_le_mul_left 25 hs2
        _ = 2 * n * (25 * (P 1).card) := by ring
    exact Nat.le_of_mul_le_mul_left h2 (by omega)
  have hr3 : 27 * (P 3).card ≤ 25 * (P 2).card := by
    have h1 : 18 * n ≤ 25 * (n - 7) := by omega
    have h2 : 2 * n * (27 * (P 3).card) ≤ 2 * n * (25 * (P 2).card) := by
      calc 2 * n * (27 * (P 3).card) = 3 * (18 * n) * (P 3).card := by ring
        _ ≤ 3 * (25 * (n - 7)) * (P 3).card :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 h1)
        _ = 25 * (3 * (n - 7) * (P 3).card) := by ring
        _ ≤ 25 * (2 * n * (P 2).card) := Nat.mul_le_mul_left 25 hs3
        _ = 2 * n * (25 * (P 2).card) := by ring
    exact Nat.le_of_mul_le_mul_left h2 (by omega)
  have hr4 : 34 * (P 4).card ≤ 25 * (P 3).card := by
    have h1 : 17 * n ≤ 25 * (n - 8) := by omega
    have h2 : 2 * n * (34 * (P 4).card) ≤ 2 * n * (25 * (P 3).card) := by
      calc 2 * n * (34 * (P 4).card) = 4 * (17 * n) * (P 4).card := by ring
        _ ≤ 4 * (25 * (n - 8)) * (P 4).card :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 h1)
        _ = 25 * (4 * (n - 8) * (P 4).card) := by ring
        _ ≤ 25 * (2 * n * (P 3).card) := Nat.mul_le_mul_left 25 hs4
        _ = 2 * n * (25 * (P 3).card) := by ring
    exact Nat.le_of_mul_le_mul_left h2 (by omega)
  have hP1 : n.factorial ≤ 15 * (P 1).card := by linarith
  have hnat : (cyclePowerHypergraph n 1).card ≤
      15 * overlapCount (cyclePowerHypergraph n 1) S₀ 1 := by
    rw [hH_card, hP_card 1] at hP1
    exact Nat.le_of_mul_le_mul_left (by linarith) hF_pos
  have hreal : ((cyclePowerHypergraph n 1).card : ℝ) ≤
      15 * (overlapCount (cyclePowerHypergraph n 1) S₀ 1 : ℝ) := by exact_mod_cast hnat
  linarith

/-- Disproof of `ConditionP1` on `cyclePowerHypergraph n 1` at `r = n`, `α = 1 / 3` whenever
`25 ≤ n`, `0 < κ`, and `15 * K₀ < κ`: at `t = 1`, `f_{1, S} ≥ (1 / 15) |ℋ| > (K₀ / κ)^1 |ℋ|`. -/
theorem erratum_cyclePower_conditionP1_counterexample {n : ℕ} (hn : 25 ≤ n) {κ K₀ : ℝ}
    (hκ : 0 < κ) (hKκ : 15 * K₀ < κ) :
    ¬ ConditionP1 (cyclePowerHypergraph n 1) n κ (1 / 3) K₀ := by
  intro hp1; let S₀ := (SimpleGraph.cyclePowerGraph n 1).edgeFinset
  have hS₀ : S₀ ∈ cyclePowerHypergraph n 1 := edgeFinset_mem_cyclePowerHypergraph n 1
  have ht_up : ((1 : ℕ) : ℝ) ≤ (1 / 3 : ℝ) * (n : ℝ) := by
    have : (25 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    push_cast; linarith
  have hub := (conditionP1_iff.mp hp1) S₀ hS₀ 1 le_rfl ht_up
  have hlb := erratum_cyclePower_t1_overlap_lower_bound hn hS₀
  have hpos : (0 : ℝ) < ((cyclePowerHypergraph n 1).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨S₀, hS₀⟩
  have hdiv : K₀ / κ < 1 / 15 := by rw [div_lt_div_iff₀ hκ (by positivity)]; linarith
  have hstrict : (K₀ / κ) ^ 1 * ((cyclePowerHypergraph n 1).card : ℝ) <
      (1 / 15 : ℝ) * ((cyclePowerHypergraph n 1).card : ℝ) := by
    rw [pow_one]; exact mul_lt_mul_of_pos_right hdiv hpos
  linarith

end ErratumSingleEdgeOverlap

end Papers.arxiv_2210_08534
