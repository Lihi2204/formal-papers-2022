module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Brissette, Andy Huang, George
   Slota, "Parallel coarsening of graph data with spectral guarantees", arXiv:2204.11757 (v1),
   https://arxiv.org/abs/2204.11757. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_11757.Defs
import Papers.arxiv_2204_11757.SpectralLift
import Papers.arxiv_2204_11757.SingleMergeBounds

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Merge Discrepancy Analysis, Repaired Theorem 2, and Algorithm 1 (`arXiv:2204.11757v1`)

This module formalizes Section 2 of `arXiv:2204.11757v1` (`main.tex:122-158`):

- **Theorem 2 Proof Parts 1 & 2** (`main.tex:127-134`):
  - `merge_normalized_adj_diff_eq` and `merge_normalized_adj_diff_le`:
    `‖w_a/d_a - (w_a + w_b)/(d_a + d_b)‖_1 ≤ ε / (d_a/d_b + 1) ≤ ε`.
  - `sequential_merge_l1_discrepancy_le`: at merge step `k`, the intermediate supernodes have
    `ℓ_1` discrepancy at most `k ε` in the coarsened graph.
- **Repaired Theorem 2** (Theorem 2, `main.tex:122-125`):
  - `theorem2_repaired_sqrt`: `‖Λ(G) - Λ(Ĝ_s)‖_∞ ≤ ∑_{k=0}^{s-1} √(2 (k + 1) ε / 3)`.
  - `theorem2_repaired_sqrt_closed_form`: `‖Λ(G) - Λ(Ĝ_s)‖_∞ ≤ s * √(2 s ε / 3)`.
  - `theorem2_exact_twins`: exact spectral preservation for twin merges (`ε = 0`).
  - `theorem2_regular_disjoint_linear`: literal linear bound `‖Λ(G) - Λ(Ĝ_s)‖_∞ ≤ s * ε`
    for pairwise vertex-disjoint merges on any `d`-regular graph (`d > 0`).
- **Algorithm 1** (`main.tex:139-158`): formal edge-fitness ordering and spectral guarantee
  `approxGreedy_spectral_bound`.
-/

public section

open Finset Matrix

namespace Papers.arxiv_2204_11757

namespace SymmetricWeightGraph

/-! ### 4. Theorem 2 Proof Parts 1 & 2 (`main.tex:127-134`) -/

section Theorem2ProofParts

variable {V Vc : Type*} [Fintype V]

/-- **Theorem 2 Proof Part 1 (exact vector identity)** (`main.tex:127`):
`w_a/d_a - (w_a + w_b)/(d_a + d_b) = (1 / (d_a/d_b + 1)) * (w_a/d_a - w_b/d_b)`. -/
theorem merge_normalized_adj_diff_eq {G : SymmetricWeightGraph V} {a b : V}
    (ha : 0 < G.weightedDegree a) (hb : 0 < G.weightedDegree b) (x : V) :
    G.normAdjVec a x -
        (G.weight a x + G.weight b x) / (G.weightedDegree a + G.weightedDegree b) =
      (1 / (G.weightedDegree a / G.weightedDegree b + 1)) *
        (G.normAdjVec a x - G.normAdjVec b x) := by
  have hsum : G.weightedDegree a + G.weightedDegree b ≠ 0 := (add_pos ha hb).ne'
  have hden : G.weightedDegree a / G.weightedDegree b + 1 ≠ 0 := by positivity
  simp only [normAdjVec_apply]
  field_simp [ha.ne', hb.ne', hsum, hden]
  ring

/-- **Theorem 2 Proof Part 1 (`ℓ_1` inequality)** (`main.tex:127`):
if `‖w_a/d_a - w_b/d_b‖_1 ≤ ε`, then
`‖w_a/d_a - (w_a + w_b)/(d_a + d_b)‖_1 ≤ ε / (d_a/d_b + 1) ≤ ε`. -/
theorem merge_normalized_adj_diff_le {G : SymmetricWeightGraph V} {a b : V} {ε : ℝ}
    (ha : 0 < G.weightedDegree a) (hb : 0 < G.weightedDegree b)
    (hdist : G.normAdjL1Dist a b ≤ ε) :
    ∑ x : V, |G.normAdjVec a x -
        (G.weight a x + G.weight b x) / (G.weightedDegree a + G.weightedDegree b)| ≤
      ε / (G.weightedDegree a / G.weightedDegree b + 1) ∧
    ε / (G.weightedDegree a / G.weightedDegree b + 1) ≤ ε := by
  have hden_gt : 1 < G.weightedDegree a / G.weightedDegree b + 1 := by
    linarith [div_pos ha hb]
  have hden_pos : 0 < G.weightedDegree a / G.weightedDegree b + 1 := by linarith
  have hε : 0 ≤ ε := (G.normAdjL1Dist_nonneg a b).trans hdist
  constructor
  · calc ∑ x : V, |G.normAdjVec a x -
            (G.weight a x + G.weight b x) / (G.weightedDegree a + G.weightedDegree b)|
        = ∑ x : V, |(1 / (G.weightedDegree a / G.weightedDegree b + 1)) *
            (G.normAdjVec a x - G.normAdjVec b x)| := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [merge_normalized_adj_diff_eq ha hb x]
      _ = (1 / (G.weightedDegree a / G.weightedDegree b + 1)) * G.normAdjL1Dist a b := by
            rw [normAdjL1Dist_eq_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [abs_mul, abs_of_pos (one_div_pos.mpr hden_pos)]
      _ ≤ (1 / (G.weightedDegree a / G.weightedDegree b + 1)) * ε :=
            mul_le_mul_of_nonneg_left hdist (by positivity)
      _ = ε / (G.weightedDegree a / G.weightedDegree b + 1) := by ring
  · exact div_le_self hε hden_gt.le

/-- Uncoarsened-column normalized adjacency vector of supernode `c` under partition `π`:
`x ↦ (∑_{u ∈ fiber π c} w(u, x)) / d_c(c)`. -/
@[nolint defsWithUnderscore]
noncomputable def superNormAdjVec (G : SymmetricWeightGraph V) (π : V → Vc) (c : Vc) : V → ℝ :=
  fun x ↦ (∑ u ∈ fiber π c, G.weight u x) / (∑ u ∈ fiber π c, G.weightedDegree u)

/-- Evaluation formula for `superNormAdjVec`. -/
theorem superNormAdjVec_apply (G : SymmetricWeightGraph V) (π : V → Vc) (c : Vc) (x : V) :
    superNormAdjVec G π c x =
      (∑ u ∈ fiber π c, G.weight u x) / (∑ u ∈ fiber π c, G.weightedDegree u) := by rfl

/-- Column coarsening contracts `ℓ_1` discrepancy: for any partition `π : V → Vc`,
`‖w^c_{c₁}/d^c_{c₁} - w^c_{c₂}/d^c_{c₂}‖_1 ≤
  ∑_{x ∈ V} |superNormAdjVec c₁ x - superNormAdjVec c₂ x|`. -/
theorem coarsen_normAdjL1Dist_le [Fintype Vc] (G : SymmetricWeightGraph V) (π : V → Vc)
    (c₁ c₂ : Vc) :
    (G.coarsen π).normAdjL1Dist c₁ c₂ ≤
      ∑ x : V, |superNormAdjVec G π c₁ x - superNormAdjVec G π c₂ x| := by
  classical
  rw [normAdjL1Dist_eq_sum]
  have hpart :
      ∑ x : V, |superNormAdjVec G π c₁ x - superNormAdjVec G π c₂ x| =
        ∑ c' : Vc, ∑ x ∈ fiber π c', |superNormAdjVec G π c₁ x - superNormAdjVec G π c₂ x| := by
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext x; simp [mem_fiber]
    · intro a _ b _ hab
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x ha hb
      exact hab (((mem_fiber π).mp ha).symm.trans ((mem_fiber π).mp hb))
  rw [hpart]
  refine Finset.sum_le_sum fun c' _ ↦ ?_
  have heq : (G.coarsen π).normAdjVec c₁ c' - (G.coarsen π).normAdjVec c₂ c' =
      ∑ x ∈ fiber π c', (superNormAdjVec G π c₁ x - superNormAdjVec G π c₂ x) := by
    simp only [normAdjVec_apply, coarsen_weight, coarsen_weightedDegree, superNormAdjVec,
      Finset.sum_sub_distrib, ← Finset.sum_div]
    rw [Finset.sum_comm (s := fiber π c₁), Finset.sum_comm (s := fiber π c₂)]
  rw [heq]
  exact Finset.abs_sum_le_sum_abs _ _

/-- Convexity bound for a supernode's normalized adjacency vector: if every vertex `u` in the
fiber of `c` satisfies `‖w_{u₀}/d_{u₀} - w_u/d_u‖_1 ≤ B`, then
`∑_x |w_{u₀}(x)/d_{u₀} - superNormAdjVec c x| ≤ B`. -/
theorem normAdjL1Dist_superNormAdjVec_le {G : SymmetricWeightGraph V} {π : V → Vc}
    {c : Vc} {u₀ : V} {B : ℝ} (hpos : G.HasPosDegrees) (hu₀ : u₀ ∈ fiber π c)
    (hB : ∀ u ∈ fiber π c, G.normAdjL1Dist u₀ u ≤ B) :
    ∑ x : V, |G.normAdjVec u₀ x - superNormAdjVec G π c x| ≤ B := by
  have hdc_pos : 0 < ∑ u ∈ fiber π c, G.weightedDegree u :=
    Finset.sum_pos (fun u _ ↦ hpos.pos u) ⟨u₀, hu₀⟩
  have hpt : ∀ x : V,
      |G.normAdjVec u₀ x - superNormAdjVec G π c x| ≤
        (∑ u ∈ fiber π c, G.weightedDegree u * |G.normAdjVec u₀ x - G.normAdjVec u x|) /
          (∑ u ∈ fiber π c, G.weightedDegree u) := by
    intro x
    have hid : G.normAdjVec u₀ x - superNormAdjVec G π c x =
        (∑ u ∈ fiber π c, G.weightedDegree u * (G.normAdjVec u₀ x - G.normAdjVec u x)) /
          (∑ u ∈ fiber π c, G.weightedDegree u) := by
      have hterm : ∑ u ∈ fiber π c, G.weightedDegree u * (G.normAdjVec u₀ x - G.normAdjVec u x) =
          (∑ u ∈ fiber π c, G.weightedDegree u) * G.normAdjVec u₀ x -
            ∑ u ∈ fiber π c, G.weight u x := by
        calc ∑ u ∈ fiber π c, G.weightedDegree u * (G.normAdjVec u₀ x - G.normAdjVec u x)
            = ∑ u ∈ fiber π c, (G.weightedDegree u * G.normAdjVec u₀ x - G.weight u x) := by
                refine Finset.sum_congr rfl fun u _ ↦ ?_
                rw [mul_sub, normAdjVec_apply G u x, mul_div_cancel₀ _ (hpos.pos u).ne']
          _ = (∑ u ∈ fiber π c, G.weightedDegree u) * G.normAdjVec u₀ x -
                ∑ u ∈ fiber π c, G.weight u x := by
                rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
      rw [hterm, sub_div, mul_div_cancel_left₀ _ hdc_pos.ne', superNormAdjVec]
    rw [hid, abs_div, abs_of_pos hdc_pos]
    refine div_le_div_of_nonneg_right ?_ hdc_pos.le
    calc |∑ u ∈ fiber π c, G.weightedDegree u * (G.normAdjVec u₀ x - G.normAdjVec u x)|
        ≤ ∑ u ∈ fiber π c, |G.weightedDegree u * (G.normAdjVec u₀ x - G.normAdjVec u x)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ = ∑ u ∈ fiber π c, G.weightedDegree u * |G.normAdjVec u₀ x - G.normAdjVec u x| := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [abs_mul, abs_of_pos (hpos.pos u)]
  calc ∑ x : V, |G.normAdjVec u₀ x - superNormAdjVec G π c x|
      ≤ ∑ x : V,
          (∑ u ∈ fiber π c, G.weightedDegree u * |G.normAdjVec u₀ x - G.normAdjVec u x|) /
            (∑ u ∈ fiber π c, G.weightedDegree u) := Finset.sum_le_sum fun x _ ↦ hpt x
    _ = (∑ u ∈ fiber π c, G.weightedDegree u * G.normAdjL1Dist u₀ u) /
          (∑ u ∈ fiber π c, G.weightedDegree u) := by
          rw [← Finset.sum_div, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [normAdjL1Dist_eq_sum, Finset.mul_sum]
    _ ≤ (∑ u ∈ fiber π c, G.weightedDegree u * B) /
          (∑ u ∈ fiber π c, G.weightedDegree u) := by
          refine div_le_div_of_nonneg_right ?_ hdc_pos.le
          exact Finset.sum_le_sum fun u hu ↦ mul_le_mul_of_nonneg_left (hB u hu) (hpos.pos u).le
    _ = B := by
          rw [← Finset.sum_mul, mul_div_cancel_left₀ _ hdc_pos.ne']

/-- Total merged-component excess `∑_c (|fiber c| - 1)` is bounded by the number of merges. -/
theorem sum_fiber_card_sub_one_le_length (L : List (V × V))
    [inst : Fintype (Quotient (mergeSetoid L))] :
    ∑ c : Quotient (mergeSetoid L), ((fiber (mergeProj L) c).card - 1) ≤ L.length := by
  classical
  revert inst
  induction L with
  | nil =>
      intro inst
      have hcard : ∀ c : Quotient (mergeSetoid ([] : List (V × V))),
          (fiber (mergeProj ([] : List (V × V))) c).card = 1 := by
        intro c
        obtain ⟨u, rfl⟩ := mergeProj_surjective ([] : List (V × V)) c
        have hfib : fiber (mergeProj ([] : List (V × V))) (mergeProj [] u) = {u} := by
          ext x
          simp only [mem_fiber, Finset.mem_singleton]
          constructor
          · intro hx
            have hrel := (mergeProj_eq_iff ([] : List (V × V)) x u).mp hx
            clear hx
            induction hrel with
            | rel _ _ h => simp at h
            | refl _ => rfl
            | symm _ _ _ ih => exact ih.symm
            | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
          · rintro rfl; rfl
        rw [hfib, Finset.card_singleton]
      simp [hcard]
  | cons p L ih =>
      intro inst
      rcases p with ⟨a, b⟩
      let q₁ := mergeProj L
      let q₂ := mergeProj ((a, b) :: L)
      obtain ⟨f, hf_comp⟩ := mergeProj_lift L q₂ fun x y hxy ↦
        (mergeProj_eq_iff ((a, b) :: L) x y).mpr (by
          induction hxy with
          | rel u v huv => exact Relation.EqvGen.rel u v (List.mem_cons_of_mem _ huv)
          | refl u => exact Relation.EqvGen.refl u
          | symm u v _ ih' => exact Relation.EqvGen.symm u v ih'
          | trans u v w _ _ ih₁ ih₂ => exact Relation.EqvGen.trans u v w ih₁ ih₂)
      have hker : ∀ x y : V, q₂ x = q₂ y ↔
          q₁ x = q₁ y ∨ (q₁ x = q₁ a ∧ q₁ y = q₁ b) ∨ (q₁ x = q₁ b ∧ q₁ y = q₁ a) := by
        intro x y
        constructor
        · intro hxy
          have hrel := (mergeProj_eq_iff ((a, b) :: L) x y).mp hxy
          clear hxy
          induction hrel with
          | rel u v huv =>
              rcases List.mem_cons.mp huv with h | h
              · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
                exact Or.inr (Or.inl ⟨rfl, rfl⟩)
              · exact Or.inl ((mergeProj_eq_iff L u v).mpr (Relation.EqvGen.rel u v h))
          | refl u => exact Or.inl rfl
          | symm u v _ ih' =>
              rcases ih' with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inl h.symm
              · exact Or.inr (Or.inr ⟨h2, h1⟩)
              · exact Or.inr (Or.inl ⟨h2, h1⟩)
          | trans u v w _ _ ih₁ ih₂ =>
              rcases ih₁ with h1 | ⟨h1a, h1b⟩ | ⟨h1b, h1a⟩ <;>
                rcases ih₂ with h2 | ⟨h2a, h2b⟩ | ⟨h2b, h2a⟩
              · exact Or.inl (h1.trans h2)
              · exact Or.inr (Or.inl ⟨h1.trans h2a, h2b⟩)
              · exact Or.inr (Or.inr ⟨h1.trans h2b, h2a⟩)
              · exact Or.inr (Or.inl ⟨h1a, h2.symm.trans h1b⟩)
              · exact Or.inr (Or.inl ⟨h1a, h2b⟩)
              · exact Or.inl (h1a.trans h2a.symm)
              · exact Or.inr (Or.inr ⟨h1b, h2.symm.trans h1a⟩)
              · exact Or.inl (h1b.trans h2b.symm)
              · exact Or.inr (Or.inr ⟨h1b, h2a⟩)
        · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
          · calc q₂ x = f (q₁ x) := (hf_comp x).symm
              _ = f (q₁ y) := congrArg f h
              _ = q₂ y := hf_comp y
          · have hab : q₂ a = q₂ b :=
              (mergeProj_eq_iff ((a, b) :: L) a b).mpr (Relation.EqvGen.rel a b List.mem_cons_self)
            calc q₂ x = f (q₁ x) := (hf_comp x).symm
              _ = f (q₁ a) := by rw [h1]
              _ = q₂ a := hf_comp a
              _ = q₂ b := hab
              _ = f (q₁ b) := (hf_comp b).symm
              _ = f (q₁ y) := by rw [h2]
              _ = q₂ y := hf_comp y
          · have hba : q₂ b = q₂ a :=
              (mergeProj_eq_iff ((a, b) :: L) b a).mpr
                (Relation.EqvGen.symm a b (Relation.EqvGen.rel a b List.mem_cons_self))
            calc q₂ x = f (q₁ x) := (hf_comp x).symm
              _ = f (q₁ b) := by rw [h1]
              _ = q₂ b := hf_comp b
              _ = q₂ a := hba
              _ = f (q₁ a) := (hf_comp a).symm
              _ = f (q₁ y) := by rw [h2]
              _ = q₂ y := hf_comp y
      have hsub_sum : ∀ (M : List (V × V)) [Fintype (Quotient (mergeSetoid M))],
          ∑ c : Quotient (mergeSetoid M), ((fiber (mergeProj M) c).card - 1) +
            Fintype.card (Quotient (mergeSetoid M)) = Fintype.card V := by
        intro M _
        have hg := mergeProj_surjective M
        have h1 : ∀ c : Quotient (mergeSetoid M),
            ((fiber (mergeProj M) c).card - 1) + 1 = (fiber (mergeProj M) c).card := fun c ↦
          Nat.sub_add_cancel (Finset.card_pos.mpr (fiber_nonempty_of_surjective hg c))
        calc ∑ c : Quotient (mergeSetoid M), ((fiber (mergeProj M) c).card - 1) +
              Fintype.card (Quotient (mergeSetoid M))
            = ∑ c : Quotient (mergeSetoid M), ((fiber (mergeProj M) c).card - 1) +
                ∑ _c : Quotient (mergeSetoid M), 1 := by simp
          _ = ∑ c : Quotient (mergeSetoid M), (((fiber (mergeProj M) c).card - 1) + 1) :=
                (Finset.sum_add_distrib).symm
          _ = ∑ c : Quotient (mergeSetoid M), (fiber (mergeProj M) c).card :=
                Finset.sum_congr rfl fun c _ ↦ h1 c
          _ = Fintype.card V := by
              have hbi : (Finset.univ : Finset V) = Finset.univ.biUnion (fiber (mergeProj M)) := by
                ext x; simp [mem_fiber]
              rw [← Finset.card_univ, hbi, Finset.card_biUnion]
              intro c₁ _ c₁' _ hne
              dsimp only [Function.onFun]
              rw [Finset.disjoint_left]
              intro x h1' h2'
              exact hne (((mem_fiber (mergeProj M)).mp h1').symm.trans
                ((mem_fiber (mergeProj M)).mp h2'))
      have h1 := hsub_sum L
      have h2 := hsub_sum ((a, b) :: L)
      have hih := ih
      have hcard_Q : Fintype.card (Quotient (mergeSetoid L)) ≤
          Fintype.card (Quotient (mergeSetoid ((a, b) :: L))) + 1 := by
        by_cases hab : q₁ a = q₁ b
        · have hinj : Function.Injective f := by
            intro c₁ c₁' hEq
            obtain ⟨x, rfl⟩ := mergeProj_surjective L c₁
            obtain ⟨y, rfl⟩ := mergeProj_surjective L c₁'
            rw [hf_comp x, hf_comp y] at hEq
            rcases (hker x y).mp hEq with h | ⟨h1', h2'⟩ | ⟨h1', h2'⟩
            · exact h
            · exact h1'.trans (hab.trans h2'.symm)
            · exact h1'.trans (hab.symm.trans h2'.symm)
          have hle := Fintype.card_le_of_injective f hinj
          omega
        · have hinj_sub :
              Function.Injective (fun c : {c : Quotient (mergeSetoid L) // c ≠ q₁ b} ↦ f c.1) := by
            rintro ⟨c₁, hc₁⟩ ⟨c₁', hc₁'⟩ hEq
            obtain ⟨x, rfl⟩ := mergeProj_surjective L c₁
            obtain ⟨y, rfl⟩ := mergeProj_surjective L c₁'
            dsimp only at hEq
            rw [hf_comp x, hf_comp y] at hEq
            apply Subtype.ext
            rcases (hker x y).mp hEq with h | ⟨_, h2'⟩ | ⟨h1', _⟩
            · exact h
            · exact absurd h2' hc₁'
            · exact absurd h1' hc₁
          have hle := Fintype.card_le_of_injective _ hinj_sub
          have hsub_card : Fintype.card {c : Quotient (mergeSetoid L) // c ≠ q₁ b} =
              Fintype.card (Quotient (mergeSetoid L)) - 1 := by
            rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
          have hpos_Q : 1 ≤ Fintype.card (Quotient (mergeSetoid L)) :=
            Fintype.card_pos_iff.mpr ⟨q₁ a⟩
          omega
      simp only [List.length_cons]
      omega

/-- Within any merged supernode of `L`, pairwise `ℓ_1` discrepancy is at most
`(|fiber| - 1) * ε`. -/
theorem normAdjL1Dist_le_of_mergeProj_eq {G : SymmetricWeightGraph V} {L : List (V × V)} {ε : ℝ}
    (hε : 0 ≤ ε) (hL : ∀ p ∈ L, G.normAdjL1Dist p.1 p.2 ≤ ε)
    {u v : V} (huv : mergeProj L u = mergeProj L v) :
    G.normAdjL1Dist u v ≤ (((fiber (mergeProj L) (mergeProj L u)).card - 1 : ℕ) : ℝ) * ε := by
  classical
  let H : SimpleGraph V := SimpleGraph.fromRel fun x y ↦ (x, y) ∈ L
  have hreach : H.Reachable u v := by
    have hrel := (mergeProj_eq_iff L u v).mp huv
    clear huv
    induction hrel with
    | rel x y hxy =>
        by_cases h : x = y
        · subst h; exact SimpleGraph.Reachable.refl x
        · exact SimpleGraph.Adj.reachable ⟨h, Or.inl hxy⟩
    | refl x => exact SimpleGraph.Reachable.refl x
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  obtain ⟨w⟩ := hreach
  let p := w.toPath
  have hwalk_bound : ∀ {x y : V} (q : H.Walk x y),
      G.normAdjL1Dist x y ≤ (q.length : ℝ) * ε := by
    intro x y q
    induction q with
    | nil => simp
    | @cons x y z hadj q ih =>
        have hstep : G.normAdjL1Dist x y ≤ ε := by
          rcases hadj.2 with h | h
          · exact hL (x, y) h
          · rw [normAdjL1Dist_comm]; exact hL (y, x) h
        have htri := G.normAdjL1Dist_triangle x y z
        simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
        linarith
  have hwalk_eq : ∀ {x y : V}, H.Walk x y → mergeProj L x = mergeProj L y := by
    intro x y q
    induction q with
    | nil => rfl
    | @cons a b c hadj _ ih =>
        have hab : mergeProj L a = mergeProj L b := by
          rcases hadj.2 with h | h
          · exact (mergeProj_eq_iff L a b).mpr (Relation.EqvGen.rel a b h)
          · exact (mergeProj_eq_iff L a b).mpr
              (Relation.EqvGen.symm b a (Relation.EqvGen.rel b a h))
        exact hab.trans ih
  have hsub : ∀ x ∈ p.1.support, x ∈ fiber (mergeProj L) (mergeProj L u) := by
    intro x hx
    rw [mem_fiber]
    have hrx : H.Reachable u x :=
      SimpleGraph.Walk.reachable_of_mem_support p.1.start_mem_support hx
    obtain ⟨q⟩ := hrx
    exact (hwalk_eq q).symm
  have hnodup : p.1.support.Nodup := p.2.support_nodup
  have hlen_le : p.1.support.length ≤ (fiber (mergeProj L) (mergeProj L u)).card := by
    have htoFinset : p.1.support.toFinset ⊆ fiber (mergeProj L) (mergeProj L u) := by
      intro x hx
      exact hsub x (List.mem_toFinset.mp hx)
    calc p.1.support.length
        = p.1.support.toFinset.card := (List.toFinset_card_of_nodup hnodup).symm
      _ ≤ (fiber (mergeProj L) (mergeProj L u)).card := Finset.card_le_card htoFinset
  have hplen : p.1.length ≤ (fiber (mergeProj L) (mergeProj L u)).card - 1 := by
    have hsupp := SimpleGraph.Walk.length_support p.1
    omega
  exact (hwalk_bound p.1).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hplen) hε)

/-- **Theorem 2 Proof Part 2 (exact supernode `ℓ_1` discrepancy bound)** (`main.tex:129`):
after performing a sequence `L` of merges each having original discrepancy `≤ ε`, if the next
merge `(a, b)` satisfies `‖w_a/d_a - w_b/d_b‖_1 ≤ ε` and joins two distinct supernodes
`[a] ≠ [b]` of `G.coarsenMerges L`, then their coarsened normalized-adjacency `ℓ_1` discrepancy
is at most `(|L| + 1) * ε`. -/
theorem sequential_merge_l1_discrepancy_le {G : SymmetricWeightGraph V} {L : List (V × V)}
    [Fintype (Quotient (mergeSetoid L))]
    {a b : V} {ε : ℝ} (hpos : G.HasPosDegrees)
    (hL : ∀ p ∈ L, G.normAdjL1Dist p.1 p.2 ≤ ε) (hab : G.normAdjL1Dist a b ≤ ε)
    (hne : mergeProj L a ≠ mergeProj L b) :
    (G.coarsenMerges L).normAdjL1Dist (mergeProj L a) (mergeProj L b) ≤
      ((L.length + 1 : ℕ) : ℝ) * ε := by
  classical
  have hε : 0 ≤ ε := (G.normAdjL1Dist_nonneg a b).trans hab
  let π := mergeProj L
  let ca := π a
  let cb := π b
  have hca : ∑ x : V, |G.normAdjVec a x - superNormAdjVec G π ca x| ≤
      (((fiber π ca).card - 1 : ℕ) : ℝ) * ε := by
    refine normAdjL1Dist_superNormAdjVec_le hpos (self_mem_fiber π a) fun u hu ↦ ?_
    exact normAdjL1Dist_le_of_mergeProj_eq hε hL ((mem_fiber π).mp hu).symm
  have hcb : ∑ x : V, |G.normAdjVec b x - superNormAdjVec G π cb x| ≤
      (((fiber π cb).card - 1 : ℕ) : ℝ) * ε := by
    refine normAdjL1Dist_superNormAdjVec_le hpos (self_mem_fiber π b) fun u hu ↦ ?_
    exact normAdjL1Dist_le_of_mergeProj_eq hε hL ((mem_fiber π).mp hu).symm
  have hsuper : ∑ x : V, |superNormAdjVec G π ca x - superNormAdjVec G π cb x| ≤
      (((fiber π ca).card - 1 : ℕ) : ℝ) * ε + ε + (((fiber π cb).card - 1 : ℕ) : ℝ) * ε := by
    have htri : ∑ x : V, |superNormAdjVec G π ca x - superNormAdjVec G π cb x| ≤
        ∑ x : V, |G.normAdjVec a x - superNormAdjVec G π ca x| +
          G.normAdjL1Dist a b +
          ∑ x : V, |G.normAdjVec b x - superNormAdjVec G π cb x| := by
      rw [normAdjL1Dist_eq_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x _ ↦ ?_
      have h1 := abs_sub_le (superNormAdjVec G π ca x) (G.normAdjVec a x) (superNormAdjVec G π cb x)
      have h2 := abs_sub_le (G.normAdjVec a x) (G.normAdjVec b x) (superNormAdjVec G π cb x)
      rw [abs_sub_comm (superNormAdjVec G π ca x) (G.normAdjVec a x)] at h1
      linarith
    linarith
  have hpair_sum : ((fiber π ca).card - 1) + ((fiber π cb).card - 1) ≤ L.length := by
    have hsub : ({ca, cb} : Finset (Quotient (mergeSetoid L))) ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.sum_le_sum_of_subset hsub (f := fun c ↦ (fiber π c).card - 1)
    rw [Finset.sum_pair hne] at hle
    exact hle.trans (sum_fiber_card_sub_one_le_length L)
  have hpair_cast : (((fiber π ca).card - 1 : ℕ) : ℝ) + (((fiber π cb).card - 1 : ℕ) : ℝ) + 1 ≤
      ((L.length + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_le_add_right hpair_sum 1
  calc (G.coarsenMerges L).normAdjL1Dist ca cb
      ≤ ∑ x : V, |superNormAdjVec G π ca x - superNormAdjVec G π cb x| := by
          rw [coarsenMerges_eq]
          exact coarsen_normAdjL1Dist_le G π ca cb
    _ ≤ (((fiber π ca).card - 1 : ℕ) : ℝ) * ε + ε + (((fiber π cb).card - 1 : ℕ) : ℝ) * ε :=
          hsuper
    _ = ((((fiber π ca).card - 1 : ℕ) : ℝ) + (((fiber π cb).card - 1 : ℕ) : ℝ) + 1) * ε := by
          ring
    _ ≤ ((L.length + 1 : ℕ) : ℝ) * ε := mul_le_mul_of_nonneg_right hpair_cast hε

/-! ### 5. Repaired Theorem 2 (`main.tex:122-125`) -/

/-- General one-step lifted spectral shift from a quadratic-form bound `C` on the coarsened
rank-at-most-2 perturbation `M(G_L) - Π_+ M(G_L) Π_+`. -/
private lemma spectralInfDist_liftMerges_cons_le_of_quad_bound {G : SymmetricWeightGraph V}
    {L : List (V × V)} {a b : V} {C : ℝ} (hpos : G.HasPosDegrees) (hC : 0 ≤ C)
    (hquad :
      ∀ [Fintype (Quotient (mergeSetoid L))] [DecidableEq (Quotient (mergeSetoid L))],
      mergeProj L a ≠ mergeProj L b →
      ∀ y : Quotient (mergeSetoid L) → ℝ,
        |y ⬝ᵥ (((G.coarsenMerges L).normAdjMatrix -
          (1 - Matrix.vecMulVec (eMinus (G.coarsenMerges L) (mergeProj L a) (mergeProj L b))
            (eMinus (G.coarsenMerges L) (mergeProj L a) (mergeProj L b))) *
          (G.coarsenMerges L).normAdjMatrix *
          (1 - Matrix.vecMulVec (eMinus (G.coarsenMerges L) (mergeProj L a) (mergeProj L b))
            (eMinus (G.coarsenMerges L) (mergeProj L a) (mergeProj L b)))) *ᵥ y)| ≤
          C * (y ⬝ᵥ y)) :
    spectralInfDist (G.liftMerges L) (G.liftMerges ((a, b) :: L)) ≤ C := by
  classical
  let q₁ := mergeProj L
  let q₂ := mergeProj ((a, b) :: L)
  let G₁ := G.coarsenMerges L
  have hpos₁ : G₁.HasPosDegrees := by
    dsimp only [G₁]
    rw [coarsenMerges_eq]
    exact coarsen_hasPosDegrees hpos (mergeProj_surjective L)
  have hlift_L : ∀ x y : V, q₁ x = q₁ y → q₂ x = q₂ y := fun x y hxy ↦
    (mergeProj_eq_iff ((a, b) :: L) x y).mpr (by
      have hrel := (mergeProj_eq_iff L x y).mp hxy
      clear hxy
      induction hrel with
      | rel u v huv => exact Relation.EqvGen.rel u v (List.mem_cons_of_mem _ huv)
      | refl u => exact Relation.EqvGen.refl u
      | symm u v _ ih => exact Relation.EqvGen.symm u v ih
      | trans u v w _ _ ih₁ ih₂ => exact Relation.EqvGen.trans u v w ih₁ ih₂)
  by_cases heq_ab : q₁ a = q₁ b
  · have hker : ∀ x y : V, q₂ x = q₂ y ↔ q₁ x = q₁ y := by
      intro x y
      constructor
      · intro hxy
        have hrel := (mergeProj_eq_iff ((a, b) :: L) x y).mp hxy
        clear hxy
        induction hrel with
        | rel u v huv =>
            rcases List.mem_cons.mp huv with h | h
            · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact heq_ab
            · exact (mergeProj_eq_iff L u v).mpr (Relation.EqvGen.rel u v h)
        | refl u => rfl
        | symm u v _ ih => exact ih.symm
        | trans u v w _ _ ih₁ ih₂ => exact ih₁.trans ih₂
      · exact hlift_L x y
    have hlift_eq : G.liftMerges ((a, b) :: L) = G.liftMerges L := by
      rw [liftMerges_eq, liftMerges_eq]
      exact G.lift_eq_of_kernel_eq hker
    rw [hlift_eq, spectralInfDist_self]
    exact hC
  · let σ := pairMergeProj (q₁ a) (q₁ b)
    have hker : ∀ x y : V, q₂ x = q₂ y ↔ (σ ∘ q₁) x = (σ ∘ q₁) y := by
      intro x y
      simp only [Function.comp_apply, σ, pairMergeProj_eq_iff]
      constructor
      · intro hxy
        have hrel := (mergeProj_eq_iff ((a, b) :: L) x y).mp hxy
        clear hxy
        induction hrel with
        | rel u v huv =>
            rcases List.mem_cons.mp huv with h | h
            · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
              exact Or.inr (Or.inl ⟨rfl, rfl⟩)
            · exact Or.inl ((mergeProj_eq_iff L u v).mpr (Relation.EqvGen.rel u v h))
        | refl u => exact Or.inl rfl
        | symm u v _ ih =>
            rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl h.symm
            · exact Or.inr (Or.inr ⟨h2, h1⟩)
            · exact Or.inr (Or.inl ⟨h2, h1⟩)
        | trans u v w _ _ ih₁ ih₂ =>
            rcases ih₁ with h1 | ⟨h1a, h1b⟩ | ⟨h1b, h1a⟩ <;>
              rcases ih₂ with h2 | ⟨h2a, h2b⟩ | ⟨h2b, h2a⟩
            · exact Or.inl (h1.trans h2)
            · exact Or.inr (Or.inl ⟨h1.trans h2a, h2b⟩)
            · exact Or.inr (Or.inr ⟨h1.trans h2b, h2a⟩)
            · exact Or.inr (Or.inl ⟨h1a, h2.symm.trans h1b⟩)
            · exact Or.inr (Or.inl ⟨h1a, h2b⟩)
            · exact Or.inl (h1a.trans h2a.symm)
            · exact Or.inr (Or.inr ⟨h1b, h2.symm.trans h1a⟩)
            · exact Or.inl (h1b.trans h2b.symm)
            · exact Or.inr (Or.inr ⟨h1b, h2a⟩)
      · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact hlift_L x y h
        · exact (hlift_L x a h1).trans
            (((mergeProj_eq_iff ((a, b) :: L) a b).mpr
              (Relation.EqvGen.rel a b List.mem_cons_self)).trans (hlift_L y b h2).symm)
        · exact (hlift_L x b h1).trans
            (((mergeProj_eq_iff ((a, b) :: L) b a).mpr
              (Relation.EqvGen.symm a b (Relation.EqvGen.rel a b List.mem_cons_self))).trans
              (hlift_L y a h2).symm)
    have hlift_eq : G.liftMerges ((a, b) :: L) = G.lift (σ ∘ q₁) := by
      rw [liftMerges_eq]
      exact G.lift_eq_of_kernel_eq hker
    rw [hlift_eq, spectralInfDist_le_iff hC]
    intro i
    let Q₁ := liftIsometry q₁
    let Q_deg := degIsometry G₁ σ
    let Q_comp := Q₁ * Q_deg
    have hQ₁ : Q₁ᵀ * Q₁ = 1 := liftIsometry_transpose_mul (mergeProj_surjective L)
    have hQ_deg : Q_degᵀ * Q_deg = 1 :=
      degIsometry_transpose_mul hpos₁ (pairMergeProj_surjective (q₁ a) (q₁ b))
    have hQ_comp : Q_compᵀ * Q_comp = 1 := by
      dsimp only [Q_comp]
      rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Q₁ᵀ Q₁ Q_deg, hQ₁,
        Matrix.one_mul, hQ_deg]
    have hQ₂ : (liftIsometry (σ ∘ q₁))ᵀ * liftIsometry (σ ∘ q₁) = 1 :=
      liftIsometry_transpose_mul ((pairMergeProj_surjective _ _).comp (mergeProj_surjective L))
    have hG₂_eq : G.coarsen (σ ∘ q₁) = G₁.coarsenPair (q₁ a) (q₁ b) := by
      dsimp only [G₁]
      rw [coarsenMerges_eq, coarsenPair_eq]
      exact (G.coarsen_comp q₁ σ).symm
    let P₁ := 1 - Matrix.vecMulVec (eMinus G₁ (q₁ a) (q₁ b)) (eMinus G₁ (q₁ a) (q₁ b))
    let M₁_proj := P₁ * G₁.normAdjMatrix * P₁
    have hconj_eq : Q_comp * (G₁.coarsenPair (q₁ a) (q₁ b)).normAdjMatrix * Q_compᵀ =
        Q₁ * M₁_proj * Q₁ᵀ := by
      dsimp only [Q_comp, M₁_proj, P₁]
      rw [Matrix.transpose_mul, ← degIsometry_pairMerge_conj_eq_proj hpos₁ heq_ab]
      simp only [Q_deg, σ, Matrix.mul_assoc]
    have hH_1 : (1 - Q₁ * G₁.normAdjMatrix * Q₁ᵀ).IsHermitian :=
      Matrix.isHermitian_one.sub (isHermitian_conj_isometry Q₁ G₁.isHermitian_normAdjMatrix)
    have hH_2_lift : (1 - liftIsometry (σ ∘ q₁) * (G.coarsen (σ ∘ q₁)).normAdjMatrix *
        (liftIsometry (σ ∘ q₁))ᵀ).IsHermitian :=
      Matrix.isHermitian_one.sub (isHermitian_conj_isometry (liftIsometry (σ ∘ q₁))
        (G.coarsen (σ ∘ q₁)).isHermitian_normAdjMatrix)
    have hH_2_proj : (1 - Q₁ * M₁_proj * Q₁ᵀ).IsHermitian := by
      have h := Matrix.isHermitian_one.sub
        (isHermitian_conj_isometry Q_comp (G₁.coarsenPair (q₁ a) (q₁ b)).isHermitian_normAdjMatrix)
      rwa [hconj_eq] at h
    have hL₁ : (G.liftMerges L).normLaplacian = 1 - Q₁ * G₁.normAdjMatrix * Q₁ᵀ := by
      dsimp only [G₁]
      rw [liftMerges_eq, normLaplacian_eq_one_sub (lift_hasPosDegrees hpos), normAdjMatrix_lift_eq,
        coarsenMerges_eq]
    have hL₂ : (G.lift (σ ∘ q₁)).normLaplacian =
        1 - liftIsometry (σ ∘ q₁) * (G.coarsen (σ ∘ q₁)).normAdjMatrix *
          (liftIsometry (σ ∘ q₁))ᵀ := by
      rw [normLaplacian_eq_one_sub (lift_hasPosDegrees hpos), normAdjMatrix_lift_eq]
    have heig₁ : (G.liftMerges L).normLapEigenvalue i = hH_1.eigenvalues₀ i.rev := by
      rw [normLapEigenvalue_apply]; congr 2
    have heig₂ : (G.lift (σ ∘ q₁)).normLapEigenvalue i = hH_2_proj.eigenvalues₀ i.rev := by
      rw [normLapEigenvalue_apply]
      have h1 : (G.lift (σ ∘ q₁)).isHermitian_normLaplacian.eigenvalues₀ i.rev =
          hH_2_lift.eigenvalues₀ i.rev := by congr 2
      rw [h1]
      have h2 := eigenvalues₀_one_sub_conj_isometry_eq hQ₂ hQ_comp
        (G.coarsen (σ ∘ q₁)).isHermitian_normAdjMatrix
      rw [congr_fun h2 i.rev]
      congr 2
      rw [hG₂_eq, hconj_eq]
    rw [heig₁, heig₂]
    refine abs_eigenvalues₀_sub_le_of_quad_bound hH_1 hH_2_proj (fun x ↦ ?_) i.rev
    have hsub : (1 - Q₁ * G₁.normAdjMatrix * Q₁ᵀ) - (1 - Q₁ * M₁_proj * Q₁ᵀ) =
        -(Q₁ * (G₁.normAdjMatrix - M₁_proj) * Q₁ᵀ) := by
      simp only [Matrix.mul_sub, Matrix.sub_mul]
      abel
    rw [hsub, Matrix.neg_mulVec, dotProduct_neg, abs_neg]
    exact quad_bound_conj_isometry hQ₁ hC (fun y ↦ hquad heq_ab y) x

/-- One-step lifted spectral shift when adding a single merge `(a, b)` to an existing merge list
`L`: `‖Λ(Ĝ_L) - Λ(Ĝ_{(a,b)::L})‖_∞ ≤ √(2 * (|L| + 1) * ε / 3)`. -/
private lemma spectralInfDist_liftMerges_cons_le {G : SymmetricWeightGraph V} {L : List (V × V)}
    {a b : V} {ε : ℝ} (hpos : G.HasPosDegrees)
    (hL : ∀ p ∈ L, G.normAdjL1Dist p.1 p.2 ≤ ε) (hab : G.normAdjL1Dist a b ≤ ε) :
    spectralInfDist (G.liftMerges L) (G.liftMerges ((a, b) :: L)) ≤
      Real.sqrt (2 * ((L.length + 1 : ℕ) : ℝ) * ε / 3) := by
  classical
  refine spectralInfDist_liftMerges_cons_le_of_quad_bound hpos (Real.sqrt_nonneg _) ?_
  intro _ _ heq_ab y
  let G₁ := G.coarsenMerges L
  let q₁ := mergeProj L
  have hpos₁ : G₁.HasPosDegrees := by
    dsimp only [G₁]
    rw [coarsenMerges_eq]
    exact coarsen_hasPosDegrees hpos (mergeProj_surjective L)
  let epsStep : ℝ := ((L.length + 1 : ℕ) : ℝ) * ε
  have hε : 0 ≤ ε := (G.normAdjL1Dist_nonneg a b).trans hab
  have hstep_dist : G₁.normAdjL1Dist (q₁ a) (q₁ b) ≤ epsStep :=
    sequential_merge_l1_discrepancy_le hpos hL hab heq_ab
  have hepsStep_nn : 0 ≤ epsStep := by positivity
  have hr_le : Real.sqrt ((G₁.normAdjMatrix *ᵥ eMinus G₁ (q₁ a) (q₁ b)) ⬝ᵥ
      (G₁.normAdjMatrix *ᵥ eMinus G₁ (q₁ a) (q₁ b))) ≤ Real.sqrt (epsStep / 2) :=
    Real.sqrt_le_sqrt (by linarith [dotProduct_normAdjMatrix_mulVec_eMinus_le hpos₁ heq_ab])
  have hC_eq : (2 / Real.sqrt 3) * Real.sqrt (epsStep / 2) =
      Real.sqrt (2 * ((L.length + 1 : ℕ) : ℝ) * ε / 3) := by
    have hnn1 : 0 ≤ (2 / Real.sqrt 3) * Real.sqrt (epsStep / 2) := by positivity
    have hnn2 : 0 ≤ Real.sqrt (2 * ((L.length + 1 : ℕ) : ℝ) * ε / 3) := Real.sqrt_nonneg _
    have hsq : ((2 / Real.sqrt 3) * Real.sqrt (epsStep / 2)) ^ 2 =
        (Real.sqrt (2 * ((L.length + 1 : ℕ) : ℝ) * ε / 3)) ^ 2 := by
      rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by linarith),
        Real.sq_sqrt (by positivity)]
      dsimp only [epsStep]
      ring
    nlinarith
  have hy_nn : 0 ≤ y ⬝ᵥ y := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (y i)
  rw [← hC_eq]
  exact (abs_quad_sub_proj_le G₁.isSymm_normAdjMatrix
    (eMinus_dotProduct_self hpos₁ heq_ab) y).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr_le (by positivity)) hy_nn)

/-- **Repaired Theorem 2 (universal multi-merge square-root bound)** (Theorem 2,
`main.tex:122-125`): given any list `merges` of `s = merges.length` pairwise merges where
`‖w_{a_i}/d_{a_i} - w_{b_i}/d_{b_i}‖_1 ≤ ε` for every merge `(a_i, b_i) ∈ merges`, the lifted
normalized Laplacian spectrum satisfies
`‖Λ(G) - Λ(Ĝ)‖_∞ ≤ ∑_{k=0}^{s-1} √(2 (k + 1) ε / 3)`. -/
theorem theorem2_repaired_sqrt {G : SymmetricWeightGraph V} {merges : List (V × V)} {ε : ℝ}
    (hpos : G.HasPosDegrees) (hmerges : ∀ p ∈ merges, G.normAdjL1Dist p.1 p.2 ≤ ε) :
    spectralInfDist G (G.liftMerges merges) ≤
      ∑ k ∈ Finset.range merges.length, Real.sqrt (2 * ((k + 1 : ℕ) : ℝ) * ε / 3) := by
  induction merges with
  | nil => simp
  | cons p L ih =>
      rcases p with ⟨a, b⟩
      have hab : G.normAdjL1Dist a b ≤ ε := hmerges (a, b) List.mem_cons_self
      have hL : ∀ q ∈ L, G.normAdjL1Dist q.1 q.2 ≤ ε := fun q hq ↦
        hmerges q (List.mem_cons_of_mem _ hq)
      have h1 := ih hL
      have h2 := spectralInfDist_liftMerges_cons_le hpos hL hab
      have htri := spectralInfDist_triangle G (G.liftMerges L) (G.liftMerges ((a, b) :: L))
      rw [List.length_cons, Finset.sum_range_succ]
      linarith

/-- Closed-form upper bound for Repaired Theorem 2:
`‖Λ(G) - Λ(Ĝ)‖_∞ ≤ s * √(2 s ε / 3)` (for `0 ≤ ε`). -/
theorem theorem2_repaired_sqrt_closed_form {G : SymmetricWeightGraph V} {merges : List (V × V)}
    {ε : ℝ} (hpos : G.HasPosDegrees) (hε : 0 ≤ ε)
    (hmerges : ∀ p ∈ merges, G.normAdjL1Dist p.1 p.2 ≤ ε) :
    spectralInfDist G (G.liftMerges merges) ≤
      (merges.length : ℝ) * Real.sqrt (2 * (merges.length : ℝ) * ε / 3) := by
  have h1 := theorem2_repaired_sqrt hpos hmerges
  have h2 : ∑ k ∈ Finset.range merges.length, Real.sqrt (2 * ((k + 1 : ℕ) : ℝ) * ε / 3) ≤
      ∑ _k ∈ Finset.range merges.length, Real.sqrt (2 * (merges.length : ℝ) * ε / 3) := by
    refine Finset.sum_le_sum fun k hk ↦ Real.sqrt_le_sqrt ?_
    have hk_le : ((k + 1 : ℕ) : ℝ) ≤ (merges.length : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hk)
    nlinarith
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
  exact h1.trans h2

/-- Exact `ε = 0` multi-merge spectral preservation: merging any list of exact twin pairs
(`w_{a_i}/d_{a_i} = w_{b_i}/d_{b_i}`) preserves the normalized Laplacian spectrum identically. -/
theorem theorem2_exact_twins {G : SymmetricWeightGraph V} {merges : List (V × V)}
    (hpos : G.HasPosDegrees) (htwins : ∀ p ∈ merges, G.normAdjVec p.1 = G.normAdjVec p.2) :
    (G.liftMerges merges).normLapEigenvalue = G.normLapEigenvalue := by
  have hmerges : ∀ p ∈ merges, G.normAdjL1Dist p.1 p.2 ≤ 0 := fun p hp ↦ by
    rw [(G.normAdjL1Dist_eq_zero_iff p.1 p.2).mpr (htwins p hp)]
  have hle := theorem2_repaired_sqrt hpos hmerges
  simp only [mul_zero, zero_div, Real.sqrt_zero, Finset.sum_const_zero] at hle
  have h0 : spectralInfDist G (G.liftMerges merges) = 0 :=
    le_antisymm hle (spectralInfDist_nonneg _ _)
  exact ((spectralInfDist_eq_zero_iff G (G.liftMerges merges)).mp h0).symm

/-- If vertex `a` does not appear in any pair of `L`, its equivalence class under `mergeProj L`
is the singleton `{a}`. -/
private lemma fiber_mergeProj_eq_singleton_of_not_mem {L : List (V × V)} {a : V}
    (ha : ∀ q ∈ L, a ≠ q.1 ∧ a ≠ q.2) :
    fiber (mergeProj L) (mergeProj L a) = {a} := by
  classical
  have hinv : ∀ x y : V, Relation.EqvGen (fun u v ↦ (u, v) ∈ L) x y → (x = a ↔ y = a) := by
    intro x y h
    induction h with
    | rel u v huv =>
        obtain ⟨h1, h2⟩ := ha (u, v) huv
        simp [h1.symm, h2.symm]
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  ext x
  simp only [mem_fiber, Finset.mem_singleton, mergeProj_eq_iff]
  exact ⟨fun h ↦ (hinv x a h).mpr rfl, fun h ↦ by subst h; exact Relation.EqvGen.refl _⟩

/-- **Regular-graph disjoint-merge specialization of Theorem 2** (Theorem 2, `main.tex:122-125,
129`): on any `d`-regular weighted graph (`d > 0`), for any list `merges` of pairwise
vertex-disjoint merges with `‖w_{a_i}/d_{a_i} - w_{b_i}/d_{b_i}‖_1 ≤ ε`, the literal linear bound
`‖Λ(G) - Λ(Ĝ)‖_∞ ≤ s * ε` (hence `≤ (s (s + 1) / 2) * ε`) holds unconditionally. -/
theorem theorem2_regular_disjoint_linear {G : SymmetricWeightGraph V} {merges : List (V × V)}
    {d ε : ℝ} (hd_pos : 0 < d) (hreg : ∀ x : V, G.weightedDegree x = d)
    (hdisj : merges.Pairwise fun p q ↦ p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2)
    (hmerges : ∀ p ∈ merges, G.normAdjL1Dist p.1 p.2 ≤ ε) :
    spectralInfDist G (G.liftMerges merges) ≤ (merges.length : ℝ) * ε := by
  classical
  have hpos : G.HasPosDegrees := (hasPosDegrees_iff G).mpr fun x ↦ by rw [hreg x]; exact hd_pos
  induction merges with
  | nil => simp
  | cons p L ih =>
      rcases p with ⟨a, b⟩
      rw [List.pairwise_cons] at hdisj
      rcases hdisj with ⟨hpL, hL_disj⟩
      have hab : G.normAdjL1Dist a b ≤ ε := hmerges (a, b) List.mem_cons_self
      have hL : ∀ q ∈ L, G.normAdjL1Dist q.1 q.2 ≤ ε := fun q hq ↦
        hmerges q (List.mem_cons_of_mem _ hq)
      have hε : 0 ≤ ε := (G.normAdjL1Dist_nonneg a b).trans hab
      have h1 := ih hL_disj hL
      have haL : ∀ q ∈ L, a ≠ q.1 ∧ a ≠ q.2 := fun q hq ↦ ⟨(hpL q hq).1, (hpL q hq).2.1⟩
      have hbL : ∀ q ∈ L, b ≠ q.1 ∧ b ≠ q.2 := fun q hq ↦ ⟨(hpL q hq).2.2.1, (hpL q hq).2.2.2⟩
      have hfib_a : fiber (mergeProj L) (mergeProj L a) = {a} :=
        fiber_mergeProj_eq_singleton_of_not_mem haL
      have hfib_b : fiber (mergeProj L) (mergeProj L b) = {b} :=
        fiber_mergeProj_eq_singleton_of_not_mem hbL
      have hstep : spectralInfDist (G.liftMerges L) (G.liftMerges ((a, b) :: L)) ≤ ε := by
        refine spectralInfDist_liftMerges_cons_le_of_quad_bound hpos hε ?_
        intro _ _ hne y
        let G₁ := G.coarsenMerges L
        let q₁ := mergeProj L
        have hpos₁ : G₁.HasPosDegrees := by
          dsimp only [G₁]
          rw [coarsenMerges_eq]
          exact coarsen_hasPosDegrees hpos (mergeProj_surjective L)
        have hdMin : ∀ c : Quotient (mergeSetoid L), d ≤ G₁.weightedDegree c := by
          intro c
          dsimp only [G₁]
          rw [coarsenMerges_eq, coarsen_weightedDegree]
          have hcard : 1 ≤ (fiber q₁ c).card :=
            Finset.card_pos.mpr (fiber_nonempty_of_surjective (mergeProj_surjective L) c)
          have hsum_d : ∑ x ∈ fiber q₁ c, G.weightedDegree x = ((fiber q₁ c).card : ℝ) * d := by
            rw [Finset.sum_congr rfl fun x _ ↦ hreg x, Finset.sum_const, nsmul_eq_mul]
          rw [hsum_d]
          have h1d : (1 : ℝ) ≤ ((fiber q₁ c).card : ℝ) := by exact_mod_cast hcard
          nlinarith
        have hda : G₁.weightedDegree (q₁ a) = d := by
          dsimp only [G₁, q₁]
          rw [coarsenMerges_eq, coarsen_weightedDegree, hfib_a, Finset.sum_singleton, hreg a]
        have hdb : G₁.weightedDegree (q₁ b) = d := by
          dsimp only [G₁, q₁]
          rw [coarsenMerges_eq, coarsen_weightedDegree, hfib_b, Finset.sum_singleton, hreg b]
        have hdist₁ : G₁.normAdjL1Dist (q₁ a) (q₁ b) ≤ ε := by
          have hsup_a : ∀ x : V, superNormAdjVec G q₁ (q₁ a) x = G.normAdjVec a x := fun x ↦ by
            simp only [superNormAdjVec, q₁, hfib_a, Finset.sum_singleton, normAdjVec_apply]
          have hsup_b : ∀ x : V, superNormAdjVec G q₁ (q₁ b) x = G.normAdjVec b x := fun x ↦ by
            simp only [superNormAdjVec, q₁, hfib_b, Finset.sum_singleton, normAdjVec_apply]
          have hle := coarsen_normAdjL1Dist_le G q₁ (q₁ a) (q₁ b)
          simp_rw [hsup_a, hsup_b] at hle
          rw [← normAdjL1Dist_eq_sum] at hle
          dsimp only [G₁]
          rw [coarsenMerges_eq]
          exact hle.trans hab
        have hratio : G₁.weightedDegree (q₁ a) * G₁.weightedDegree (q₁ b) ≤
            (3 / 4 : ℝ) * (G₁.weightedDegree (q₁ a) + G₁.weightedDegree (q₁ b)) * d := by
          rw [hda, hdb]
          nlinarith
        let r : ℝ := (Real.sqrt 3 / 2) * ε
        have hr_nn : 0 ≤ r := by positivity
        have hr_sq : (G₁.normAdjMatrix *ᵥ eMinus G₁ (q₁ a) (q₁ b)) ⬝ᵥ
            (G₁.normAdjMatrix *ᵥ eMinus G₁ (q₁ a) (q₁ b)) ≤ r ^ 2 := by
          have hdeg := dotProduct_normAdjMatrix_mulVec_eMinus_le_degRatio hpos₁ hne hd_pos hdMin
          have hsum : 0 < G₁.weightedDegree (q₁ a) + G₁.weightedDegree (q₁ b) :=
            add_pos (hpos₁.pos (q₁ a)) (hpos₁.pos (q₁ b))
          have hratio_div : G₁.weightedDegree (q₁ a) * G₁.weightedDegree (q₁ b) /
              ((G₁.weightedDegree (q₁ a) + G₁.weightedDegree (q₁ b)) * d) ≤ 3 / 4 :=
            (div_le_iff₀ (mul_pos hsum hd_pos)).mpr (by linarith)
          have hdist_sq : (G₁.normAdjL1Dist (q₁ a) (q₁ b)) ^ 2 ≤ ε ^ 2 :=
            pow_le_pow_left₀ (G₁.normAdjL1Dist_nonneg (q₁ a) (q₁ b)) hdist₁ 2
          have h2 : (G₁.weightedDegree (q₁ a) * G₁.weightedDegree (q₁ b) /
              ((G₁.weightedDegree (q₁ a) + G₁.weightedDegree (q₁ b)) * d)) *
              (G₁.normAdjL1Dist (q₁ a) (q₁ b)) ^ 2 ≤ (3 / 4 : ℝ) * ε ^ 2 :=
            mul_le_mul hratio_div hdist_sq (sq_nonneg _) (by norm_num)
          have h3 : r ^ 2 = (3 / 4 : ℝ) * ε ^ 2 := by
            dsimp only [r]
            rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num)]
            ring
          linarith
        have hr_le : Real.sqrt ((G₁.normAdjMatrix *ᵥ eMinus G₁ (q₁ a) (q₁ b)) ⬝ᵥ
            (G₁.normAdjMatrix *ᵥ eMinus G₁ (q₁ a) (q₁ b))) ≤ r := by
          rw [Real.sqrt_le_iff]
          exact ⟨hr_nn, hr_sq⟩
        have hy_nn : 0 ≤ y ⬝ᵥ y := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (y i)
        have hC_eq : (2 / Real.sqrt 3) * r = ε := by
          dsimp only [r]
          have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
          field_simp [hs3]
        rw [← hC_eq]
        exact (abs_quad_sub_proj_le G₁.isSymm_normAdjMatrix
          (eMinus_dotProduct_self hpos₁ hne) y).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr_le (by positivity)) hy_nn)
      have htri := spectralInfDist_triangle G (G.liftMerges L) (G.liftMerges ((a, b) :: L))
      rw [List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith

/-! ### 6. Algorithm 1 (`main.tex:139-158`) Formal Specification -/

/-- Edge fitness `‖w_a/d_a - w_b/d_b‖_1` evaluated in parallel by Algorithm 1 (`main.tex:147`). -/
@[nolint defsWithUnderscore]
noncomputable def edgeFitness (G : SymmetricWeightGraph V) (e : V × V) : ℝ :=
  G.normAdjL1Dist e.1 e.2

/-- Definitional formula for `edgeFitness`. -/
theorem edgeFitness_eq (G : SymmetricWeightGraph V) (e : V × V) :
    G.edgeFitness e = G.normAdjL1Dist e.1 e.2 := by rfl

/-- **Algorithm 1 spectral guarantee** (`main.tex:139-158`):
given a list of candidate edges sorted in nondecreasing order of `edgeFitness G`, selecting the
first `s` edges (`s ≤ sortedEdges.length`, `0 < s`) and applying them as merges guarantees
`‖Λ(G) - Λ(Ĝ)‖_∞ ≤ ∑_{k=0}^{s-1} √(2 (k + 1) ε_s / 3)` where `ε_s` is the fitness of the
`s`-th edge. -/
theorem approxGreedy_spectral_bound {G : SymmetricWeightGraph V}
    {sortedEdges : List (V × V)} {s : ℕ} (hpos : G.HasPosDegrees)
    (hsorted : sortedEdges.Pairwise fun e₁ e₂ ↦ G.edgeFitness e₁ ≤ G.edgeFitness e₂)
    (hs_pos : 0 < s) (hs_le : s ≤ sortedEdges.length) :
    let ε : ℝ := G.edgeFitness (sortedEdges[s - 1]'(by omega))
    spectralInfDist G (G.liftMerges (sortedEdges.take s)) ≤
      ∑ k ∈ Finset.range s, Real.sqrt (2 * ((k + 1 : ℕ) : ℝ) * ε / 3) := by
  intro ε
  have hlen : (sortedEdges.take s).length = s := List.length_take_of_le hs_le
  have hbound : ∀ p ∈ sortedEdges.take s, G.normAdjL1Dist p.1 p.2 ≤ ε := by
    intro p hp
    rw [List.mem_iff_getElem] at hp
    obtain ⟨i, hi, rfl⟩ := hp
    have hi_s : i < s := by simpa [hlen] using hi
    have hi_len : i < sortedEdges.length := lt_of_lt_of_le hi_s hs_le
    have hget : (sortedEdges.take s)[i]'hi = sortedEdges[i]'hi_len := List.getElem_take
    rw [hget]
    rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hi_s) with hlast | hlt
    · simp only [ε, edgeFitness, hlast]
      exact le_rfl
    · exact List.pairwise_iff_getElem.mp hsorted i (s - 1) hi_len (by omega) hlt
  simpa only [hlen] using theorem2_repaired_sqrt hpos hbound

end Theorem2ProofParts

end SymmetricWeightGraph

end Papers.arxiv_2204_11757
