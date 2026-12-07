/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-
Source paper attribution (adapted work): Deepak Bal, Alan Frieze, and Paweł Prałat,
"Rainbow spanning trees in randomly coloured $G_{k-out}$", arXiv:2210.01327 (v2),
https://arxiv.org/abs/2210.01327. Copyright © 2022 Deepak Bal, Alan Frieze, and Paweł Prałat.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode). This Lean 4 formalization is an
AI-generated adaptation with modifications of the original preprint, provided without warranties
(CC BY 4.0 Section 5) and without endorsement by the authors.
-/

public import Papers.arxiv_2210_01327.Defs

import Papers.arxiv_2210_01327.OutGraphProb
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Edge-Cut Definitions and Small-Set Expansion Property A in $G_{k\text{-out}}(n)$

This module defines the edge-cut counts `outEdgeCutCount`, `edgeCutCount`, `outInjEdgeCutCount`,
and the threshold `mZero` for small-set expansion in $G_{k\text{-out}}(n)$, together with
embedding/combinatorial helpers and the Property A bound (`expansion_propA_le`) for sets of size
$9m \le |U| \le n / (200 \cdot 4^{k-2})$ from Deepak Bal, Alan Frieze, and Paweł Prałat,
*Rainbow spanning trees in randomly coloured $G_{k-out}$* (`arXiv:2210.01327v2`):

- `outEdgeCutCount`, `outEdgeCutCount_def`, `edgeCutCount`,
  `edgeCutCount_def`, `edgeCutCount_outGraph_eq`: edge cuts in `outGraph S`.
- `mZero`, `mZero_def`: size threshold
  $\lfloor 10002 n \log\log n / (k \log n) \rfloor$.
- `outInjEdgeCutCount`, `outInjEdgeCutCount_def`,
  `outEdgeCutCount_forgetOrder_eq`, `kOutInjProb_pi_le`: ordered-injection cut
  counts and product-measure upper bound.
- `descFactorial_split`, `card_filter_emb_split_le`,
  `pow_six_le_five_fourths_pow`, `nat_sub_pow_le_descFactorial`,
  `nat_choose_mono_le_half`, `binary_entropy_neg_le_max`,
  `nat_le_four_pow_sub_two_add_two`: combinatorial and analytic helpers for expansion.
- `expansion_propA_le`: $O(1/n)$ failure probability for sets of size at most
  $n / (200 \cdot 4^{k-2})$.

## Source correspondence

- `Rkout.tex` (Lemma , lines 525–560).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators Graph

namespace Papers.arxiv_2210_01327

open Graph
open scoped Papers.arxiv_2210_01327

section Expansion

/-- Number of edges in `outGraph S` crossing between `U` and `Uᶜ`. -/
def outEdgeCutCount {n k : ℕ} (S : OutChoice n k) (U : Finset (Fin n)) : ℕ :=
  (Finset.univ.filter fun e : Fin n × Fin k ↦
    (e.1 ∈ U ∧ outNeighbor S e.1 e.2 ∉ U) ∨ (e.1 ∉ U ∧ outNeighbor S e.1 e.2 ∈ U)).card

/-- Unfolding characterization of `outEdgeCutCount`. -/
theorem outEdgeCutCount_def {n k : ℕ} (S : OutChoice n k) (U : Finset (Fin n)) :
    outEdgeCutCount S U = (Finset.univ.filter fun e : Fin n × Fin k ↦
      (e.1 ∈ U ∧ outNeighbor S e.1 e.2 ∉ U) ∨
      (e.1 ∉ U ∧ outNeighbor S e.1 e.2 ∈ U)).card := rfl

/-- Number of edges in a graph `G : Graph (Fin n) β` with one endpoint in `U` and one in `Uᶜ`. -/
noncomputable def edgeCutCount {n : ℕ} {β : Type*} (G : Graph (Fin n) β)
    (U : Finset (Fin n)) : ℕ :=
  {e : β | ∃ x ∈ U, ∃ y ∉ U, G.IsLink e x y}.ncard

/-- Unfolding characterization of `edgeCutCount`. -/
theorem edgeCutCount_def {n : ℕ} {β : Type*} (G : Graph (Fin n) β) (U : Finset (Fin n)) :
    edgeCutCount G U = {e : β | ∃ x ∈ U, ∃ y ∉ U, G.IsLink e x y}.ncard := rfl

/-- Exact equality between `edgeCutCount (outGraph S) U` and `outEdgeCutCount S U`. -/
theorem edgeCutCount_outGraph_eq {n k : ℕ} (S : OutChoice n k) (U : Finset (Fin n)) :
    edgeCutCount (outGraph S) U = outEdgeCutCount S U := by
  classical
  have heq : {e : Fin n × Fin k | ∃ x ∈ U, ∃ y ∉ U, (outGraph S).IsLink e x y} =
      ((Finset.univ.filter fun e : Fin n × Fin k ↦
        (e.1 ∈ U ∧ outNeighbor S e.1 e.2 ∉ U) ∨
        (e.1 ∉ U ∧ outNeighbor S e.1 e.2 ∈ U) : Finset _) : Set _) := by
    ext e; simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
      true_and, outGraph_isLink]
    constructor
    · rintro ⟨x, hx, y, hy, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact Or.inl ⟨hx, hy⟩
      · exact Or.inr ⟨hy, hx⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨e.1, h1, outNeighbor S e.1 e.2, h2, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨outNeighbor S e.1 e.2, h2, e.1, h1, Or.inr ⟨rfl, rfl⟩⟩
  rw [edgeCutCount_def, heq, Set.ncard_coe_finset, outEdgeCutCount_def]

/-- Threshold $m_0(n, k) = \lfloor 10002 \, n \log\log n / (k \log n) \rfloor$ (which equals
$\lfloor 5001 \, n \log\log n / \log n \rfloor$ when $k = 2$). -/
noncomputable def mZero (n k : ℕ) : ℕ :=
  Nat.floor (10002 * (n : ℝ) * Real.log (Real.log (n : ℝ)) / ((k : ℝ) * Real.log (n : ℝ)))

/-- Unfolding characterization of `mZero`. -/
theorem mZero_def (n k : ℕ) :
    mZero n k = Nat.floor
      (10002 * (n : ℝ) * Real.log (Real.log (n : ℝ)) / ((k : ℝ) * Real.log (n : ℝ))) := rfl

/-- Number of ordered out-edges in `f` crossing between `U` and `Uᶜ`. -/
def outInjEdgeCutCount {n k : ℕ} (f : OutInjChoice n k) (U : Finset (Fin n)) : ℕ :=
  (Finset.univ.filter fun e : Fin n × Fin k ↦
    (e.1 ∈ U ∧ (f e.1 e.2).1 ∉ U) ∨ (e.1 ∉ U ∧ (f e.1 e.2).1 ∈ U)).card

/-- Unfolding characterization of `outInjEdgeCutCount`. -/
theorem outInjEdgeCutCount_def {n k : ℕ} (f : OutInjChoice n k)
    (U : Finset (Fin n)) :
    outInjEdgeCutCount f U = (Finset.univ.filter fun e : Fin n × Fin k ↦
      (e.1 ∈ U ∧ (f e.1 e.2).1 ∉ U) ∨ (e.1 ∉ U ∧ (f e.1 e.2).1 ∈ U)).card := rfl

/-- `outEdgeCutCount (forgetOrder f) U` equals `outInjEdgeCutCount f U`. -/
theorem outEdgeCutCount_forgetOrder_eq {n k : ℕ} (f : OutInjChoice n k)
    (U : Finset (Fin n)) :
    outEdgeCutCount (forgetOrder f) U = outInjEdgeCutCount f U := by
  classical
  rw [outEdgeCutCount_def, outInjEdgeCutCount_def]
  refine Finset.card_bij (fun e _ ↦ (e.1, (injOrderPerm f e.1).symm e.2))
    (fun e he ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have h := (Finset.mem_filter.mp he).2
      have hnb : outNeighbor (forgetOrder f) e.1 e.2 =
          (f e.1 ((injOrderPerm f e.1).symm e.2)).1 := by
        have h' := outNeighbor_forgetOrder_injOrderPerm f e.1 ((injOrderPerm f e.1).symm e.2)
        simpa using h'
      simpa [hnb] using h⟩)
    (fun e₁ _ e₂ _ h ↦ by
      have h1 : e₁.1 = e₂.1 := (Prod.ext_iff.mp h).1
      have h2 := (Prod.ext_iff.mp h).2
      dsimp at h2; rw [h1] at h2
      exact Prod.ext h1 ((injOrderPerm f e₂.1).symm.injective h2))
    (fun e he ↦ ⟨(e.1, injOrderPerm f e.1 e.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have h := (Finset.mem_filter.mp he).2
      simpa [outNeighbor_forgetOrder_injOrderPerm] using h⟩, by simp⟩)

/-- Product-measure upper bound on `kOutInjProb` for coordinatewise independent events. -/
theorem kOutInjProb_pi_le {n k : ℕ} (hk : k ≤ n - 1)
    (P : ∀ v : Fin n, (Fin k ↪ {u : Fin n // u ≠ v}) → Prop)
    [∀ v, DecidablePred (P v)]
    (b : Fin n → ℝ)
    (hb : ∀ v, ((Finset.univ.filter (P v)).card : ℝ) /
      (((n - 1).descFactorial k : ℕ) : ℝ) ≤ b v) :
    (kOutInjProb n k).real {f : OutInjChoice n k | ∀ v, P v (f v)} ≤ ∏ v : Fin n, b v := by
  classical
  let T : ∀ v : Fin n, Finset (Fin k ↪ {u : Fin n // u ≠ v}) := fun v ↦ Finset.univ.filter (P v)
  have hcard : (Finset.univ.filter fun f : OutInjChoice n k ↦ ∀ v, P v (f v)).card =
      ∏ v : Fin n, (T v).card := by
    have hbij : (Finset.univ.filter fun f : OutInjChoice n k ↦ ∀ v, P v (f v)).card =
        (Finset.univ.pi T).card :=
      Finset.card_bij (fun f _ v _ ↦ f v)
        (fun f hf ↦ Finset.mem_pi.mpr fun v _ ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hf).2 v⟩)
        (fun _ _ _ _ h ↦ funext fun v ↦ congrFun (congrFun h v) (Finset.mem_univ v))
        (fun g hg ↦ ⟨fun v ↦ g v (Finset.mem_univ v), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun v ↦ (Finset.mem_filter.mp ((Finset.mem_pi.mp hg) v (Finset.mem_univ v))).2⟩,
          rfl⟩)
    rw [hbij, Finset.card_pi]
  rw [kOutInjProb_real_setOf hk, hcard, card_outInjChoice, Nat.cast_prod, Nat.cast_pow,
    show (((n - 1).descFactorial k : ℝ) ^ n) =
      ∏ _v : Fin n, (((n - 1).descFactorial k : ℕ) : ℝ) from by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin], ← Finset.prod_div_distrib]
  gcongr with v _
  simpa [T] using hb v

/-- Splitting identity `m.descFactorial (a + d) = m.descFactorial a * (m - a).descFactorial d`. -/
theorem descFactorial_split (m a d : ℕ) :
    m.descFactorial (a + d) = m.descFactorial a * (m - a).descFactorial d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← add_assoc, Nat.descFactorial_succ, ih, Nat.descFactorial_succ (m - a) d]
    rw [show m - (a + d) = m - a - d by omega]; ring

private lemma card_filter_emb_subset_le {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (A : Finset α) (T : Finset β) :
    (Finset.univ.filter fun g : α ↪ β ↦ ∀ a ∈ A, g a ∈ T).card ≤
      T.card.descFactorial A.card *
        (Fintype.card β - A.card).descFactorial (Fintype.card α - A.card) := by
  classical
  let proj (g : {g : α ↪ β // ∀ a ∈ A, g a ∈ T}) : (↥A ↪ ↥T) :=
    ⟨fun a ↦ ⟨g.1 a.1, g.2 a.1 a.2⟩, fun _ _ h ↦
      Subtype.ext (g.1.injective (congrArg Subtype.val h))⟩
  let S_sub : Finset (α ↪ β) := Finset.univ.filter fun g : α ↪ β ↦ ∀ a ∈ A, g a ∈ T
  have hS_eq : S_sub.card = Fintype.card {g : α ↪ β // ∀ a ∈ A, g a ∈ T} := by
    rw [Fintype.card_subtype]
  rw [hS_eq]
  have hpart : Fintype.card {g : α ↪ β // ∀ a ∈ A, g a ∈ T} =
      ∑ g₁ : (↥A ↪ ↥T), (Finset.univ.filter fun g : {g : α ↪ β // ∀ a ∈ A, g a ∈ T} ↦
        proj g = g₁).card := by
    rw [← Finset.card_univ]
    exact Finset.card_eq_sum_card_fiberwise (fun _ _ ↦ Finset.mem_univ _)
  rw [hpart]
  have hfib_le : ∀ g₁ : (↥A ↪ ↥T),
      (Finset.univ.filter fun g : {g : α ↪ β // ∀ a ∈ A, g a ∈ T} ↦ proj g = g₁).card ≤
        (Fintype.card β - A.card).descFactorial (Fintype.card α - A.card) := fun g₁ ↦ by
    let im₁ : Finset β := Finset.univ.image fun a : ↥A ↦ (g₁ a).1
    have him₁_card : im₁.card = A.card := by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ g₁.injective (Subtype.ext h)),
        Finset.card_univ, Fintype.card_coe]
    let compA : Finset α := Finset.univ \ A
    let compB : Finset β := Finset.univ \ im₁
    have hcompA_card : compA.card = Fintype.card α - A.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
    have hcompB_card : compB.card = Fintype.card β - A.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, him₁_card]
    let Fib := {g : {g : α ↪ β // ∀ a ∈ A, g a ∈ T} // proj g = g₁}
    let φ (g : Fib) : (↥compA ↪ ↥compB) :=
      ⟨fun a ↦ ⟨g.1.1 a.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem ↦ by
        obtain ⟨a', _, ha'⟩ := Finset.mem_image.mp hmem
        have ha1 : (proj g.1 a').1 = (g₁ a').1 := congrArg (fun f : ↥A ↪ ↥T ↦ (f a').1) g.2
        have heq := g.1.1.injective (ha'.symm.trans ha1.symm)
        exact (Finset.mem_sdiff.mp a.2).2 (heq ▸ a'.2)⟩⟩,
        fun _ _ h ↦ Subtype.ext (g.1.1.injective (congrArg Subtype.val h))⟩
    have hφ_inj : Function.Injective φ := fun g_a g_b h ↦ by
      refine Subtype.ext (Subtype.ext (DFunLike.ext' (funext fun a ↦ ?_)))
      by_cases ha : a ∈ A
      · have ha1 : (proj g_a.1 ⟨a, ha⟩).1 = (g₁ ⟨a, ha⟩).1 :=
          congrArg (fun f : ↥A ↪ ↥T ↦ (f ⟨a, ha⟩).1) g_a.2
        have ha2 : (proj g_b.1 ⟨a, ha⟩).1 = (g₁ ⟨a, ha⟩).1 :=
          congrArg (fun f : ↥A ↪ ↥T ↦ (f ⟨a, ha⟩).1) g_b.2
        exact ha1.trans ha2.symm
      · exact congrArg (fun f : ↥compA ↪ ↥compB ↦
          (f ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ha⟩⟩).1) h
    have hcard_inj : (Finset.univ.filter fun g : {g : α ↪ β // ∀ a ∈ A, g a ∈ T} ↦
        proj g = g₁).card ≤ Fintype.card (↥compA ↪ ↥compB) := by
      rw [← Fintype.card_subtype]
      exact Fintype.card_le_of_injective φ hφ_inj
    rw [Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_coe,
      hcompA_card, hcompB_card] at hcard_inj
    exact hcard_inj
  calc ∑ g₁ : (↥A ↪ ↥T), _
      ≤ ∑ _g₁ : (↥A ↪ ↥T), (Fintype.card β - A.card).descFactorial (Fintype.card α - A.card) :=
        Finset.sum_le_sum fun g₁ _ ↦ hfib_le g₁
    _ = Fintype.card (↥A ↪ ↥T) *
          (Fintype.card β - A.card).descFactorial (Fintype.card α - A.card) := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    _ = T.card.descFactorial A.card *
          (Fintype.card β - A.card).descFactorial (Fintype.card α - A.card) := by
        rw [Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_coe]

/-- Upper bound on embeddings mapping `A` into `T` and `Aᶜ` into `Tᶜ`. -/
theorem card_filter_emb_split_le {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (A : Finset α) (T : Finset β) :
    (Finset.univ.filter fun g : α ↪ β ↦ (∀ a ∈ A, g a ∈ T) ∧ (∀ a ∉ A, g a ∉ T)).card ≤
      T.card.descFactorial A.card *
        (Fintype.card β - T.card).descFactorial (Fintype.card α - A.card) := by
  classical
  let compA : Finset α := Finset.univ \ A
  let compT : Finset β := Finset.univ \ T
  have hcompA_card : compA.card = Fintype.card α - A.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
  have hcompT_card : compT.card = Fintype.card β - T.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
  let S_sub := Finset.univ.filter fun g : α ↪ β ↦ (∀ a ∈ A, g a ∈ T) ∧ (∀ a ∉ A, g a ∉ T)
  have hle : S_sub.card ≤ Fintype.card ((↥A ↪ ↥T) × (↥compA ↪ ↥compT)) := by
    let φ (g : S_sub) : (↥A ↪ ↥T) × (↥compA ↪ ↥compT) :=
      (⟨fun a ↦ ⟨g.1 a.1, (Finset.mem_filter.mp g.2).2.1 a.1 a.2⟩,
          fun _ _ h ↦ Subtype.ext (g.1.injective (congrArg Subtype.val h))⟩,
       ⟨fun a ↦ ⟨g.1 a.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
            (Finset.mem_filter.mp g.2).2.2 a.1 (Finset.mem_sdiff.mp a.2).2⟩⟩,
          fun _ _ h ↦ Subtype.ext (g.1.injective (congrArg Subtype.val h))⟩)
    have hφ_inj : Function.Injective φ := fun g₁ g₂ h ↦
        Subtype.ext (DFunLike.ext' (funext fun a ↦ by
      by_cases ha : a ∈ A
      · exact congrArg (fun p : (↥A ↪ ↥T) × (↥compA ↪ ↥compT) ↦ (p.1 ⟨a, ha⟩).1) h
      · exact congrArg (fun p : (↥A ↪ ↥T) × (↥compA ↪ ↥compT) ↦
          (p.2 ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ha⟩⟩).1) h))
    rw [← Fintype.card_coe S_sub]
    exact Fintype.card_le_of_injective φ hφ_inj
  rw [Fintype.card_prod, Fintype.card_embedding_eq, Fintype.card_embedding_eq,
    Fintype.card_coe, Fintype.card_coe, Fintype.card_coe, Fintype.card_coe,
    hcompA_card, hcompT_card] at hle
  exact hle

/-- Polynomial-vs-exponential bound `t^6 ≤ (5/4)^t` for all `t ≥ 150`. -/
theorem pow_six_le_five_fourths_pow (t : ℕ) (ht : 150 ≤ t) :
    (t : ℝ) ^ 6 ≤ (5 / 4 : ℝ) ^ t := by
  induction t, ht using Nat.le_induction with
  | base =>
    norm_num
  | succ m hm ih =>
    have h54 : ((m : ℝ) + 1) ^ 6 ≤ (5 / 4 : ℝ) * (m : ℝ) ^ 6 := by
      have hm150 : (150 : ℝ) ≤ m := by exact_mod_cast hm
      have h1 : (m : ℝ) + 1 ≤ (151 / 150 : ℝ) * m := by linarith
      have hpow := pow_le_pow_left₀ (by positivity) h1 6
      have hnum : (151 / 150 : ℝ) ^ 6 ≤ 5 / 4 := by norm_num
      calc ((m : ℝ) + 1) ^ 6 ≤ ((151 / 150 : ℝ) * m) ^ 6 := hpow
        _ = (151 / 150 : ℝ) ^ 6 * (m : ℝ) ^ 6 := by ring
        _ ≤ (5 / 4 : ℝ) * (m : ℝ) ^ 6 := by gcongr
    calc ((m + 1 : ℕ) : ℝ) ^ 6 = ((m : ℝ) + 1) ^ 6 := by push_cast; rfl
      _ ≤ (5 / 4 : ℝ) * (m : ℝ) ^ 6 := h54
      _ ≤ (5 / 4 : ℝ) * (5 / 4 : ℝ) ^ m := by gcongr
      _ = (5 / 4 : ℝ) ^ (m + 1) := by rw [pow_succ']

/-- Lower bound `(n - k)^k ≤ (n - 1).descFactorial k` for `k ≤ n - 1`. -/
theorem nat_sub_pow_le_descFactorial (n k : ℕ) (hk : k ≤ n - 1) :
    (n - k) ^ k ≤ (n - 1).descFactorial k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ]
    have hk' : k ≤ n - 1 := by omega
    have h1 : (n - (k + 1)) ^ k ≤ (n - k) ^ k := Nat.pow_le_pow_left (by omega) k
    have h2 : n - (k + 1) ≤ n - 1 - k := by omega
    calc (n - (k + 1)) ^ (k + 1) = (n - (k + 1)) ^ k * (n - (k + 1)) := by rw [pow_succ]
      _ ≤ (n - k) ^ k * (n - 1 - k) := Nat.mul_le_mul h1 h2
      _ ≤ (n - 1).descFactorial k * (n - 1 - k) := Nat.mul_le_mul_right _ (ih hk')
      _ = (n - 1 - k) * (n - 1).descFactorial k := Nat.mul_comm _ _

/-- Monotonicity `choose N j ≤ choose N M` when `j ≤ M` and `2 * M ≤ N`. -/
theorem nat_choose_mono_le_half {N j M : ℕ} (hj : j ≤ M) (hM : 2 * M ≤ N) :
    N.choose j ≤ N.choose M := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep : N.choose (j + d) ≤ N.choose (j + d + 1) := by
      have hmul : (N.choose (j + d)) * (N - (j + d)) = (N.choose (j + d + 1)) * (j + d + 1) :=
        Nat.choose_succ_right_eq N (j + d) |>.symm
      have hle : j + d + 1 ≤ N - (j + d) := by omega
      nlinarith
    exact (ih (by omega) (by omega)).trans hstep

/-- Convexity upper bound on negative binary entropy on `[δ, 1/2]`. -/
theorem binary_entropy_neg_le_max {δ x : ℝ} (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4)
    (hx1 : δ ≤ x) (hx2 : x ≤ 1 / 2) :
    x * Real.log x + (1 - x) * Real.log (1 - x) ≤
      max (δ * Real.log δ + (1 - δ) * Real.log (1 - δ)) (-(Real.log 2)) := by
  let f : ℝ → ℝ := fun z ↦ z * Real.log z
  let t : ℝ := (x - δ) / (1 / 2 - δ)
  have hden : 0 < (1 / 2 : ℝ) - δ := by linarith
  have h2d : (1 : ℝ) - 2 * δ ≠ 0 := by linarith
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hden.le
  have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith)
  have ht1' : 0 ≤ 1 - t := by linarith
  have hsum_t : (1 - t) + t = 1 := by ring
  have hcomb1 : (1 - t) * δ + t * (1 / 2 : ℝ) = x := by
    have ht_eq : t * ((1 / 2 : ℝ) - δ) = x - δ := div_mul_cancel₀ _ hden.ne'
    linarith
  have hcomb2 : (1 - t) * (1 - δ) + t * (1 - (1 / 2 : ℝ)) = 1 - x := by
    have ht_eq : t * ((1 / 2 : ℝ) - δ) = x - δ := div_mul_cancel₀ _ hden.ne'
    linarith
  have hc1 : f x ≤ (1 - t) * f δ + t * f (1 / 2) := by
    have h := Real.convexOn_mul_log.2 (by simp [hδ0.le] : δ ∈ Set.Ici (0 : ℝ))
      (by simp : (1 / 2 : ℝ) ∈ Set.Ici (0 : ℝ)) ht1' ht0 hsum_t
    rw [smul_eq_mul, smul_eq_mul, hcomb1] at h; exact h
  have hc2 : f (1 - x) ≤ (1 - t) * f (1 - δ) + t * f (1 - 1 / 2) := by
    have h := Real.convexOn_mul_log.2 (by simp; linarith : (1 - δ) ∈ Set.Ici (0 : ℝ))
      (by simp; norm_num : (1 - (1 / 2 : ℝ)) ∈ Set.Ici (0 : ℝ)) ht1' ht0 hsum_t
    rw [smul_eq_mul, smul_eq_mul, hcomb2] at h; exact h
  have hf_half : f (1 / 2) + f (1 - 1 / 2) = -(Real.log 2) := by
    dsimp [f]
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by ring, ← two_mul, show (2 : ℝ) * (1 / 2 * Real.log (1 / 2)) =
      Real.log (2⁻¹) by rw [one_div]; ring, Real.log_inv]
  let M_ent := max (δ * Real.log δ + (1 - δ) * Real.log (1 - δ)) (-(Real.log 2))
  calc f x + f (1 - x)
      ≤ (1 - t) * (f δ + f (1 - δ)) + t * (f (1 / 2) + f (1 - 1 / 2)) := by linarith
    _ = (1 - t) * (δ * Real.log δ + (1 - δ) * Real.log (1 - δ)) + t * (-(Real.log 2)) := by
          rw [hf_half]
    _ ≤ (1 - t) * M_ent + t * M_ent := by
          gcongr
          · exact le_max_left _ _
          · exact le_max_right _ _
    _ = M_ent := by ring

/-- Elementary bound `k ≤ 4^(k - 2) + 2` for `k ≥ 2`. -/
theorem nat_le_four_pow_sub_two_add_two (k : ℕ) (hk : 2 ≤ k) : k ≤ 4 ^ (k - 2) + 2 := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hstep : 4 ^ (m + 1 - 2) = 4 * 4 ^ (m - 2) := by
      rw [show m + 1 - 2 = (m - 2) + 1 by omega, pow_succ']
    have hpos : 1 ≤ 4 ^ (m - 2) := Nat.one_le_pow _ _ (by omega)
    omega

private lemma propA_A_le {n k s : ℕ} (hk : 1 ≤ k) (hnk : k ≤ n - 1) (hs1 : 1 ≤ s) (hsn : s ≤ n)
    (U : Finset (Fin n)) (hUc : U.card = s) (A : Finset (↥U × Fin k)) :
    (kOutInjProb n k).real {f : OutInjChoice n k | ∀ e ∈ A, (f e.1.1 e.2).1 ∈ U} ≤
      ((s : ℝ) / (n : ℝ)) ^ A.card := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
  let Av (v : Fin n) : Finset (Fin k) :=
    Finset.univ.filter fun j ↦ ∃ hv : v ∈ U, (⟨v, hv⟩, j) ∈ A
  have heq_A : {f : OutInjChoice n k | ∀ e ∈ A, (f e.1.1 e.2).1 ∈ U} =
      {f : OutInjChoice n k | ∀ v : Fin n, ∀ j ∈ Av v, (f v j).1 ∈ U} := by
    ext f; simp only [Set.mem_ofPred_eq, Av, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h v j ⟨hv, hj⟩ ↦ h (⟨v, hv⟩, j) hj,
      fun h ⟨⟨v, hv⟩, j⟩ hmem ↦ h v j ⟨hv, hmem⟩⟩
  rw [heq_A]
  let P (v : Fin n) (g : Fin k ↪ {u : Fin n // u ≠ v}) : Prop := ∀ j ∈ Av v, (g j).1 ∈ U
  let b (v : Fin n) : ℝ := ((s : ℝ) / (n : ℝ)) ^ (Av v).card
  have hb : ∀ v : Fin n, ((Finset.univ.filter (P v)).card : ℝ) /
      (((n - 1).descFactorial k : ℕ) : ℝ) ≤ b v := fun v ↦ by
    by_cases hv : v ∈ U
    · let Tv : Finset {u : Fin n // u ≠ v} := Finset.univ.filter fun u ↦ u.1 ∈ U
      have hTv_card : Tv.card = s - 1 := by
        have hbij : Tv.card = (U.erase v).card := Finset.card_bij (fun u _ ↦ u.1)
          (fun u hu ↦ Finset.mem_erase.mpr ⟨u.2, (Finset.mem_filter.mp hu).2⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun u hu ↦ ⟨⟨u, (Finset.mem_erase.mp hu).1⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_erase.mp hu).2⟩, rfl⟩)
        rw [hbij, Finset.card_erase_of_mem hv, hUc]
      have hfilt_eq : (Finset.univ.filter (P v)).card =
          (Finset.univ.filter fun g : Fin k ↪ {u : Fin n // u ≠ v} ↦
            ∀ a ∈ Av v, g a ∈ Tv).card :=
        congrArg Finset.card (by ext g; simp [P, Tv])
      have hcard_emb : (Finset.univ.filter (P v)).card ≤
          (s - 1).descFactorial (Av v).card *
            (n - 1 - (Av v).card).descFactorial (k - (Av v).card) := by
        have hc0 := card_filter_emb_subset_le (Av v) Tv
        rw [hTv_card, Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_fin,
          Fintype.card_subtype_eq] at hc0
        rw [hfilt_eq]; convert hc0
      have ha_le : (Av v).card ≤ k := (Finset.card_le_univ _).trans_eq (Fintype.card_fin k)
      have hsplit : (n - 1).descFactorial k =
          (n - 1).descFactorial (Av v).card *
            (n - 1 - (Av v).card).descFactorial (k - (Av v).card) := by
        rw [← descFactorial_split (n - 1) (Av v).card (k - (Av v).card),
          Nat.add_sub_cancel' ha_le]
      have hpos_rem : (0 : ℝ) <
          (((n - 1 - (Av v).card).descFactorial (k - (Av v).card) : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by omega))
      have hratio : ((Finset.univ.filter (P v)).card : ℝ) /
          (((n - 1).descFactorial k : ℕ) : ℝ) ≤
          ((s - 1).descFactorial (Av v).card : ℝ) /
            ((n - 1).descFactorial (Av v).card : ℝ) := by
        have hc : ((Finset.univ.filter (P v)).card : ℝ) ≤
            ((s - 1).descFactorial (Av v).card : ℝ) *
              ((n - 1 - (Av v).card).descFactorial (k - (Av v).card) : ℝ) := by
          exact_mod_cast hcard_emb
        calc ((Finset.univ.filter (P v)).card : ℝ) / (((n - 1).descFactorial k : ℕ) : ℝ)
            ≤ (((s - 1).descFactorial (Av v).card : ℝ) *
                ((n - 1 - (Av v).card).descFactorial (k - (Av v).card) : ℝ)) /
                (((n - 1).descFactorial (Av v).card : ℝ) *
                  ((n - 1 - (Av v).card).descFactorial (k - (Av v).card) : ℝ)) := by
                rw [hsplit, Nat.cast_mul]; gcongr
          _ = ((s - 1).descFactorial (Av v).card : ℝ) /
                ((n - 1).descFactorial (Av v).card : ℝ) :=
                mul_div_mul_right _ _ hpos_rem.ne'
      refine hratio.trans ?_
      have h1 := descFactorial_div_le_pow (a := s - 1) (b := n - 1) (d := (Av v).card)
        (by omega) (ha_le.trans hnk)
      have h2 : (((s - 1 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ)) ^ (Av v).card ≤
          ((s : ℝ) / (n : ℝ)) ^ (Av v).card := by
        refine pow_le_pow_left₀ (by positivity) ?_ _
        rw [div_le_div_iff₀ hn1_pos hn_pos]
        exact_mod_cast (by zify [hs1, show 1 ≤ n by omega]; nlinarith :
          (s - 1) * n ≤ s * (n - 1))
      exact h1.trans h2
    · have hem : Av v = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro j _; rintro ⟨hmem, _⟩; exact hv hmem
      have hle1 : (Finset.univ.filter (P v)).card ≤
          Fintype.card (Fin k ↪ {u : Fin n // u ≠ v}) := Finset.card_le_univ _
      rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_subtype_compl,
        Fintype.card_fin] at hle1
      have hpos_d : (0 : ℝ) < (((n - 1).descFactorial k : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hnk)
      have hle_one : ((Finset.univ.filter (P v)).card : ℝ) /
          (((n - 1).descFactorial k : ℕ) : ℝ) ≤ 1 := by
        rw [div_le_one hpos_d]; exact_mod_cast hle1
      simpa [b, hem] using hle_one
  have hsum_Av : ∑ v : Fin n, (Av v).card = A.card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun p hp ↦
        (⟨p.1, (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2.1⟩, p.2))
      (fun p hp ↦ (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2.2)
      (fun p₁ _ p₂ _ h ↦ by
        rcases p₁ with ⟨x₁, y₁⟩; rcases p₂ with ⟨x₂, y₂⟩
        simp only [Prod.mk.injEq] at h
        rcases h with ⟨h1, h2⟩
        have h1' : x₁ = x₂ := congrArg Subtype.val h1
        subst h1'; subst h2; rfl)
      (fun ⟨⟨v, hv⟩, j⟩ hj ↦ ⟨⟨v, j⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv, hj⟩⟩, rfl⟩)
  calc (kOutInjProb n k).real {f : OutInjChoice n k | ∀ v : Fin n, P v (f v)}
      ≤ ∏ v : Fin n, b v := kOutInjProb_pi_le hnk P b hb
    _ = ((s : ℝ) / (n : ℝ)) ^ (∑ v : Fin n, (Av v).card) := by
        dsimp [b]; rw [Finset.prod_pow_eq_pow_sum]
    _ = ((s : ℝ) / (n : ℝ)) ^ A.card := by rw [hsum_Av]

private lemma propA_badU_le {n k s : ℕ} (hk : 1 ≤ k) (hnk : k ≤ n - 1) (hs1 : 1 ≤ s) (hsn : s ≤ n)
    (U : Finset (Fin n)) (hUc : U.card = s) :
    let r := k * s - (2 * k * s) / 9
    (kOutInjProb n k).real {f : OutInjChoice n k | outInjEdgeCutCount f U ≤ (2 * k * s) / 9} ≤
      (2 : ℝ) ^ (k * s) * ((s : ℝ) / (n : ℝ)) ^ r := by
  classical
  intro r
  have hr_le : r ≤ k * s := Nat.sub_le _ _
  have hbad_sub : {f : OutInjChoice n k | outInjEdgeCutCount f U ≤ (2 * k * s) / 9} ⊆
      ⋃ A ∈ (Finset.univ : Finset (↥U × Fin k)).powersetCard r,
        {f : OutInjChoice n k | ∀ e ∈ A, (f e.1.1 e.2).1 ∈ U} := fun f hf ↦ by
    let E_int : Finset (↥U × Fin k) := Finset.univ.filter fun e ↦ (f e.1.1 e.2).1 ∈ U
    have hcut_out : (Finset.univ.filter fun e : Fin n × Fin k ↦
        e.1 ∈ U ∧ (f e.1 e.2).1 ∉ U).card ≤ (2 * k * s) / 9 := by
      have hsub_c : (Finset.univ.filter fun e : Fin n × Fin k ↦ e.1 ∈ U ∧ (f e.1 e.2).1 ∉ U) ⊆
          Finset.univ.filter fun e : Fin n × Fin k ↦
            (e.1 ∈ U ∧ (f e.1 e.2).1 ∉ U) ∨ (e.1 ∉ U ∧ (f e.1 e.2).1 ∈ U) :=
        fun e he ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (Finset.mem_filter.mp he).2⟩
      exact (Finset.card_le_card hsub_c).trans (by simpa [outInjEdgeCutCount] using hf)
    have htot_U : (Finset.univ.filter fun e : Fin n × Fin k ↦ e.1 ∈ U).card = k * s := by
      have hbij : (Finset.univ.filter fun e : Fin n × Fin k ↦ e.1 ∈ U).card =
          (Finset.univ : Finset (↥U × Fin k)).card :=
        Finset.card_bij (fun e he ↦ (⟨e.1, (Finset.mem_filter.mp he).2⟩, e.2))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ Prod.ext (congrArg Subtype.val (Prod.ext_iff.mp h).1)
            (Prod.ext_iff.mp h).2)
          (fun ⟨⟨v, hv⟩, j⟩ _ ↦ ⟨(v, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩)
      rw [hbij, Finset.card_univ, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin,
        hUc, mul_comm]
    have hE_int_ge : r ≤ E_int.card := by
      have hcomp : E_int.card = (Finset.univ.filter fun e : Fin n × Fin k ↦
          e.1 ∈ U ∧ (f e.1 e.2).1 ∈ U).card :=
        Finset.card_bij (fun e _ ↦ (e.1.1, e.2))
          (fun e he ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.1.2,
            (Finset.mem_filter.mp he).2⟩)
          (fun _ _ _ _ h ↦ Prod.ext (Subtype.ext (Prod.ext_iff.mp h).1) (Prod.ext_iff.mp h).2)
          (fun e he ↦ ⟨(⟨e.1, (Finset.mem_filter.mp he).2.1⟩, e.2),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2.2⟩, rfl⟩)
      have hadd : (Finset.univ.filter fun e : Fin n × Fin k ↦ e.1 ∈ U ∧ (f e.1 e.2).1 ∈ U).card +
          (Finset.univ.filter fun e : Fin n × Fin k ↦ e.1 ∈ U ∧ (f e.1 e.2).1 ∉ U).card =
          (Finset.univ.filter fun e : Fin n × Fin k ↦ e.1 ∈ U).card := by
        rw [← Finset.card_filter_add_card_filter_not
          (s := Finset.univ.filter fun e : Fin n × Fin k ↦ e.1 ∈ U)
          (p := fun e ↦ (f e.1 e.2).1 ∈ U)]
        congr 2 <;> ext e <;> simp
      omega
    obtain ⟨A, hAE, hAr⟩ := Finset.exists_subset_card_eq hE_int_ge
    exact Set.mem_biUnion (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hAr⟩)
      fun e he ↦ (Finset.mem_filter.mp (hAE he)).2
  have hIsProb : IsProbabilityMeasure (kOutInjProb n k) := isProbabilityMeasure_kOutInjProb hnk
  have hchoose_2pow : (k * s).choose r ≤ 2 ^ (k * s) := by
    calc (k * s).choose r ≤ ∑ i ∈ Finset.range (k * s + 1), (k * s).choose i :=
          Finset.single_le_sum (f := fun i ↦ (k * s).choose i)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hr_le))
      _ = 2 ^ (k * s) := Nat.sum_range_choose (k * s)
  calc (kOutInjProb n k).real {f : OutInjChoice n k | outInjEdgeCutCount f U ≤ (2 * k * s) / 9}
      ≤ (kOutInjProb n k).real (⋃ A ∈ (Finset.univ : Finset (↥U × Fin k)).powersetCard r,
            {f : OutInjChoice n k | ∀ e ∈ A, (f e.1.1 e.2).1 ∈ U}) :=
        measureReal_mono (h₂ := measure_ne_top _ _) hbad_sub
    _ ≤ ∑ A ∈ (Finset.univ : Finset (↥U × Fin k)).powersetCard r,
          (kOutInjProb n k).real {f : OutInjChoice n k | ∀ e ∈ A, (f e.1.1 e.2).1 ∈ U} :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _A ∈ (Finset.univ : Finset (↥U × Fin k)).powersetCard r,
          ((s : ℝ) / (n : ℝ)) ^ r := by
        refine Finset.sum_le_sum fun A hA ↦ ?_
        have hAr : A.card = r := (Finset.mem_powersetCard.mp hA).2
        simpa [hAr] using propA_A_le hk hnk hs1 hsn U hUc A
    _ = ((k * s).choose r : ℝ) * ((s : ℝ) / (n : ℝ)) ^ r := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_prod,
          Fintype.card_coe, Fintype.card_fin, hUc, mul_comm s k, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ (k * s) * ((s : ℝ) / (n : ℝ)) ^ r := by
        gcongr; exact_mod_cast hchoose_2pow

private lemma propA_s_le {n k s : ℕ} (hk : 2 ≤ k) (hn22500 : 22500 ≤ n)
    (hnc : (Nat.ceil (64 * Real.exp 1 ^ 2 * 4 ^ (k - 2))) ^ 2 ≤ n) (hnk : k ≤ n - 1)
    (hs9 : 9 ≤ s) (hsmax : s ≤ n / (200 * 4 ^ (k - 2))) :
    (kOutInjProb n k).real
      (⋃ U ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
        {f : OutInjChoice n k | outInjEdgeCutCount f U ≤ (2 * k * U.card) / 9}) ≤
      if s ≤ 30 then (Real.exp 1 * 2 ^ k) ^ 30 * 30 ^ 5 / (n : ℝ) ^ 5
      else if s * s ≤ n then (16 * Real.exp 1 ^ 2 * 4 ^ (k - 2)) ^ 4 / (n : ℝ) ^ 2
      else 1 / (n : ℝ) ^ 3 := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsn : s ≤ n := hsmax.trans (Nat.div_le_self _ _)
  let r := k * s - (2 * k * s) / 9
  have h3s_2r : 3 * s ≤ 2 * r := by
    have h9d : 9 * ((2 * k * s) / 9) ≤ 2 * k * s := by
      rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ 9
    have h9d2 : (2 * k * s) / 9 ≤ k * s := Nat.div_le_of_le_mul (by nlinarith)
    have h7 : 7 * (k * s) ≤ 9 * r := by
      have : r + (2 * k * s) / 9 = k * s := Nat.sub_add_cancel h9d2
      nlinarith
    nlinarith
  have hIsProb : IsProbabilityMeasure (kOutInjProb n k) := isProbabilityMeasure_kOutInjProb hnk
  have hEs_le : (kOutInjProb n k).real
      (⋃ U ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
        {f : OutInjChoice n k | outInjEdgeCutCount f U ≤ (2 * k * U.card) / 9}) ≤
      (n.choose s : ℝ) * (2 : ℝ) ^ (k * s) * ((s : ℝ) / (n : ℝ)) ^ r := by
    calc _ ≤ ∑ U ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
            (kOutInjProb n k).real {f | outInjEdgeCutCount f U ≤ (2 * k * U.card) / 9} :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _U ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
            ((2 : ℝ) ^ (k * s) * ((s : ℝ) / (n : ℝ)) ^ r) := by
          refine Finset.sum_le_sum fun U hU ↦ ?_
          have hUc : U.card = s := (Finset.mem_powersetCard.mp hU).2
          simpa [hUc] using propA_badU_le (by omega) hnk (by omega) hsn U hUc
      _ = (n.choose s : ℝ) * (2 : ℝ) ^ (k * s) * ((s : ℝ) / (n : ℝ)) ^ r := by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]; ring
  have hps_le : (n.choose s : ℝ) * (2 : ℝ) ^ (k * s) * ((s : ℝ) / (n : ℝ)) ^ r ≤
      (Real.exp 1 * (2 : ℝ) ^ k) ^ s * ((s : ℝ) / (n : ℝ)) ^ (r - s) := by
    have hchoose := nat_choose_le_exp_pow n s (by omega : 0 < s)
    have hsplit_r : r = s + (r - s) := by omega
    have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
    calc (n.choose s : ℝ) * (2 : ℝ) ^ (k * s) * ((s : ℝ) / (n : ℝ)) ^ r
        ≤ (Real.exp 1 * (n : ℝ) / (s : ℝ)) ^ s * (2 : ℝ) ^ (k * s) *
            ((s : ℝ) / (n : ℝ)) ^ (s + (r - s)) := by
            rw [← hsplit_r]; gcongr
      _ = (Real.exp 1 * (2 : ℝ) ^ k) ^ s * ((s : ℝ) / (n : ℝ)) ^ (r - s) := by
            rw [pow_add, pow_mul, div_pow, div_pow, mul_pow]
            field_simp [hs_pos.ne', hn_pos.ne']; ring
  refine hEs_le.trans (hps_le.trans ?_)
  have hsn_le1 : (s : ℝ) / (n : ℝ) ≤ 1 := by
    rw [div_le_one hn_pos]; exact_mod_cast hsn
  by_cases hs30 : s ≤ 30
  · simp only [hs30, ↓reduceIte]
    have hrs5 : 5 ≤ r - s := by omega
    have hpow1 : (Real.exp 1 * (2 : ℝ) ^ k) ^ s ≤ (Real.exp 1 * (2 : ℝ) ^ k) ^ 30 :=
      pow_le_pow_right₀ (by
        have h2k : (4 : ℝ) ≤ (2 : ℝ) ^ k := by
          exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ 2) hk
        have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        nlinarith) hs30
    have hpow2 : ((s : ℝ) / (n : ℝ)) ^ (r - s) ≤ (30 / (n : ℝ)) ^ 5 := by
      calc ((s : ℝ) / (n : ℝ)) ^ (r - s) ≤ ((s : ℝ) / (n : ℝ)) ^ 5 :=
            pow_le_pow_of_le_one (by positivity) hsn_le1 hrs5
        _ ≤ (30 / (n : ℝ)) ^ 5 := by gcongr; exact_mod_cast hs30
    calc (Real.exp 1 * (2 : ℝ) ^ k) ^ s * ((s : ℝ) / (n : ℝ)) ^ (r - s)
        ≤ (Real.exp 1 * (2 : ℝ) ^ k) ^ 30 * (30 / (n : ℝ)) ^ 5 := mul_le_mul hpow1 hpow2
            (by positivity) (by positivity)
      _ = (Real.exp 1 * 2 ^ k) ^ 30 * 30 ^ 5 / (n : ℝ) ^ 5 := by ring
  · simp only [hs30, ↓reduceIte]
    have hsq_p : ((Real.exp 1 * (2 : ℝ) ^ k) ^ s * ((s : ℝ) / (n : ℝ)) ^ (r - s)) ^ 2 ≤
        ((16 * Real.exp 1 ^ 2 * 4 ^ (k - 2)) * ((s : ℝ) / (n : ℝ))) ^ s := by
      have h4k : (4 : ℝ) ^ k = 16 * 4 ^ (k - 2) := by
        have : k = 2 + (k - 2) := by omega
        conv_lhs => rw [this, pow_add]; norm_num
      have h2pow : ((2 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ k := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have hpow_le : ((s : ℝ) / (n : ℝ)) ^ (2 * (r - s)) ≤ ((s : ℝ) / (n : ℝ)) ^ s :=
        pow_le_pow_of_le_one (by positivity) hsn_le1 (by omega)
      calc ((Real.exp 1 * (2 : ℝ) ^ k) ^ s * ((s : ℝ) / (n : ℝ)) ^ (r - s)) ^ 2
          = ((Real.exp 1 ^ 2 * ((2 : ℝ) ^ k) ^ 2) ^ s) * ((s : ℝ) / (n : ℝ)) ^ (2 * (r - s)) := by
              ring
        _ = (16 * Real.exp 1 ^ 2 * 4 ^ (k - 2)) ^ s * ((s : ℝ) / (n : ℝ)) ^ (2 * (r - s)) := by
              rw [h2pow, h4k]; ring
        _ ≤ (16 * Real.exp 1 ^ 2 * 4 ^ (k - 2)) ^ s * ((s : ℝ) / (n : ℝ)) ^ s := by gcongr
        _ = ((16 * Real.exp 1 ^ 2 * 4 ^ (k - 2)) * ((s : ℝ) / (n : ℝ))) ^ s := by rw [← mul_pow]
    by_cases hsq : s * s ≤ n
    · simp only [hsq, ↓reduceIte]
      have hsn_sq : (s : ℝ) ^ 2 ≤ (n : ℝ) := by
        exact_mod_cast (by simpa [sq] using hsq : s ^ 2 ≤ n)
      have hle1 : (16 * Real.exp 1 ^ 2 * 4 ^ (k - 2)) * ((s : ℝ) / (n : ℝ)) ≤ 1 := by
        have hceil : (64 * Real.exp 1 ^ 2 * 4 ^ (k - 2)) ^ 2 ≤ (n : ℝ) := by
          have h1 : 64 * Real.exp 1 ^ 2 * 4 ^ (k - 2) ≤
              (Nat.ceil (64 * Real.exp 1 ^ 2 * 4 ^ (k - 2)) : ℝ) := Nat.le_ceil _
          have h2 : ((Nat.ceil (64 * Real.exp 1 ^ 2 * 4 ^ (k - 2)) : ℝ)) ^ 2 ≤ (n : ℝ) := by
            exact_mod_cast hnc
          exact (pow_le_pow_left₀ (by positivity) h1 2).trans h2
        rw [mul_div_assoc', div_le_one hn_pos]
        have hprod : (16 * Real.exp 1 ^ 2 * 4 ^ (k - 2) * s) ^ 2 ≤ (n : ℝ) ^ 2 := by
          calc (16 * Real.exp 1 ^ 2 * 4 ^ (k - 2) * s) ^ 2
              = (16 * Real.exp 1 ^ 2 * 4 ^ (k - 2)) ^ 2 * (s : ℝ) ^ 2 := by ring
            _ ≤ (64 * Real.exp 1 ^ 2 * 4 ^ (k - 2)) ^ 2 * (s : ℝ) ^ 2 := by gcongr; norm_num
            _ ≤ (n : ℝ) * (n : ℝ) := mul_le_mul hceil hsn_sq (by positivity) (by positivity)
            _ = (n : ℝ) ^ 2 := by ring
        exact le_of_pow_le_pow_left₀ (by omega) hn_pos.le hprod
      have h8 : 8 ≤ s := by omega
      have hsq8 : ((Real.exp 1 * (2 : ℝ) ^ k) ^ s * ((s : ℝ) / (n : ℝ)) ^ (r - s)) ^ 2 ≤
          ((16 * Real.exp 1 ^ 2 * 4 ^ (k - 2)) ^ 4 / (n : ℝ) ^ 2) ^ 2 := by
        calc _ ≤ ((16 * Real.exp 1 ^ 2 * 4 ^ (k - 2)) * ((s : ℝ) / (n : ℝ))) ^ s := hsq_p
          _ ≤ ((16 * Real.exp 1 ^ 2 * 4 ^ (k - 2)) * ((s : ℝ) / (n : ℝ))) ^ 8 :=
              pow_le_pow_of_le_one (by positivity) hle1 h8
          _ = (16 * Real.exp 1 ^ 2 * 4 ^ (k - 2)) ^ 8 * ((s : ℝ) ^ 2 / (n : ℝ) ^ 2) ^ 4 := by ring
          _ ≤ (16 * Real.exp 1 ^ 2 * 4 ^ (k - 2)) ^ 8 * ((n : ℝ) / (n : ℝ) ^ 2) ^ 4 := by gcongr
          _ = ((16 * Real.exp 1 ^ 2 * 4 ^ (k - 2)) ^ 4 / (n : ℝ) ^ 2) ^ 2 := by
              field_simp [hn_pos.ne']
      exact le_of_pow_le_pow_left₀ (by omega) (by positivity) hsq8
    · simp only [hsq, ↓reduceIte]
      have hlt_sq : n < s * s := by omega
      have hs150 : 150 ≤ s := by nlinarith
      have he2 : Real.exp 1 ^ 2 ≤ 8 := by
        have := Real.exp_one_lt_d9; have := Real.exp_pos 1; nlinarith
      have hbase_le : (16 * Real.exp 1 ^ 2 * 4 ^ (k - 2)) * ((s : ℝ) / (n : ℝ)) ≤ 16 / 25 := by
        have h200n : s * (200 * 4 ^ (k - 2)) ≤ n :=
          (Nat.le_div_iff_mul_le (by positivity)).mp hsmax
        have h200 : (s : ℝ) * (200 * 4 ^ (k - 2)) ≤ (n : ℝ) := by exact_mod_cast h200n
        have h4pos : (0 : ℝ) < 4 ^ (k - 2) := by positivity
        calc (16 * Real.exp 1 ^ 2 * 4 ^ (k - 2)) * ((s : ℝ) / (n : ℝ))
            ≤ (16 * 8 * 4 ^ (k - 2)) * ((s : ℝ) / ((s : ℝ) * (200 * 4 ^ (k - 2)))) := by gcongr
          _ = 16 / 25 := by
              have hs0 : (s : ℝ) ≠ 0 := by exact_mod_cast (by omega : s ≠ 0)
              field_simp [hs0, h4pos.ne']; norm_num
      have hps_45 : (Real.exp 1 * (2 : ℝ) ^ k) ^ s * ((s : ℝ) / (n : ℝ)) ^ (r - s) ≤
          (4 / 5 : ℝ) ^ s := by
        have hsq45 : ((Real.exp 1 * (2 : ℝ) ^ k) ^ s * ((s : ℝ) / (n : ℝ)) ^ (r - s)) ^ 2 ≤
            ((4 / 5 : ℝ) ^ s) ^ 2 := by
          calc _ ≤ ((16 * Real.exp 1 ^ 2 * 4 ^ (k - 2)) * ((s : ℝ) / (n : ℝ))) ^ s := hsq_p
            _ ≤ (16 / 25 : ℝ) ^ s := pow_le_pow_left₀ (by positivity) hbase_le s
            _ = ((4 / 5 : ℝ) ^ s) ^ 2 := by rw [← pow_mul, mul_comm s 2, pow_mul]; norm_num
        exact le_of_pow_le_pow_left₀ (by omega) (by positivity) hsq45
      have hn3_le : (n : ℝ) ^ 3 ≤ (5 / 4 : ℝ) ^ s := by
        have h1 : (n : ℝ) ^ 3 ≤ (s : ℝ) ^ 6 := by
          have : n ^ 3 ≤ s ^ 6 := calc n ^ 3 ≤ (s * s) ^ 3 := Nat.pow_le_pow_left hlt_sq.le 3
            _ = s ^ 6 := by ring
          exact_mod_cast this
        exact h1.trans (pow_six_le_five_fourths_pow s hs150)
      calc _ ≤ (4 / 5 : ℝ) ^ s := hps_45
        _ = 1 / (5 / 4 : ℝ) ^ s := by rw [one_div, ← inv_pow]; congr 1; norm_num
        _ ≤ 1 / (n : ℝ) ^ 3 := one_div_le_one_div_of_le (by positivity) hn3_le

/-- Small-set expansion Property A: sets of size `9m ≤ |U| ≤ n / (200 * 4^(k-2))` have
cut at most `k * m + k` with probability `O(1/n)`. -/
theorem expansion_propA_le {n k : ℕ} (hk : 2 ≤ k)
    (hn : max 22500 ((Nat.ceil (64 * Real.exp 1 ^ 2 * 4 ^ (k - 2))) ^ 2 + 200 * 4 ^ (k - 2)) ≤ n) :
    (kOutInjProb n k).real
      {f : OutInjChoice n k | ∃ (m : ℕ) (U : Finset (Fin n)), 1 ≤ m ∧ 9 * m ≤ U.card ∧
        U.card ≤ n / (200 * 4 ^ (k - 2)) ∧ outInjEdgeCutCount f U ≤ k * m + k} ≤
      ((16 * Real.exp 1 ^ 2 * 4 ^ (k - 2)) ^ 4 +
        (Real.exp 1 * 2 ^ k) ^ 30 * 30 ^ 5 * 22 + 1) / (n : ℝ) := by
  classical
  have hn22500 : 22500 ≤ n := le_trans (le_max_left _ _) hn
  have hnc : (Nat.ceil (64 * Real.exp 1 ^ 2 * 4 ^ (k - 2))) ^ 2 + 200 * 4 ^ (k - 2) ≤ n :=
    le_trans (le_max_right _ _) hn
  have hnk : k ≤ n - 1 := by
    have h4 : k ≤ 4 ^ (k - 2) + 2 := nat_le_four_pow_sub_two_add_two k hk
    have h200 : 200 * 4 ^ (k - 2) ≤ n := by omega
    omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let sMax := n / (200 * 4 ^ (k - 2))
  let badU (U : Finset (Fin n)) : Set (OutInjChoice n k) :=
    {f | outInjEdgeCutCount f U ≤ (2 * k * U.card) / 9}
  let E_s (s : ℕ) : Set (OutInjChoice n k) :=
    ⋃ U ∈ (Finset.univ : Finset (Fin n)).powersetCard s, badU U
  have hsub_s : {f : OutInjChoice n k | ∃ (m : ℕ) (U : Finset (Fin n)), 1 ≤ m ∧
        9 * m ≤ U.card ∧ U.card ≤ sMax ∧ outInjEdgeCutCount f U ≤ k * m + k} ⊆
      ⋃ s ∈ Finset.Icc 9 sMax, E_s s := fun f ⟨m, U, hm1, h9m, hsU, hcut⟩ ↦ by
    have h9 : 9 ≤ U.card := by omega
    have hle : k * m + k ≤ (2 * k * U.card) / 9 := by
      rw [Nat.le_div_iff_mul_le (by omega)]; nlinarith
    exact Set.mem_biUnion (Finset.mem_Icc.mpr ⟨h9, hsU⟩)
      (Set.mem_biUnion (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩) (hcut.trans hle))
  have hs_bound : ∀ s ∈ Finset.Icc 9 sMax,
      (kOutInjProb n k).real (E_s s) ≤
        (if s ≤ 30 then (Real.exp 1 * 2 ^ k) ^ 30 * 30 ^ 5 / (n : ℝ) ^ 5
          else if s * s ≤ n then (16 * Real.exp 1 ^ 2 * 4 ^ (k - 2)) ^ 4 / (n : ℝ) ^ 2
          else 1 / (n : ℝ) ^ 3) := fun s hs ↦ by
    rw [Finset.mem_Icc] at hs
    exact propA_s_le hk hn22500 (by omega) hnk hs.1 hs.2
  have hIsProb : IsProbabilityMeasure (kOutInjProb n k) := isProbabilityMeasure_kOutInjProb hnk
  calc (kOutInjProb n k).real {f : OutInjChoice n k | ∃ (m : ℕ) (U : Finset (Fin n)), 1 ≤ m ∧
          9 * m ≤ U.card ∧ U.card ≤ sMax ∧ outInjEdgeCutCount f U ≤ k * m + k}
      ≤ (kOutInjProb n k).real (⋃ s ∈ Finset.Icc 9 sMax, E_s s) :=
        measureReal_mono (h₂ := measure_ne_top _ _) hsub_s
    _ ≤ ∑ s ∈ Finset.Icc 9 sMax, (kOutInjProb n k).real (E_s s) :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ s ∈ Finset.Icc 9 sMax,
          ((if s ≤ 30 then (Real.exp 1 * 2 ^ k) ^ 30 * 30 ^ 5 / (n : ℝ) ^ 5 else 0) +
           (if 30 < s ∧ s * s ≤ n then
              (16 * Real.exp 1 ^ 2 * 4 ^ (k - 2)) ^ 4 / (n : ℝ) ^ 2 else 0) +
           (if 30 < s ∧ ¬ (s * s ≤ n) then 1 / (n : ℝ) ^ 3 else 0)) := by
        refine Finset.sum_le_sum fun s hs ↦ (hs_bound s hs).trans ?_
        by_cases h1 : s ≤ 30
        · simp only [h1, ↓reduceIte]
          have hgt : ¬ (30 < s) := by omega
          simp only [hgt, false_and, ↓reduceIte, add_zero]; exact le_rfl
        · by_cases h2 : s * s ≤ n
          · have hgt : 30 < s := by omega
            simp only [h1, h2, hgt, true_and, ↓reduceIte, zero_add, not_true_eq_false, add_zero]
            exact le_rfl
          · have hgt : 30 < s := by omega
            simp only [h1, h2, hgt, true_and, not_false_eq_true, ↓reduceIte, zero_add]; exact le_rfl
    _ = (∑ s ∈ Finset.Icc 9 sMax,
            if s ≤ 30 then (Real.exp 1 * 2 ^ k) ^ 30 * 30 ^ 5 / (n : ℝ) ^ 5 else 0) +
        (∑ s ∈ Finset.Icc 9 sMax,
            if 30 < s ∧ s * s ≤ n then
              (16 * Real.exp 1 ^ 2 * 4 ^ (k - 2)) ^ 4 / (n : ℝ) ^ 2 else 0) +
        (∑ s ∈ Finset.Icc 9 sMax,
            if 30 < s ∧ ¬ (s * s ≤ n) then 1 / (n : ℝ) ^ 3 else 0) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ ≤ ((22 : ℝ) * ((Real.exp 1 * 2 ^ k) ^ 30 * 30 ^ 5 / (n : ℝ) ^ 5)) +
          ((n : ℝ) * ((16 * Real.exp 1 ^ 2 * 4 ^ (k - 2)) ^ 4 / (n : ℝ) ^ 2)) +
          ((n : ℝ) * (1 / (n : ℝ) ^ 3)) := by
        have hIcc_le : (Finset.Icc 9 sMax).card ≤ n := by
          rw [Nat.card_Icc]
          have hs_le : sMax ≤ n := Nat.div_le_self _ _
          omega
        have hsum1 : (∑ s ∈ Finset.Icc 9 sMax,
            if s ≤ 30 then (Real.exp 1 * 2 ^ k) ^ 30 * 30 ^ 5 / (n : ℝ) ^ 5 else 0) ≤
            22 * ((Real.exp 1 * 2 ^ k) ^ 30 * 30 ^ 5 / (n : ℝ) ^ 5) := by
          rw [← Finset.sum_filter]
          have hc : ((Finset.Icc 9 sMax).filter fun s ↦ s ≤ 30).card ≤ 22 := by
            have hsub : (Finset.Icc 9 sMax).filter (fun s ↦ s ≤ 30) ⊆ Finset.Icc 9 30 :=
              fun s hs ↦ Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).1,
                (Finset.mem_filter.mp hs).2⟩
            exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc])
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity)
        have hsum2 : (∑ s ∈ Finset.Icc 9 sMax,
            if 30 < s ∧ s * s ≤ n then
              (16 * Real.exp 1 ^ 2 * 4 ^ (k - 2)) ^ 4 / (n : ℝ) ^ 2 else 0) ≤
            (n : ℝ) * ((16 * Real.exp 1 ^ 2 * 4 ^ (k - 2)) ^ 4 / (n : ℝ) ^ 2) := by
          rw [← Finset.sum_filter]
          have hc : ((Finset.Icc 9 sMax).filter fun s ↦ 30 < s ∧ s * s ≤ n).card ≤ n :=
            (Finset.card_filter_le _ _).trans hIcc_le
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity)
        have hsum3 : (∑ s ∈ Finset.Icc 9 sMax,
            if 30 < s ∧ ¬ (s * s ≤ n) then 1 / (n : ℝ) ^ 3 else 0) ≤
            (n : ℝ) * (1 / (n : ℝ) ^ 3) := by
          rw [← Finset.sum_filter]
          have hc : ((Finset.Icc 9 sMax).filter fun s ↦ 30 < s ∧ ¬ (s * s ≤ n)).card ≤ n :=
            (Finset.card_filter_le _ _).trans hIcc_le
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity)
        exact add_le_add (add_le_add hsum1 hsum2) hsum3
    _ ≤ ((16 * Real.exp 1 ^ 2 * 4 ^ (k - 2)) ^ 4 +
          (Real.exp 1 * 2 ^ k) ^ 30 * 30 ^ 5 * 22 + 1) / (n : ℝ) := by
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
        have hn_le_n5 : (n : ℝ) ≤ (n : ℝ) ^ 5 :=
          pow_le_pow_right₀ hn1 (by omega : 1 ≤ 5) |>.trans' (by rw [pow_one])
        have hn_le_n3 : (n : ℝ) ≤ (n : ℝ) ^ 3 :=
          pow_le_pow_right₀ hn1 (by omega : 1 ≤ 3) |>.trans' (by rw [pow_one])
        have h1 : 22 * ((Real.exp 1 * 2 ^ k) ^ 30 * 30 ^ 5 / (n : ℝ) ^ 5) ≤
            (Real.exp 1 * 2 ^ k) ^ 30 * 30 ^ 5 * 22 / (n : ℝ) := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) hn_pos]
          calc 22 * ((Real.exp 1 * 2 ^ k) ^ 30 * 30 ^ 5) * (n : ℝ)
              ≤ 22 * ((Real.exp 1 * 2 ^ k) ^ 30 * 30 ^ 5) * (n : ℝ) ^ 5 := by gcongr
            _ = (Real.exp 1 * 2 ^ k) ^ 30 * 30 ^ 5 * 22 * (n : ℝ) ^ 5 := by ring
        have h2 : (n : ℝ) * ((16 * Real.exp 1 ^ 2 * 4 ^ (k - 2)) ^ 4 / (n : ℝ) ^ 2) =
            (16 * Real.exp 1 ^ 2 * 4 ^ (k - 2)) ^ 4 / (n : ℝ) := by
          field_simp [hn_pos.ne']
        have h3 : (n : ℝ) * (1 / (n : ℝ) ^ 3) ≤ 1 / (n : ℝ) := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) hn_pos]
          nlinarith [sq_nonneg (n : ℝ)]
        rw [add_div, add_div]
        linarith

end Expansion

end Papers.arxiv_2210_01327
