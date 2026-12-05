module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Víctor Blanco, Elena Fernández, Yolanda
   Hinojosa, "Hub Location with Protection under Link Failures", arXiv:2204.03707 (v1),
   https://arxiv.org/abs/2204.03707v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.BigM.IntervalIndicator
public import Papers.arxiv_2204_03707.Problem
public import TauCeti.Combinatorics.Network.MinimumCut.Graph
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Graph.Connectivity.Menger.CutValue
import TauCeti.Combinatorics.Graph.Connectivity.Menger.Edge

/-!
# Hub Location Problem under Link Failures: λ-Connected Model

Formalizes the `λ`-connected hub location model `(HLPLF-λ)` and Gomory–Hu cut-tree separation
from `HLPF_Arxiv.tex` (`arXiv:2204.03707v1`, Section 4).

## Main declarations

- `Papers.arxiv_2204_03707.cutEdgeFinset`: Cutset `δ(S)` matching `TauCeti.pairCutCapacity`.
- `Papers.arxiv_2204_03707.IsHlplfLambdaFeasible`, `Papers.arxiv_2204_03707.hlplfLambdaObj`:
  Feasibility constraints `(2.1)`–`(2.9)` and objective for `(HLPLF-λ)`.
- `Papers.arxiv_2204_03707.openHubs`, `Papers.arxiv_2204_03707.activatedEdges`,
  `Papers.arxiv_2204_03707.backboneSimpleGraph`: Activated backbone graph and simple graph on
  open hubs.
- `Papers.arxiv_2204_03707.IsHlplfLambdaFeasible.card_openHubs_ge`: Lower bound `λ ≤ |H|`.
- `Papers.arxiv_2204_03707.IsHlplfLambdaFeasible.exists_backup_path_after_failure`: Backup
  path existence in `(H, E_H \ {s(k_r, l_r)})` for `λ ≥ 2`.
- `Papers.arxiv_2204_03707.IsHlplfLambdaFeasible.isEdgeConnected_sub_one`,
  `Papers.arxiv_2204_03707.IsHlplfLambdaFeasible.isEdgeConnected_of_no_loops`: Simple-graph
  edge-connectivity `(λ - 1)` in general and `λ` without loops, with Menger edge-disjoint paths.
- `Papers.arxiv_2204_03707.IsSingleLambdaCut`,
  `Papers.arxiv_2204_03707.IsHlplfLambdaFeasible.isSingleLambdaCut`,
  `Papers.arxiv_2204_03707.isHlplfLambdaFeasible_iff_reduced`: Proposition 4.1 domination,
  validity for `1 ≤ |S| ≤ λ - 1`, reduced equivalence, and sharpness witnesses.
- `Papers.arxiv_2204_03707.cutTree_separation_iff`: Gomory–Hu cut-tree separation theorem.

## Formalization Notes

- At L399, `HLPF_Arxiv.tex` claims the 4-hub network of Figure 1 (`fig0:0`) is `2`-connected.
  While it satisfies `(cutset2)` for `λ = 2`, the subset `S = {q, m}` violates `(cutset)` since
  `y(δ({q, m})) + y_{qq} = 1 < 2` (`fig1Network_not_cutset`).
- At L481, replacing `(cutset)` and `(cutset2)` solely by `(singlelambda)` is valid only for
  `1 ≤ |S| ≤ λ - 1` (`k4InFin5_not_isSingleLambdaCut`) and still requires `(cutset)` for
  `|S| ≥ λ` (`twoK4Bridged_not_cutset`).
-/

public section

open Finset

namespace Papers.arxiv_2204_03707

universe u v

/-! ### Cutsets and `(HLPLF-λ)` formulation -/

section Cutsets

variable {V : Type u}

/-- Cutset `δ(S)` of unordered pairs `{k, l}` with one endpoint in `S` and one outside `S`. -/
def cutEdgeFinset [Fintype V] [DecidableEq V] (S : Finset V) : Finset (Sym2 V) :=
  Finset.univ.filter fun e ↦ Sym2.lift
    ⟨fun k l ↦ decide ((k ∈ S ∧ l ∉ S) ∨ (l ∈ S ∧ k ∉ S)), fun _ _ ↦ by simp [or_comm]⟩ e

lemma cutEdgeFinset_def [Fintype V] [DecidableEq V] (S : Finset V) :
    cutEdgeFinset S = Finset.univ.filter fun e ↦ Sym2.lift
      ⟨fun k l ↦ decide ((k ∈ S ∧ l ∉ S) ∨ (l ∈ S ∧ k ∉ S)), fun _ _ ↦ by simp [or_comm]⟩ e := by
  rw [cutEdgeFinset]

@[simp, grind =]
lemma mem_cutEdgeFinset [Fintype V] [DecidableEq V] {S : Finset V} {e : Sym2 V} :
    e ∈ cutEdgeFinset S ↔ e.Crosses (S : Set V) := by
  induction e using Sym2.inductionOn with
  | _ k l => simp [cutEdgeFinset_def, Sym2.crosses_mk_iff]

@[grind =]
lemma mk_mem_cutEdgeFinset [Fintype V] [DecidableEq V] {S : Finset V} {k l : V} :
    s(k, l) ∈ cutEdgeFinset S ↔ (k ∈ S ∧ l ∉ S) ∨ (l ∈ S ∧ k ∉ S) := by
  simp [Sym2.crosses_mk_iff]

lemma not_mem_cutEdgeFinset_diag [Fintype V] [DecidableEq V] (S : Finset V) (k : V) :
    s(k, k) ∉ cutEdgeFinset S := by simp

/-- `TauCeti.pairCutCapacity y S` equals the sum of `y e` over `cutEdgeFinset S`. -/
theorem pairCutCapacity_eq_sum_cutEdgeFinset [Fintype V] [DecidableEq V] {K : Type*}
    [AddCommMonoid K] (y : Sym2 V → K) (S : Finset V) :
    TauCeti.pairCutCapacity y S = ∑ e ∈ cutEdgeFinset S, y e := by
  classical
  rw [TauCeti.pairCutCapacity_def, ← Finset.sum_filter]
  exact Finset.sum_congr (by ext e; simp [mem_cutEdgeFinset]) fun _ _ ↦ rfl

/-- The singleton cut capacity `y(δ({k}))` equals `∑ l ∈ univ.erase k, y s(k, l)`. -/
theorem pairCutCapacity_singleton_eq_sum [Fintype V] [DecidableEq V] {K : Type*}
    [AddCommMonoid K] (y : Sym2 V → K) (k : V) :
    TauCeti.pairCutCapacity y {k} = ∑ l ∈ Finset.univ.erase k, y s(k, l) := by
  rw [pairCutCapacity_eq_sum_cutEdgeFinset]
  have himg : cutEdgeFinset ({k} : Finset V) = (Finset.univ.erase k).image (fun l ↦ s(k, l)) := by
    ext e
    induction e using Sym2.inductionOn with
    | _ a b =>
      simp only [mk_mem_cutEdgeFinset, mem_singleton, mem_image, mem_erase, mem_univ,
        and_true, Sym2.eq_iff]
      exact ⟨by rintro (⟨rfl, hb⟩ | ⟨rfl, ha⟩); exacts [⟨b, hb, .inl ⟨rfl, rfl⟩⟩,
        ⟨a, ha, .inr ⟨rfl, rfl⟩⟩],
        by rintro ⟨l, hl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩; exacts [.inl ⟨rfl, hl⟩, .inr ⟨rfl, hl⟩]⟩
  rw [himg, Finset.sum_image]
  intro l₁ _ l₂ _ hEq
  rcases Sym2.eq_iff.mp hEq with ⟨_, h⟩ | ⟨rfl, rfl⟩ <;> [exact h; rfl]

end Cutsets

section Formulation

variable {V : Type u} {R : Type v} [Fintype V]

/-- Feasibility predicate for the `λ`-connected hub location model `(HLPLF-λ)`. -/
def IsHlplfLambdaFeasible (lam : ℕ) (x : R → V → V → ℝ) (y : Sym2 V → ℝ)
    (z : V → ℝ) : Prop :=
  (∀ r : R, ∑ k : V, ∑ l : V, x r k l = 1) ∧
  (∀ (r : R) (k l : V), k ≠ l → x r k l + x r l k ≤ y s(k, l)) ∧
  (∀ (r : R) (k : V), x r k k ≤ y s(k, k)) ∧
  (∀ e : Sym2 V, ∀ k ∈ e, y e ≤ z k) ∧
  (∀ S : Finset V, 2 ≤ S.card → ∀ k ∈ S, ∀ l ∉ S,
    (lam : ℝ) * (z k + z l - 1) ≤ TauCeti.pairCutCapacity y S + y s(k, k)) ∧
  (∀ k : V, (lam : ℝ) * z k ≤ TauCeti.pairCutCapacity y {k} + y s(k, k)) ∧
  (∀ (r : R) (k l : V), Optimization.IsBinary (x r k l)) ∧
  (∀ k : V, Optimization.IsBinary (z k)) ∧
  (∀ e : Sym2 V, Optimization.IsBinary (y e))

lemma isHlplfLambdaFeasible_def (lam : ℕ) (x : R → V → V → ℝ) (y : Sym2 V → ℝ) (z : V → ℝ) :
    IsHlplfLambdaFeasible lam x y z =
      ((∀ r : R, ∑ k : V, ∑ l : V, x r k l = 1) ∧
       (∀ (r : R) (k l : V), k ≠ l → x r k l + x r l k ≤ y s(k, l)) ∧
       (∀ (r : R) (k : V), x r k k ≤ y s(k, k)) ∧
       (∀ e : Sym2 V, ∀ k ∈ e, y e ≤ z k) ∧
       (∀ S : Finset V, 2 ≤ S.card → ∀ k ∈ S, ∀ l ∉ S,
         (lam : ℝ) * (z k + z l - 1) ≤ TauCeti.pairCutCapacity y S + y s(k, k)) ∧
       (∀ k : V, (lam : ℝ) * z k ≤ TauCeti.pairCutCapacity y {k} + y s(k, k)) ∧
       (∀ (r : R) (k l : V), Optimization.IsBinary (x r k l)) ∧
       (∀ k : V, Optimization.IsBinary (z k)) ∧
       (∀ e : Sym2 V, Optimization.IsBinary (y e))) := by rw [IsHlplfLambdaFeasible]

@[simp, grind =]
lemma isHlplfLambdaFeasible_iff (lam : ℕ) (x : R → V → V → ℝ) (y : Sym2 V → ℝ) (z : V → ℝ) :
    IsHlplfLambdaFeasible lam x y z ↔
      (∀ r : R, ∑ k : V, ∑ l : V, x r k l = 1) ∧
      (∀ (r : R) (k l : V), k ≠ l → x r k l + x r l k ≤ y s(k, l)) ∧
      (∀ (r : R) (k : V), x r k k ≤ y s(k, k)) ∧
      (∀ e : Sym2 V, ∀ k ∈ e, y e ≤ z k) ∧
      (∀ S : Finset V, 2 ≤ S.card → ∀ k ∈ S, ∀ l ∉ S,
        (lam : ℝ) * (z k + z l - 1) ≤ TauCeti.pairCutCapacity y S + y s(k, k)) ∧
      (∀ k : V, (lam : ℝ) * z k ≤ TauCeti.pairCutCapacity y {k} + y s(k, k)) ∧
      (∀ (r : R) (k l : V), Optimization.IsBinary (x r k l)) ∧
      (∀ k : V, Optimization.IsBinary (z k)) ∧
      (∀ e : Sym2 V, Optimization.IsBinary (y e)) := by rw [isHlplfLambdaFeasible_def]

section Projections
variable {lam : ℕ} {x : R → V → V → ℝ} {y : Sym2 V → ℝ} {z : V → ℝ}
lemma IsHlplfLambdaFeasible.sum_x_eq_one (h : IsHlplfLambdaFeasible lam x y z) (r : R) :
    ∑ k : V, ∑ l : V, x r k l = 1 := ((isHlplfLambdaFeasible_iff lam x y z).mp h).1 r
lemma IsHlplfLambdaFeasible.x_add_x_le_y (h : IsHlplfLambdaFeasible lam x y z)
    (r : R) {k l : V} (hkl : k ≠ l) : x r k l + x r l k ≤ y s(k, l) :=
  ((isHlplfLambdaFeasible_iff lam x y z).mp h).2.1 r k l hkl
lemma IsHlplfLambdaFeasible.x_diag_le_y (h : IsHlplfLambdaFeasible lam x y z) (r : R) (k : V) :
    x r k k ≤ y s(k, k) := ((isHlplfLambdaFeasible_iff lam x y z).mp h).2.2.1 r k
lemma IsHlplfLambdaFeasible.y_le_z (h : IsHlplfLambdaFeasible lam x y z)
    {e : Sym2 V} {k : V} (hk : k ∈ e) : y e ≤ z k :=
  ((isHlplfLambdaFeasible_iff lam x y z).mp h).2.2.2.1 e k hk
lemma IsHlplfLambdaFeasible.y_le_z_left (h : IsHlplfLambdaFeasible lam x y z) (k l : V) :
    y s(k, l) ≤ z k := h.y_le_z (Sym2.mem_mk_left k l)
lemma IsHlplfLambdaFeasible.y_le_z_right (h : IsHlplfLambdaFeasible lam x y z) (k l : V) :
    y s(k, l) ≤ z l := h.y_le_z (Sym2.mem_mk_right k l)
lemma IsHlplfLambdaFeasible.cutset (h : IsHlplfLambdaFeasible lam x y z)
    {S : Finset V} (hS : 2 ≤ S.card) {k l : V} (hk : k ∈ S) (hl : l ∉ S) :
    (lam : ℝ) * (z k + z l - 1) ≤ TauCeti.pairCutCapacity y S + y s(k, k) :=
  ((isHlplfLambdaFeasible_iff lam x y z).mp h).2.2.2.2.1 S hS k hk l hl
lemma IsHlplfLambdaFeasible.cutset2 (h : IsHlplfLambdaFeasible lam x y z) (k : V) :
    (lam : ℝ) * z k ≤ TauCeti.pairCutCapacity y {k} + y s(k, k) :=
  ((isHlplfLambdaFeasible_iff lam x y z).mp h).2.2.2.2.2.1 k
lemma IsHlplfLambdaFeasible.x_isBinary (h : IsHlplfLambdaFeasible lam x y z) (r : R) (k l : V) :
    Optimization.IsBinary (x r k l) :=
  ((isHlplfLambdaFeasible_iff lam x y z).mp h).2.2.2.2.2.2.1 r k l
lemma IsHlplfLambdaFeasible.z_isBinary (h : IsHlplfLambdaFeasible lam x y z) (k : V) :
    Optimization.IsBinary (z k) := ((isHlplfLambdaFeasible_iff lam x y z).mp h).2.2.2.2.2.2.2.1 k
lemma IsHlplfLambdaFeasible.y_isBinary (h : IsHlplfLambdaFeasible lam x y z) (e : Sym2 V) :
    Optimization.IsBinary (y e) := ((isHlplfLambdaFeasible_iff lam x y z).mp h).2.2.2.2.2.2.2.2 e
end Projections

/-- Objective function of `(HLPLF-λ)` with estimated backup routing costs `cBarEst`. -/
def hlplfLambdaObj [Fintype R] (N : HubNetwork V R) (cBarEst : R → V → V → ℝ)
    (x : R → V → V → ℝ) (y : Sym2 V → ℝ) (z : V → ℝ) : ℝ :=
  ∑ k : V, N.f k * z k + ∑ e : Sym2 V, N.h e * y e +
    ∑ r : R, ∑ k : V, ∑ l : V,
      ((1 - N.p s(k, l)) * arcRoutingCost N r k l + N.p s(k, l) * cBarEst r k l) * x r k l

lemma hlplfLambdaObj_def [Fintype R] (N : HubNetwork V R) (cBarEst : R → V → V → ℝ)
    (x : R → V → V → ℝ) (y : Sym2 V → ℝ) (z : V → ℝ) :
    hlplfLambdaObj N cBarEst x y z =
      ∑ k : V, N.f k * z k + ∑ e : Sym2 V, N.h e * y e +
        ∑ r : R, ∑ k : V, ∑ l : V,
          ((1 - N.p s(k, l)) * arcRoutingCost N r k l +
            N.p s(k, l) * cBarEst r k l) * x r k l := by rw [hlplfLambdaObj]

/-- Under proportional backup cost estimation `cBarEst r k l = (1 + β) * C^r_{kl}`, the expected
routing term simplifies to `∑_r ∑_{k,l} (1 + β * p_{kl}) * C^r_{kl} * x^r_{kl}`. -/
theorem hlplfLambdaObj_proportional [Fintype R] (N : HubNetwork V R)
    (cBarEst : R → V → V → ℝ) (β : ℝ)
    (hcBar : ∀ r k l, cBarEst r k l = (1 + β) * arcRoutingCost N r k l)
    (x : R → V → V → ℝ) (y : Sym2 V → ℝ) (z : V → ℝ) :
    hlplfLambdaObj N cBarEst x y z =
      ∑ k : V, N.f k * z k + ∑ e : Sym2 V, N.h e * y e +
        ∑ r : R, ∑ k : V, ∑ l : V,
          (1 + β * N.p s(k, l)) * arcRoutingCost N r k l * x r k l := by
  rw [hlplfLambdaObj_def]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun k _ ↦
    Finset.sum_congr rfl fun l _ ↦ ?_
  rw [hcBar r k l]; ring

end Formulation

/-! ### Open hubs, backbone graph, lower bound, backup paths, and Menger connectivity -/

section BackboneAndConnectivity

variable {V : Type u} {R : Type v}

/-- Set of activated hub nodes `H = {k ∈ V | z_k = 1}`. -/
noncomputable def openHubs [Fintype V] (z : V → ℝ) : Finset V :=
  @Finset.filter V (fun k ↦ z k = 1) (Classical.decPred _) Finset.univ

lemma openHubs_def [Fintype V] (z : V → ℝ) :
    openHubs z = @Finset.filter V (fun k ↦ z k = 1) (Classical.decPred _) Finset.univ := by
  rw [openHubs]

@[simp, grind =]
lemma mem_openHubs [Fintype V] {z : V → ℝ} {k : V} : k ∈ openHubs z ↔ z k = 1 := by
  rw [openHubs_def, @Finset.mem_filter]
  simp

/-- Set of activated inter-hub edges `E_H = {e ∈ Sym2 V | y_e = 1}`. -/
noncomputable def activatedEdges [Fintype V] (y : Sym2 V → ℝ) : Finset (Sym2 V) :=
  have : DecidableEq V := Classical.decEq V
  @Finset.filter (Sym2 V) (fun e ↦ y e = 1) (Classical.decPred _) Finset.univ

lemma activatedEdges_def [Fintype V] (y : Sym2 V → ℝ) :
    activatedEdges y =
      have : DecidableEq V := Classical.decEq V
      @Finset.filter (Sym2 V) (fun e ↦ y e = 1) (Classical.decPred _) Finset.univ := by
  rw [activatedEdges]

@[simp, grind =]
lemma mem_activatedEdges [Fintype V] {y : Sym2 V → ℝ} {e : Sym2 V} :
    e ∈ activatedEdges y ↔ y e = 1 := by
  classical
  rw [activatedEdges_def, @Finset.mem_filter]
  simp

/-- Simple graph induced by activated non-loop edges on `{v : V // z v = 1}`. -/
def backboneSimpleGraph (y : Sym2 V → ℝ) (z : V → ℝ) : SimpleGraph {v : V // z v = 1} where
  Adj u v := u ≠ v ∧ y s(u.1, v.1) = 1
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by simpa [Sym2.eq_swap] using h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp, grind =]
lemma backboneSimpleGraph_adj (y : Sym2 V → ℝ) (z : V → ℝ) (u v : {v : V // z v = 1}) :
    (backboneSimpleGraph y z).Adj u v ↔ u ≠ v ∧ y s(u.1, v.1) = 1 := Iff.rfl

variable [Fintype V]

/-- The open hubs and activated edges of any `(HLPLF-λ)`-feasible tuple form a valid backbone. -/
theorem IsHlplfLambdaFeasible.isBackbone {lam : ℕ} {x : R → V → V → ℝ} {y : Sym2 V → ℝ}
    {z : V → ℝ} (h : IsHlplfLambdaFeasible lam x y z) :
    IsBackbone (openHubs z) (activatedEdges y) := by
  rw [isBackbone_iff]
  intro e he k hk
  rw [mem_activatedEdges] at he
  rw [mem_openHubs]
  exact le_antisymm (h.z_isBinary k).le_one (he ▸ h.y_le_z hk)

/-- If `R` is nonempty, every feasible solution opens at least one hub node. -/
theorem IsHlplfLambdaFeasible.openHubs_nonempty_of_nonempty [Nonempty R]
    {lam : ℕ} {x : R → V → V → ℝ} {y : Sym2 V → ℝ} {z : V → ℝ}
    (h : IsHlplfLambdaFeasible lam x y z) : (openHubs z).Nonempty := by
  obtain ⟨r⟩ := ‹Nonempty R›
  have hsum : ∑ k : V, ∑ l : V, x r k l = 1 := h.sum_x_eq_one r
  have hex : ∃ k l : V, x r k l ≠ 0 := by by_contra! hzero; simp [hzero] at hsum
  obtain ⟨k, l, hkl⟩ := hex
  have hx1 : x r k l = 1 := (h.x_isBinary r k l).eq_one_of_ne_zero hkl
  have hy1 : y s(k, l) = 1 := by
    apply le_antisymm (h.y_isBinary s(k, l)).le_one
    by_cases heq : k = l
    · subst heq; exact hx1 ▸ h.x_diag_le_y r k
    · linarith [(h.x_isBinary r l k).nonneg, h.x_add_x_le_y r heq]
  exact ⟨k, mem_openHubs.mpr (le_antisymm (h.z_isBinary k).le_one (hy1 ▸ h.y_le_z_left k l))⟩

/-- Every feasible solution with at least one open hub opens at least `λ` hubs (`λ ≤ |H|`). -/
theorem IsHlplfLambdaFeasible.card_openHubs_ge {lam : ℕ} {x : R → V → V → ℝ}
    {y : Sym2 V → ℝ} {z : V → ℝ} (h : IsHlplfLambdaFeasible lam x y z)
    (hk₀ : ∃ k₀, z k₀ = 1) : lam ≤ (openHubs z).card := by
  classical
  obtain ⟨k₀, hk₀⟩ := hk₀
  have hcut : (lam : ℝ) ≤ TauCeti.pairCutCapacity y {k₀} + y s(k₀, k₀) := by
    simpa [hk₀] using h.cutset2 k₀
  rw [pairCutCapacity_singleton_eq_sum] at hcut
  have hsub :
      ∑ l ∈ Finset.univ.erase k₀, y s(k₀, l) = ∑ l ∈ (openHubs z).erase k₀, y s(k₀, l) := by
    symm
    refine Finset.sum_subset (Finset.erase_subset_erase k₀ (Finset.subset_univ _))
      fun l hl hnl ↦ ?_
    have hz0 : z l = 0 := (h.z_isBinary l).eq_zero_of_ne_one fun hzl ↦
      hnl (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hl).1, mem_openHubs.mpr hzl⟩)
    exact le_antisymm ((h.y_le_z_right k₀ l).trans_eq hz0) (h.y_isBinary s(k₀, l)).nonneg
  rw [hsub] at hcut
  have hsum_le :
      ∑ l ∈ (openHubs z).erase k₀, y s(k₀, l) ≤ (((openHubs z).erase k₀).card : ℝ) := by
    simpa using Finset.sum_le_sum fun l _ ↦ (h.y_isBinary s(k₀, l)).le_one
  have hy_diag : y s(k₀, k₀) ≤ 1 := (h.y_isBinary s(k₀, k₀)).le_one
  have hcard : (((openHubs z).erase k₀).card : ℝ) + 1 = ((openHubs z).card : ℝ) := by
    exact_mod_cast Finset.card_erase_add_one (mem_openHubs.mpr hk₀)
  exact Nat.cast_le (α := ℝ).mp (by linarith)

/-- When `R` is nonempty, every `(HLPLF-λ)`-feasible solution opens at least `λ` hubs. -/
theorem IsHlplfLambdaFeasible.card_openHubs_ge_of_nonempty [Nonempty R]
    {lam : ℕ} {x : R → V → V → ℝ} {y : Sym2 V → ℝ} {z : V → ℝ}
    (h : IsHlplfLambdaFeasible lam x y z) : lam ≤ (openHubs z).card :=
  let ⟨k₀, hk₀⟩ := h.openHubs_nonempty_of_nonempty
  h.card_openHubs_ge ⟨k₀, mem_openHubs.mp hk₀⟩

/-- For `λ ≥ 2`, if commodity `r` uses inter-hub arc `(k_r, l_r)` in its original path, there
exists a feasible hub path of length at least `2` in `(openHubs z, (activatedEdges y).erase
s(k_r, l_r))`. -/
theorem IsHlplfLambdaFeasible.exists_backup_path_after_failure [DecidableEq V]
    {lam : ℕ} {x : R → V → V → ℝ} {y : Sym2 V → ℝ} {z : V → ℝ}
    (h : IsHlplfLambdaFeasible lam x y z) (hlam : 2 ≤ lam)
    {r : R} {k_r l_r : V} (hx : x r k_r l_r = 1) :
    ∃ hubs : List V, 2 ≤ hubs.length ∧ ∃ (k₁ : V) (ks : List V), hubs = k₁ :: ks ∧
      IsFeasibleHubPath (openHubs z) ((activatedEdges y).erase s(k_r, l_r)) k₁ ks := by
  have hy_orig : y s(k_r, l_r) = 1 := by
    apply le_antisymm (h.y_isBinary s(k_r, l_r)).le_one
    by_cases heq : k_r = l_r
    · subst heq; exact hx ▸ h.x_diag_le_y r k_r
    · linarith [(h.x_isBinary r l_r k_r).nonneg, h.x_add_x_le_y r heq]
  have hzk : z k_r = 1 :=
    le_antisymm (h.z_isBinary k_r).le_one (hy_orig ▸ h.y_le_z_left k_r l_r)
  have hcut := h.cutset2 k_r
  rw [hzk, mul_one, pairCutCapacity_singleton_eq_sum] at hcut
  have h2 : (2 : ℝ) ≤ (lam : ℝ) := by exact_mod_cast hlam
  let nbrs : Finset V := Finset.univ.filter fun l ↦ y s(k_r, l) = 1
  have hsum_nbrs :
      (∑ l ∈ Finset.univ.erase k_r, y s(k_r, l)) + y s(k_r, k_r) = (nbrs.card : ℝ) := by
    rw [add_comm, Finset.add_sum_erase Finset.univ (fun l ↦ y s(k_r, l)) (Finset.mem_univ k_r)]
    have hbin : ∀ l : V, y s(k_r, l) = if l ∈ nbrs then 1 else 0 := fun l ↦ by
      split_ifs with hl
      · exact (Finset.mem_filter.mp hl).2
      · exact (h.y_isBinary s(k_r, l)).eq_zero_of_ne_one fun h1 ↦
          hl (Finset.mem_filter.mpr ⟨Finset.mem_univ l, h1⟩)
    simp_rw [hbin, Finset.sum_ite_mem, Finset.univ_inter]; simp
  rw [hsum_nbrs] at hcut
  have hcard2 : 2 ≤ nbrs.card := Nat.cast_le (α := ℝ).mp (h2.trans hcut)
  have hex : ∃ l' ∈ nbrs, l' ≠ l_r := by
    by_contra! hsub
    have hle : nbrs.card ≤ ({l_r} : Finset V).card :=
      Finset.card_le_card fun a ha ↦ Finset.mem_singleton.mpr (hsub a ha)
    simp only [Finset.card_singleton] at hle; omega
  obtain ⟨l', hl', hne⟩ := hex
  have hyl' : y s(k_r, l') = 1 := (Finset.mem_filter.mp hl').2
  have hzl' : z l' = 1 := le_antisymm (h.z_isBinary l').le_one (hyl' ▸ h.y_le_z_right k_r l')
  have hsne : s(k_r, l') ≠ s(k_r, l_r) := fun hEq ↦ by
    rcases Sym2.eq_iff.mp hEq with ⟨_, h1⟩ | ⟨rfl, rfl⟩ <;> exact hne (by first | exact h1 | rfl)
  refine ⟨[k_r, l'], by simp, k_r, [l'], rfl, ?_⟩
  rw [isFeasibleHubPath_iff]
  refine ⟨mem_openHubs.mpr hzk, fun a ha ↦ ?_, ?_⟩
  · simp only [List.mem_singleton] at ha; subst ha; exact mem_openHubs.mpr hzl'
  · rw [List.isChain_cons_cons]
    exact ⟨Finset.mem_erase.mpr ⟨hsne, mem_activatedEdges.mpr hyl'⟩, List.isChain_singleton _⟩

private lemma isEdgeConnected_of_cutLowerBound
    {lam : ℕ} {x : R → V → V → ℝ} {y : Sym2 V → ℝ} {z : V → ℝ}
    (h : IsHlplfLambdaFeasible lam x y z) (b : ℕ)
    (hb : ∀ S : Finset V, S.Nonempty → (∃ l, l ∉ S ∧ z l = 1) →
      ∀ k ∈ S, z k = 1 → (b : ℝ) ≤ TauCeti.pairCutCapacity y S) :
    (backboneSimpleGraph y z).IsEdgeConnected b := by
  classical
  let G := backboneSimpleGraph y z
  let H := {v : V // z v = 1}
  have : Finite H := Subtype.finite
  have : Fintype H := Fintype.ofFinite H
  let MG := Graph.ofSimpleGraph G
  intro u v
  by_cases huv : u = v
  · subst huv; exact SimpleGraph.IsEdgeReachable.rfl
  · have hne : G.toOfSimpleGraphVertex u ≠ G.toOfSimpleGraphVertex v := fun hEq ↦
      huv (by simpa [SimpleGraph.toOfSimpleGraphVertex_val] using congrArg Subtype.val hEq)
    obtain ⟨T, hT⟩ := TauCeti.TerminalCut.exists_minimum
      (MG.edgeCutCapacity fun _ ↦ (1 : ℕ)) (Finset.disjoint_singleton.mpr hne)
    obtain ⟨huT, hvT⟩ := TauCeti.TerminalCut.isAdmissible_singleton.mp hT.admissible
    let T_H : Finset H := T.map ⟨Subtype.val, Subtype.val_injective⟩
    have hT_eq : G.toOfSimpleGraphFinset T_H = T := G.toOfSimpleGraphFinset_map_val T
    have huH : u ∈ T_H := G.toOfSimpleGraphVertex_val u ▸ Finset.mem_map.mpr ⟨_, huT, rfl⟩
    have hvH : v ∉ T_H := fun hv ↦ let ⟨w, hw, hwv⟩ := Finset.mem_map.mp hv
      hvT (Subtype.ext (hwv.trans (G.toOfSimpleGraphVertex_val v).symm) ▸ hw)
    let S : Finset V := T_H.map ⟨Subtype.val, Subtype.val_injective⟩
    have huS : u.1 ∈ S := Finset.mem_map.mpr ⟨u, huH, rfl⟩
    have hvS : v.1 ∉ S := fun hmem ↦
      let ⟨w, hw, hwv⟩ := Finset.mem_map.mp hmem; hvH (Subtype.ext hwv ▸ hw)
    let cH : Sym2 H → ℕ := fun p ↦ if p ∈ G.edgeSet then 1 else 0
    have hcH_cap : G.ofSimpleGraphCapacity cH = fun _ ↦ (1 : ℕ) := by
      funext e; have he : e.1 ∈ G.edgeSet := by simpa [MG] using e.2
      rw [SimpleGraph.ofSimpleGraphCapacity_apply]; simp [cH, he]
    have hcap_eq : MG.edgeCutCapacity (K := ℕ) (fun _ ↦ 1) T =
        TauCeti.pairCutCapacity (K := ℕ) cH T_H := by
      rw [← hcH_cap, ← hT_eq]
      exact G.edgeCutCapacity_eq_pairCutCapacity cH (fun p _ hp ↦ by simp [cH, hp]) T_H
    have himg_eq :
        (TauCeti.pairCutCapacity (K := ℕ) cH T_H : ℝ) = TauCeti.pairCutCapacity y S := by
      rw [TauCeti.pairCutCapacity_def, TauCeti.pairCutCapacity_def, Nat.cast_sum]
      let ι : Sym2 H ↪ Sym2 V := ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
      have hι_cross (p : Sym2 H) : (ι p).Crosses (S : Set V) ↔ p.Crosses (T_H : Set H) := by
        induction p using Sym2.inductionOn with
        | _ a b =>
          simp only [ι, Function.Embedding.coeFn_mk, Sym2.map_mk, Sym2.crosses_mk_iff,
            Finset.mem_coe, S, Finset.mem_map]
          constructor
          · rintro (⟨⟨x, hx, hxa⟩, hnb⟩ | ⟨⟨x, hx, hxb⟩, hna⟩)
            · exact Or.inl ⟨Subtype.ext hxa ▸ hx, fun hb' ↦ hnb ⟨b, hb', rfl⟩⟩
            · exact Or.inr ⟨Subtype.ext hxb ▸ hx, fun ha' ↦ hna ⟨a, ha', rfl⟩⟩
          · rintro (⟨ha, hnb⟩ | ⟨hb, hna⟩)
            · exact Or.inl ⟨⟨a, ha, rfl⟩, fun ⟨x, hx, hxb⟩ ↦ hnb (Subtype.ext hxb ▸ hx)⟩
            · exact Or.inr ⟨⟨b, hb, rfl⟩, fun ⟨x, hx, hxa⟩ ↦ hna (Subtype.ext hxa ▸ hx)⟩
      have hsum_img : ∑ q ∈ (Finset.univ : Finset (Sym2 H)).image ι,
            (if q.Crosses (S : Set V) then y q else 0) =
          ∑ p : Sym2 H, ((if p.Crosses (T_H : Set H) then cH p else 0 : ℕ) : ℝ) := by
        rw [Finset.sum_image (fun p₁ _ p₂ _ hEq ↦ ι.injective hEq)]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [hι_cross p]
        by_cases hp : p.Crosses (T_H : Set H)
        · simp only [hp, ↓reduceIte]
          induction p using Sym2.inductionOn with
          | _ a b =>
            have hab : a ≠ b := fun hEq ↦ by subst hEq; simp at hp
            simp only [cH, ι, Function.Embedding.coeFn_mk, Sym2.map_mk, SimpleGraph.mem_edgeSet,
              G, backboneSimpleGraph_adj, hab, ne_eq, not_false_eq_true, true_and]
            by_cases hy : y s(a.1, b.1) = 1
            · simp [hy]
            · simp [(h.y_isBinary s(a.1, b.1)).eq_zero_of_ne_one hy]
        · simp [hp]
      rw [← hsum_img]
      refine Finset.sum_subset (Finset.subset_univ _) fun q _ hq_not_img ↦ ?_
      split_ifs with hcross
      · induction q using Sym2.inductionOn with
        | _ x₁ x₂ =>
          have hzero_of {a b : V} (ha : a ∈ S) (hb : b ∉ S) (hq : s(a, b) = s(x₁, x₂)) :
              y s(x₁, x₂) = 0 := by
            rw [← hq]
            by_cases hzb : z b = 1
            · obtain ⟨a', ha', ha'eq⟩ := Finset.mem_map.mp ha
              have ha'v : a'.1 = a := ha'eq
              exact False.elim (hq_not_img (Finset.mem_image.mpr
                ⟨s(a', ⟨b, hzb⟩), Finset.mem_univ _,
                  by change Sym2.map Subtype.val s(a', ⟨b, hzb⟩) = s(x₁, x₂)
                     rw [Sym2.map_mk, ha'v, hq]⟩))
            · exact le_antisymm ((h.y_le_z_right a b).trans_eq
                ((h.z_isBinary b).eq_zero_of_ne_one hzb)) (h.y_isBinary s(a, b)).nonneg
          rcases Sym2.crosses_mk_iff.mp hcross with ⟨hx₁, hx₂⟩ | ⟨hx₂, hx₁⟩
          · exact hzero_of hx₁ hx₂ rfl
          · exact hzero_of hx₂ hx₁ Sym2.eq_swap
      · rfl
    have hreal : (b : ℝ) ≤ (MG.edgeCutCapacity (K := ℕ) (fun _ ↦ 1) T : ℝ) := by
      rw [hcap_eq, himg_eq]; exact hb S ⟨u.1, huS⟩ ⟨v.1, hvS, v.2⟩ u.1 huS u.2
    have hmin : b ≤ TauCeti.TerminalCut.pairMinimumValue (MG.edgeCutCapacity fun _ ↦ (1 : ℕ))
        (G.toOfSimpleGraphVertex u) (G.toOfSimpleGraphVertex v) := by
      rw [hT.pairMinimumValue_eq]; exact Nat.cast_le.mp hreal
    have hreach := (Graph.isEdgeReachable_iff_le_pairMinimumValue hne b).mpr hmin
    rw [G.toOfSimpleGraphVertex_val, G.toOfSimpleGraphVertex_val] at hreach
    exact (Graph.isEdgeReachable_ofSimpleGraph_iff G b u v).mp hreach

/-- For `1 ≤ λ`, the simple backbone graph on open hubs is `(λ - 1)`-edge-connected. -/
theorem IsHlplfLambdaFeasible.isEdgeConnected_sub_one
    {lam : ℕ} {x : R → V → V → ℝ} {y : Sym2 V → ℝ} {z : V → ℝ}
    (h : IsHlplfLambdaFeasible lam x y z) (hlam : 1 ≤ lam) :
    (backboneSimpleGraph y z).IsEdgeConnected (lam - 1) := by
  refine isEdgeConnected_of_cutLowerBound h (lam - 1) fun S _ ⟨l, hlS, hzl⟩ k hkS hzk ↦ ?_
  rw [Nat.cast_sub hlam, Nat.cast_one]
  have hy_diag : y s(k, k) ≤ 1 := (h.y_isBinary s(k, k)).le_one
  by_cases hcard : S.card = 1
  · obtain ⟨k₀, rfl⟩ := Finset.card_eq_one.mp hcard; obtain rfl := Finset.mem_singleton.mp hkS
    have hcut2 := h.cutset2 k; rw [hzk, mul_one] at hcut2; linarith
  · have hcard2 : 2 ≤ S.card := by have hpos : 0 < S.card := Finset.card_pos.mpr ⟨k, hkS⟩; omega
    have hcut := h.cutset hcard2 hkS hlS; rw [hzk, hzl] at hcut; linarith

/-- When no loop edges are activated (`∀ k, y s(k, k) = 0`), the simple backbone graph on open
hubs is `λ`-edge-connected. -/
theorem IsHlplfLambdaFeasible.isEdgeConnected_of_no_loops
    {lam : ℕ} {x : R → V → V → ℝ} {y : Sym2 V → ℝ} {z : V → ℝ}
    (h : IsHlplfLambdaFeasible lam x y z) (hno : ∀ k, y s(k, k) = 0) :
    (backboneSimpleGraph y z).IsEdgeConnected lam := by
  refine isEdgeConnected_of_cutLowerBound h lam fun S _ ⟨l, hlS, hzl⟩ k hkS hzk ↦ ?_
  by_cases hcard : S.card = 1
  · obtain ⟨k₀, rfl⟩ := Finset.card_eq_one.mp hcard; obtain rfl := Finset.mem_singleton.mp hkS
    have hcut2 := h.cutset2 k; rw [hzk, hno k, mul_one, add_zero] at hcut2; exact hcut2
  · have hcard2 : 2 ≤ S.card := by have hpos : 0 < S.card := Finset.card_pos.mpr ⟨k, hkS⟩; omega
    have hcut := h.cutset hcard2 hkS hlS; rw [hzk, hzl, hno k] at hcut; linarith

/-- Menger edge-disjoint path guarantee for `(HLPLF-λ)`: any two open hubs are joined by `λ - 1`
edge-disjoint paths in `backboneSimpleGraph y z`. -/
theorem IsHlplfLambdaFeasible.exists_edgeDisjoint_paths_sub_one
    {lam : ℕ} {x : R → V → V → ℝ} {y : Sym2 V → ℝ} {z : V → ℝ}
    (h : IsHlplfLambdaFeasible lam x y z) (hlam : 1 ≤ lam) (u v : {v : V // z v = 1}) :
    ∃ P : Fin (lam - 1) → (backboneSimpleGraph y z).Walk u v,
      (∀ i, (P i).IsPath) ∧ Pairwise fun i j ↦ (P i).edges.Disjoint (P j).edges := by
  have : Finite {v : V // z v = 1} := Subtype.finite
  exact (SimpleGraph.isEdgeReachable_iff_exists_paths (lam - 1)).mp
    ((h.isEdgeConnected_sub_one hlam) u v)

/-- Menger edge-disjoint path guarantee without loops: any two open hubs are joined by `λ`
edge-disjoint paths in `backboneSimpleGraph y z`. -/
theorem IsHlplfLambdaFeasible.exists_edgeDisjoint_paths_of_no_loops
    {lam : ℕ} {x : R → V → V → ℝ} {y : Sym2 V → ℝ} {z : V → ℝ}
    (h : IsHlplfLambdaFeasible lam x y z) (hno : ∀ k, y s(k, k) = 0) (u v : {v : V // z v = 1}) :
    ∃ P : Fin lam → (backboneSimpleGraph y z).Walk u v,
      (∀ i, (P i).IsPath) ∧ Pairwise fun i j ↦ (P i).edges.Disjoint (P j).edges := by
  have : Finite {v : V // z v = 1} := Subtype.finite
  exact (SimpleGraph.isEdgeReachable_iff_exists_paths lam).mp
    ((h.isEdgeConnected_of_no_loops hno) u v)

end BackboneAndConnectivity

/-! ### Single-hub cutset constraints, reduced formulation, and sharpness witnesses -/

section SingleHubCutset

variable {V : Type u} {R : Type v} [Fintype V]

/-- Strengthened cutset constraint `y(δ(S)) + y_{kk} ≥ λ z_k` for every `k ∈ S`. -/
def IsSingleLambdaCut (lam : ℕ) (y : Sym2 V → ℝ) (z : V → ℝ) (S : Finset V) : Prop :=
  ∀ k ∈ S, (lam : ℝ) * z k ≤ TauCeti.pairCutCapacity y S + y s(k, k)

lemma isSingleLambdaCut_def (lam : ℕ) (y : Sym2 V → ℝ) (z : V → ℝ) (S : Finset V) :
    IsSingleLambdaCut lam y z S =
      (∀ k ∈ S, (lam : ℝ) * z k ≤ TauCeti.pairCutCapacity y S + y s(k, k)) := by
  rw [IsSingleLambdaCut]

@[simp, grind =]
lemma isSingleLambdaCut_iff (lam : ℕ) (y : Sym2 V → ℝ) (z : V → ℝ) (S : Finset V) :
    IsSingleLambdaCut lam y z S ↔
      ∀ k ∈ S, (lam : ℝ) * z k ≤ TauCeti.pairCutCapacity y S + y s(k, k) := by
  rw [isSingleLambdaCut_def]

lemma IsSingleLambdaCut.apply {lam : ℕ} {y : Sym2 V → ℝ} {z : V → ℝ} {S : Finset V}
    (h : IsSingleLambdaCut lam y z S) {k : V} (hk : k ∈ S) :
    (lam : ℝ) * z k ≤ TauCeti.pairCutCapacity y S + y s(k, k) :=
  (isSingleLambdaCut_iff lam y z S).mp h k hk

/-- When `z_l ≤ 1` for all `l ∉ S`, `IsSingleLambdaCut` dominates the pairwise cutset inequality
for all `k ∈ S` and `l ∉ S`. -/
theorem IsSingleLambdaCut.dominates_cutset {lam : ℕ} {y : Sym2 V → ℝ} {z : V → ℝ}
    {S : Finset V} (h : IsSingleLambdaCut lam y z S) (hz : ∀ l ∉ S, z l ≤ 1)
    {k l : V} (hk : k ∈ S) (hl : l ∉ S) :
    (lam : ℝ) * (z k + z l - 1) ≤ TauCeti.pairCutCapacity y S + y s(k, k) :=
  (mul_le_mul_of_nonneg_left (by linarith [hz l hl]) (Nat.cast_nonneg lam)).trans (h.apply hk)

/-- On a singleton `S = {k}`, `IsSingleLambdaCut` reduces to `(cutset2)`. -/
theorem isSingleLambdaCut_singleton_iff (lam : ℕ) (y : Sym2 V → ℝ) (z : V → ℝ) (k : V) :
    IsSingleLambdaCut lam y z {k} ↔
      (lam : ℝ) * z k ≤ TauCeti.pairCutCapacity y {k} + y s(k, k) := by simp

/-- Validity of `IsSingleLambdaCut` for every nonempty subset `S` with `|S| ≤ λ - 1`. -/
theorem IsHlplfLambdaFeasible.isSingleLambdaCut
    {lam : ℕ} {x : R → V → V → ℝ} {y : Sym2 V → ℝ} {z : V → ℝ}
    (h : IsHlplfLambdaFeasible lam x y z)
    {S : Finset V} (hSne : S.Nonempty) (hScard : S.card ≤ lam - 1) :
    IsSingleLambdaCut lam y z S := by
  classical
  have hpos : 0 < S.card := Finset.card_pos.mpr hSne
  rw [isSingleLambdaCut_iff]
  intro k hkS
  rcases h.z_isBinary k with hzk0 | hzk1
  · rw [hzk0, mul_zero]
    have hcap : 0 ≤ TauCeti.pairCutCapacity y S := by
      rw [TauCeti.pairCutCapacity_def]
      exact Finset.sum_nonneg fun e _ ↦ by
        split_ifs <;> [exact (h.y_isBinary e).nonneg; exact le_rfl]
    exact add_nonneg hcap (h.y_isBinary s(k, k)).nonneg
  · have hopen : lam ≤ (openHubs z).card := h.card_openHubs_ge ⟨k, hzk1⟩
    have hlt : S.card < (openHubs z).card := by omega
    have hnotSub : ¬ (openHubs z ⊆ S) := fun hsub ↦
      (Nat.not_lt_of_ge (Finset.card_le_card hsub)) hlt
    rw [Finset.not_subset] at hnotSub
    obtain ⟨lBar, hlBarOpen, hlBarS⟩ := hnotSub
    have hzlBar : z lBar = 1 := mem_openHubs.mp hlBarOpen
    by_cases hcard1 : S.card = 1
    · obtain ⟨k₀, rfl⟩ := Finset.card_eq_one.mp hcard1
      rw [Finset.mem_singleton.mp hkS]; exact h.cutset2 k₀
    · have hcard2 : 2 ≤ S.card := by omega
      simpa [hzlBar] using h.cutset hcard2 hkS hlBarS

/-- Equivalent reduced formulation of `(HLPLF-λ)` for `λ ≥ 2`, replacing `(cutset2)` and
`(cutset)` on `2 ≤ |S| ≤ λ - 1` by `IsSingleLambdaCut` on `1 ≤ |S| ≤ λ - 1` while retaining
`(cutset)` for `|S| ≥ λ`. -/
theorem isHlplfLambdaFeasible_iff_reduced {lam : ℕ} (hlam : 2 ≤ lam)
    (x : R → V → V → ℝ) (y : Sym2 V → ℝ) (z : V → ℝ) :
    IsHlplfLambdaFeasible lam x y z ↔
      (∀ r : R, ∑ k : V, ∑ l : V, x r k l = 1) ∧
      (∀ (r : R) (k l : V), k ≠ l → x r k l + x r l k ≤ y s(k, l)) ∧
      (∀ (r : R) (k : V), x r k k ≤ y s(k, k)) ∧
      (∀ e : Sym2 V, ∀ k ∈ e, y e ≤ z k) ∧
      (∀ S : Finset V, S.Nonempty → S.card ≤ lam - 1 → IsSingleLambdaCut lam y z S) ∧
      (∀ S : Finset V, lam ≤ S.card → ∀ k ∈ S, ∀ l ∉ S,
        (lam : ℝ) * (z k + z l - 1) ≤ TauCeti.pairCutCapacity y S + y s(k, k)) ∧
      (∀ (r : R) (k l : V), Optimization.IsBinary (x r k l)) ∧
      (∀ k : V, Optimization.IsBinary (z k)) ∧
      (∀ e : Sym2 V, Optimization.IsBinary (y e)) := by
  rw [isHlplfLambdaFeasible_iff]
  constructor
  · rintro h
    have hf : IsHlplfLambdaFeasible lam x y z := (isHlplfLambdaFeasible_iff lam x y z).mpr h
    refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
      fun S hSne hScard ↦ hf.isSingleLambdaCut hSne hScard,
      fun S hS k hk l hl ↦ h.2.2.2.2.1 S (hlam.trans hS) k hk l hl,
      h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩
  · rintro ⟨h1, h2, h3, h4, hsmall, hbig, hbx, hbz, hby⟩
    refine ⟨h1, h2, h3, h4, ?_, ?_, hbx, hbz, hby⟩
    · intro S hS k hk l hl
      by_cases hle : S.card ≤ lam - 1
      · exact (hsmall S (Finset.card_pos.mp (by omega)) hle).dominates_cutset
          (fun v _ ↦ (hbz v).le_one) hk hl
      · exact hbig S (by omega) k hk l hl
    · intro k
      exact (isSingleLambdaCut_singleton_iff lam y z k).mp
        (hsmall {k} (Finset.singleton_nonempty k) (by simp; omega))

end SingleHubCutset

/-! ### Sharpness witnesses -/

section SharpnessWitnesses

private lemma pairCutCapacity_natCast {V : Type u} [Fintype V]
    (yNat : Sym2 V → ℕ) (S : Finset V) :
    TauCeti.pairCutCapacity (fun e ↦ (yNat e : ℝ)) S =
      (TauCeti.pairCutCapacity (K := ℕ) yNat S : ℝ) := by
  classical
  rw [pairCutCapacity_eq_sum_cutEdgeFinset (fun e ↦ (yNat e : ℝ)),
    pairCutCapacity_eq_sum_cutEdgeFinset yNat, Nat.cast_sum]

private def k4zNat (k : Fin 5) : ℕ := if k = 4 then 0 else 1

private def k4yNat : Sym2 (Fin 5) → ℕ :=
  Sym2.lift ⟨fun a b ↦ if a ≠ b ∧ a ≠ 4 ∧ b ≠ 4 then 1 else 0,
    fun _ _ ↦ by simp only [ne_comm, and_comm]⟩

/-- `K_4 ⊂ Fin 5` hub indicator (`z_4 = 0`, `z_k = 1` for `k < 4`). -/
def k4z (k : Fin 5) : ℝ := (k4zNat k : ℝ)
lemma k4z_def (k : Fin 5) : k4z k = (if k = 4 then 0 else 1 : ℝ) := by
  fin_cases k <;> simp [k4z, k4zNat]

/-- `K_4 ⊂ Fin 5` edge indicator (complete graph on `{0, 1, 2, 3}`, no loops). -/
def k4y (e : Sym2 (Fin 5)) : ℝ := (k4yNat e : ℝ)
lemma k4y_def :
    k4y = Sym2.lift ⟨fun a b ↦ if a ≠ b ∧ a ≠ 4 ∧ b ≠ 4 then 1 else 0,
      fun _ _ ↦ by simp only [ne_comm, and_comm]⟩ := by
  funext e; induction e using Sym2.inductionOn with
  | _ a b => fin_cases a <;> fin_cases b <;> simp [k4y, k4yNat]

/-- `K_4 ⊂ Fin 5` routing variable sending the single commodity over `(0, 1)`. -/
def k4x (_ : Unit) (k l : Fin 5) : ℝ := if k = 0 ∧ l = 1 then 1 else 0
lemma k4x_def (r : Unit) (k l : Fin 5) : k4x r k l = if k = 0 ∧ l = 1 then 1 else 0 := by rw [k4x]

private lemma k4z_eq_natCast (k : Fin 5) : k4z k = (k4zNat k : ℝ) := rfl
private lemma k4y_eq_natCast : k4y = fun e ↦ (k4yNat e : ℝ) := rfl

/-- The `K_4 ⊂ Fin 5` configuration is feasible for `(HLPLF-3)`. -/
theorem k4InFin5_feasible : IsHlplfLambdaFeasible 3 k4x k4y k4z := by
  rw [isHlplfLambdaFeasible_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _; simp only [k4x_def, Fin.sum_univ_five]; norm_num
  · intro _ k l hkl
    fin_cases k <;> fin_cases l <;> first | exact absurd rfl hkl | simp [k4x_def, k4y_def]
  · intro _ k; fin_cases k <;> simp [k4x_def, k4y_def]
  · intro e k hk
    induction e using Sym2.inductionOn with
    | _ a b => fin_cases a <;> fin_cases b <;>
        (rcases Sym2.mem_iff.mp hk with rfl | rfl <;> simp [k4y_def, k4z_def])
  · intro S hS k hk l hl
    rw [k4y_eq_natCast, pairCutCapacity_natCast, k4z_eq_natCast, k4z_eq_natCast]; dsimp only
    by_cases hzero : k4zNat k + k4zNat l ≤ 1
    · have hnonneg : (0 : ℝ) ≤ (TauCeti.pairCutCapacity (K := ℕ) k4yNat S : ℝ) +
          (k4yNat s(k, k) : ℝ) := by positivity
      have hcast : ((k4zNat k : ℝ) + (k4zNat l : ℝ)) ≤ 1 := by exact_mod_cast hzero
      norm_num at *
      linarith
    · have hNat : ∀ (S : Finset (Fin 5)) (k l : Fin 5),
          2 ≤ S.card → k ∈ S → l ∉ S → 2 ≤ k4zNat k + k4zNat l →
          3 * (k4zNat k + k4zNat l - 1) ≤
            ∑ e ∈ cutEdgeFinset S, k4yNat e + k4yNat s(k, k) := by decide
      have hle := hNat S k l hS hk hl (by omega)
      rw [← pairCutCapacity_eq_sum_cutEdgeFinset] at hle
      have hleR : ((3 * (k4zNat k + k4zNat l - 1) : ℕ) : ℝ) ≤
          ((TauCeti.pairCutCapacity (K := ℕ) k4yNat S + k4yNat s(k, k) : ℕ) : ℝ) := by
        exact_mod_cast hle
      have hge1 : 1 ≤ k4zNat k + k4zNat l := by omega
      push_cast [hge1] at hleR; exact hleR
  · intro k
    rw [k4y_eq_natCast, pairCutCapacity_natCast, k4z_eq_natCast]; dsimp only
    have hNat : ∀ k : Fin 5,
        3 * k4zNat k ≤ ∑ e ∈ cutEdgeFinset ({k} : Finset (Fin 5)), k4yNat e + k4yNat s(k, k) := by
      decide
    have hle := hNat k
    rw [← pairCutCapacity_eq_sum_cutEdgeFinset] at hle
    exact_mod_cast hle
  · intro _ k l; fin_cases k <;> fin_cases l <;> simp [k4x_def, Optimization.isBinary_iff]
  · intro k; fin_cases k <;> simp [k4z_def, Optimization.isBinary_iff]
  · intro e
    induction e using Sym2.inductionOn with
    | _ a b => fin_cases a <;> fin_cases b <;> simp [k4y_def, Optimization.isBinary_iff]

/-- The `K_4 ⊂ Fin 5` solution violates `IsSingleLambdaCut` on `S = {0, 1, 2, 3}` (`|S| = 4`). -/
theorem k4InFin5_not_isSingleLambdaCut :
    ¬ IsSingleLambdaCut 3 k4y k4z ({0, 1, 2, 3} : Finset (Fin 5)) := by
  intro h
  have hk := h.apply (k := (0 : Fin 5)) (by decide)
  rw [k4y_eq_natCast, pairCutCapacity_natCast, pairCutCapacity_eq_sum_cutEdgeFinset] at hk
  dsimp only at hk
  have h0 : ∑ e ∈ cutEdgeFinset ({0, 1, 2, 3} : Finset (Fin 5)), k4yNat e + k4yNat s(0, 0) = 0 := by
    decide
  have h0R : ((∑ e ∈ cutEdgeFinset ({0, 1, 2, 3} : Finset (Fin 5)), k4yNat e +
      k4yNat s(0, 0) : ℕ) : ℝ) = 0 := by exact_mod_cast h0
  rw [Nat.cast_add, Nat.cast_sum] at h0R
  have hz0 : k4z 0 = 1 := by simp [k4z_def]
  rw [hz0] at hk
  norm_num at hk
  linarith

private def twoK4yNat : Sym2 (Fin 8) → ℕ :=
  Sym2.lift ⟨fun a b ↦
      if a ≠ b ∧ ((a.1 < 4 ∧ b.1 < 4) ∨ (4 ≤ a.1 ∧ 4 ≤ b.1) ∨
        s(a, b) = s(0, 4) ∨ s(a, b) = s(1, 5)) then 1 else 0,
    fun a b ↦ by
      simp only [ne_comm, Sym2.eq_swap (a := a) (b := b)]
      split_ifs with h1 h2 h2 <;> first | rfl | exact False.elim (by tauto)⟩

/-- Edge indicator for two `K_4` cliques `{0, 1, 2, 3}` and `{4, 5, 6, 7}` in `Fin 8` joined by
two bridges `s(0, 4)` and `s(1, 5)`. -/
def twoK4y (e : Sym2 (Fin 8)) : ℝ := (twoK4yNat e : ℝ)

lemma twoK4y_def :
    twoK4y = Sym2.lift ⟨fun a b ↦
        if a ≠ b ∧ ((a.1 < 4 ∧ b.1 < 4) ∨ (4 ≤ a.1 ∧ 4 ≤ b.1) ∨
          s(a, b) = s(0, 4) ∨ s(a, b) = s(1, 5)) then 1 else 0,
      fun a b ↦ by
        simp only [ne_comm, Sym2.eq_swap (a := a) (b := b)]
        split_ifs with h1 h2 h2 <;> first | rfl | exact False.elim (by tauto)⟩ := by
  funext e; induction e using Sym2.inductionOn with
  | _ a b => simp only [twoK4y, twoK4yNat, Sym2.lift_mk]; split_ifs <;> norm_num

private lemma twoK4y_eq_natCast : twoK4y = fun e ↦ (twoK4yNat e : ℝ) := rfl

private def cliqueNbrs (k : Fin 8) : Finset (Fin 8) :=
  (if k.1 < 4 then ({0, 1, 2, 3} : Finset (Fin 8)) else {4, 5, 6, 7}).erase k

private lemma cliqueNbrs_spec (k : Fin 8) :
    (cliqueNbrs k).card = 3 ∧ ∀ b ∈ cliqueNbrs k, twoK4yNat s(k, b) = 1 := by
  have hall : ∀ k : Fin 8,
      (cliqueNbrs k).card = 3 ∧ ∀ b ∈ cliqueNbrs k, twoK4yNat s(k, b) = 1 := by decide
  exact hall k

private lemma twoK4_star_card {S : Finset (Fin 8)} {k : Fin 8} (T : Finset (Fin 8))
    (hT_sub : ∀ b ∈ T, b ∉ S ∧ twoK4yNat s(k, b) = 1) (hkS : k ∈ S) :
    T.card ≤ ∑ e ∈ T.image (fun b ↦ s(k, b)), twoK4yNat e ∧
      T.image (fun b ↦ s(k, b)) ⊆ cutEdgeFinset S := by
  have hinj : Function.Injective (fun b : Fin 8 ↦ s(k, b)) := fun b₁ b₂ hEq ↦ by
    rcases Sym2.eq_iff.mp hEq with ⟨_, h⟩ | ⟨rfl, rfl⟩ <;> [exact h; rfl]
  refine ⟨?_, fun e he ↦ ?_⟩
  · rw [Finset.sum_image (fun b₁ _ b₂ _ hEq ↦ hinj hEq)]
    exact (calc T.card = ∑ _ ∈ T, 1 := by simp
      _ = ∑ b ∈ T, twoK4yNat s(k, b) :=
        Finset.sum_congr rfl fun b hb ↦ (hT_sub b hb).2.symm).le
  · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp he
    exact mk_mem_cutEdgeFinset.mpr (.inl ⟨hkS, (hT_sub b hb).1⟩)

/-- The two bridged `K_4`'s satisfy `IsSingleLambdaCut` for `λ = 3` on all nonempty `S` with
`|S| ≤ 2`. -/
theorem twoK4Bridged_isSingleLambdaCut (S : Finset (Fin 8))
    (hSne : S.Nonempty) (hScard : S.card ≤ 2) :
    IsSingleLambdaCut 3 twoK4y (fun _ ↦ 1) S := by
  rw [isSingleLambdaCut_iff]
  intro k _
  have hdiag : twoK4y s(k, k) = 0 := by simp [twoK4y_def]
  rw [mul_one, hdiag, add_zero, twoK4y_eq_natCast, pairCutCapacity_natCast,
    pairCutCapacity_eq_sum_cutEdgeFinset]
  suffices hNat : 3 ≤ ∑ e ∈ cutEdgeFinset S, twoK4yNat e by exact_mod_cast hNat
  by_cases h1 : S.card = 1
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
    have hsp := cliqueNbrs_spec a
    obtain ⟨hsum, hsub⟩ := twoK4_star_card (k := a) (cliqueNbrs a) (fun b hb ↦ by
      have hne : b ≠ a := by
        intro hEq; subst hEq; simp [cliqueNbrs] at hb
      exact ⟨by simp [hne], hsp.2 b hb⟩) (Finset.mem_singleton_self a)
    exact hsp.1 ▸ hsum.trans (Finset.sum_le_sum_of_subset hsub)
  · have h2 : S.card = 2 := by have hpos := Finset.card_pos.mpr hSne; omega
    obtain ⟨a, b, hab, hSab⟩ := Finset.card_eq_two.mp h2
    rw [hSab]
    have hspa := cliqueNbrs_spec a
    have hspb := cliqueNbrs_spec b
    have hTa := twoK4_star_card (S := {a, b}) (k := a) ((cliqueNbrs a).erase b) (fun x hx ↦
      ⟨fun hxS ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxS
        rcases hxS with rfl | rfl
        · simp [cliqueNbrs] at hx
        · exact (Finset.mem_erase.mp hx).1 rfl,
      hspa.2 x (Finset.mem_erase.mp hx).2⟩) (Finset.mem_insert_self a {b})
    have hTb := twoK4_star_card (S := {a, b}) (k := b) ((cliqueNbrs b).erase a) (fun x hx ↦
      ⟨fun hxS ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxS
        rcases hxS with rfl | rfl
        · exact (Finset.mem_erase.mp hx).1 rfl
        · simp [cliqueNbrs] at hx,
      hspb.2 x (Finset.mem_erase.mp hx).2⟩)
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
    have hdisj : Disjoint (((cliqueNbrs a).erase b).image (fun x ↦ s(a, x)))
        (((cliqueNbrs b).erase a).image (fun x ↦ s(b, x))) := by
      rw [Finset.disjoint_left]
      intro e he₁ he₂
      obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp he₁
      obtain ⟨x₂, _, hEq⟩ := Finset.mem_image.mp he₂
      rcases Sym2.eq_iff.mp hEq with ⟨h12, _⟩ | ⟨hbx₁, _⟩
      · exact hab h12.symm
      · exact (Finset.mem_erase.mp hx₁).1 hbx₁.symm
    have hca : 2 ≤ ((cliqueNbrs a).erase b).card := by
      have := Finset.card_erase_le (a := b) (s := cliqueNbrs a)
      have := hspa.1
      by_cases hmem : b ∈ cliqueNbrs a
      · rw [Finset.card_erase_of_mem hmem]; omega
      · rw [Finset.erase_eq_of_notMem hmem]; omega
    have hcb : 2 ≤ ((cliqueNbrs b).erase a).card := by
      have := hspb.1
      by_cases hmem : a ∈ cliqueNbrs b
      · rw [Finset.card_erase_of_mem hmem]; omega
      · rw [Finset.erase_eq_of_notMem hmem]; omega
    calc 3 ≤ 2 + 2 := by omega
      _ ≤ ((cliqueNbrs a).erase b).card + ((cliqueNbrs b).erase a).card := Nat.add_le_add hca hcb
      _ ≤ ∑ e ∈ ((cliqueNbrs a).erase b).image (fun x ↦ s(a, x)), twoK4yNat e +
          ∑ e ∈ ((cliqueNbrs b).erase a).image (fun x ↦ s(b, x)), twoK4yNat e :=
        Nat.add_le_add hTa.1 hTb.1
      _ = ∑ e ∈ ((cliqueNbrs a).erase b).image (fun x ↦ s(a, x)) ∪
            ((cliqueNbrs b).erase a).image (fun x ↦ s(b, x)), twoK4yNat e :=
        (Finset.sum_union hdisj).symm
      _ ≤ ∑ e ∈ cutEdgeFinset {a, b}, twoK4yNat e :=
        Finset.sum_le_sum_of_subset (Finset.union_subset hTa.2 hTb.2)

/-- The two bridged `K_4`'s violate `(cutset)` on `S = {0, 1, 2, 3}` (`|S| = 4`) for `λ = 3`. -/
theorem twoK4Bridged_not_cutset :
    ¬ ((3 : ℝ) * ((1 : ℝ) + 1 - 1) ≤
      TauCeti.pairCutCapacity twoK4y ({0, 1, 2, 3} : Finset (Fin 8)) + twoK4y s(0, 0)) := by
  rw [twoK4y_eq_natCast, pairCutCapacity_natCast, pairCutCapacity_eq_sum_cutEdgeFinset]
  dsimp only
  have hval : ∑ e ∈ cutEdgeFinset ({0, 1, 2, 3} : Finset (Fin 8)), twoK4yNat e +
      twoK4yNat s(0, 0) = 2 := by decide
  have hvalR : ((∑ e ∈ cutEdgeFinset ({0, 1, 2, 3} : Finset (Fin 8)), twoK4yNat e +
      twoK4yNat s(0, 0) : ℕ) : ℝ) = 2 := by exact_mod_cast hval
  rw [Nat.cast_add] at hvalR; linarith

/-- The two bridged `K_4`'s are infeasible for `(HLPLF-3)` under any routing assignment. -/
theorem twoK4Bridged_not_feasible (x : Unit → Fin 8 → Fin 8 → ℝ) :
    ¬ IsHlplfLambdaFeasible 3 x twoK4y (fun _ ↦ 1) := fun h ↦
  twoK4Bridged_not_cutset
    (h.cutset (S := {0, 1, 2, 3}) (by decide) (k := 0) (by decide) (l := 4) (by decide))

private def fig1yNat : Sym2 (Fin 4) → ℕ :=
  Sym2.lift ⟨fun a b ↦
      if s(a, b) = s(0, 3) ∨ s(a, b) = s(0, 1) ∨ s(a, b) = s(3, 2) ∨
         s(a, b) = s(1, 1) ∨ s(a, b) = s(2, 2) then 1 else 0,
    fun _ _ ↦ by simp [Sym2.eq_swap]⟩

/-- Edge indicator for the Figure 1 4-hub network (`k=0, l=1, m=2, q=3`), with edges
`{k, q}, {k, l}, {q, m}` and loops `{l, l}, {m, m}`. -/
def fig1y (e : Sym2 (Fin 4)) : ℝ := (fig1yNat e : ℝ)

lemma fig1y_def :
    fig1y = Sym2.lift ⟨fun a b ↦
        if s(a, b) = s(0, 3) ∨ s(a, b) = s(0, 1) ∨ s(a, b) = s(3, 2) ∨
           s(a, b) = s(1, 1) ∨ s(a, b) = s(2, 2) then 1 else 0,
      fun _ _ ↦ by simp [Sym2.eq_swap]⟩ := by
  funext e; induction e using Sym2.inductionOn with
  | _ a b => fin_cases a <;> fin_cases b <;> simp [fig1y, fig1yNat]

private lemma fig1y_eq_natCast : fig1y = fun e ↦ (fig1yNat e : ℝ) := rfl

/-- The Figure 1 4-hub network satisfies all singleton `(cutset2)` constraints for `λ = 2`. -/
theorem fig1Network_cutset2 (k : Fin 4) :
    (2 : ℝ) * (1 : ℝ) ≤ TauCeti.pairCutCapacity fig1y {k} + fig1y s(k, k) := by
  rw [fig1y_eq_natCast, pairCutCapacity_natCast]; dsimp only
  have hNat : ∀ k : Fin 4,
      2 ≤ ∑ e ∈ cutEdgeFinset ({k} : Finset (Fin 4)), fig1yNat e + fig1yNat s(k, k) := by decide
  have hle := hNat k
  rw [← pairCutCapacity_eq_sum_cutEdgeFinset] at hle
  have hleR : ((2 : ℕ) : ℝ) ≤
      ((TauCeti.pairCutCapacity (K := ℕ) fig1yNat {k} + fig1yNat s(k, k) : ℕ) : ℝ) := by
    exact_mod_cast hle
  push_cast at hleR; linarith

/-- The Figure 1 4-hub network violates `(cutset)` for `λ = 2` on `S = {q, m} = {3, 2}` with
`q ∈ S` and `k = 0 ∉ S`. -/
theorem fig1Network_not_cutset :
    ¬ ((2 : ℝ) * ((1 : ℝ) + 1 - 1) ≤
      TauCeti.pairCutCapacity fig1y ({3, 2} : Finset (Fin 4)) + fig1y s(3, 3)) := by
  rw [fig1y_eq_natCast, pairCutCapacity_natCast, pairCutCapacity_eq_sum_cutEdgeFinset]
  dsimp only
  have hval : ∑ e ∈ cutEdgeFinset ({3, 2} : Finset (Fin 4)), fig1yNat e + fig1yNat s(3, 3) = 1 := by
    decide
  have hvalR : ((∑ e ∈ cutEdgeFinset ({3, 2} : Finset (Fin 4)), fig1yNat e +
      fig1yNat s(3, 3) : ℕ) : ℝ) = 1 := by exact_mod_cast hval
  rw [Nat.cast_add] at hvalR; linarith

/-- The Figure 1 4-hub network is infeasible for `(HLPLF-2)` under any routing assignment. -/
theorem fig1Network_not_feasible (x : Unit → Fin 4 → Fin 4 → ℝ) :
    ¬ IsHlplfLambdaFeasible 2 x fig1y (fun _ ↦ 1) := fun h ↦
  fig1Network_not_cutset
    (h.cutset (S := {3, 2}) (by decide) (k := 3) (by decide) (l := 0) (by decide))

end SharpnessWitnesses

/-! ### Gomory–Hu cut-tree separation theorem -/

section CutTreeSeparation

variable {V : Type u} [Fintype V]

private lemma exists_cutTree_edge_side_le (yBar : Sym2 V → ℝ) (T : SimpleGraph V) (w : Sym2 V → ℝ)
    (hT : TauCeti.TerminalCut.IsCutTree (TauCeti.pairCutCapacity yBar) T w)
    {S : Finset V} {k l : V} (hkS : k ∈ S) (hlS : l ∉ S) :
    ∃ u v : V, T.Adj u v ∧ k ∈ T.edgeSide u v ∧ l ∉ T.edgeSide u v ∧
      w s(u, v) ≤ TauCeti.pairCutCapacity yBar S := by
  classical
  have hkl : k ≠ l := fun hEq ↦ hlS (hEq ▸ hkS)
  obtain ⟨p, hp, -⟩ := hT.isTree.existsUnique_path k l
  obtain ⟨e, he, hwe⟩ := hT.exists_weight_eq hkl hp
  induction e using Sym2.ind with
  | _ u v =>
    have huv : T.Adj u v := p.adj_of_mem_edges he
    have hmin : w s(u, v) ≤ TauCeti.pairCutCapacity yBar S :=
      hwe ▸ TauCeti.TerminalCut.pairMinimumValue_le (TauCeti.pairCutCapacity yBar) hkS hlS
    rcases (hT.isTree.connected.preconnected u k).mem_edgeSide_or_mem_edgeSide (v := v) with
        hk_uv | hk_vu
    · exact ⟨u, v, huv, hk_uv,
        (hp.mem_edges_iff_notMem_edgeSide hT.isTree.isAcyclic hk_uv).mp he, hmin⟩
    · have he' : s(v, u) ∈ p.edges := by rwa [Sym2.eq_swap]
      exact ⟨v, u, huv.symm, hk_vu,
        (hp.mem_edges_iff_notMem_edgeSide hT.isTree.isAcyclic hk_vu).mp he',
        by rwa [Sym2.eq_swap]⟩

/-- **Gomory–Hu cut-tree separation theorem.** Given a Gomory–Hu cut tree `(T, w)` for
`TauCeti.pairCutCapacity yBar` with `zBar ≤ 1`, checking `(cutset)` for all `S` (`|S| ≥ 2`) and
`(cutset2)` for all `k` is equivalent to checking `(cutset2)` for all `k` and checking `(cutset)`
only on the fundamental edge-sides `T.edgeSide u v` for tree edges `T.Adj u v` (using tree-edge
weight `w s(u, v)`). -/
theorem cutTree_separation_iff (lam : ℕ) (yBar : Sym2 V → ℝ) (zBar : V → ℝ)
    (T : SimpleGraph V) (w : Sym2 V → ℝ) (hz : ∀ v : V, zBar v ≤ 1)
    (hT : TauCeti.TerminalCut.IsCutTree (TauCeti.pairCutCapacity yBar) T w) :
    ((∀ S : Finset V, 2 ≤ S.card → ∀ k ∈ S, ∀ l ∉ S,
        (lam : ℝ) * (zBar k + zBar l - 1) ≤ TauCeti.pairCutCapacity yBar S + yBar s(k, k)) ∧
      (∀ k : V, (lam : ℝ) * zBar k ≤ TauCeti.pairCutCapacity yBar {k} + yBar s(k, k))) ↔
    ((∀ u v : V, T.Adj u v → ∀ k ∈ T.edgeSide u v, ∀ l ∉ T.edgeSide u v,
        (lam : ℝ) * (zBar k + zBar l - 1) ≤ w s(u, v) + yBar s(k, k)) ∧
      (∀ k : V, (lam : ℝ) * zBar k ≤ TauCeti.pairCutCapacity yBar {k} + yBar s(k, k))) := by
  classical
  constructor
  · rintro ⟨hcut, hcut2⟩
    refine ⟨fun u v huv k hk l hl ↦ ?_, hcut2⟩
    rw [← hT.apply_edgeSide huv]
    by_cases hcard1 : (T.edgeSide u v).card = 1
    · obtain ⟨k₀, hk₀⟩ := Finset.card_eq_one.mp hcard1
      have hkeq : k = k₀ := Finset.mem_singleton.mp (hk₀ ▸ hk)
      subst hkeq; rw [hk₀]
      exact (mul_le_mul_of_nonneg_left (by linarith [hz l]) (Nat.cast_nonneg lam)).trans (hcut2 k)
    · have hpos : 0 < (T.edgeSide u v).card := Finset.card_pos.mpr ⟨k, hk⟩
      exact hcut (T.edgeSide u v) (by omega) k hk l hl
  · rintro ⟨htree, hcut2⟩
    refine ⟨fun S _ k hkS l hlS ↦ ?_, hcut2⟩
    obtain ⟨u, v, huv, hk_uv, hl_uv, hmin⟩ := exists_cutTree_edge_side_le yBar T w hT hkS hlS
    linarith [htree u v huv k hk_uv l hl_uv]

/-- Existence-bundled Gomory–Hu cut-tree separation for nonnegative pair capacities `yBar ≥ 0` on
a nonempty finite vertex type. -/
theorem exists_cutTree_separation [Nonempty V] (lam : ℕ) (yBar : Sym2 V → ℝ) (zBar : V → ℝ)
    (hy : ∀ e : Sym2 V, 0 ≤ yBar e) (hz : ∀ v : V, zBar v ≤ 1) :
    ∃ (T : SimpleGraph V) (w : Sym2 V → ℝ),
      TauCeti.TerminalCut.IsCutTree (TauCeti.pairCutCapacity yBar) T w ∧
      (((∀ S : Finset V, 2 ≤ S.card → ∀ k ∈ S, ∀ l ∉ S,
          (lam : ℝ) * (zBar k + zBar l - 1) ≤ TauCeti.pairCutCapacity yBar S + yBar s(k, k)) ∧
        (∀ k : V, (lam : ℝ) * zBar k ≤ TauCeti.pairCutCapacity yBar {k} + yBar s(k, k))) ↔
      ((∀ u v : V, T.Adj u v → ∀ k ∈ T.edgeSide u v, ∀ l ∉ T.edgeSide u v,
          (lam : ℝ) * (zBar k + zBar l - 1) ≤ w s(u, v) + yBar s(k, k)) ∧
        (∀ k : V, (lam : ℝ) * zBar k ≤ TauCeti.pairCutCapacity yBar {k} + yBar s(k, k)))) := by
  classical
  obtain ⟨T, w, hT⟩ :=
    TauCeti.TerminalCut.exists_isCutTree_pairCutCapacity yBar (fun x y _ ↦ hy s(x, y))
  exact ⟨T, w, hT, cutTree_separation_iff lam yBar zBar T w hz hT⟩

/-- Gomory–Hu cut-tree separation for the single-hub cutset family `(singlelambda)` over all
nonempty proper subsets `S ⊊ V`. -/
theorem cutTree_singleLambda_separation_iff (lam : ℕ) (yBar : Sym2 V → ℝ) (zBar : V → ℝ)
    (T : SimpleGraph V) (w : Sym2 V → ℝ)
    (hT : TauCeti.TerminalCut.IsCutTree (TauCeti.pairCutCapacity yBar) T w) :
    (∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → IsSingleLambdaCut lam yBar zBar S) ↔
    (∀ u v : V, T.Adj u v → ∀ k ∈ T.edgeSide u v,
      (lam : ℝ) * zBar k ≤ w s(u, v) + yBar s(k, k)) := by
  classical
  constructor
  · intro hS u v huv k hk
    have hbr := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hT.isTree.isAcyclic huv
    have hne : T.edgeSide u v ≠ Finset.univ := fun huniv ↦
      hbr.notMem_edgeSide (huniv ▸ Finset.mem_univ v)
    rw [← hT.apply_edgeSide huv]
    exact (hS (T.edgeSide u v) ⟨u, T.self_mem_edgeSide u v⟩ hne).apply hk
  · intro htree S ⟨_, _⟩ hSuniv
    rw [isSingleLambdaCut_iff]
    intro k hkS
    obtain ⟨l, hlS⟩ : ∃ l : V, l ∉ S := by
      by_contra! hall; exact hSuniv (Finset.eq_univ_iff_forall.mpr hall)
    obtain ⟨u, v, huv, hk_uv, _, hmin⟩ := exists_cutTree_edge_side_le yBar T w hT hkS hlS
    linarith [htree u v huv k hk_uv]

end CutTreeSeparation

end Papers.arxiv_2204_03707
