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

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.List.Chain
public import Mathlib.Data.Sym.Sym2
public import TauCeti.Probability.Distributions.Bernoulli.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Basic

/-!
# Hub Location Problem under Link Failures: Base Model

Formalizes the foundational combinatorial and stochastic hub location setting from
`HLPF_Arxiv.tex` (`arXiv:2204.03707v1`, Section 2).

## Main declarations

- `Papers.arxiv_2204_03707.HubNetwork`,
  `Papers.arxiv_2204_03707.HubNetwork.ofDiscountedCosts`: Hub location network instance on
  vertices `V` and commodities `R`, with set-up costs `f`, `h`, unit routing costs `c`, `cBar`,
  demands `(o, d, w)`, link failure probabilities `p : Sym2 V → ℝ`, and canonical discounted
  inter-hub cost constructor `c_{kl} = α (a_k + c'_{kl} + d_l)`.
- `Papers.arxiv_2204_03707.IsBackbone`: Backbone admissibility `E_H ⊆ E[H]`.
- `Papers.arxiv_2204_03707.IsFeasibleHubPath`, `Papers.arxiv_2204_03707.pathRoutingCost`,
  `Papers.arxiv_2204_03707.arcRoutingCost`,
  `Papers.arxiv_2204_03707.exists_nodup_isFeasibleHubPath_le`,
  `Papers.arxiv_2204_03707.exists_min_pathRoutingCost`,
  `Papers.arxiv_2204_03707.exists_nodup_nonempty_isFeasibleHubPath_le`,
  `Papers.arxiv_2204_03707.exists_min_nonempty_pathRoutingCost`: Feasible hub routing paths
  (with loops allowed), their routing costs, cycle-removal shortcutting, and minimum-cost path
  attainment (both over general paths `s ≥ 1` and over inter-hub-arc paths `s ≥ 2`).
- `Papers.arxiv_2204_03707.randomPathRoutingCost`,
  `Papers.arxiv_2204_03707.expected_randomPathRoutingCost`,
  `Papers.arxiv_2204_03707.exists_canonical_failureSpace`: Bernoulli link-failure random routing
  cost and exact expectation formula using `TauCeti.Probability.bernoulliMeasure`.
- `Papers.arxiv_2204_03707.setupCost`, `Papers.arxiv_2204_03707.hlpTotalCost`,
  `Papers.arxiv_2204_03707.hlp1TotalCost`, `Papers.arxiv_2204_03707.hlplfCombCost`,
  `Papers.arxiv_2204_03707.hlplf1bpCombCost`: Objective functionals and feasibility predicates
  for `(HLP)`, `(HLP^1)`, and `(HLPLF)`.

## Source correspondence

- `HLPF_Arxiv.tex` Section 2: complete graph with loops `E = Sym2 V`,
  backbone `(H, E_H)`, feasible routing paths `\Pi_{(H, E_H)}(r)`, routing costs `C^r_\pi` and
  `C^r_{kl}`, problems `(HLP)` (`HLPF_Arxiv.tex:169`), `(HLP^1)` (`HLPF_Arxiv.tex:177`),
  and `(HLPLF)` (`HLPF_Arxiv.tex:198`), and Bernoulli failure expectation
  `E[\mathcal{C}_r \mid \pi_0]`.

## Formalization Notes

None for Section 2.
-/

public section

open Finset MeasureTheory ProbabilityTheory

open scoped ProbabilityTheory unitInterval

namespace Papers.arxiv_2204_03707

universe u v

/-! ### Hub network instance and cost regularity -/

/-- A hub location problem instance under link failures on vertex set `V` and commodity index
set `R`. The complete graph with loops has potential edge set `Sym2 V` and arc set `V × V`. -/
@[ext]
structure HubNetwork (V : Type u) (R : Type v) where
  /-- Set-up cost for activating a hub at node `k`. -/
  f : V → ℝ
  /-- Set-up cost for activating potential inter-hub edge `{k, l}` (including loops `{k, k}`). -/
  h : Sym2 V → ℝ
  /-- Unit routing cost along inter-hub arc `(k, l)`. -/
  c : V → V → ℝ
  /-- Unit routing cost along access or delivery arc `(i, j)`. -/
  cBar : V → V → ℝ
  /-- Commodity origin node `o_r`. -/
  o : R → V
  /-- Commodity destination node `d_r`. -/
  d : R → V
  /-- Commodity flow demand `w_r`. -/
  w : R → ℝ
  /-- Link failure probability `p_{kl}` for each edge `{k, l} ∈ E`. -/
  p : Sym2 V → ℝ

section NetworkProperties

variable {V : Type u} {R : Type v} (N : HubNetwork V R)

/-- Nonnegativity assumptions on link set-up costs, routing costs, and commodity demands. -/
def HubNetwork.NonnegCosts : Prop :=
  (∀ e : Sym2 V, 0 ≤ N.h e) ∧
  (∀ k l : V, 0 ≤ N.c k l) ∧
  (∀ i j : V, 0 ≤ N.cBar i j) ∧
  (∀ r : R, 0 ≤ N.w r)

lemma HubNetwork.nonnegCosts_def :
    N.NonnegCosts =
      ((∀ e : Sym2 V, 0 ≤ N.h e) ∧
       (∀ k l : V, 0 ≤ N.c k l) ∧
       (∀ i j : V, 0 ≤ N.cBar i j) ∧
       (∀ r : R, 0 ≤ N.w r)) := by
  rw [HubNetwork.NonnegCosts]

@[simp, grind =]
lemma HubNetwork.nonnegCosts_iff :
    N.NonnegCosts ↔
      (∀ e : Sym2 V, 0 ≤ N.h e) ∧
      (∀ k l : V, 0 ≤ N.c k l) ∧
      (∀ i j : V, 0 ≤ N.cBar i j) ∧
      (∀ r : R, 0 ≤ N.w r) := by
  rw [HubNetwork.nonnegCosts_def]

/-- Probability validity assumption `p_e ∈ [0, 1]` for every edge `e ∈ Sym2 V`. -/
def HubNetwork.ValidProbs : Prop :=
  ∀ e : Sym2 V, N.p e ∈ Set.Icc (0 : ℝ) 1

lemma HubNetwork.validProbs_def :
    N.ValidProbs = (∀ e : Sym2 V, N.p e ∈ Set.Icc (0 : ℝ) 1) := by
  rw [HubNetwork.ValidProbs]

@[simp, grind =]
lemma HubNetwork.validProbs_iff :
    N.ValidProbs ↔ ∀ e : Sym2 V, N.p e ∈ Set.Icc (0 : ℝ) 1 := by
  rw [HubNetwork.validProbs_def]

lemma HubNetwork.ValidProbs.mem {N : HubNetwork V R} (hp : N.ValidProbs) (e : Sym2 V) :
    N.p e ∈ Set.Icc (0 : ℝ) 1 :=
  (N.validProbs_iff.mp hp) e

lemma HubNetwork.ValidProbs.nonneg {N : HubNetwork V R} (hp : N.ValidProbs) (e : Sym2 V) :
    0 ≤ N.p e := (hp.mem e).1

lemma HubNetwork.ValidProbs.le_one {N : HubNetwork V R} (hp : N.ValidProbs) (e : Sym2 V) :
    N.p e ≤ 1 := (hp.mem e).2

lemma HubNetwork.ValidProbs.one_sub_nonneg {N : HubNetwork V R} (hp : N.ValidProbs)
    (e : Sym2 V) : 0 ≤ 1 - N.p e :=
  sub_nonneg.mpr (hp.le_one e)

/-- Canonical discounted inter-hub cost constructor (`c_{kl} = α (a_k + c'_{kl} + d_l)` and
`\bar c_{ij} = c'_{ij}`) with discount factor `α ∈ [0, 1]` and node collection/redistribution
handling costs `a`, `dCol`. -/
def HubNetwork.ofDiscountedCosts (f : V → ℝ) (h : Sym2 V → ℝ) (α : ℝ) (a dCol : V → ℝ)
    (cPrime : V → V → ℝ) (o d : R → V) (w : R → ℝ) (p : Sym2 V → ℝ) : HubNetwork V R where
  f := f
  h := h
  c := fun k l ↦ α * (a k + cPrime k l + dCol l)
  cBar := cPrime
  o := o
  d := d
  w := w
  p := p

@[simp]
lemma HubNetwork.ofDiscountedCosts_f (f : V → ℝ) (h : Sym2 V → ℝ) (α : ℝ) (a dCol : V → ℝ)
    (cPrime : V → V → ℝ) (o d : R → V) (w : R → ℝ) (p : Sym2 V → ℝ) :
    (HubNetwork.ofDiscountedCosts f h α a dCol cPrime o d w p).f = f := by
  rw [ofDiscountedCosts]

@[simp]
lemma HubNetwork.ofDiscountedCosts_h (f : V → ℝ) (h : Sym2 V → ℝ) (α : ℝ) (a dCol : V → ℝ)
    (cPrime : V → V → ℝ) (o d : R → V) (w : R → ℝ) (p : Sym2 V → ℝ) :
    (HubNetwork.ofDiscountedCosts f h α a dCol cPrime o d w p).h = h := by
  rw [ofDiscountedCosts]

@[simp]
lemma HubNetwork.ofDiscountedCosts_c (f : V → ℝ) (h : Sym2 V → ℝ) (α : ℝ) (a dCol : V → ℝ)
    (cPrime : V → V → ℝ) (o d : R → V) (w : R → ℝ) (p : Sym2 V → ℝ) (k l : V) :
    (HubNetwork.ofDiscountedCosts f h α a dCol cPrime o d w p).c k l =
      α * (a k + cPrime k l + dCol l) := by
  rw [ofDiscountedCosts]

@[simp]
lemma HubNetwork.ofDiscountedCosts_cBar (f : V → ℝ) (h : Sym2 V → ℝ) (α : ℝ) (a dCol : V → ℝ)
    (cPrime : V → V → ℝ) (o d : R → V) (w : R → ℝ) (p : Sym2 V → ℝ) (i j : V) :
    (HubNetwork.ofDiscountedCosts f h α a dCol cPrime o d w p).cBar i j = cPrime i j := by
  rw [ofDiscountedCosts]

@[simp]
lemma HubNetwork.ofDiscountedCosts_o (f : V → ℝ) (h : Sym2 V → ℝ) (α : ℝ) (a dCol : V → ℝ)
    (cPrime : V → V → ℝ) (o d : R → V) (w : R → ℝ) (p : Sym2 V → ℝ) :
    (HubNetwork.ofDiscountedCosts f h α a dCol cPrime o d w p).o = o := by
  rw [ofDiscountedCosts]

@[simp]
lemma HubNetwork.ofDiscountedCosts_d (f : V → ℝ) (h : Sym2 V → ℝ) (α : ℝ) (a dCol : V → ℝ)
    (cPrime : V → V → ℝ) (o d : R → V) (w : R → ℝ) (p : Sym2 V → ℝ) :
    (HubNetwork.ofDiscountedCosts f h α a dCol cPrime o d w p).d = d := by
  rw [ofDiscountedCosts]

@[simp]
lemma HubNetwork.ofDiscountedCosts_w (f : V → ℝ) (h : Sym2 V → ℝ) (α : ℝ) (a dCol : V → ℝ)
    (cPrime : V → V → ℝ) (o d : R → V) (w : R → ℝ) (p : Sym2 V → ℝ) :
    (HubNetwork.ofDiscountedCosts f h α a dCol cPrime o d w p).w = w := by
  rw [ofDiscountedCosts]

@[simp]
lemma HubNetwork.ofDiscountedCosts_p (f : V → ℝ) (h : Sym2 V → ℝ) (α : ℝ) (a dCol : V → ℝ)
    (cPrime : V → V → ℝ) (o d : R → V) (w : R → ℝ) (p : Sym2 V → ℝ) :
    (HubNetwork.ofDiscountedCosts f h α a dCol cPrime o d w p).p = p := by
  rw [ofDiscountedCosts]

/-- Nonnegativity of `HubNetwork.ofDiscountedCosts` under nonnegative set-up, discount, handling,
transportation, and demand parameters. -/
theorem HubNetwork.ofDiscountedCosts_nonnegCosts {f : V → ℝ} {h : Sym2 V → ℝ} {α : ℝ}
    {a dCol : V → ℝ} {cPrime : V → V → ℝ} {o d : R → V} {w : R → ℝ} {p : Sym2 V → ℝ}
    (hh : ∀ e, 0 ≤ h e) (hα : 0 ≤ α) (ha : ∀ k, 0 ≤ a k) (hdCol : ∀ l, 0 ≤ dCol l)
    (hcP : ∀ i j, 0 ≤ cPrime i j) (hw : ∀ r, 0 ≤ w r) :
    (HubNetwork.ofDiscountedCosts f h α a dCol cPrime o d w p).NonnegCosts :=
  (nonnegCosts_iff _).mpr
    ⟨hh, fun k l ↦ mul_nonneg hα (add_nonneg (add_nonneg (ha k) (hcP k l)) (hdCol l)), hcP, hw⟩

end NetworkProperties

/-! ### Backbone networks, routing paths, and routing costs -/

section BackboneAndPaths

variable {V : Type u} {R : Type v}

/-- A pair `(H, E_H)` forms a valid backbone network (`E_H ⊆ E[H]`) when every endpoint of an
activated edge `e ∈ E_H` belongs to `H`. -/
def IsBackbone (H : Finset V) (E_H : Finset (Sym2 V)) : Prop :=
  ∀ e ∈ E_H, ∀ k ∈ e, k ∈ H

lemma isBackbone_def (H : Finset V) (E_H : Finset (Sym2 V)) :
    IsBackbone H E_H = (∀ e ∈ E_H, ∀ k ∈ e, k ∈ H) := by
  rw [IsBackbone]

@[simp, grind =]
lemma isBackbone_iff (H : Finset V) (E_H : Finset (Sym2 V)) :
    IsBackbone H E_H ↔ ∀ e ∈ E_H, ∀ k ∈ e, k ∈ H := by
  rw [isBackbone_def]

lemma IsBackbone.left_mem {H : Finset V} {E_H : Finset (Sym2 V)} (hB : IsBackbone H E_H)
    {k l : V} (he : s(k, l) ∈ E_H) : k ∈ H :=
  (isBackbone_iff H E_H).mp hB s(k, l) he k (Sym2.mem_mk_left k l)

lemma IsBackbone.right_mem {H : Finset V} {E_H : Finset (Sym2 V)} (hB : IsBackbone H E_H)
    {k l : V} (he : s(k, l) ∈ E_H) : l ∈ H :=
  (isBackbone_iff H E_H).mp hB s(k, l) he l (Sym2.mem_mk_right k l)

/-- A hub sequence `k₁ :: ks` (encoding `(o_r, k₁, ..., k_s, d_r)` with `s ≥ 1`) is a feasible
backbone routing path in `(H, E_H)` if all hubs lie in `H` and consecutive hubs are joined by
activated edges in `E_H` (allowing loops `{k, k} ∈ E_H`). -/
def IsFeasibleHubPath (H : Finset V) (E_H : Finset (Sym2 V)) (k₁ : V) (ks : List V) : Prop :=
  k₁ ∈ H ∧ (∀ k ∈ ks, k ∈ H) ∧ (k₁ :: ks).IsChain (fun u v ↦ s(u, v) ∈ E_H)

lemma isFeasibleHubPath_def (H : Finset V) (E_H : Finset (Sym2 V)) (k₁ : V) (ks : List V) :
    IsFeasibleHubPath H E_H k₁ ks =
      (k₁ ∈ H ∧ (∀ k ∈ ks, k ∈ H) ∧ (k₁ :: ks).IsChain (fun u v ↦ s(u, v) ∈ E_H)) := by
  rw [IsFeasibleHubPath]

@[simp, grind =]
lemma isFeasibleHubPath_iff (H : Finset V) (E_H : Finset (Sym2 V)) (k₁ : V) (ks : List V) :
    IsFeasibleHubPath H E_H k₁ ks ↔
      k₁ ∈ H ∧ (∀ k ∈ ks, k ∈ H) ∧ (k₁ :: ks).IsChain (fun u v ↦ s(u, v) ∈ E_H) := by
  rw [isFeasibleHubPath_def]

/-- Single inter-hub arc admissibility `(o_r, k, l, d_r) ∈ Π_{(H, E_H)}(r)` with `k, l ∈ H` and
`{k, l} ∈ E_H` (including loops `k = l`). -/
def IsSingleArcPath (H : Finset V) (E_H : Finset (Sym2 V)) (k l : V) : Prop :=
  k ∈ H ∧ l ∈ H ∧ s(k, l) ∈ E_H

lemma isSingleArcPath_def (H : Finset V) (E_H : Finset (Sym2 V)) (k l : V) :
    IsSingleArcPath H E_H k l = (k ∈ H ∧ l ∈ H ∧ s(k, l) ∈ E_H) := by
  rw [IsSingleArcPath]

@[simp, grind =]
lemma isSingleArcPath_iff (H : Finset V) (E_H : Finset (Sym2 V)) (k l : V) :
    IsSingleArcPath H E_H k l ↔ k ∈ H ∧ l ∈ H ∧ s(k, l) ∈ E_H := by
  rw [isSingleArcPath_def]

/-- A single-arc path `(k, l)` is feasible as the two-hub path `[k, l]`. -/
theorem isSingleArcPath_iff_isFeasibleHubPath (H : Finset V) (E_H : Finset (Sym2 V)) (k l : V) :
    IsSingleArcPath H E_H k l ↔ IsFeasibleHubPath H E_H k [l] := by
  simp

/-- Sum of inter-hub arc routing costs `∑_{i=1}^{s-1} c_{k_i k_{i+1}}` along `k₁ :: ks`. -/
def chainInterHubCost (c : V → V → ℝ) : V → List V → ℝ
  | _, [] => 0
  | u, v :: rest => c u v + chainInterHubCost c v rest

@[simp]
lemma chainInterHubCost_nil (c : V → V → ℝ) (u : V) : chainInterHubCost c u [] = 0 := by
  rw [chainInterHubCost]

@[simp]
lemma chainInterHubCost_cons (c : V → V → ℝ) (u v : V) (rest : List V) :
    chainInterHubCost c u (v :: rest) = c u v + chainInterHubCost c v rest := by
  rw [chainInterHubCost]

lemma chainInterHubCost_nonneg {c : V → V → ℝ} (hc : ∀ k l, 0 ≤ c k l) (u : V) (ks : List V) :
    0 ≤ chainInterHubCost c u ks := by
  induction ks generalizing u with
  | nil => simp
  | cons v rest ih => simp [add_nonneg (hc u v) (ih v)]

/-- Total routing cost `C^r_\pi` for commodity `r` along path `(o_r, k₁, ..., k_s, d_r)` encoded by
`(k₁, ks)`. -/
def pathRoutingCost (N : HubNetwork V R) (r : R) (k₁ : V) (ks : List V) : ℝ :=
  N.w r *
    (N.cBar (N.o r) k₁ + chainInterHubCost N.c k₁ ks +
      N.cBar ((k₁ :: ks).getLast (List.cons_ne_nil _ _)) (N.d r))

lemma pathRoutingCost_def (N : HubNetwork V R) (r : R) (k₁ : V) (ks : List V) :
    pathRoutingCost N r k₁ ks =
      N.w r *
        (N.cBar (N.o r) k₁ + chainInterHubCost N.c k₁ ks +
          N.cBar ((k₁ :: ks).getLast (List.cons_ne_nil _ _)) (N.d r)) := by
  rw [pathRoutingCost]

/-- Routing cost `C^r_{kl}` for commodity `r` via the single inter-hub arc `(k, l)` (possibly a
loop `k = l`). -/
def arcRoutingCost (N : HubNetwork V R) (r : R) (k l : V) : ℝ :=
  N.w r * (N.cBar (N.o r) k + N.c k l + N.cBar l (N.d r))

lemma arcRoutingCost_def (N : HubNetwork V R) (r : R) (k l : V) :
    arcRoutingCost N r k l = N.w r * (N.cBar (N.o r) k + N.c k l + N.cBar l (N.d r)) := by
  rw [arcRoutingCost]

@[simp]
theorem pathRoutingCost_pair (N : HubNetwork V R) (r : R) (k l : V) :
    pathRoutingCost N r k [l] = arcRoutingCost N r k l := by
  simp [pathRoutingCost_def, arcRoutingCost_def]

theorem pathRoutingCost_nonneg {N : HubNetwork V R} (hN : N.NonnegCosts) (r : R) (k₁ : V)
    (ks : List V) : 0 ≤ pathRoutingCost N r k₁ ks := by
  rcases N.nonnegCosts_iff.mp hN with ⟨-, hc, hcBar, hw⟩
  rw [pathRoutingCost_def]
  exact mul_nonneg (hw r)
    (add_nonneg (add_nonneg (hcBar _ _) (chainInterHubCost_nonneg hc k₁ ks)) (hcBar _ _))

theorem arcRoutingCost_nonneg {N : HubNetwork V R} (hN : N.NonnegCosts) (r : R) (k l : V) :
    0 ≤ arcRoutingCost N r k l := by
  simpa using pathRoutingCost_nonneg hN r k [l]

private lemma isChain_suffix_of_append {R_edge : V → V → Prop} :
    ∀ (pre : List V) {suf : List V}, (pre ++ suf).IsChain R_edge → suf.IsChain R_edge
  | [], _, h => h
  | [_], [], _ => List.isChain_nil
  | [_], _ :: _, h => (List.isChain_cons_cons.mp h).2
  | _ :: b :: rest, _, h =>
      isChain_suffix_of_append (b :: rest) (List.isChain_cons_cons.mp h).2

private lemma chainInterHubCost_le_append {c : V → V → ℝ} (hc : ∀ a b, 0 ≤ c a b)
    (w : V) (tail : List V) :
    ∀ (s : List V) (u : V), chainInterHubCost c w tail ≤ chainInterHubCost c u (s ++ w :: tail)
  | [], u => le_add_of_nonneg_left (hc u w)
  | a :: s, u =>
      (chainInterHubCost_le_append hc w tail s a).trans (le_add_of_nonneg_left (hc u a))

private lemma shortcut_not_nodup {c : V → V → ℝ} (hc : ∀ a b, 0 ≤ c a b) (H : Finset V)
    (E_H : Finset (Sym2 V)) :
    ∀ (u : V) (rest : List V),
      ¬ (u :: rest).Nodup → IsFeasibleHubPath H E_H u rest →
      ∃ rest' : List V, rest'.length < rest.length ∧
        (u :: rest').getLast (List.cons_ne_nil _ _) =
          (u :: rest).getLast (List.cons_ne_nil _ _) ∧
        IsFeasibleHubPath H E_H u rest' ∧
        chainInterHubCost c u rest' ≤ chainInterHubCost c u rest
  | u, [], hnd, _ => absurd (List.nodup_singleton u) hnd
  | u, v :: rest₁, hnd, hfeas => by
      classical
      rcases (isFeasibleHubPath_iff H E_H u (v :: rest₁)).mp hfeas with ⟨huH, hallH, hchain⟩
      by_cases humem : u ∈ v :: rest₁
      · obtain ⟨s, t, hst⟩ := List.append_of_mem humem
        refine ⟨t, ?_, ?_, ?_, ?_⟩
        · have hlen := congrArg List.length hst
          simp only [List.length_append, List.length_cons] at hlen ⊢
          omega
        · have hcons : u :: v :: rest₁ = (u :: s) ++ (u :: t) := by simp [hst]
          simp only [hcons, List.getLast_append_of_ne_nil _ (List.cons_ne_nil u t)]
        · rw [isFeasibleHubPath_iff]
          refine ⟨huH, fun x hx ↦ hallH x (by rw [hst]; simp [hx]), ?_⟩
          have hcons : u :: v :: rest₁ = (u :: s) ++ (u :: t) := by simp [hst]
          exact isChain_suffix_of_append (u :: s) (hcons ▸ hchain)
        · rw [hst]
          exact chainInterHubCost_le_append hc u t s u
      · have hnd₁ : ¬ (v :: rest₁).Nodup := fun h1 ↦ hnd (List.nodup_cons.mpr ⟨humem, h1⟩)
        have hfeas₁ : IsFeasibleHubPath H E_H v rest₁ :=
          (isFeasibleHubPath_iff H E_H v rest₁).mpr
            ⟨hallH v List.mem_cons_self, fun x hx ↦ hallH x (List.mem_cons_of_mem v hx),
              (List.isChain_cons_cons.mp hchain).2⟩
        obtain ⟨rest₁', hlen', hlast', hfeas₁', hcost'⟩ :=
          shortcut_not_nodup hc H E_H v rest₁ hnd₁ hfeas₁
        rcases (isFeasibleHubPath_iff H E_H v rest₁').mp hfeas₁' with ⟨hvH, hallH', hchain'⟩
        refine ⟨v :: rest₁', Nat.succ_lt_succ hlen', ?_, ?_, ?_⟩
        · simpa using hlast'
        · rw [isFeasibleHubPath_iff]
          refine ⟨huH, fun x hx ↦ ?_,
            List.isChain_cons_cons.mpr ⟨(List.isChain_cons_cons.mp hchain).1, hchain'⟩⟩
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hvH
          · exact hallH' x hx'
        · simp only [chainInterHubCost_cons]
          exact add_le_add_right hcost' (c u v)

private lemma exists_nodup_aux {N : HubNetwork V R} (hN : N.NonnegCosts) (r : R)
    (H : Finset V) (E_H : Finset (Sym2 V)) :
    ∀ (n : ℕ) (k₁ : V) (ks : List V), ks.length ≤ n → IsFeasibleHubPath H E_H k₁ ks →
      ∃ ks' : List V, (k₁ :: ks').Nodup ∧ IsFeasibleHubPath H E_H k₁ ks' ∧
        pathRoutingCost N r k₁ ks' ≤ pathRoutingCost N r k₁ ks
  | 0, k₁, ks, hlen, hfeas => by
      have hnil : ks = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
      subst hnil
      exact ⟨[], List.nodup_singleton k₁, hfeas, le_rfl⟩
  | n + 1, k₁, ks, hlen, hfeas => by
      classical
      by_cases hnd : (k₁ :: ks).Nodup
      · exact ⟨ks, hnd, hfeas, le_rfl⟩
      · rcases N.nonnegCosts_iff.mp hN with ⟨-, hc, -, hw⟩
        obtain ⟨ks₁, hlt, hlast, hfeas₁, hcost₁⟩ :=
          shortcut_not_nodup hc H E_H k₁ ks hnd hfeas
        have hpath₁ : pathRoutingCost N r k₁ ks₁ ≤ pathRoutingCost N r k₁ ks := by
          rw [pathRoutingCost_def, pathRoutingCost_def, hlast]
          exact mul_le_mul_of_nonneg_left
            (add_le_add_left (add_le_add_right hcost₁ _) _) (hw r)
        obtain ⟨ks', hnd', hfeas', hpath'⟩ :=
          exists_nodup_aux hN r H E_H n k₁ ks₁ (by omega) hfeas₁
        exact ⟨ks', hnd', hfeas', hpath'.trans hpath₁⟩

/-- Under `N.NonnegCosts`, any feasible hub walk `(k₁, ks)` in `(H, E_H)` can be shortcut by
cycle removal to a simple (`Nodup`) feasible hub path `(k₁, ks')` with the same first hub and
no larger routing cost `pathRoutingCost N r k₁ ks' ≤ pathRoutingCost N r k₁ ks`. -/
theorem exists_nodup_isFeasibleHubPath_le {N : HubNetwork V R} (hN : N.NonnegCosts) (r : R)
    {H : Finset V} {E_H : Finset (Sym2 V)} {k₁ : V} {ks : List V}
    (hfeas : IsFeasibleHubPath H E_H k₁ ks) :
    ∃ ks' : List V, (k₁ :: ks').Nodup ∧ IsFeasibleHubPath H E_H k₁ ks' ∧
      pathRoutingCost N r k₁ ks' ≤ pathRoutingCost N r k₁ ks :=
  exists_nodup_aux hN r H E_H ks.length k₁ ks le_rfl hfeas

/-- Under `N.NonnegCosts` on a finite vertex set `V`, whenever at least one feasible hub path
exists in `(H, E_H)`, `pathRoutingCost N r` attains its global minimum over all arbitrarily long
feasible hub paths in `(H, E_H)`. -/
theorem exists_min_pathRoutingCost [Finite V] {N : HubNetwork V R} (hN : N.NonnegCosts)
    (r : R) (H : Finset V) (E_H : Finset (Sym2 V))
    (hex : ∃ (k₁ : V) (ks : List V), IsFeasibleHubPath H E_H k₁ ks) :
    ∃ (k₁ : V) (ks : List V), IsFeasibleHubPath H E_H k₁ ks ∧
      ∀ (k₁' : V) (ks' : List V), IsFeasibleHubPath H E_H k₁' ks' →
        pathRoutingCost N r k₁ ks ≤ pathRoutingCost N r k₁' ks' := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let P := (m : Fin (Fintype.card V)) × (Fin (m.1 + 1) → V)
  let headOf : P → V := fun p ↦ p.2 0
  let tailOf : P → List V := fun p ↦ List.ofFn fun i : Fin p.1.1 ↦ p.2 i.succ
  let S : Finset P := univ.filter fun p ↦ IsFeasibleHubPath H E_H (headOf p) (tailOf p)
  have hcover : ∀ {a : V} {as : List V}, (a :: as).Nodup → IsFeasibleHubPath H E_H a as →
      ∃ p ∈ S, headOf p = a ∧ tailOf p = as := by
    intro a as hnd hf
    have hcard : (a :: as).length ≤ Fintype.card V := by
      rw [← List.toFinset_card_of_nodup hnd]
      exact card_le_univ (a :: as).toFinset
    have hlt : as.length < Fintype.card V := by simp only [List.length_cons] at hcard; omega
    let m : Fin (Fintype.card V) := ⟨as.length, hlt⟩
    let f : Fin (m.1 + 1) → V := fun i ↦ (a :: as)[i.1]'(by simp [m]; omega)
    let p : P := ⟨m, f⟩
    have hhd : headOf p = a := rfl
    have htl : tailOf p = as := List.ext_getElem (by simp [tailOf, p, m]) fun i hi1 hi2 ↦ by
      simp [tailOf, p, f]
    exact ⟨p, mem_filter.mpr ⟨mem_univ p, by rwa [hhd, htl]⟩, hhd, htl⟩
  obtain ⟨k₀, ks₀, hf₀⟩ := hex
  obtain ⟨ks₀', hnd₀, hf₀', -⟩ := exists_nodup_isFeasibleHubPath_le hN r hf₀
  obtain ⟨p₀, hp₀, -⟩ := hcover hnd₀ hf₀'
  obtain ⟨pMin, hpMin, hmin⟩ :=
    S.exists_min_image (fun p ↦ pathRoutingCost N r (headOf p) (tailOf p)) ⟨p₀, hp₀⟩
  refine ⟨headOf pMin, tailOf pMin, (mem_filter.mp hpMin).2, fun k₁' ks' hf' ↦ ?_⟩
  obtain ⟨ks'', hnd'', hf'', hle''⟩ := exists_nodup_isFeasibleHubPath_le hN r hf'
  obtain ⟨q, hq, hq1, hq2⟩ := hcover hnd'' hf''
  have hqeq : pathRoutingCost N r (headOf q) (tailOf q) = pathRoutingCost N r k₁' ks'' := by
    rw [hq1, hq2]
  exact (hmin q hq).trans (hqeq.le.trans hle'')

private lemma shortcut_tail_not_nodup {c : V → V → ℝ} (hc : ∀ a b, 0 ≤ c a b) (H : Finset V)
    (E_H : Finset (Sym2 V)) :
    ∀ (u : V) (rest : List V),
      ¬ rest.Nodup → IsFeasibleHubPath H E_H u rest →
      ∃ rest' : List V, rest' ≠ [] ∧ rest'.length < rest.length ∧
        (u :: rest').getLast (List.cons_ne_nil _ _) =
          (u :: rest).getLast (List.cons_ne_nil _ _) ∧
        IsFeasibleHubPath H E_H u rest' ∧
        chainInterHubCost c u rest' ≤ chainInterHubCost c u rest
  | _, [], hnd, _ => absurd List.nodup_nil hnd
  | u, v :: rest₁, hnd, hfeas => by
      classical
      rcases (isFeasibleHubPath_iff H E_H u (v :: rest₁)).mp hfeas with ⟨huH, hallH, hchain⟩
      have huv : s(u, v) ∈ E_H := (List.isChain_cons_cons.mp hchain).1
      have hchain₁ : (v :: rest₁).IsChain (fun a b ↦ s(a, b) ∈ E_H) :=
        (List.isChain_cons_cons.mp hchain).2
      by_cases hvmem : v ∈ rest₁
      · obtain ⟨s, t, hst⟩ := List.append_of_mem hvmem
        refine ⟨v :: t, List.cons_ne_nil v t, ?_, ?_, ?_, ?_⟩
        · have hlen := congrArg List.length hst
          simp only [List.length_append, List.length_cons] at hlen ⊢
          omega
        · have hcons : u :: v :: rest₁ = (u :: v :: s) ++ (v :: t) := by simp [hst]
          simp only [hcons, List.getLast_append_of_ne_nil _ (List.cons_ne_nil v t),
            List.getLast_cons_cons]
        · rw [isFeasibleHubPath_iff]
          refine ⟨huH, fun x hx ↦ hallH x (by
            rcases List.mem_cons.mp hx with rfl | hxt
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem v (by rw [hst]; simp [hxt])), ?_⟩
          have hvcons : v :: rest₁ = (v :: s) ++ (v :: t) := by simp [hst]
          exact List.isChain_cons_cons.mpr
            ⟨huv, isChain_suffix_of_append (v :: s) (hvcons ▸ hchain₁)⟩
        · simp only [chainInterHubCost_cons, hst]
          exact add_le_add_right (chainInterHubCost_le_append hc v t s v) (c u v)
      · have hnd₁ : ¬ rest₁.Nodup := fun h1 ↦ hnd (List.nodup_cons.mpr ⟨hvmem, h1⟩)
        have hfeas₁ : IsFeasibleHubPath H E_H v rest₁ :=
          (isFeasibleHubPath_iff H E_H v rest₁).mpr
            ⟨hallH v List.mem_cons_self, fun x hx ↦ hallH x (List.mem_cons_of_mem v hx), hchain₁⟩
        obtain ⟨rest₁', _, hlen', hlast', hfeas₁', hcost'⟩ :=
          shortcut_tail_not_nodup hc H E_H v rest₁ hnd₁ hfeas₁
        rcases (isFeasibleHubPath_iff H E_H v rest₁').mp hfeas₁' with ⟨hvH, hallH', hchain'⟩
        refine ⟨v :: rest₁', List.cons_ne_nil v rest₁', Nat.succ_lt_succ hlen', ?_, ?_, ?_⟩
        · simpa using hlast'
        · rw [isFeasibleHubPath_iff]
          refine ⟨huH, fun x hx ↦ ?_, List.isChain_cons_cons.mpr ⟨huv, hchain'⟩⟩
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hvH
          · exact hallH' x hx'
        · simp only [chainInterHubCost_cons]
          exact add_le_add_right hcost' (c u v)

private lemma exists_nodup_nonempty_aux {N : HubNetwork V R} (hN : N.NonnegCosts) (r : R)
    (H : Finset V) (E_H : Finset (Sym2 V)) :
    ∀ (n : ℕ) (k₁ : V) (ks : List V), ks ≠ [] → ks.length ≤ n → IsFeasibleHubPath H E_H k₁ ks →
      ∃ ks' : List V, ks' ≠ [] ∧ ks'.Nodup ∧ IsFeasibleHubPath H E_H k₁ ks' ∧
        pathRoutingCost N r k₁ ks' ≤ pathRoutingCost N r k₁ ks
  | 0, _, ks, hne, hlen, _ => absurd (List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)) hne
  | n + 1, k₁, ks, hne, hlen, hfeas => by
      classical
      by_cases hnd : ks.Nodup
      · exact ⟨ks, hne, hnd, hfeas, le_rfl⟩
      · rcases N.nonnegCosts_iff.mp hN with ⟨-, hc, -, hw⟩
        obtain ⟨ks₁, hne₁, hlt, hlast, hfeas₁, hcost₁⟩ :=
          shortcut_tail_not_nodup hc H E_H k₁ ks hnd hfeas
        have hpath₁ : pathRoutingCost N r k₁ ks₁ ≤ pathRoutingCost N r k₁ ks := by
          rw [pathRoutingCost_def, pathRoutingCost_def, hlast]
          exact mul_le_mul_of_nonneg_left
            (add_le_add_left (add_le_add_right hcost₁ _) _) (hw r)
        obtain ⟨ks', hne', hnd', hfeas', hpath'⟩ :=
          exists_nodup_nonempty_aux hN r H E_H n k₁ ks₁ hne₁ (by omega) hfeas₁
        exact ⟨ks', hne', hnd', hfeas', hpath'.trans hpath₁⟩

/-- Under `N.NonnegCosts`, any feasible hub walk `(k₁, ks)` traversing at least one inter-hub arc
(`ks ≠ []`, including a single loop `[k₁]`) can be shortcut by cycle removal to `(k₁, ks')` with
`ks' ≠ []`, `ks'.Nodup`, and `pathRoutingCost N r k₁ ks' ≤ pathRoutingCost N r k₁ ks`. -/
theorem exists_nodup_nonempty_isFeasibleHubPath_le {N : HubNetwork V R} (hN : N.NonnegCosts)
    (r : R) {H : Finset V} {E_H : Finset (Sym2 V)} {k₁ : V} {ks : List V} (hne : ks ≠ [])
    (hfeas : IsFeasibleHubPath H E_H k₁ ks) :
    ∃ ks' : List V, ks' ≠ [] ∧ ks'.Nodup ∧ IsFeasibleHubPath H E_H k₁ ks' ∧
      pathRoutingCost N r k₁ ks' ≤ pathRoutingCost N r k₁ ks :=
  exists_nodup_nonempty_aux hN r H E_H ks.length k₁ ks hne le_rfl hfeas

/-- Under `N.NonnegCosts` on a finite vertex set `V`, whenever at least one feasible hub path
traversing at least one inter-hub arc (`ks ≠ []`) exists in `(H, E_H)`, `pathRoutingCost N r`
attains its minimum over all such paths. -/
theorem exists_min_nonempty_pathRoutingCost [Finite V] {N : HubNetwork V R} (hN : N.NonnegCosts)
    (r : R) (H : Finset V) (E_H : Finset (Sym2 V))
    (hex : ∃ (k₁ : V) (ks : List V), ks ≠ [] ∧ IsFeasibleHubPath H E_H k₁ ks) :
    ∃ (k₁ : V) (ks : List V), ks ≠ [] ∧ IsFeasibleHubPath H E_H k₁ ks ∧
      ∀ (k₁' : V) (ks' : List V), ks' ≠ [] → IsFeasibleHubPath H E_H k₁' ks' →
        pathRoutingCost N r k₁ ks ≤ pathRoutingCost N r k₁' ks' := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let P := V × ((m : Fin (Fintype.card V + 1)) × (Fin (m.1 + 1) → V))
  let headOf : P → V := fun p ↦ p.1
  let tailOf : P → List V := fun p ↦ List.ofFn p.2.2
  let S : Finset P := univ.filter fun p ↦ IsFeasibleHubPath H E_H (headOf p) (tailOf p)
  have hcover : ∀ {a : V} {as : List V}, as ≠ [] → as.Nodup → IsFeasibleHubPath H E_H a as →
      ∃ p ∈ S, headOf p = a ∧ tailOf p = as := by
    intro a as hne hnd hf
    have hcard : as.length ≤ Fintype.card V := by
      rw [← List.toFinset_card_of_nodup hnd]
      exact card_le_univ as.toFinset
    have hpos : 1 ≤ as.length := List.length_pos_of_ne_nil hne
    let m : Fin (Fintype.card V + 1) := ⟨as.length - 1, by omega⟩
    have hm1 : m.1 + 1 = as.length := by dsimp [m]; omega
    let f : Fin (m.1 + 1) → V := fun i ↦ as[i.1]'(by omega)
    let p : P := ⟨a, ⟨m, f⟩⟩
    have hhd : headOf p = a := rfl
    have htl : tailOf p = as := List.ext_getElem (by simp [tailOf, p, hm1]) fun i hi1 hi2 ↦ by
      simp only [tailOf, p, f, List.getElem_ofFn]
    exact ⟨p, mem_filter.mpr ⟨mem_univ p, by rwa [hhd, htl]⟩, hhd, htl⟩
  obtain ⟨k₀, ks₀, hne₀, hf₀⟩ := hex
  obtain ⟨ks₀', hne₀', hnd₀, hf₀', -⟩ := exists_nodup_nonempty_isFeasibleHubPath_le hN r hne₀ hf₀
  obtain ⟨p₀, hp₀, -⟩ := hcover hne₀' hnd₀ hf₀'
  obtain ⟨pMin, hpMin, hmin⟩ :=
    S.exists_min_image (fun p ↦ pathRoutingCost N r (headOf p) (tailOf p)) ⟨p₀, hp₀⟩
  have hneMin : tailOf pMin ≠ [] := by simp [tailOf]
  refine ⟨headOf pMin, tailOf pMin, hneMin, (mem_filter.mp hpMin).2, fun k₁' ks' hne' hf' ↦ ?_⟩
  obtain ⟨ks'', hne'', hnd'', hf'', hle''⟩ :=
    exists_nodup_nonempty_isFeasibleHubPath_le hN r hne' hf'
  obtain ⟨q, hq, hq1, hq2⟩ := hcover hne'' hnd'' hf''
  have hqeq : pathRoutingCost N r (headOf q) (tailOf q) = pathRoutingCost N r k₁' ks'' := by
    rw [hq1, hq2]
  exact (hmin q hq).trans (hqeq.le.trans hle'')

end BackboneAndPaths

/-! ### Combinatorial `(HLP)`, `(HLP^1)`, and `(HLPLF)` costs -/

section CombinatorialCosts

variable {V : Type u} {R : Type v}

/-- Set-up cost `∑_{k ∈ H} f_k + ∑_{e ∈ E_H} h_e` of an activated backbone `(H, E_H)`. -/
def setupCost (N : HubNetwork V R) (H : Finset V) (E_H : Finset (Sym2 V)) : ℝ :=
  ∑ k ∈ H, N.f k + ∑ e ∈ E_H, N.h e

lemma setupCost_def (N : HubNetwork V R) (H : Finset V) (E_H : Finset (Sym2 V)) :
    setupCost N H E_H = ∑ k ∈ H, N.f k + ∑ e ∈ E_H, N.h e := by
  rw [setupCost]

/-- Combinatorial feasibility for `(HLP)`: `(H, E_H)` is a valid backbone and every commodity `r`
is assigned a feasible hub path `(k₁ r, ks r) ∈ Π_{(H, E_H)}(r)`. -/
def IsHlpFeasible (H : Finset V) (E_H : Finset (Sym2 V)) (k₁ : R → V) (ks : R → List V) : Prop :=
  IsBackbone H E_H ∧ ∀ r : R, IsFeasibleHubPath H E_H (k₁ r) (ks r)

lemma isHlpFeasible_def (H : Finset V) (E_H : Finset (Sym2 V)) (k₁ : R → V) (ks : R → List V) :
    IsHlpFeasible H E_H k₁ ks =
      (IsBackbone H E_H ∧ ∀ r : R, IsFeasibleHubPath H E_H (k₁ r) (ks r)) := by
  rw [IsHlpFeasible]

@[simp, grind =]
lemma isHlpFeasible_iff (H : Finset V) (E_H : Finset (Sym2 V)) (k₁ : R → V) (ks : R → List V) :
    IsHlpFeasible H E_H k₁ ks ↔
      IsBackbone H E_H ∧ ∀ r : R, IsFeasibleHubPath H E_H (k₁ r) (ks r) := by
  rw [isHlpFeasible_def]

/-- Total `(HLP)` objective for a backbone `(H, E_H)` and chosen paths `π_r = (k₁ r, ks r)`. -/
def hlpTotalCost [Fintype R] (N : HubNetwork V R) (H : Finset V) (E_H : Finset (Sym2 V))
    (k₁ : R → V) (ks : R → List V) : ℝ :=
  setupCost N H E_H + ∑ r : R, pathRoutingCost N r (k₁ r) (ks r)

lemma hlpTotalCost_def [Fintype R] (N : HubNetwork V R) (H : Finset V) (E_H : Finset (Sym2 V))
    (k₁ : R → V) (ks : R → List V) :
    hlpTotalCost N H E_H k₁ ks =
      setupCost N H E_H + ∑ r : R, pathRoutingCost N r (k₁ r) (ks r) := by
  rw [hlpTotalCost]

/-- Combinatorial feasibility for `(HLP^1)`: `(H, E_H)` is a valid backbone and every commodity `r`
is assigned a single inter-hub arc `orig r`. -/
def IsHlp1Feasible (H : Finset V) (E_H : Finset (Sym2 V)) (orig : R → V × V) : Prop :=
  IsBackbone H E_H ∧ ∀ r : R, IsSingleArcPath H E_H (orig r).1 (orig r).2

lemma isHlp1Feasible_def (H : Finset V) (E_H : Finset (Sym2 V)) (orig : R → V × V) :
    IsHlp1Feasible H E_H orig =
      (IsBackbone H E_H ∧ ∀ r : R, IsSingleArcPath H E_H (orig r).1 (orig r).2) := by
  rw [IsHlp1Feasible]

@[simp, grind =]
lemma isHlp1Feasible_iff (H : Finset V) (E_H : Finset (Sym2 V)) (orig : R → V × V) :
    IsHlp1Feasible H E_H orig ↔
      IsBackbone H E_H ∧ ∀ r : R, IsSingleArcPath H E_H (orig r).1 (orig r).2 := by
  rw [isHlp1Feasible_def]

/-- Total `(HLP^1)` objective for a backbone `(H, E_H)` and single inter-hub arcs `orig r`. -/
def hlp1TotalCost [Fintype R] (N : HubNetwork V R) (H : Finset V) (E_H : Finset (Sym2 V))
    (orig : R → V × V) : ℝ :=
  setupCost N H E_H + ∑ r : R, arcRoutingCost N r (orig r).1 (orig r).2

lemma hlp1TotalCost_def [Fintype R] (N : HubNetwork V R) (H : Finset V) (E_H : Finset (Sym2 V))
    (orig : R → V × V) :
    hlp1TotalCost N H E_H orig =
      setupCost N H E_H + ∑ r : R, arcRoutingCost N r (orig r).1 (orig r).2 := by
  rw [hlp1TotalCost]

@[simp]
theorem hlpTotalCost_pair [Fintype R] (N : HubNetwork V R) (H : Finset V) (E_H : Finset (Sym2 V))
    (orig : R → V × V) :
    hlpTotalCost N H E_H (fun r ↦ (orig r).1) (fun r ↦ [(orig r).2]) =
      hlp1TotalCost N H E_H orig := by
  simp [hlpTotalCost_def, hlp1TotalCost_def]

/-- Expected routing cost `E[\mathcal{C}_r \mid \pi_0]` when original arc `(k, l)` fails with
probability `p_{kl}` and triggers backup path `(kBar, ksBar)`. -/
def expectedPathCost (N : HubNetwork V R) (r : R) (k l kBar : V) (ksBar : List V) : ℝ :=
  (1 - N.p s(k, l)) * arcRoutingCost N r k l +
    N.p s(k, l) * pathRoutingCost N r kBar ksBar

lemma expectedPathCost_def (N : HubNetwork V R) (r : R) (k l kBar : V) (ksBar : List V) :
    expectedPathCost N r k l kBar ksBar =
      (1 - N.p s(k, l)) * arcRoutingCost N r k l +
        N.p s(k, l) * pathRoutingCost N r kBar ksBar := by
  rw [expectedPathCost]

/-- Expected routing cost `(1 - p_{kl}) C^r_{kl} + p_{kl} C^r_{\bar k \bar l}` for a single-arc
backup path `(kBar, lBar)`. -/
def expectedArcCost (N : HubNetwork V R) (r : R) (k l kBar lBar : V) : ℝ :=
  (1 - N.p s(k, l)) * arcRoutingCost N r k l +
    N.p s(k, l) * arcRoutingCost N r kBar lBar

lemma expectedArcCost_def (N : HubNetwork V R) (r : R) (k l kBar lBar : V) :
    expectedArcCost N r k l kBar lBar =
      (1 - N.p s(k, l)) * arcRoutingCost N r k l +
        N.p s(k, l) * arcRoutingCost N r kBar lBar := by
  rw [expectedArcCost]

@[simp]
theorem expectedPathCost_pair (N : HubNetwork V R) (r : R) (k l kBar lBar : V) :
    expectedPathCost N r k l kBar [lBar] = expectedArcCost N r k l kBar lBar := by
  simp [expectedPathCost_def, expectedArcCost_def]

/-- General combinatorial feasibility for `(HLPLF)`: `(H, E_H)` is a valid backbone, each commodity
`r` has a single-arc original path `orig r` in `(H, E_H)`, and its backup path `(kBar r, ksBar r)`
traverses at least one surviving inter-hub edge (`ksBar r ≠ []`, including loops) in
`(H, E_H.erase s((orig r).1, (orig r).2))` after failure of the original inter-hub edge. -/
def IsHlplfCombFeasible [DecidableEq V] (H : Finset V) (E_H : Finset (Sym2 V))
    (orig : R → V × V) (kBar : R → V) (ksBar : R → List V) : Prop :=
  IsBackbone H E_H ∧
  ∀ r : R,
    IsSingleArcPath H E_H (orig r).1 (orig r).2 ∧
    ksBar r ≠ [] ∧
    IsFeasibleHubPath H (E_H.erase s((orig r).1, (orig r).2)) (kBar r) (ksBar r)

lemma isHlplfCombFeasible_def [DecidableEq V] (H : Finset V) (E_H : Finset (Sym2 V))
    (orig : R → V × V) (kBar : R → V) (ksBar : R → List V) :
    IsHlplfCombFeasible H E_H orig kBar ksBar =
      (IsBackbone H E_H ∧
       ∀ r : R,
         IsSingleArcPath H E_H (orig r).1 (orig r).2 ∧
         ksBar r ≠ [] ∧
         IsFeasibleHubPath H (E_H.erase s((orig r).1, (orig r).2)) (kBar r) (ksBar r)) := by
  rw [IsHlplfCombFeasible]

@[simp, grind =]
lemma isHlplfCombFeasible_iff [DecidableEq V] (H : Finset V) (E_H : Finset (Sym2 V))
    (orig : R → V × V) (kBar : R → V) (ksBar : R → List V) :
    IsHlplfCombFeasible H E_H orig kBar ksBar ↔
      IsBackbone H E_H ∧
      ∀ r : R,
        IsSingleArcPath H E_H (orig r).1 (orig r).2 ∧
        ksBar r ≠ [] ∧
        IsFeasibleHubPath H (E_H.erase s((orig r).1, (orig r).2)) (kBar r) (ksBar r) := by
  rw [isHlplfCombFeasible_def]

/-- Total combinatorial `(HLPLF)` objective with single-arc original paths `orig r` and general
feasible backup paths `(kBar r, ksBar r)`. -/
def hlplfCombCost [Fintype R] (N : HubNetwork V R) (H : Finset V) (E_H : Finset (Sym2 V))
    (orig : R → V × V) (kBar : R → V) (ksBar : R → List V) : ℝ :=
  setupCost N H E_H +
    ∑ r : R, expectedPathCost N r (orig r).1 (orig r).2 (kBar r) (ksBar r)

lemma hlplfCombCost_def [Fintype R] (N : HubNetwork V R) (H : Finset V) (E_H : Finset (Sym2 V))
    (orig : R → V × V) (kBar : R → V) (ksBar : R → List V) :
    hlplfCombCost N H E_H orig kBar ksBar =
      setupCost N H E_H +
        ∑ r : R, expectedPathCost N r (orig r).1 (orig r).2 (kBar r) (ksBar r) := by
  rw [hlplfCombCost]

/-- Total combinatorial `(HLPLF)` objective with single-arc original paths `orig r` and single-arc
backup paths `backup r`. -/
def hlplf1bpCombCost [Fintype R] (N : HubNetwork V R) (H : Finset V) (E_H : Finset (Sym2 V))
    (orig backup : R → V × V) : ℝ :=
  setupCost N H E_H +
    ∑ r : R, expectedArcCost N r (orig r).1 (orig r).2 (backup r).1 (backup r).2

lemma hlplf1bpCombCost_def [Fintype R] (N : HubNetwork V R) (H : Finset V) (E_H : Finset (Sym2 V))
    (orig backup : R → V × V) :
    hlplf1bpCombCost N H E_H orig backup =
      setupCost N H E_H +
        ∑ r : R, expectedArcCost N r (orig r).1 (orig r).2 (backup r).1 (backup r).2 := by
  rw [hlplf1bpCombCost]

@[simp]
theorem hlplfCombCost_pair [Fintype R] (N : HubNetwork V R) (H : Finset V) (E_H : Finset (Sym2 V))
    (orig backup : R → V × V) :
    hlplfCombCost N H E_H orig (fun r ↦ (backup r).1) (fun r ↦ [(backup r).2]) =
      hlplf1bpCombCost N H E_H orig backup := by
  simp [hlplfCombCost_def, hlplf1bpCombCost_def]

end CombinatorialCosts

/-! ### Bernoulli link-failure random variables and expected routing cost -/

section StochasticModel

variable {V : Type u} {R : Type v}

/-- Random routing cost `\mathcal{C}_r(ω)` of commodity `r` given original inter-hub arc `(k, l)`,
backup path `(kBar, ksBar)`, and link failure indicator `X : Sym2 V → Ω → ℝ` (`1` on failure, `0`
on survival). -/
def randomPathRoutingCost {Ω : Type*} (N : HubNetwork V R) (r : R) (k l kBar : V)
    (ksBar : List V) (X : Sym2 V → Ω → ℝ) (ω : Ω) : ℝ :=
  (1 - X s(k, l) ω) * arcRoutingCost N r k l +
    X s(k, l) ω * pathRoutingCost N r kBar ksBar

lemma randomPathRoutingCost_def {Ω : Type*} (N : HubNetwork V R) (r : R) (k l kBar : V)
    (ksBar : List V) (X : Sym2 V → Ω → ℝ) (ω : Ω) :
    randomPathRoutingCost N r k l kBar ksBar X ω =
      (1 - X s(k, l) ω) * arcRoutingCost N r k l +
        X s(k, l) ω * pathRoutingCost N r kBar ksBar := by
  rw [randomPathRoutingCost]

/-- If `X s(k, l)` has the Bernoulli law `Ber((1 : ℝ), 0, p_{kl})` under a probability measure `P`,
then the expected random routing cost `E[\mathcal{C}_r \mid \pi_0]` equals `expectedPathCost`. -/
theorem expected_randomPathRoutingCost {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (N : HubNetwork V R) (hp : N.ValidProbs) (r : R)
    (k l kBar : V) (ksBar : List V) (X : Sym2 V → Ω → ℝ)
    (hX : HasLaw (X s(k, l)) Ber((1 : ℝ), 0, ⟨N.p s(k, l), hp.mem s(k, l)⟩) P) :
    ∫ ω, randomPathRoutingCost N r k l kBar ksBar X ω ∂P =
      expectedPathCost N r k l kBar ksBar := by
  have hint : Integrable (X s(k, l)) P :=
    hX.integrable
      (integrable_bernoulliMeasure (1 : ℝ) 0 ⟨N.p s(k, l), hp.mem s(k, l)⟩ id)
  have h1 : Integrable (fun ω ↦ (1 - X s(k, l) ω) * arcRoutingCost N r k l) P :=
    ((integrable_const (1 : ℝ)).sub hint).mul_const _
  have h2 : Integrable (fun ω ↦ X s(k, l) ω * pathRoutingCost N r kBar ksBar) P :=
    hint.mul_const _
  have hmean : ∫ ω, X s(k, l) ω ∂P = N.p s(k, l) :=
    TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure hX
  simp only [randomPathRoutingCost_def, expectedPathCost_def]
  rw [integral_add h1 h2, integral_mul_const, integral_mul_const,
    integral_sub (integrable_const (1 : ℝ)) hint, integral_const, probReal_univ, one_smul,
    hmean]

/-- Specialization of `expected_randomPathRoutingCost` to a single-arc backup `(kBar, lBar)`. -/
theorem expected_randomArcRoutingCost {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (N : HubNetwork V R) (hp : N.ValidProbs) (r : R)
    (k l kBar lBar : V) (X : Sym2 V → Ω → ℝ)
    (hX : HasLaw (X s(k, l)) Ber((1 : ℝ), 0, ⟨N.p s(k, l), hp.mem s(k, l)⟩) P) :
    ∫ ω, randomPathRoutingCost N r k l kBar [lBar] X ω ∂P =
      expectedArcCost N r k l kBar lBar := by
  simpa using expected_randomPathRoutingCost N hp r k l kBar [lBar] X hX

/-- Canonical joint probability space `(Ω, P)` for independent Bernoulli link failures across all
edges `e ∈ Sym2 V`, realizing `expected_randomPathRoutingCost` unconditionally. -/
theorem exists_canonical_failureSpace [Finite V] (N : HubNetwork V R) (hp : N.ValidProbs) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : Sym2 V → Ω → ℝ),
      ∀ e : Sym2 V, HasLaw (X e) Ber((1 : ℝ), 0, ⟨N.p e, hp.mem e⟩) P := by
  classical
  have : Fintype (Sym2 V) := Fintype.ofFinite _
  let q : Sym2 V → I := fun e ↦ ⟨N.p e, hp.mem e⟩
  let P : Measure (Sym2 V → ℕ) := Measure.pi fun e ↦ Ber((1 : ℕ), 0, q e)
  refine ⟨Sym2 V → ℕ, inferInstance, P, inferInstance, fun e ω ↦ (ω e : ℝ), fun e ↦ ?_⟩
  exact TauCeti.Probability.hasLaw_cast_eval_bernoulliMeasure q e

end StochasticModel

end Papers.arxiv_2204_03707
