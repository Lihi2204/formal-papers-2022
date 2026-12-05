module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eleni Batziou, Martin Bichler, Maximilian
   Fichtl, "Assignment Markets with Budget Constraints", arXiv:2205.06132,
   https://arxiv.org/abs/2205.06132. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2205_06132.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 5.2 Gadgets and Fixed-Budget Cubic-MIS Reduction

Formalization of the Section 5.2 fixed-budget matching model and reduction of Batziou, Bichler,
and Fichtl, *Assignment Markets with Budget Constraints* (`arXiv:2205.06132`):

* the fixed-budget matching model (`main.tex:796-802`),
* the vertex and edge gadgets (Tables 1–2, using Table 2's valuation
  `v_{ε_u}(α^u_e) = |V| + 16`),
* Lemma 7 (`lem:match-conditions`, `main.tex:1539-1556`),
* Lemma 4 (`lem:match-welfare`, `main.tex:877-880, 1493-1534`), and
* the fixed-budget cubic-MIS reduction equivalence (`main.tex:1569-1632`).

The public disproofs of Lemma 5 (`lem:generality`, `main.tex:888-891`) under variable prices live
in `Lemma5Disproof.lean`, and its sharp repair (the Rigid-Budget Equivalence Lemma) lives in
`RigidBudget.lean`.

## Main definitions

* `Papers.arxiv_2205_06132.AssignmentMarket.fixedBuyerPayoff`,
  `Papers.arxiv_2205_06132.AssignmentMarket.fixedSellerPayoff`,
  `Papers.arxiv_2205_06132.AssignmentMarket.IsFixedBudgetStable`: Section 5.2 fixed-budget
  matching model (`main.tex:796-802`).
* `Papers.arxiv_2205_06132.VertexBuyer`, `Papers.arxiv_2205_06132.VertexSeller`,
  `Papers.arxiv_2205_06132.EdgeBuyer`, `Papers.arxiv_2205_06132.EdgeSeller`,
  `Papers.arxiv_2205_06132.paperEdgeGadgetMarket`,
  `Papers.arxiv_2205_06132.paperReducedMarket`: Tables 1–2 gadgets and combined market for a
  finite simple graph `G`.

## Main results

* `Papers.arxiv_2205_06132.paperEdgeGadget_solid_no_blocking`,
  `Papers.arxiv_2205_06132.paperEdgeGadget_dashed_no_blocking`: Lemma 7 (`lem:match-conditions`).
* `Papers.arxiv_2205_06132.paperEdgeGadget_welfare_le`,
  `Papers.arxiv_2205_06132.paperEdgeGadget_welfare_lt_of_unsatisfied`: Lemma 4
  (`lem:match-welfare`).
* `Papers.arxiv_2205_06132.paperFixedBudget_reduction_iff`: equivalence between cubic-graph
  `MIS` and fixed-budget stability on `paperReducedMarket G` (`main.tex:1569-1632`).
-/

public section

namespace Papers.arxiv_2205_06132

open scoped BigOperators

universe u v

/-! ### Section 1: Fixed-Budget Matching Model (`main.tex:796-802`) -/

namespace AssignmentMarket

variable {B : Type u} {S : Type v}

/-- Buyer payoff `π_i(j) = v_i(j) - b^i` in the Section 5.2 fixed-budget model for edges
`(i, j) ∈ E'` (i.e., `v_i(j) > 0`), and `0` when unassigned or on non-edges (`main.tex:796`). -/
@[expose] def fixedBuyerPayoff (M : AssignmentMarket B S) (i : B) : Option S → ℤ
  | none => 0
  | some s => if 0 < M.val i s then (M.val i s : ℤ) - (M.budget i : ℤ) else 0

/-- Seller payoff `π_j(i) = b^i - r_j` in the Section 5.2 fixed-budget model for edges
`(i, j) ∈ E'` (i.e., `v_i(j) > 0`), and `0` when unassigned or on non-edges (`main.tex:797`). -/
@[expose] def fixedSellerPayoff (M : AssignmentMarket B S) (s : S) : Option B → ℤ
  | none => 0
  | some i => if 0 < M.val i s then (M.budget i : ℤ) - (M.reserve s : ℤ) else 0

/-- The buyer assigned to seller `s` under `μ`, or `none` if `s` is unassigned. -/
noncomputable def sellerPartner (μ : B → Option S) (s : S) : Option B := by
  classical
  exact if h : ∃ i : B, μ i = some s then some (Classical.choose h) else none

theorem sellerPartner_eq_some_iff {μ : B → Option S} (hμ : IsAssignment μ) {s : S} {i : B} :
    sellerPartner μ s = some i ↔ μ i = some s := by
  classical
  unfold sellerPartner
  constructor
  · intro h
    split_ifs at h with hex
    · rw [← Option.some.inj h]
      exact Classical.choose_spec hex
  · intro h
    have hex : ∃ i' : B, μ i' = some s := ⟨i, h⟩
    simp only [hex, ↓reduceDIte]
    exact congrArg some (hμ _ i s (Classical.choose_spec hex) h)

theorem sellerPartner_eq_none_iff {μ : B → Option S} {s : S} :
    sellerPartner μ s = none ↔ ∀ i : B, μ i ≠ some s := by
  classical
  unfold sellerPartner
  constructor
  · intro h i hi
    have hex : ∃ i' : B, μ i' = some s := ⟨i, hi⟩
    simp only [hex, ↓reduceDIte] at h
    cases h
  · intro h
    have hnot : ¬ ∃ i : B, μ i = some s := by push Not; exact h
    simp only [hnot, ↓reduceDIte]

/-- A fixed-budget assignment only matches pairs `(i, s) ∈ E'` with `v_i(s) > 0`
(`main.tex:802`). -/
@[expose] def IsFixedBudgetAssignment (M : AssignmentMarket B S) (μ : B → Option S) : Prop :=
  IsAssignment μ ∧ ∀ i : B, ∀ s : S, μ i = some s → 0 < M.val i s

/-- Fixed-budget blocking pair `(i, s) ∈ E'` (`main.tex:802`):
`π_i(μ(i)) < π_i(s)` and `π_s(μ⁻¹(s)) < π_s(i)`. -/
@[expose] def IsFixedBudgetBlockingPair (M : AssignmentMarket B S) (μ : B → Option S)
    (i : B) (s : S) : Prop :=
  0 < M.val i s ∧
  M.fixedBuyerPayoff i (μ i) < M.fixedBuyerPayoff i (some s) ∧
  M.fixedSellerPayoff s (sellerPartner μ s) < M.fixedSellerPayoff s (some i)

/-- Fixed-budget stability (`main.tex:802`): a valid fixed-budget assignment with no fixed-budget
blocking pairs. -/
@[expose] def IsFixedBudgetStable (M : AssignmentMarket B S) (μ : B → Option S) : Prop :=
  M.IsFixedBudgetAssignment μ ∧ ∀ i : B, ∀ s : S, ¬ M.IsFixedBudgetBlockingPair μ i s

/-- Total welfare in the fixed-budget model: sum of all buyer payoffs and all seller payoffs. -/
noncomputable def fixedBudgetWelfare [Fintype B] [Fintype S] (M : AssignmentMarket B S)
    (μ : B → Option S) : ℤ :=
  ∑ i : B, M.fixedBuyerPayoff i (μ i) + ∑ s : S, M.fixedSellerPayoff s (sellerPartner μ s)

/-- For any fixed-budget assignment `μ`, the sum of buyer and seller fixed-budget payoffs equals
the gains-from-trade social welfare `∑_i (v_i(μ(i)) - r_{μ(i)})` (`main.tex:1562`). -/
theorem fixedBudgetWelfare_eq_socialWelfare [Fintype B] [Fintype S] (M : AssignmentMarket B S)
    {μ : B → Option S} (hμ : M.IsFixedBudgetAssignment μ) :
    M.fixedBudgetWelfare μ = M.socialWelfare μ := by
  classical
  have hS : ∑ s : S, M.fixedSellerPayoff s (sellerPartner μ s) =
      ∑ i : B, match μ i with
        | none => (0 : ℤ)
        | some s => (M.budget i : ℤ) - (M.reserve s : ℤ) := by
    have hL : ∑ s : S, M.fixedSellerPayoff s (sellerPartner μ s) =
        ∑ s : S, ∑ i : B, if μ i = some s then (M.budget i : ℤ) - (M.reserve s : ℤ) else 0 := by
      refine Finset.sum_congr rfl fun s _ => ?_
      cases hsp : sellerPartner μ s with
      | none =>
        have hunm := sellerPartner_eq_none_iff.mp hsp
        simp only [fixedSellerPayoff]
        symm
        exact Finset.sum_eq_zero fun i _ => ite_eq_right (hunm i)
      | some i₀ =>
        have hi₀ : μ i₀ = some s := (sellerPartner_eq_some_iff hμ.1).mp hsp
        have hpos : 0 < M.val i₀ s := hμ.2 i₀ s hi₀
        simp only [fixedSellerPayoff, hpos, ↓reduceIte]
        rw [Finset.sum_eq_single i₀]
        · simp [hi₀]
        · intro i _ hne
          exact ite_eq_right fun h => hne (hμ.1 i i₀ s h hi₀)
        · intro hmem
          exact False.elim (hmem (Finset.mem_univ i₀))
    have hR : ∑ i : B, (match μ i with
          | none => (0 : ℤ)
          | some s => (M.budget i : ℤ) - (M.reserve s : ℤ)) =
        ∑ i : B, ∑ s : S, if μ i = some s then (M.budget i : ℤ) - (M.reserve s : ℤ) else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      cases h : μ i with
      | none =>
        symm
        exact Finset.sum_eq_zero fun s _ => ite_eq_right (by simp)
      | some s₀ =>
        rw [Finset.sum_eq_single s₀]
        · simp
        · intro s _ hne
          exact ite_eq_right (by simp [hne.symm])
        · intro hmem
          exact False.elim (hmem (Finset.mem_univ s₀))
    rw [hL, hR, Finset.sum_comm]
  unfold fixedBudgetWelfare
  rw [socialWelfare_eq_sum_val_sub_sum_reserve, ← Finset.sum_sub_distrib]
  rw [hS, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases h : μ i with
  | none => simp [fixedBuyerPayoff]
  | some s =>
    have hpos : 0 < M.val i s := hμ.2 i s h
    simp only [fixedBuyerPayoff, hpos, ↓reduceIte, itemVal_some, itemReserve_some]
    ring

end AssignmentMarket

/-! ### Section 2: Paper's Section 5.2 Gadgets, Lemmas 4 & 7, and Cubic-MIS Reduction -/

/-- The three buyers `{ε_u, ζ_u, θ_u}` in a vertex gadget `G'_u` (Table 2, `main.tex:860-870`). -/
inductive VertexBuyer where
  /-- Gate buyer `ε_u` (budget `8`). -/
  | eps
  /-- Buyer `ζ_u` (budget `6`). -/
  | zeta
  /-- Buyer `θ_u` (budget `8`). -/
  | theta
deriving DecidableEq

/-- The three sellers `{κ_u, λ_u, ξ_u}` in a vertex gadget `G'_u` (Table 2). -/
inductive VertexSeller where
  /-- Seller `κ_u` (reserve `2`). -/
  | kappa
  /-- Seller `λ_u` (reserve `7`). -/
  | lam
  /-- Seller `ξ_u` (reserve `1`). -/
  | xi
deriving DecidableEq

/-- The three buyers `{β_e, γ_e, δ_e}` in an edge gadget `G'_e` (Table 1, `main.tex:832-846`). -/
inductive EdgeBuyer where
  /-- Buyer `β_e` (budget `9`). -/
  | beta
  /-- Buyer `γ_e` (budget `7`). -/
  | gamma
  /-- Buyer `δ_e` (budget `9`). -/
  | delta
deriving DecidableEq

/-- The three sellers `{α^u_e, η_e, α^{u'}_e}` in an edge gadget `G'_e` (Table 1). -/
inductive EdgeSeller where
  /-- First endpoint gate seller `α^u_e` (reserve `5`). -/
  | alphaU
  /-- Internal seller `η_e` (reserve `8`). -/
  | eta
  /-- Second endpoint gate seller `α^{u'}_e` (reserve `1`). -/
  | alphaV
deriving DecidableEq

instance : Fintype VertexBuyer := ⟨{.eps, .zeta, .theta}, fun x => by cases x <;> simp⟩
instance : Fintype VertexSeller := ⟨{.kappa, .lam, .xi}, fun x => by cases x <;> simp⟩
instance : Fintype EdgeBuyer := ⟨{.beta, .gamma, .delta}, fun x => by cases x <;> simp⟩
instance : Fintype EdgeSeller := ⟨{.alphaU, .eta, .alphaV}, fun x => by cases x <;> simp⟩

private theorem sum_vertexBuyer (f : VertexBuyer → ℤ) :
    ∑ x : VertexBuyer, f x = f .eps + f .zeta + f .theta := by
  change Finset.sum ({VertexBuyer.eps, .zeta, .theta} : Finset VertexBuyer) f = _; simp [add_assoc]

private theorem sum_vertexSeller (f : VertexSeller → ℤ) :
    ∑ x : VertexSeller, f x = f .kappa + f .lam + f .xi := by
  change Finset.sum ({VertexSeller.kappa, .lam, .xi} : Finset VertexSeller) f = _; simp [add_assoc]

private theorem sum_edgeBuyer (f : EdgeBuyer → ℤ) :
    ∑ x : EdgeBuyer, f x = f .beta + f .gamma + f .delta := by
  change Finset.sum ({EdgeBuyer.beta, .gamma, .delta} : Finset EdgeBuyer) f = _; simp [add_assoc]

private theorem sum_edgeSeller (f : EdgeSeller → ℤ) :
    ∑ x : EdgeSeller, f x = f .alphaU + f .eta + f .alphaV := by
  change Finset.sum ({EdgeSeller.alphaU, .eta, .alphaV} : Finset EdgeSeller) f = _; simp [add_assoc]

/-- Valuation matrix of the standalone edge gadget `G'_e` (Table 1, `main.tex:832-846`)
parameterized by `m = |E|`. -/
@[expose] def paperEdgeGadgetVal (m : ℕ) : EdgeBuyer → EdgeSeller → ℕ
  | .beta, .alphaU => 0
  | .beta, .eta => 2 * m ^ 2 + 12
  | .beta, .alphaV => 2 * m ^ 2 + 11
  | .gamma, .alphaU => 2 * m ^ 2 + 12
  | .gamma, .eta => 0
  | .gamma, .alphaV => 2 * m ^ 2 + 13
  | .delta, .alphaU => 2 * m ^ 2 + 16
  | .delta, .eta => 2 * m ^ 2 + 18
  | .delta, .alphaV => 0

theorem paperEdgeGadgetVal_beta (m : ℕ) (s : EdgeSeller) :
    paperEdgeGadgetVal m .beta s =
      match s with | .alphaU => 0 | .eta => 2 * m ^ 2 + 12 | .alphaV => 2 * m ^ 2 + 11 := by
  cases s <;> rfl

theorem paperEdgeGadgetVal_gamma (m : ℕ) (s : EdgeSeller) :
    paperEdgeGadgetVal m .gamma s =
      match s with | .alphaU => 2 * m ^ 2 + 12 | .eta => 0 | .alphaV => 2 * m ^ 2 + 13 := by
  cases s <;> rfl

theorem paperEdgeGadgetVal_delta (m : ℕ) (s : EdgeSeller) :
    paperEdgeGadgetVal m .delta s =
      match s with | .alphaU => 2 * m ^ 2 + 16 | .eta => 2 * m ^ 2 + 18 | .alphaV => 0 := by
  cases s <;> rfl

/-- Standalone edge gadget `G'_e` as an `AssignmentMarket` (Table 1, `main.tex:832-846`). -/
@[expose] def paperEdgeGadgetMarket (m : ℕ) : AssignmentMarket EdgeBuyer EdgeSeller where
  val := paperEdgeGadgetVal m
  budget
    | .beta => 9
    | .gamma => 7
    | .delta => 9
  budget_pos b := by cases b <;> decide
  reserve
    | .alphaU => 5
    | .eta => 8
    | .alphaV => 1

theorem paperEdgeGadgetMarket_val (m : ℕ) (b : EdgeBuyer) (s : EdgeSeller) :
    (paperEdgeGadgetMarket m).val b s = paperEdgeGadgetVal m b s := rfl

theorem paperEdgeGadgetMarket_budget (m : ℕ) (b : EdgeBuyer) :
    (paperEdgeGadgetMarket m).budget b =
      match b with | .beta => 9 | .gamma => 7 | .delta => 9 := by cases b <;> rfl

theorem paperEdgeGadgetMarket_reserve (m : ℕ) (s : EdgeSeller) :
    (paperEdgeGadgetMarket m).reserve s =
      match s with | .alphaU => 5 | .eta => 8 | .alphaV => 1 := by cases s <;> rfl

/-- Canonical first endpoint `u` of an undirected edge `e : G.edgeSet`. -/
noncomputable def edgeU {V : Type u} {G : SimpleGraph V} (e : G.edgeSet) : V :=
  e.1.out.1

/-- Canonical second endpoint `u'` of an undirected edge `e : G.edgeSet`. -/
noncomputable def edgeV {V : Type u} {G : SimpleGraph V} (e : G.edgeSet) : V :=
  e.1.out.2

theorem edgeU_adj_edgeV {V : Type u} {G : SimpleGraph V} (e : G.edgeSet) :
    G.Adj (edgeU e) (edgeV e) := by
  have he : s(edgeU e, edgeV e) = e.1 := Quot.out_eq e.1
  have hmem : s(edgeU e, edgeV e) ∈ G.edgeSet := he ▸ e.2
  exact G.mem_edgeSet.mp hmem

theorem edgeU_ne_edgeV {V : Type u} {G : SimpleGraph V} (e : G.edgeSet) :
    edgeU e ≠ edgeV e :=
  G.ne_of_adj (edgeU_adj_edgeV e)

/-- Buyers in the Section 5.2 reduced market for a graph `G`: vertex-gadget buyers `V × {ε,ζ,θ}`
disjoint union edge-gadget buyers `E × {β,γ,δ}`. -/
abbrev PaperBuyer {V : Type u} (G : SimpleGraph V) : Type u :=
  (V × VertexBuyer) ⊕ (G.edgeSet × EdgeBuyer)

/-- Sellers in the Section 5.2 reduced market for a graph `G`: vertex-gadget sellers `V × {κ,λ,ξ}`
disjoint union edge-gadget sellers `E × {α^u,η,α^{u'}}`. -/
abbrev PaperSeller {V : Type u} (G : SimpleGraph V) : Type u :=
  (V × VertexSeller) ⊕ (G.edgeSet × EdgeSeller)

/-- The combined Section 5.2 market `G'` (Tables 1–2, `main.tex:832-871`) for a finite simple graph
`G`, using Table 2's cross-gadget valuation `v_{ε_u}(α^u_e) = |V| + 16`. -/
noncomputable def paperReducedMarket {V : Type u} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] : AssignmentMarket (PaperBuyer G) (PaperSeller G) := by
  classical
  let n : ℕ := Fintype.card V
  let m : ℕ := Fintype.card G.edgeSet
  exact {
    val := fun b s =>
      match b, s with
      | .inl (u, .eps), .inl (u', .lam) => if u = u' then n + 17 else 0
      | .inl (u, .eps), .inl (u', .xi) => if u = u' then n + 13 else 0
      | .inl (u, .eps), .inr (e, .alphaU) => if u = edgeU e then n + 16 else 0
      | .inl (u, .eps), .inr (e, .alphaV) => if u = edgeV e then n + 16 else 0
      | .inl (u, .zeta), .inl (u', .kappa) => if u = u' then n + 9 else 0
      | .inl (u, .zeta), .inl (u', .xi) => if u = u' then n + 10 else 0
      | .inl (u, .theta), .inl (u', .kappa) => if u = u' then n + 9 else 0
      | .inl (u, .theta), .inl (u', .lam) => if u = u' then n + 15 else 0
      | .inr (e, eb), .inr (e', es) => if e = e' then paperEdgeGadgetVal m eb es else 0
      | _, _ => 0
    budget := fun b =>
      match b with
      | .inl (_, .eps) => 8
      | .inl (_, .zeta) => 6
      | .inl (_, .theta) => 8
      | .inr (_, .beta) => 9
      | .inr (_, .gamma) => 7
      | .inr (_, .delta) => 9
    budget_pos := fun b => by
      rcases b with ⟨_, vb⟩ | ⟨_, eb⟩
      · cases vb <;> simp
      · cases eb <;> simp
    reserve := fun s =>
      match s with
      | .inl (_, .kappa) => 2
      | .inl (_, .lam) => 7
      | .inl (_, .xi) => 1
      | .inr (_, .alphaU) => 5
      | .inr (_, .eta) => 8
      | .inr (_, .alphaV) => 1
  }

theorem paperReducedMarket_budget_inl {V : Type u} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (u : V) (vb : VertexBuyer) :
    (paperReducedMarket G).budget (.inl (u, vb)) =
      match vb with | .eps => 8 | .zeta => 6 | .theta => 8 := by
  cases vb <;> rfl

theorem paperReducedMarket_budget_inr {V : Type u} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (e : G.edgeSet) (eb : EdgeBuyer) :
    (paperReducedMarket G).budget (.inr (e, eb)) =
      match eb with | .beta => 9 | .gamma => 7 | .delta => 9 := by
  cases eb <;> rfl

theorem paperReducedMarket_reserve_inl {V : Type u} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (u : V) (vs : VertexSeller) :
    (paperReducedMarket G).reserve (.inl (u, vs)) =
      match vs with | .kappa => 2 | .lam => 7 | .xi => 1 := by
  cases vs <;> rfl

theorem paperReducedMarket_reserve_inr {V : Type u} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (e : G.edgeSet) (es : EdgeSeller) :
    (paperReducedMarket G).reserve (.inr (e, es)) =
      match es with | .alphaU => 5 | .eta => 8 | .alphaV => 1 := by
  cases es <;> rfl

theorem paperReducedMarket_val_diag {V : Type u} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (u : V) (e : G.edgeSet) :
    (paperReducedMarket G).val (.inl (u, .eps)) (.inl (u, .xi)) = Fintype.card V + 13 ∧
    (paperReducedMarket G).val (.inl (u, .zeta)) (.inl (u, .kappa)) = Fintype.card V + 9 ∧
    (paperReducedMarket G).val (.inl (u, .theta)) (.inl (u, .lam)) = Fintype.card V + 15 ∧
    (paperReducedMarket G).val (.inr (e, .beta)) (.inr (e, .alphaV)) =
      2 * (Fintype.card G.edgeSet) ^ 2 + 11 ∧
    (paperReducedMarket G).val (.inr (e, .gamma)) (.inr (e, .alphaU)) =
      2 * (Fintype.card G.edgeSet) ^ 2 + 12 ∧
    (paperReducedMarket G).val (.inr (e, .delta)) (.inr (e, .eta)) =
      2 * (Fintype.card G.edgeSet) ^ 2 + 18 := by
  simp [paperReducedMarket, paperEdgeGadgetVal]

theorem paperReducedMarket_val_le {V : Type u} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (b : PaperBuyer G) (s : PaperSeller G) :
    (paperReducedMarket G).val b s ≤
      match b, s with
      | .inl (_, .eps), .inl (_, .lam) => Fintype.card V + 17
      | .inl (_, .eps), .inl (_, .xi) => Fintype.card V + 13
      | .inl (_, .eps), .inr (_, .alphaU) => Fintype.card V + 16
      | .inl (_, .eps), .inr (_, .alphaV) => Fintype.card V + 16
      | .inl (_, .zeta), .inl (_, .kappa) => Fintype.card V + 9
      | .inl (_, .zeta), .inl (_, .xi) => Fintype.card V + 10
      | .inl (_, .theta), .inl (_, .kappa) => Fintype.card V + 9
      | .inl (_, .theta), .inl (_, .lam) => Fintype.card V + 15
      | .inr (_, eb), .inr (_, es) => paperEdgeGadgetVal (Fintype.card G.edgeSet) eb es
      | _, _ => 0 := by
  rcases b with ⟨u, vb⟩ | ⟨e, eb⟩ <;> rcases s with ⟨u', vs⟩ | ⟨e', es⟩
  · cases vb <;> cases vs <;> dsimp only [paperReducedMarket] <;> (try split_ifs) <;> omega
  · cases vb <;> cases es <;> dsimp only [paperReducedMarket] <;> (try split_ifs) <;> omega
  · cases eb <;> cases vs <;> dsimp only [paperReducedMarket] <;> omega
  · dsimp only [paperReducedMarket]
    split_ifs <;> omega

/-- Welfare contributed by edge gadget `G'_e` (`SW_e`, `main.tex:1495`): sum of fixed-budget
payoffs of `{β_e, γ_e, δ_e}` and `{α^u_e, η_e, α^{u'}_e}`. -/
noncomputable def edgeGadgetWelfare {V : Type u} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (μ : PaperBuyer G → Option (PaperSeller G)) (e : G.edgeSet) : ℤ :=
  ∑ eb : EdgeBuyer,
    (paperReducedMarket G).fixedBuyerPayoff (.inr (e, eb)) (μ (.inr (e, eb))) +
  ∑ es : EdgeSeller,
    (paperReducedMarket G).fixedSellerPayoff (.inr (e, es))
      (AssignmentMarket.sellerPartner μ (.inr (e, es)))

/-- Welfare contributed by vertex gadget `G'_u` (`main.tex:1615`): sum of fixed-budget payoffs of
`{ε_u, ζ_u, θ_u}` and `{κ_u, λ_u, ξ_u}`. -/
noncomputable def vertexGadgetWelfare {V : Type u} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (μ : PaperBuyer G → Option (PaperSeller G)) (u : V) : ℤ :=
  ∑ vb : VertexBuyer,
    (paperReducedMarket G).fixedBuyerPayoff (.inl (u, vb)) (μ (.inl (u, vb))) +
  ∑ vs : VertexSeller,
    (paperReducedMarket G).fixedSellerPayoff (.inl (u, vs))
      (AssignmentMarket.sellerPartner μ (.inl (u, vs)))

/-- Total fixed-budget welfare decomposes cleanly as the sum of all vertex-gadget and
edge-gadget welfares. -/
theorem fixedBudgetWelfare_paperReducedMarket {V : Type u} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (μ : PaperBuyer G → Option (PaperSeller G)) :
    (paperReducedMarket G).fixedBudgetWelfare μ =
      ∑ u : V, vertexGadgetWelfare G μ u + ∑ e : G.edgeSet, edgeGadgetWelfare G μ e := by
  unfold AssignmentMarket.fixedBudgetWelfare vertexGadgetWelfare edgeGadgetWelfare
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type,
      Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_add_distrib, Finset.sum_add_distrib]
  ring

/-! #### Lemma 7 (`lem:match-conditions`, `main.tex:1539-1556`) -/

/-- **Lemma 7, part (1) (`lem:match-conditions`, `main.tex:1543`)**: under the solid matching
`μ(β_e) = η_e`, `μ(γ_e) = α^{u'}_e`, `μ(δ_e) = α^u_e`, no fixed-budget blocking pair involves any
buyer in `{β_e, γ_e, δ_e}` or any seller in `{α^u_e, η_e}`. -/
theorem paperEdgeGadget_solid_no_blocking {V : Type u} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] {μ : PaperBuyer G → Option (PaperSeller G)}
    (hμ : AssignmentMarket.IsAssignment μ) (e : G.edgeSet)
    (hβ : μ (.inr (e, .beta)) = some (.inr (e, .eta)))
    (hγ : μ (.inr (e, .gamma)) = some (.inr (e, .alphaV)))
    (hδ : μ (.inr (e, .delta)) = some (.inr (e, .alphaU))) :
    (∀ eb : EdgeBuyer, ∀ s : PaperSeller G,
      ¬ (paperReducedMarket G).IsFixedBudgetBlockingPair μ (.inr (e, eb)) s) ∧
    (∀ b : PaperBuyer G,
      ¬ (paperReducedMarket G).IsFixedBudgetBlockingPair μ b (.inr (e, .alphaU))) ∧
    (∀ b : PaperBuyer G,
      ¬ (paperReducedMarket G).IsFixedBudgetBlockingPair μ b (.inr (e, .eta))) := by
  classical
  have hsp_eta : AssignmentMarket.sellerPartner μ (.inr (e, .eta)) = some (.inr (e, .beta)) :=
    (AssignmentMarket.sellerPartner_eq_some_iff hμ).mpr hβ
  have hsp_aU : AssignmentMarket.sellerPartner μ (.inr (e, .alphaU)) = some (.inr (e, .delta)) :=
    (AssignmentMarket.sellerPartner_eq_some_iff hμ).mpr hδ
  refine ⟨?_, ?_, ?_⟩
  · intro eb s ⟨hpos, hbp, hsp⟩
    cases eb with
    | beta =>
      rcases s with ⟨u, vs⟩ | ⟨e', es⟩
      · simp [paperReducedMarket] at hpos
      · by_cases heq : e = e'
        · subst heq
          cases es <;> simp [paperReducedMarket, paperEdgeGadgetVal,
            AssignmentMarket.fixedBuyerPayoff, hβ] at hpos hbp
        · simp [paperReducedMarket, heq] at hpos
    | gamma =>
      rcases s with ⟨u, vs⟩ | ⟨e', es⟩
      · simp [paperReducedMarket] at hpos
      · by_cases heq : e = e'
        · subst heq
          cases es <;> simp [paperReducedMarket, paperEdgeGadgetVal,
            AssignmentMarket.fixedBuyerPayoff, hγ] at hpos hbp
        · simp [paperReducedMarket, heq] at hpos
    | delta =>
      rcases s with ⟨u, vs⟩ | ⟨e', es⟩
      · simp [paperReducedMarket] at hpos
      · by_cases heq : e = e'
        · subst heq
          cases es with
          | alphaU => simp [hδ] at hbp
          | eta =>
            simp [paperReducedMarket, paperEdgeGadgetVal,
              AssignmentMarket.fixedSellerPayoff, hsp_eta] at hsp
          | alphaV => simp [paperReducedMarket, paperEdgeGadgetVal] at hpos
        · simp [paperReducedMarket, heq] at hpos
  · intro b ⟨hpos, _, hsp⟩
    rcases b with ⟨u, vb⟩ | ⟨e', eb⟩
    · cases vb with
      | eps =>
        by_cases hu : u = edgeU e
        · simp [paperReducedMarket, paperEdgeGadgetVal,
            AssignmentMarket.fixedSellerPayoff, hsp_aU, hu] at hsp
        · simp [paperReducedMarket, hu] at hpos
      | zeta => simp [paperReducedMarket] at hpos
      | theta => simp [paperReducedMarket] at hpos
    · by_cases heq : e' = e
      · subst heq
        cases eb <;> simp [paperReducedMarket, paperEdgeGadgetVal,
          AssignmentMarket.fixedSellerPayoff, hsp_aU] at hpos hsp
      · simp [paperReducedMarket, heq] at hpos
  · intro b ⟨hpos, _, hsp⟩
    rcases b with ⟨u, vb⟩ | ⟨e', eb⟩
    · cases vb <;> simp [paperReducedMarket] at hpos
    · by_cases heq : e' = e
      · subst heq
        cases eb <;> simp [paperReducedMarket, paperEdgeGadgetVal,
          AssignmentMarket.fixedSellerPayoff, hsp_eta] at hpos hsp
      · simp [paperReducedMarket, heq] at hpos

/-- **Lemma 7, part (2) (`lem:match-conditions`, `main.tex:1544`)**: under the dashed matching
`μ(β_e) = α^{u'}_e`, `μ(γ_e) = α^u_e`, `μ(δ_e) = η_e`, no fixed-budget blocking pair involves any
buyer in `{β_e, γ_e, δ_e}` or any seller in `{α^{u'}_e, η_e}`. -/
theorem paperEdgeGadget_dashed_no_blocking {V : Type u} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] {μ : PaperBuyer G → Option (PaperSeller G)}
    (hμ : AssignmentMarket.IsAssignment μ) (e : G.edgeSet)
    (hβ : μ (.inr (e, .beta)) = some (.inr (e, .alphaV)))
    (hγ : μ (.inr (e, .gamma)) = some (.inr (e, .alphaU)))
    (hδ : μ (.inr (e, .delta)) = some (.inr (e, .eta))) :
    (∀ eb : EdgeBuyer, ∀ s : PaperSeller G,
      ¬ (paperReducedMarket G).IsFixedBudgetBlockingPair μ (.inr (e, eb)) s) ∧
    (∀ b : PaperBuyer G,
      ¬ (paperReducedMarket G).IsFixedBudgetBlockingPair μ b (.inr (e, .alphaV))) ∧
    (∀ b : PaperBuyer G,
      ¬ (paperReducedMarket G).IsFixedBudgetBlockingPair μ b (.inr (e, .eta))) := by
  classical
  have hsp_eta : AssignmentMarket.sellerPartner μ (.inr (e, .eta)) = some (.inr (e, .delta)) :=
    (AssignmentMarket.sellerPartner_eq_some_iff hμ).mpr hδ
  have hsp_aV : AssignmentMarket.sellerPartner μ (.inr (e, .alphaV)) = some (.inr (e, .beta)) :=
    (AssignmentMarket.sellerPartner_eq_some_iff hμ).mpr hβ
  refine ⟨?_, ?_, ?_⟩
  · intro eb s ⟨hpos, hbp, hsp⟩
    cases eb with
    | beta =>
      rcases s with ⟨u, vs⟩ | ⟨e', es⟩
      · simp [paperReducedMarket] at hpos
      · by_cases heq : e = e'
        · subst heq
          cases es with
          | alphaU => simp [paperReducedMarket, paperEdgeGadgetVal] at hpos
          | eta =>
            simp [paperReducedMarket, paperEdgeGadgetVal,
              AssignmentMarket.fixedSellerPayoff, hsp_eta] at hsp
          | alphaV => simp [hβ] at hbp
        · simp [paperReducedMarket, heq] at hpos
    | gamma =>
      rcases s with ⟨u, vs⟩ | ⟨e', es⟩
      · simp [paperReducedMarket] at hpos
      · by_cases heq : e = e'
        · subst heq
          cases es with
          | alphaU => simp [hγ] at hbp
          | eta => simp [paperReducedMarket, paperEdgeGadgetVal] at hpos
          | alphaV =>
            simp [paperReducedMarket, paperEdgeGadgetVal,
              AssignmentMarket.fixedSellerPayoff, hsp_aV] at hsp
        · simp [paperReducedMarket, heq] at hpos
    | delta =>
      rcases s with ⟨u, vs⟩ | ⟨e', es⟩
      · simp [paperReducedMarket] at hpos
      · by_cases heq : e = e'
        · subst heq
          cases es <;> simp [paperReducedMarket, paperEdgeGadgetVal,
            AssignmentMarket.fixedBuyerPayoff, hδ] at hpos hbp
        · simp [paperReducedMarket, heq] at hpos
  · intro b ⟨hpos, _, hsp⟩
    rcases b with ⟨u, vb⟩ | ⟨e', eb⟩
    · cases vb with
      | eps =>
        by_cases hu : u = edgeV e
        · simp [paperReducedMarket, paperEdgeGadgetVal,
            AssignmentMarket.fixedSellerPayoff, hsp_aV, hu] at hsp
        · simp [paperReducedMarket, hu] at hpos
      | zeta => simp [paperReducedMarket] at hpos
      | theta => simp [paperReducedMarket] at hpos
    · by_cases heq : e' = e
      · subst heq
        cases eb <;> simp [paperReducedMarket, paperEdgeGadgetVal,
          AssignmentMarket.fixedSellerPayoff, hsp_aV] at hpos hsp
      · simp [paperReducedMarket, heq] at hpos
  · intro b ⟨hpos, _, hsp⟩
    rcases b with ⟨u, vb⟩ | ⟨e', eb⟩
    · cases vb <;> simp [paperReducedMarket] at hpos
    · by_cases heq : e' = e
      · subst heq
        cases eb <;> simp [paperReducedMarket, paperEdgeGadgetVal,
          AssignmentMarket.fixedSellerPayoff, hsp_eta] at hpos hsp
      · simp [paperReducedMarket, heq] at hpos

/-! #### Lemma 4 (`lem:match-welfare`, `main.tex:877-880`, `1493-1534`) -/

/-- Individual payoff bounds for the six agents of edge gadget `G'_e`. -/
private theorem edgeGadget_agent_bounds {V : Type u} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] {μ : PaperBuyer G → Option (PaperSeller G)} (e : G.edgeSet) :
    let M := paperReducedMarket G
    let m : ℤ := Fintype.card G.edgeSet
    (M.fixedBuyerPayoff (.inr (e, .beta)) (μ (.inr (e, .beta))) ≤ 2 * m ^ 2 + 3) ∧
    (M.fixedBuyerPayoff (.inr (e, .gamma)) (μ (.inr (e, .gamma))) ≤ 2 * m ^ 2 + 6) ∧
    (M.fixedBuyerPayoff (.inr (e, .delta)) (μ (.inr (e, .delta))) ≤ 2 * m ^ 2 + 9) ∧
    (M.fixedSellerPayoff (.inr (e, .alphaU))
      (AssignmentMarket.sellerPartner μ (.inr (e, .alphaU))) ≤ 4) ∧
    (M.fixedSellerPayoff (.inr (e, .eta))
      (AssignmentMarket.sellerPartner μ (.inr (e, .eta))) ≤ 1) ∧
    (M.fixedSellerPayoff (.inr (e, .alphaV))
      (AssignmentMarket.sellerPartner μ (.inr (e, .alphaV))) ≤ 8) := by
  classical
  intro M m
  have h1 : M.fixedBuyerPayoff (.inr (e, .beta)) (μ (.inr (e, .beta))) ≤ 2 * m ^ 2 + 3 := by
    cases μ (.inr (e, .beta)) with
    | none => simp only [AssignmentMarket.fixedBuyerPayoff]; positivity
    | some s =>
      rcases s with ⟨u, vs⟩ | ⟨e', es⟩
      · simp only [M, paperReducedMarket, AssignmentMarket.fixedBuyerPayoff, lt_self_iff_false,
          ↓reduceIte]; positivity
      · by_cases he : e = e'
        · subst he; cases es <;> simp [M, m, paperReducedMarket, paperEdgeGadgetVal,
            AssignmentMarket.fixedBuyerPayoff] <;> nlinarith
        · simp only [M, paperReducedMarket, AssignmentMarket.fixedBuyerPayoff, he, ↓reduceIte,
            lt_self_iff_false]; positivity
  have h2 : M.fixedBuyerPayoff (.inr (e, .gamma)) (μ (.inr (e, .gamma))) ≤ 2 * m ^ 2 + 6 := by
    cases μ (.inr (e, .gamma)) with
    | none => simp only [AssignmentMarket.fixedBuyerPayoff]; positivity
    | some s =>
      rcases s with ⟨u, vs⟩ | ⟨e', es⟩
      · simp only [M, paperReducedMarket, AssignmentMarket.fixedBuyerPayoff, lt_self_iff_false,
          ↓reduceIte]; positivity
      · by_cases he : e = e'
        · subst he; cases es <;> simp [M, m, paperReducedMarket, paperEdgeGadgetVal,
            AssignmentMarket.fixedBuyerPayoff] <;> nlinarith
        · simp only [M, paperReducedMarket, AssignmentMarket.fixedBuyerPayoff, he, ↓reduceIte,
            lt_self_iff_false]; positivity
  have h3 : M.fixedBuyerPayoff (.inr (e, .delta)) (μ (.inr (e, .delta))) ≤ 2 * m ^ 2 + 9 := by
    cases μ (.inr (e, .delta)) with
    | none => simp only [AssignmentMarket.fixedBuyerPayoff]; positivity
    | some s =>
      rcases s with ⟨u, vs⟩ | ⟨e', es⟩
      · simp only [M, paperReducedMarket, AssignmentMarket.fixedBuyerPayoff, lt_self_iff_false,
          ↓reduceIte]; positivity
      · by_cases he : e = e'
        · subst he; cases es <;> simp [M, m, paperReducedMarket, paperEdgeGadgetVal,
            AssignmentMarket.fixedBuyerPayoff] <;> nlinarith
        · simp only [M, paperReducedMarket, AssignmentMarket.fixedBuyerPayoff, he, ↓reduceIte,
            lt_self_iff_false]; positivity
  have h4 : M.fixedSellerPayoff (.inr (e, .alphaU))
      (AssignmentMarket.sellerPartner μ (.inr (e, .alphaU))) ≤ 4 := by
    cases AssignmentMarket.sellerPartner μ (.inr (e, .alphaU)) with
    | none => simp [AssignmentMarket.fixedSellerPayoff]
    | some b =>
      rcases b with ⟨u, vb⟩ | ⟨e', eb⟩
      · cases vb <;> simp [M, paperReducedMarket, AssignmentMarket.fixedSellerPayoff]
        split_ifs <;> omega
      · by_cases he : e' = e
        · subst he; cases eb <;> simp [M, paperReducedMarket, paperEdgeGadgetVal,
            AssignmentMarket.fixedSellerPayoff]
        · simp [M, paperReducedMarket, AssignmentMarket.fixedSellerPayoff, he]
  have h5 : M.fixedSellerPayoff (.inr (e, .eta))
      (AssignmentMarket.sellerPartner μ (.inr (e, .eta))) ≤ 1 := by
    cases AssignmentMarket.sellerPartner μ (.inr (e, .eta)) with
    | none => simp [AssignmentMarket.fixedSellerPayoff]
    | some b =>
      rcases b with ⟨u, vb⟩ | ⟨e', eb⟩
      · cases vb <;> simp [M, paperReducedMarket, AssignmentMarket.fixedSellerPayoff]
      · by_cases he : e' = e
        · subst he; cases eb <;> simp [M, paperReducedMarket, paperEdgeGadgetVal,
            AssignmentMarket.fixedSellerPayoff]
        · simp [M, paperReducedMarket, AssignmentMarket.fixedSellerPayoff, he]
  have h6 : M.fixedSellerPayoff (.inr (e, .alphaV))
      (AssignmentMarket.sellerPartner μ (.inr (e, .alphaV))) ≤ 8 := by
    cases AssignmentMarket.sellerPartner μ (.inr (e, .alphaV)) with
    | none => simp [AssignmentMarket.fixedSellerPayoff]
    | some b =>
      rcases b with ⟨u, vb⟩ | ⟨e', eb⟩
      · cases vb <;> simp [M, paperReducedMarket, AssignmentMarket.fixedSellerPayoff]
        split_ifs <;> omega
      · by_cases he : e' = e
        · subst he; cases eb <;> simp [M, paperReducedMarket, paperEdgeGadgetVal,
            AssignmentMarket.fixedSellerPayoff]
        · simp [M, paperReducedMarket, AssignmentMarket.fixedSellerPayoff, he]
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- Single edge-gadget upper bound `SW_e ≤ 6|E|^2 + 27` (`main.tex:1498`). -/
theorem paperEdgeGadget_welfare_le_single {V : Type u} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] {μ : PaperBuyer G → Option (PaperSeller G)}
    (hμ : (paperReducedMarket G).IsFixedBudgetAssignment μ) (e : G.edgeSet) :
    edgeGadgetWelfare G μ e ≤ 6 * (Fintype.card G.edgeSet : ℤ) ^ 2 + 27 := by
  classical
  have hm1 : (1 : ℤ) ≤ (Fintype.card G.edgeSet : ℤ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨e⟩
  unfold edgeGadgetWelfare
  rw [sum_edgeBuyer, sum_edgeSeller]
  obtain ⟨hb, hg, hd, haU, heta, haV⟩ := edgeGadget_agent_bounds G (μ := μ) e
  have hβ_cases : μ (.inr (e, .beta)) = none ∨
      μ (.inr (e, .beta)) = some (.inr (e, .eta)) ∨
      μ (.inr (e, .beta)) = some (.inr (e, .alphaV)) := by
    cases h : μ (.inr (e, .beta)) with
    | none => exact Or.inl rfl
    | some s =>
      have hpos := hμ.2 _ _ h
      rcases s with ⟨u, vs⟩ | ⟨e', es⟩
      · simp [paperReducedMarket] at hpos
      · by_cases he : e = e'
        · subst he; cases es
          · simp [paperReducedMarket, paperEdgeGadgetVal] at hpos
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        · simp [paperReducedMarket, he] at hpos
  have hγ_cases : μ (.inr (e, .gamma)) = none ∨
      μ (.inr (e, .gamma)) = some (.inr (e, .alphaU)) ∨
      μ (.inr (e, .gamma)) = some (.inr (e, .alphaV)) := by
    cases h : μ (.inr (e, .gamma)) with
    | none => exact Or.inl rfl
    | some s =>
      have hpos := hμ.2 _ _ h
      rcases s with ⟨u, vs⟩ | ⟨e', es⟩
      · simp [paperReducedMarket] at hpos
      · by_cases he : e = e'
        · subst he; cases es
          · exact Or.inr (Or.inl rfl)
          · simp [paperReducedMarket, paperEdgeGadgetVal] at hpos
          · exact Or.inr (Or.inr rfl)
        · simp [paperReducedMarket, he] at hpos
  have hδ_cases : μ (.inr (e, .delta)) = none ∨
      μ (.inr (e, .delta)) = some (.inr (e, .alphaU)) ∨
      μ (.inr (e, .delta)) = some (.inr (e, .eta)) := by
    cases h : μ (.inr (e, .delta)) with
    | none => exact Or.inl rfl
    | some s =>
      have hpos := hμ.2 _ _ h
      rcases s with ⟨u, vs⟩ | ⟨e', es⟩
      · simp [paperReducedMarket] at hpos
      · by_cases he : e = e'
        · subst he; cases es
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
          · simp [paperReducedMarket, paperEdgeGadgetVal] at hpos
        · simp [paperReducedMarket, he] at hpos
  rcases hβ_cases with hβ | hβ | hβ
  · have h0 : (paperReducedMarket G).fixedBuyerPayoff (.inr (e, .beta))
        (μ (.inr (e, .beta))) = 0 := by rw [hβ]; rfl
    nlinarith
  · rcases hγ_cases with hγ | hγ | hγ
    · have h0 : (paperReducedMarket G).fixedBuyerPayoff (.inr (e, .gamma))
          (μ (.inr (e, .gamma))) = 0 := by rw [hγ]; rfl
      nlinarith
    · rcases hδ_cases with hδ | hδ | hδ
      · have h0 : (paperReducedMarket G).fixedBuyerPayoff (.inr (e, .delta))
            (μ (.inr (e, .delta))) = 0 := by rw [hδ]; rfl
        nlinarith
      · have h := hμ.1 _ _ _ hγ hδ; cases h
      · have h := hμ.1 _ _ _ hβ hδ; cases h
    · rcases hδ_cases with hδ | hδ | hδ
      · have h0 : (paperReducedMarket G).fixedBuyerPayoff (.inr (e, .delta))
            (μ (.inr (e, .delta))) = 0 := by rw [hδ]; rfl
        nlinarith
      · have hs1 : AssignmentMarket.sellerPartner μ (.inr (e, .eta)) = some (.inr (e, .beta)) :=
          (AssignmentMarket.sellerPartner_eq_some_iff hμ.1).mpr hβ
        have hs2 : AssignmentMarket.sellerPartner μ (.inr (e, .alphaV)) = some (.inr (e, .gamma)) :=
          (AssignmentMarket.sellerPartner_eq_some_iff hμ.1).mpr hγ
        have hs3 : AssignmentMarket.sellerPartner μ (.inr (e, .alphaU)) = some (.inr (e, .delta)) :=
          (AssignmentMarket.sellerPartner_eq_some_iff hμ.1).mpr hδ
        simp [hβ, hγ, hδ, hs1, hs2, hs3, paperReducedMarket, paperEdgeGadgetVal,
          AssignmentMarket.fixedBuyerPayoff, AssignmentMarket.fixedSellerPayoff]
        linarith
      · have h := hμ.1 _ _ _ hβ hδ; cases h
  · rcases hγ_cases with hγ | hγ | hγ
    · have h0 : (paperReducedMarket G).fixedBuyerPayoff (.inr (e, .gamma))
          (μ (.inr (e, .gamma))) = 0 := by rw [hγ]; rfl
      nlinarith
    · rcases hδ_cases with hδ | hδ | hδ
      · have h0 : (paperReducedMarket G).fixedBuyerPayoff (.inr (e, .delta))
            (μ (.inr (e, .delta))) = 0 := by rw [hδ]; rfl
        nlinarith
      · have h := hμ.1 _ _ _ hγ hδ; cases h
      · have hs1 : AssignmentMarket.sellerPartner μ (.inr (e, .alphaV)) = some (.inr (e, .beta)) :=
          (AssignmentMarket.sellerPartner_eq_some_iff hμ.1).mpr hβ
        have hs2 : AssignmentMarket.sellerPartner μ (.inr (e, .alphaU)) = some (.inr (e, .gamma)) :=
          (AssignmentMarket.sellerPartner_eq_some_iff hμ.1).mpr hγ
        have hs3 : AssignmentMarket.sellerPartner μ (.inr (e, .eta)) = some (.inr (e, .delta)) :=
          (AssignmentMarket.sellerPartner_eq_some_iff hμ.1).mpr hδ
        simp [hβ, hγ, hδ, hs1, hs2, hs3, paperReducedMarket, paperEdgeGadgetVal,
          AssignmentMarket.fixedBuyerPayoff, AssignmentMarket.fixedSellerPayoff]
        linarith
    · have h := hμ.1 _ _ _ hβ hγ; cases h

/-- **Lemma 4, part (1) (`lem:match-welfare`, `main.tex:877-880`)**: the total edge-gadget welfare
is at most `|E| * (6 * |E|^2 + 27)`. -/
theorem paperEdgeGadget_welfare_le {V : Type u} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] {μ : PaperBuyer G → Option (PaperSeller G)}
    (hμ : (paperReducedMarket G).IsFixedBudgetAssignment μ) :
    ∑ e : G.edgeSet, edgeGadgetWelfare G μ e ≤
      (Fintype.card G.edgeSet : ℤ) * (6 * (Fintype.card G.edgeSet : ℤ) ^ 2 + 27) := by
  calc ∑ e : G.edgeSet, edgeGadgetWelfare G μ e
      ≤ ∑ _e : G.edgeSet, (6 * (Fintype.card G.edgeSet : ℤ) ^ 2 + 27) :=
        Finset.sum_le_sum fun e _ => paperEdgeGadget_welfare_le_single G hμ e
    _ = (Fintype.card G.edgeSet : ℤ) * (6 * (Fintype.card G.edgeSet : ℤ) ^ 2 + 27) := by
        simp

/-- Helper: in any `d`-regular finite simple graph, `d * |V| = 2 * |E|`. -/
theorem card_edgeSet_of_regular {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [Fintype G.edgeSet] {d : ℕ} (hreg : G.IsRegularOfDegree d) :
    d * Fintype.card V = 2 * Fintype.card G.edgeSet := by
  have hsum := G.sum_degrees_eq_twice_card_edges
  have hdeg : ∑ v : V, G.degree v = d * Fintype.card V := by
    simp [hreg.degree_eq, mul_comm]
  rw [hdeg] at hsum
  refine hsum.trans (congrArg (2 * ·) ?_)
  rw [SimpleGraph.edgeFinset, Set.toFinset_card]
  exact @Fintype.card_congr _ _ G.fintypeEdgeSet _ (Equiv.refl _)

/-- **Lemma 4, part (2) (`lem:match-welfare`, `main.tex:879-880, 1512-1534`)**: in a cubic graph
`G`, if `μ` is fixed-budget stable and some edge `e = (u, u')` has both
`π_{ε_u}(μ(ε_u)) < π_{ε_u}(α^u_e)` and `π_{ε_{u'}}(μ(ε_{u'})) < π_{ε_{u'}}(α^{u'}_e)`, then
`∑_e SW_e < |E| * (6|E|^2 + 27) - |V|`. -/
theorem paperEdgeGadget_welfare_lt_of_unsatisfied {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3) [Fintype G.edgeSet]
    {μ : PaperBuyer G → Option (PaperSeller G)}
    (hst : (paperReducedMarket G).IsFixedBudgetStable μ)
    (e : G.edgeSet)
    (hu : (paperReducedMarket G).fixedBuyerPayoff (.inl (edgeU e, .eps))
        (μ (.inl (edgeU e, .eps))) <
      (paperReducedMarket G).fixedBuyerPayoff (.inl (edgeU e, .eps))
        (some (.inr (e, .alphaU))))
    (hv : (paperReducedMarket G).fixedBuyerPayoff (.inl (edgeV e, .eps))
        (μ (.inl (edgeV e, .eps))) <
      (paperReducedMarket G).fixedBuyerPayoff (.inl (edgeV e, .eps))
        (some (.inr (e, .alphaV)))) :
    ∑ e' : G.edgeSet, edgeGadgetWelfare G μ e' <
      (Fintype.card G.edgeSet : ℤ) * (6 * (Fintype.card G.edgeSet : ℤ) ^ 2 + 27) -
        (Fintype.card V : ℤ) := by
  classical
  have hhand : 3 * Fintype.card V = 2 * Fintype.card G.edgeSet := card_edgeSet_of_regular G hreg
  have hαU_ge : (3 : ℤ) ≤ (paperReducedMarket G).fixedSellerPayoff (.inr (e, .alphaU))
      (AssignmentMarket.sellerPartner μ (.inr (e, .alphaU))) := by
    have hno := hst.2 (.inl (edgeU e, .eps)) (.inr (e, .alphaU))
    have hpos : 0 < (paperReducedMarket G).val (.inl (edgeU e, .eps)) (.inr (e, .alphaU)) := by
      simp [paperReducedMarket]
    have hpay : (paperReducedMarket G).fixedSellerPayoff (.inr (e, .alphaU))
        (some (.inl (edgeU e, .eps))) = 3 := by
      simp [paperReducedMarket, AssignmentMarket.fixedSellerPayoff]
    rw [← hpay]
    by_contra hlt; push Not at hlt
    exact hno ⟨hpos, hu, hlt⟩
  have hδ : μ (.inr (e, .delta)) = some (.inr (e, .alphaU)) := by
    cases hsp : AssignmentMarket.sellerPartner μ (.inr (e, .alphaU)) with
    | none => simp [hsp, AssignmentMarket.fixedSellerPayoff] at hαU_ge
    | some b =>
      have hb : μ b = some (.inr (e, .alphaU)) :=
        (AssignmentMarket.sellerPartner_eq_some_iff hst.1.1).mp hsp
      have hpos := hst.1.2 b _ hb
      rcases b with ⟨u, vb⟩ | ⟨e', eb⟩
      · cases vb with
        | eps =>
          have hue : u = edgeU e := by
            by_contra hne; simp [paperReducedMarket, hne] at hpos
          subst hue; rw [hb] at hu; exact absurd hu (lt_irrefl _)
        | zeta => simp [paperReducedMarket] at hpos
        | theta => simp [paperReducedMarket] at hpos
      · have heq : e' = e := by
          by_contra hne; simp [paperReducedMarket, hne] at hpos
        subst heq
        cases eb with
        | beta => simp [paperReducedMarket, paperEdgeGadgetVal] at hpos
        | gamma =>
          simp [hsp, paperReducedMarket, paperEdgeGadgetVal,
            AssignmentMarket.fixedSellerPayoff] at hαU_ge
        | delta => exact hb
  have hαV_ge : (7 : ℤ) ≤ (paperReducedMarket G).fixedSellerPayoff (.inr (e, .alphaV))
      (AssignmentMarket.sellerPartner μ (.inr (e, .alphaV))) := by
    have hno := hst.2 (.inl (edgeV e, .eps)) (.inr (e, .alphaV))
    have hpos : 0 < (paperReducedMarket G).val (.inl (edgeV e, .eps)) (.inr (e, .alphaV)) := by
      simp [paperReducedMarket]
    have hpay : (paperReducedMarket G).fixedSellerPayoff (.inr (e, .alphaV))
        (some (.inl (edgeV e, .eps))) = 7 := by
      simp [paperReducedMarket, AssignmentMarket.fixedSellerPayoff]
    rw [← hpay]
    by_contra hlt; push Not at hlt
    exact hno ⟨hpos, hv, hlt⟩
  have hβ : μ (.inr (e, .beta)) = some (.inr (e, .alphaV)) := by
    cases hsp : AssignmentMarket.sellerPartner μ (.inr (e, .alphaV)) with
    | none => simp [hsp, AssignmentMarket.fixedSellerPayoff] at hαV_ge
    | some b =>
      have hb : μ b = some (.inr (e, .alphaV)) :=
        (AssignmentMarket.sellerPartner_eq_some_iff hst.1.1).mp hsp
      have hpos := hst.1.2 b _ hb
      rcases b with ⟨u, vb⟩ | ⟨e', eb⟩
      · cases vb with
        | eps =>
          have hve : u = edgeV e := by
            by_contra hne; simp [paperReducedMarket, hne] at hpos
          subst hve; rw [hb] at hv; exact absurd hv (lt_irrefl _)
        | zeta => simp [paperReducedMarket] at hpos
        | theta => simp [paperReducedMarket] at hpos
      · have heq : e' = e := by
          by_contra hne; simp [paperReducedMarket, hne] at hpos
        subst heq
        cases eb with
        | beta => exact hb
        | gamma =>
          simp [hsp, paperReducedMarket, paperEdgeGadgetVal,
            AssignmentMarket.fixedSellerPayoff] at hαV_ge
        | delta => simp [paperReducedMarket, paperEdgeGadgetVal] at hpos
  have hγ : μ (.inr (e, .gamma)) = none := by
    cases h : μ (.inr (e, .gamma)) with
    | none => rfl
    | some s =>
      have hpos := hst.1.2 _ _ h
      rcases s with ⟨u, vs⟩ | ⟨e', es⟩
      · simp [paperReducedMarket] at hpos
      · by_cases he : e = e'
        · subst he; cases es
          · have h' := hst.1.1 _ _ _ h hδ; cases h'
          · simp [paperReducedMarket, paperEdgeGadgetVal] at hpos
          · have h' := hst.1.1 _ _ _ h hβ; cases h'
        · simp [paperReducedMarket, he] at hpos
  have hη : AssignmentMarket.sellerPartner μ (.inr (e, .eta)) = none := by
    rw [AssignmentMarket.sellerPartner_eq_none_iff]
    intro b hb
    have hpos := hst.1.2 b _ hb
    rcases b with ⟨u, vb⟩ | ⟨e', eb⟩
    · cases vb <;> simp [paperReducedMarket] at hpos
    · by_cases he : e' = e
      · subst he; cases eb
        · rw [hβ] at hb; cases hb
        · simp [paperReducedMarket, paperEdgeGadgetVal] at hpos
        · rw [hδ] at hb; cases hb
      · simp [paperReducedMarket, he] at hpos
  have hs1 : AssignmentMarket.sellerPartner μ (.inr (e, .alphaU)) = some (.inr (e, .delta)) :=
    (AssignmentMarket.sellerPartner_eq_some_iff hst.1.1).mpr hδ
  have hs2 : AssignmentMarket.sellerPartner μ (.inr (e, .alphaV)) = some (.inr (e, .beta)) :=
    (AssignmentMarket.sellerPartner_eq_some_iff hst.1.1).mpr hβ
  have hWe : edgeGadgetWelfare G μ e = 4 * (Fintype.card G.edgeSet : ℤ) ^ 2 + 21 := by
    unfold edgeGadgetWelfare
    rw [sum_edgeBuyer, sum_edgeSeller, hβ, hγ, hδ, hs1, hη, hs2]
    have hp1 : 0 < 2 * Fintype.card G.edgeSet ^ 2 + 11 := by positivity
    have hp2 : 0 < 2 * Fintype.card G.edgeSet ^ 2 + 16 := by positivity
    simp only [paperReducedMarket, paperEdgeGadgetVal, AssignmentMarket.fixedBuyerPayoff,
      AssignmentMarket.fixedSellerPayoff, ↓reduceIte, hp1, hp2]
    push_cast; ring
  have hlt_e : edgeGadgetWelfare G μ e <
      6 * (Fintype.card G.edgeSet : ℤ) ^ 2 + 27 - (Fintype.card V : ℤ) := by
    rw [hWe]
    have hm1 : (1 : ℤ) ≤ Fintype.card G.edgeSet := by
      exact_mod_cast Fintype.card_pos_iff.mpr ⟨e⟩
    have hnm : (Fintype.card V : ℤ) ≤ Fintype.card G.edgeSet := by omega
    nlinarith
  have hsplit : ∑ e' : G.edgeSet, edgeGadgetWelfare G μ e' =
      edgeGadgetWelfare G μ e +
        ∑ e' ∈ Finset.univ.erase e, edgeGadgetWelfare G μ e' :=
    (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ e)).symm
  have hrest : ∑ e' ∈ Finset.univ.erase e, edgeGadgetWelfare G μ e' ≤
      ((Fintype.card G.edgeSet : ℤ) - 1) * (6 * (Fintype.card G.edgeSet : ℤ) ^ 2 + 27) := by
    calc ∑ e' ∈ Finset.univ.erase e, edgeGadgetWelfare G μ e'
        ≤ ∑ _e' ∈ Finset.univ.erase e, (6 * (Fintype.card G.edgeSet : ℤ) ^ 2 + 27) :=
          Finset.sum_le_sum fun e' _ => paperEdgeGadget_welfare_le_single G hst.1 e'
      _ = ((Finset.univ.erase e).card : ℤ) * (6 * (Fintype.card G.edgeSet : ℤ) ^ 2 + 27) := by
          simp
      _ = ((Fintype.card G.edgeSet : ℤ) - 1) * (6 * (Fintype.card G.edgeSet : ℤ) ^ 2 + 27) := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ e), Finset.card_univ]
          have hm1 : 1 ≤ Fintype.card G.edgeSet := Fintype.card_pos_iff.mpr ⟨e⟩
          rw [Nat.cast_sub hm1, Nat.cast_one]
  linarith

/-! #### Paper's Fixed-Budget Cubic-MIS Reduction (`main.tex:1569-1632`) -/

private theorem sellerPartner_vertex_none {V : Type u} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] {μ : PaperBuyer G → Option (PaperSeller G)}
    (hμ : (paperReducedMarket G).IsFixedBudgetAssignment μ) (u : V) (vs : VertexSeller)
    (h : ∀ vb, (paperReducedMarket G).val (.inl (u, vb)) (.inl (u, vs)) > 0 →
      μ (.inl (u, vb)) ≠ some (.inl (u, vs))) :
    AssignmentMarket.sellerPartner μ (.inl (u, vs)) = none := by
  rw [AssignmentMarket.sellerPartner_eq_none_iff]
  intro b hb
  have hpos := hμ.2 b _ hb
  rcases b with ⟨u', vb⟩ | ⟨e', eb⟩
  · by_cases hu : u' = u
    · subst hu; exact h vb hpos hb
    · cases vb <;> cases vs <;> simp [paperReducedMarket, hu] at hpos
  · cases eb <;> cases vs <;> simp [paperReducedMarket] at hpos

/-- Upper bound on a single vertex gadget's fixed-budget welfare (`main.tex:1615-1625`):
`SW_u ≤ 3|V| + 27` when `μ(ε_u) = ξ_u`, and `SW_u ≤ 3|V| + 26` otherwise. -/
theorem paperVertexGadget_welfare_le_single {V : Type u} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] {μ : PaperBuyer G → Option (PaperSeller G)}
    (hμ : (paperReducedMarket G).IsFixedBudgetAssignment μ) (u : V) :
    (μ (.inl (u, .eps)) = some (.inl (u, .xi)) →
      vertexGadgetWelfare G μ u ≤ 3 * (Fintype.card V : ℤ) + 27) ∧
    (μ (.inl (u, .eps)) ≠ some (.inl (u, .xi)) →
      vertexGadgetWelfare G μ u ≤ 3 * (Fintype.card V : ℤ) + 26) := by
  classical
  have hS_le : ∀ vs : VertexSeller, (paperReducedMarket G).fixedSellerPayoff (.inl (u, vs))
      (AssignmentMarket.sellerPartner μ (.inl (u, vs))) ≤
      match vs with | .kappa => 6 | .lam => 1 | .xi => 7 := by
    intro vs
    cases AssignmentMarket.sellerPartner μ (.inl (u, vs)) with
    | none => cases vs <;> simp [AssignmentMarket.fixedSellerPayoff]
    | some b =>
      rcases b with ⟨u', vb⟩ | ⟨e', eb⟩
      · cases vs <;> cases vb <;>
          dsimp only [paperReducedMarket, AssignmentMarket.fixedSellerPayoff] <;>
          split_ifs <;> omega
      · cases vs <;> cases eb <;> simp [paperReducedMarket, AssignmentMarket.fixedSellerPayoff]
  have hkappa_le := hS_le .kappa; have hlam_le := hS_le .lam; have hxi_le := hS_le .xi
  dsimp only at hkappa_le hlam_le hxi_le
  have hζ_cases : μ (.inl (u, .zeta)) = none ∨
      μ (.inl (u, .zeta)) = some (.inl (u, .kappa)) ∨
      μ (.inl (u, .zeta)) = some (.inl (u, .xi)) := by
    cases h : μ (.inl (u, .zeta)) with
    | none => exact Or.inl rfl
    | some s =>
      have hpos := hμ.2 _ _ h
      rcases s with ⟨u', vs⟩ | ⟨e', es⟩
      · by_cases hu : u = u'
        · subst hu; cases vs
          · exact Or.inr (Or.inl rfl)
          · simp [paperReducedMarket] at hpos
          · exact Or.inr (Or.inr rfl)
        · cases vs <;> simp [paperReducedMarket, hu] at hpos
      · simp [paperReducedMarket] at hpos
  have hθ_cases : μ (.inl (u, .theta)) = none ∨
      μ (.inl (u, .theta)) = some (.inl (u, .kappa)) ∨
      μ (.inl (u, .theta)) = some (.inl (u, .lam)) := by
    cases h : μ (.inl (u, .theta)) with
    | none => exact Or.inl rfl
    | some s =>
      have hpos := hμ.2 _ _ h
      rcases s with ⟨u', vs⟩ | ⟨e', es⟩
      · by_cases hu : u = u'
        · subst hu; cases vs
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
          · simp [paperReducedMarket] at hpos
        · cases vs <;> simp [paperReducedMarket, hu] at hpos
      · simp [paperReducedMarket] at hpos
  have pBn : ∀ vb, (paperReducedMarket G).fixedBuyerPayoff (.inl (u, vb)) none = 0 := fun _ => rfl
  have pSn : ∀ vs, (paperReducedMarket G).fixedSellerPayoff (.inl (u, vs)) none = 0 := fun _ => rfl
  have pBζk : (paperReducedMarket G).fixedBuyerPayoff (.inl (u, .zeta)) (some (.inl (u, .kappa))) =
      (Fintype.card V : ℤ) + 3 := by
    simp [paperReducedMarket, AssignmentMarket.fixedBuyerPayoff]; omega
  have pBζx : (paperReducedMarket G).fixedBuyerPayoff (.inl (u, .zeta)) (some (.inl (u, .xi))) =
      (Fintype.card V : ℤ) + 4 := by
    simp [paperReducedMarket, AssignmentMarket.fixedBuyerPayoff]; omega
  have pBθk : (paperReducedMarket G).fixedBuyerPayoff (.inl (u, .theta)) (some (.inl (u, .kappa))) =
      (Fintype.card V : ℤ) + 1 := by
    simp [paperReducedMarket, AssignmentMarket.fixedBuyerPayoff]; omega
  have pBθl : (paperReducedMarket G).fixedBuyerPayoff (.inl (u, .theta)) (some (.inl (u, .lam))) =
      (Fintype.card V : ℤ) + 7 := by
    simp [paperReducedMarket, AssignmentMarket.fixedBuyerPayoff]; omega
  have pSkζ : (paperReducedMarket G).fixedSellerPayoff (.inl (u, .kappa)) (some (.inl (u, .zeta))) =
      4 := by simp [paperReducedMarket, AssignmentMarket.fixedSellerPayoff]
  have pSxζ : (paperReducedMarket G).fixedSellerPayoff (.inl (u, .xi)) (some (.inl (u, .zeta))) =
      5 := by simp [paperReducedMarket, AssignmentMarket.fixedSellerPayoff]
  constructor
  · intro hepsXi
    unfold vertexGadgetWelfare
    rw [sum_vertexBuyer, sum_vertexSeller]
    have hεpay : (paperReducedMarket G).fixedBuyerPayoff (.inl (u, .eps)) (some (.inl (u, .xi))) =
        (Fintype.card V : ℤ) + 5 := by
      simp [paperReducedMarket, AssignmentMarket.fixedBuyerPayoff]; omega
    rw [hepsXi, hεpay]
    rcases hζ_cases with hζ | hζ | hζ
    · rcases hθ_cases with hθ | hθ | hθ
      · rw [hζ, hθ, pBn, pBn]; omega
      · rw [hζ, hθ, pBn, pBθk]; omega
      · rw [hζ, hθ, pBn, pBθl]; omega
    · rcases hθ_cases with hθ | hθ | hθ
      · rw [hζ, hθ, pBζk, pBn]; omega
      · have h := hμ.1 _ _ _ hζ hθ; cases h
      · have hsk : AssignmentMarket.sellerPartner μ (.inl (u, .kappa)) =
            some (.inl (u, .zeta)) := (AssignmentMarket.sellerPartner_eq_some_iff hμ.1).mpr hζ
        have hsl : AssignmentMarket.sellerPartner μ (.inl (u, .lam)) =
            some (.inl (u, .theta)) := (AssignmentMarket.sellerPartner_eq_some_iff hμ.1).mpr hθ
        have hsx : AssignmentMarket.sellerPartner μ (.inl (u, .xi)) =
            some (.inl (u, .eps)) := (AssignmentMarket.sellerPartner_eq_some_iff hμ.1).mpr hepsXi
        simp [hζ, hθ, hsk, hsl, hsx, paperReducedMarket,
          AssignmentMarket.fixedBuyerPayoff, AssignmentMarket.fixedSellerPayoff]; omega
    · have h := hμ.1 _ _ _ hepsXi hζ; cases h
  · intro hepsXi
    unfold vertexGadgetWelfare
    rw [sum_vertexBuyer, sum_vertexSeller]
    by_cases hepsLam : μ (.inl (u, .eps)) = some (.inl (u, .lam))
    · have hεpay : (paperReducedMarket G).fixedBuyerPayoff (.inl (u, .eps))
          (some (.inl (u, .lam))) = (Fintype.card V : ℤ) + 9 := by
        simp [paperReducedMarket, AssignmentMarket.fixedBuyerPayoff]; omega
      rw [hepsLam, hεpay]
      rcases hζ_cases with hζ | hζ | hζ
      · have hsx := sellerPartner_vertex_none G hμ u .xi fun vb hp =>
          match vb with
          | .eps => hepsXi
          | .zeta => by rw [hζ]; simp
          | .theta => by simp [paperReducedMarket] at hp
        rcases hθ_cases with hθ | hθ | hθ
        · rw [hζ, hθ, hsx, pBn, pBn, pSn]; omega
        · rw [hζ, hθ, hsx, pBn, pBθk, pSn]; omega
        · have h := hμ.1 _ _ _ hepsLam hθ; cases h
      · have hsx := sellerPartner_vertex_none G hμ u .xi fun vb hp =>
          match vb with
          | .eps => hepsXi
          | .zeta => by rw [hζ]; simp
          | .theta => by simp [paperReducedMarket] at hp
        rcases hθ_cases with hθ | hθ | hθ
        · have hsk : AssignmentMarket.sellerPartner μ (.inl (u, .kappa)) =
              some (.inl (u, .zeta)) := (AssignmentMarket.sellerPartner_eq_some_iff hμ.1).mpr hζ
          rw [hζ, hθ, hsk, hsx, pBζk, pBn, pSkζ, pSn]; omega
        · have h := hμ.1 _ _ _ hζ hθ; cases h
        · have h := hμ.1 _ _ _ hepsLam hθ; cases h
      · rcases hθ_cases with hθ | hθ | hθ
        · have hsk := sellerPartner_vertex_none G hμ u .kappa fun vb hp =>
            match vb with
            | .eps => by simp [paperReducedMarket] at hp
            | .zeta => by rw [hζ]; simp
            | .theta => by rw [hθ]; simp
          have hsx : AssignmentMarket.sellerPartner μ (.inl (u, .xi)) =
              some (.inl (u, .zeta)) := (AssignmentMarket.sellerPartner_eq_some_iff hμ.1).mpr hζ
          rw [hζ, hθ, hsx, hsk, pBζx, pBn, pSn, pSxζ]; omega
        · have hsx : AssignmentMarket.sellerPartner μ (.inl (u, .xi)) =
              some (.inl (u, .zeta)) := (AssignmentMarket.sellerPartner_eq_some_iff hμ.1).mpr hζ
          have hsk : AssignmentMarket.sellerPartner μ (.inl (u, .kappa)) =
              some (.inl (u, .theta)) := (AssignmentMarket.sellerPartner_eq_some_iff hμ.1).mpr hθ
          have hsl : AssignmentMarket.sellerPartner μ (.inl (u, .lam)) =
              some (.inl (u, .eps)) := (AssignmentMarket.sellerPartner_eq_some_iff hμ.1).mpr hepsLam
          simp [hζ, hθ, hsx, hsk, hsl, paperReducedMarket,
            AssignmentMarket.fixedBuyerPayoff, AssignmentMarket.fixedSellerPayoff]; omega
        · have h := hμ.1 _ _ _ hepsLam hθ; cases h
    · have hε_le : (paperReducedMarket G).fixedBuyerPayoff (.inl (u, .eps)) (μ (.inl (u, .eps))) ≤
          (Fintype.card V : ℤ) + 8 := by
        cases h : μ (.inl (u, .eps)) with
        | none => simp [AssignmentMarket.fixedBuyerPayoff]; omega
        | some s =>
          rcases s with ⟨u', vs⟩ | ⟨e', es⟩
          · by_cases hu : u = u'
            · subst hu; cases vs
              · simp [paperReducedMarket, AssignmentMarket.fixedBuyerPayoff]; omega
              · exact absurd h hepsLam
              · exact absurd h hepsXi
            · cases vs <;> simp [paperReducedMarket, AssignmentMarket.fixedBuyerPayoff, hu] <;>
                omega
          · cases es <;> dsimp only [paperReducedMarket, AssignmentMarket.fixedBuyerPayoff] <;>
              split_ifs <;> omega
      have hxi_le5 : (paperReducedMarket G).fixedSellerPayoff (.inl (u, .xi))
          (AssignmentMarket.sellerPartner μ (.inl (u, .xi))) ≤ 5 := by
        cases hsp : AssignmentMarket.sellerPartner μ (.inl (u, .xi)) with
        | none => simp [AssignmentMarket.fixedSellerPayoff]
        | some b =>
          have hb := (AssignmentMarket.sellerPartner_eq_some_iff hμ.1).mp hsp
          have hpos := hμ.2 b _ hb
          rcases b with ⟨u', vb⟩ | ⟨e', eb⟩
          · by_cases hu : u' = u
            · subst hu; cases vb
              · exact absurd hb hepsXi
              · simp [paperReducedMarket, AssignmentMarket.fixedSellerPayoff]
              · simp [paperReducedMarket] at hpos
            · cases vb <;> simp [paperReducedMarket, hu] at hpos
          · cases eb <;> simp [paperReducedMarket] at hpos
      have mkK : μ (.inl (u, .zeta)) ≠ some (.inl (u, .kappa)) →
          μ (.inl (u, .theta)) ≠ some (.inl (u, .kappa)) →
          AssignmentMarket.sellerPartner μ (.inl (u, .kappa)) = none := fun h1 h2 =>
        sellerPartner_vertex_none G hμ u .kappa fun vb hp =>
          match vb with | .eps => by simp [paperReducedMarket] at hp | .zeta => h1 | .theta => h2
      have mkX : μ (.inl (u, .zeta)) ≠ some (.inl (u, .xi)) →
          AssignmentMarket.sellerPartner μ (.inl (u, .xi)) = none := fun h1 =>
        sellerPartner_vertex_none G hμ u .xi fun vb hp =>
          match vb with
          | .eps => hepsXi | .zeta => h1 | .theta => by simp [paperReducedMarket] at hp
      have mkL : μ (.inl (u, .theta)) ≠ some (.inl (u, .lam)) →
          AssignmentMarket.sellerPartner μ (.inl (u, .lam)) = none := fun h1 =>
        sellerPartner_vertex_none G hμ u .lam fun vb hp =>
          match vb with
          | .eps => hepsLam | .zeta => by simp [paperReducedMarket] at hp | .theta => h1
      rcases hζ_cases with hζ | hζ | hζ <;> rcases hθ_cases with hθ | hθ | hθ
      · have hsk := mkK (by rw [hζ]; simp) (by rw [hθ]; simp)
        rw [hζ, hθ, hsk, pBn, pBn, pSn]; omega
      · have hsx := mkX (by rw [hζ]; simp)
        rw [hζ, hθ, hsx, pBn, pBθk, pSn]; omega
      · have hsk := mkK (by rw [hζ]; simp) (by rw [hθ]; simp)
        rw [hζ, hθ, hsk, pBn, pBθl, pSn]; omega
      · have hsx := mkX (by rw [hζ]; simp)
        rw [hζ, hθ, hsx, pBζk, pBn, pSn]; omega
      · have h := hμ.1 _ _ _ hζ hθ; cases h
      · have hsk : AssignmentMarket.sellerPartner μ (.inl (u, .kappa)) =
            some (.inl (u, .zeta)) := (AssignmentMarket.sellerPartner_eq_some_iff hμ.1).mpr hζ
        have hsx := mkX (by rw [hζ]; simp)
        rw [hζ, hθ, hsk, hsx, pBζk, pBθl, pSkζ, pSn]; omega
      · have hsk := mkK (by rw [hζ]; simp) (by rw [hθ]; simp)
        rw [hζ, hθ, hsk, pBζx, pBn, pSn]; omega
      · have hsl := mkL (by rw [hθ]; simp)
        rw [hζ, hθ, hsl, pBζx, pBθk, pSn]; omega
      · have hsk := mkK (by rw [hζ]; simp) (by rw [hθ]; simp)
        rw [hζ, hθ, hsk, pBζx, pBθl, pSn]; omega

/-- **Fixed-Budget Cubic-MIS Reduction (`main.tex:1569-1632`)**: for any finite cubic graph
`G : SimpleGraph V` (`G.IsRegularOfDegree 3`) and target `k : ℕ`, `G` has an independent set of
size at least `k` if and only if `paperReducedMarket G` admits a fixed-budget stable assignment
of social welfare at least `|V|(3|V| + 26) + k + |E|(6|E|^2 + 27)`. -/
theorem paperFixedBudget_reduction_iff {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3) [Fintype G.edgeSet] (k : ℕ) :
    (∃ I : Finset V, G.IsIndepSet (I : Set V) ∧ k ≤ I.card) ↔
      ∃ μ : PaperBuyer G → Option (PaperSeller G),
        (paperReducedMarket G).IsFixedBudgetStable μ ∧
        (Fintype.card V : ℤ) * (3 * (Fintype.card V : ℤ) + 26) + (k : ℤ) +
          (Fintype.card G.edgeSet : ℤ) * (6 * (Fintype.card G.edgeSet : ℤ) ^ 2 + 27) ≤
            (paperReducedMarket G).socialWelfare μ := by
  classical
  let M := paperReducedMarket G
  let n : ℤ := Fintype.card V
  let m : ℤ := Fintype.card G.edgeSet
  constructor
  · rintro ⟨I, hIndep, hkI⟩
    let μ : PaperBuyer G → Option (PaperSeller G) := fun b =>
      match b with
      | .inl (u, .eps) => if u ∈ I then some (.inl (u, .xi)) else some (.inl (u, .lam))
      | .inl (u, .zeta) => if u ∈ I then some (.inl (u, .kappa)) else some (.inl (u, .xi))
      | .inl (u, .theta) => if u ∈ I then some (.inl (u, .lam)) else some (.inl (u, .kappa))
      | .inr (e, .beta) =>
          if edgeU e ∈ I then some (.inr (e, .eta)) else some (.inr (e, .alphaV))
      | .inr (e, .gamma) =>
          if edgeU e ∈ I then some (.inr (e, .alphaV)) else some (.inr (e, .alphaU))
      | .inr (e, .delta) =>
          if edgeU e ∈ I then some (.inr (e, .alphaU)) else some (.inr (e, .eta))
    have hAssign : AssignmentMarket.IsAssignment μ := by
      intro b₁ b₂ s h1 h2
      have h12 : μ b₁ = μ b₂ := h1.trans h2.symm
      rcases b₁ with ⟨u₁, vb₁⟩ | ⟨e₁, eb₁⟩ <;> rcases b₂ with ⟨u₂, vb₂⟩ | ⟨e₂, eb₂⟩
      · cases vb₁ <;> cases vb₂ <;> simp only [μ] at h12 <;>
          split_ifs at h12 <;> simp_all
      · cases vb₁ <;> cases eb₂ <;> simp only [μ] at h12 <;>
          split_ifs at h12 <;> cases h12
      · cases eb₁ <;> cases vb₂ <;> simp only [μ] at h12 <;>
          split_ifs at h12 <;> cases h12
      · cases eb₁ <;> cases eb₂ <;> simp only [μ] at h12 <;>
          split_ifs at h12 <;> simp_all
    have hFBAssign : M.IsFixedBudgetAssignment μ := by
      refine ⟨hAssign, fun b s h => ?_⟩
      rcases b with ⟨u, vb⟩ | ⟨e, eb⟩
      · cases vb <;> simp only [μ] at h <;> split_ifs at h <;>
          cases h <;> simp [M, paperReducedMarket]
      · cases eb <;> simp only [μ] at h <;> split_ifs at h <;>
          cases h <;> simp [M, paperReducedMarket, paperEdgeGadgetVal]
    have hStable : M.IsFixedBudgetStable μ := by
      refine ⟨hFBAssign, fun b s hblk => ?_⟩
      rcases b with ⟨u, vb⟩ | ⟨e, eb⟩
      · rcases hblk with ⟨hpos, hbp, hsp⟩
        cases vb with
        | eps =>
          by_cases hu : u ∈ I
          · rcases s with ⟨u', vs⟩ | ⟨e', es⟩
            · by_cases hu' : u = u'
              · subst hu'
                cases vs with
                | kappa => simp [M, paperReducedMarket] at hpos
                | lam =>
                  have hsp_lam : AssignmentMarket.sellerPartner μ (.inl (u, .lam)) =
                      some (.inl (u, .theta)) :=
                    (AssignmentMarket.sellerPartner_eq_some_iff hAssign).mpr (by simp [μ, hu])
                  simp [M, paperReducedMarket, AssignmentMarket.fixedSellerPayoff, hsp_lam] at hsp
                | xi => simp [μ, hu] at hbp
              · cases vs <;> simp [M, paperReducedMarket, hu'] at hpos
            · cases es with
              | alphaU =>
                have hue : u = edgeU e' := by
                  by_contra hne; simp [M, paperReducedMarket, hne] at hpos
                subst hue
                have hsp_aU : AssignmentMarket.sellerPartner μ (.inr (e', .alphaU)) =
                    some (.inr (e', .delta)) :=
                  (AssignmentMarket.sellerPartner_eq_some_iff hAssign).mpr (by simp [μ, hu])
                simp [M, paperReducedMarket, paperEdgeGadgetVal,
                  AssignmentMarket.fixedSellerPayoff, hsp_aU] at hsp
              | eta => simp [M, paperReducedMarket] at hpos
              | alphaV =>
                have hve : u = edgeV e' := by
                  by_contra hne; simp [M, paperReducedMarket, hne] at hpos
                subst hve
                have hu_not : edgeU e' ∉ I := fun huI =>
                  hIndep huI hu (edgeU_ne_edgeV e') (edgeU_adj_edgeV e')
                have hsp_aV : AssignmentMarket.sellerPartner μ (.inr (e', .alphaV)) =
                    some (.inr (e', .beta)) :=
                  (AssignmentMarket.sellerPartner_eq_some_iff hAssign).mpr (by simp [μ, hu_not])
                simp [M, paperReducedMarket, paperEdgeGadgetVal,
                  AssignmentMarket.fixedSellerPayoff, hsp_aV] at hsp
          · rcases s with ⟨u', vs⟩ | ⟨e', es⟩
            · by_cases hu' : u = u'
              · subst hu'; cases vs <;>
                  simp [μ, hu, M, paperReducedMarket, AssignmentMarket.fixedBuyerPayoff] at hpos hbp
              · cases vs <;> simp [M, paperReducedMarket, hu'] at hpos
            · cases es <;>
                simp [μ, hu, M, paperReducedMarket, AssignmentMarket.fixedBuyerPayoff] at hpos hbp
              all_goals split_ifs at hpos hbp <;> omega
        | zeta =>
          rcases s with ⟨u', vs⟩ | ⟨e', es⟩
          · by_cases hu' : u = u'
            · subst hu'
              by_cases hu : u ∈ I
              · cases vs with
                | kappa => simp [μ, hu] at hbp
                | lam => simp [M, paperReducedMarket] at hpos
                | xi =>
                  have hsp_xi : AssignmentMarket.sellerPartner μ (.inl (u, .xi)) =
                      some (.inl (u, .eps)) :=
                    (AssignmentMarket.sellerPartner_eq_some_iff hAssign).mpr (by simp [μ, hu])
                  simp [M, paperReducedMarket, AssignmentMarket.fixedSellerPayoff, hsp_xi] at hsp
              · cases vs <;>
                  simp [μ, hu, M, paperReducedMarket, AssignmentMarket.fixedBuyerPayoff] at hpos hbp
            · cases vs <;> simp [M, paperReducedMarket, hu'] at hpos
          · simp [M, paperReducedMarket] at hpos
        | theta =>
          rcases s with ⟨u', vs⟩ | ⟨e', es⟩
          · by_cases hu' : u = u'
            · subst hu'
              by_cases hu : u ∈ I
              · cases vs <;>
                  simp [μ, hu, M, paperReducedMarket, AssignmentMarket.fixedBuyerPayoff] at hpos hbp
              · cases vs with
                | kappa => simp [μ, hu] at hbp
                | lam =>
                  have hsp_lam : AssignmentMarket.sellerPartner μ (.inl (u, .lam)) =
                      some (.inl (u, .eps)) :=
                    (AssignmentMarket.sellerPartner_eq_some_iff hAssign).mpr (by simp [μ, hu])
                  simp [M, paperReducedMarket, AssignmentMarket.fixedSellerPayoff, hsp_lam] at hsp
                | xi => simp [M, paperReducedMarket] at hpos
            · cases vs <;> simp [M, paperReducedMarket, hu'] at hpos
          · simp [M, paperReducedMarket] at hpos
      · by_cases hu : edgeU e ∈ I
        · exact (paperEdgeGadget_solid_no_blocking G hAssign e
            (by simp [μ, hu]) (by simp [μ, hu]) (by simp [μ, hu])).1 eb s hblk
        · exact (paperEdgeGadget_dashed_no_blocking G hAssign e
            (by simp [μ, hu]) (by simp [μ, hu]) (by simp [μ, hu])).1 eb s hblk
    have hW : M.socialWelfare μ =
        n * (3 * n + 26) + (I.card : ℤ) + m * (6 * m ^ 2 + 27) := by
      rw [← M.fixedBudgetWelfare_eq_socialWelfare hFBAssign,
          fixedBudgetWelfare_paperReducedMarket]
      have hV : ∑ u : V, vertexGadgetWelfare G μ u = n * (3 * n + 26) + (I.card : ℤ) := by
        have hpt : ∀ u : V, vertexGadgetWelfare G μ u =
            (3 * n + 26) + if u ∈ I then 1 else 0 := by
          intro u
          unfold vertexGadgetWelfare
          rw [sum_vertexBuyer, sum_vertexSeller]
          by_cases hu : u ∈ I
          · have hsk : AssignmentMarket.sellerPartner μ (.inl (u, .kappa)) =
                some (.inl (u, .zeta)) :=
              (AssignmentMarket.sellerPartner_eq_some_iff hAssign).mpr (by simp [μ, hu])
            have hsl : AssignmentMarket.sellerPartner μ (.inl (u, .lam)) =
                some (.inl (u, .theta)) :=
              (AssignmentMarket.sellerPartner_eq_some_iff hAssign).mpr (by simp [μ, hu])
            have hsx : AssignmentMarket.sellerPartner μ (.inl (u, .xi)) =
                some (.inl (u, .eps)) :=
              (AssignmentMarket.sellerPartner_eq_some_iff hAssign).mpr (by simp [μ, hu])
            have ⟨hp9, hp13, hp15⟩ : 0 < Fintype.card V + 9 ∧ 0 < Fintype.card V + 13 ∧
                0 < Fintype.card V + 15 := by omega
            simp only [μ, hu, ↓reduceIte, hsk, hsl, hsx, n, paperReducedMarket,
              AssignmentMarket.fixedBuyerPayoff, AssignmentMarket.fixedSellerPayoff,
              hp9, hp13, hp15]
            omega
          · have hsk : AssignmentMarket.sellerPartner μ (.inl (u, .kappa)) =
                some (.inl (u, .theta)) :=
              (AssignmentMarket.sellerPartner_eq_some_iff hAssign).mpr (by simp [μ, hu])
            have hsl : AssignmentMarket.sellerPartner μ (.inl (u, .lam)) =
                some (.inl (u, .eps)) :=
              (AssignmentMarket.sellerPartner_eq_some_iff hAssign).mpr (by simp [μ, hu])
            have hsx : AssignmentMarket.sellerPartner μ (.inl (u, .xi)) =
                some (.inl (u, .zeta)) :=
              (AssignmentMarket.sellerPartner_eq_some_iff hAssign).mpr (by simp [μ, hu])
            have ⟨hp9, hp10, hp17⟩ : 0 < Fintype.card V + 9 ∧ 0 < Fintype.card V + 10 ∧
                0 < Fintype.card V + 17 := by omega
            simp only [μ, hu, ↓reduceIte, hsk, hsl, hsx, n, paperReducedMarket,
              AssignmentMarket.fixedBuyerPayoff, AssignmentMarket.fixedSellerPayoff,
              hp9, hp10, hp17]
            omega
        simp_rw [hpt]; rw [Finset.sum_add_distrib]; simp [n]
      have hE : ∑ e : G.edgeSet, edgeGadgetWelfare G μ e = m * (6 * m ^ 2 + 27) := by
        have hpt : ∀ e : G.edgeSet, edgeGadgetWelfare G μ e = 6 * m ^ 2 + 27 := by
          intro e; unfold edgeGadgetWelfare; rw [sum_edgeBuyer, sum_edgeSeller]
          by_cases hu : edgeU e ∈ I
          · have h1 : AssignmentMarket.sellerPartner μ (.inr (e, .eta)) = some (.inr (e, .beta)) :=
              (AssignmentMarket.sellerPartner_eq_some_iff hAssign).mpr (by simp [μ, hu])
            have h2 : AssignmentMarket.sellerPartner μ (.inr (e, .alphaV)) =
                some (.inr (e, .gamma)) :=
              (AssignmentMarket.sellerPartner_eq_some_iff hAssign).mpr (by simp [μ, hu])
            have h3 : AssignmentMarket.sellerPartner μ (.inr (e, .alphaU)) =
                some (.inr (e, .delta)) :=
              (AssignmentMarket.sellerPartner_eq_some_iff hAssign).mpr (by simp [μ, hu])
            have ⟨hp12, hp13, hp16⟩ : 0 < 2 * Fintype.card G.edgeSet ^ 2 + 12 ∧
                0 < 2 * Fintype.card G.edgeSet ^ 2 + 13 ∧
                0 < 2 * Fintype.card G.edgeSet ^ 2 + 16 := by omega
            simp only [μ, hu, ↓reduceIte, h1, h2, h3, m, paperReducedMarket, paperEdgeGadgetVal,
              AssignmentMarket.fixedBuyerPayoff, AssignmentMarket.fixedSellerPayoff,
              hp12, hp13, hp16]
            push_cast; ring
          · have h1 : AssignmentMarket.sellerPartner μ (.inr (e, .alphaV)) =
                some (.inr (e, .beta)) :=
              (AssignmentMarket.sellerPartner_eq_some_iff hAssign).mpr (by simp [μ, hu])
            have h2 : AssignmentMarket.sellerPartner μ (.inr (e, .alphaU)) =
                some (.inr (e, .gamma)) :=
              (AssignmentMarket.sellerPartner_eq_some_iff hAssign).mpr (by simp [μ, hu])
            have h3 : AssignmentMarket.sellerPartner μ (.inr (e, .eta)) = some (.inr (e, .delta)) :=
              (AssignmentMarket.sellerPartner_eq_some_iff hAssign).mpr (by simp [μ, hu])
            have ⟨hp11, hp12, hp18⟩ : 0 < 2 * Fintype.card G.edgeSet ^ 2 + 11 ∧
                0 < 2 * Fintype.card G.edgeSet ^ 2 + 12 ∧
                0 < 2 * Fintype.card G.edgeSet ^ 2 + 18 := by omega
            simp only [μ, hu, ↓reduceIte, h1, h2, h3, m, paperReducedMarket, paperEdgeGadgetVal,
              AssignmentMarket.fixedBuyerPayoff, AssignmentMarket.fixedSellerPayoff,
              hp11, hp12, hp18]
            push_cast; ring
        simp_rw [hpt]; simp [m]
      rw [hV, hE]
    have hkIZ : (k : ℤ) ≤ (I.card : ℤ) := Nat.cast_le.mpr hkI
    exact ⟨μ, hStable, by linarith⟩
  · rintro ⟨μ, hst, hWge⟩
    let I : Finset V := Finset.univ.filter fun u => μ (.inl (u, .eps)) = some (.inl (u, .xi))
    have hWdecomp : M.socialWelfare μ =
        ∑ u : V, vertexGadgetWelfare G μ u + ∑ e : G.edgeSet, edgeGadgetWelfare G μ e := by
      rw [← M.fixedBudgetWelfare_eq_socialWelfare hst.1, fixedBudgetWelfare_paperReducedMarket]
    have hVbound : ∑ u : V, vertexGadgetWelfare G μ u ≤ n * (3 * n + 26) + (I.card : ℤ) := by
      calc ∑ u : V, vertexGadgetWelfare G μ u
          ≤ ∑ u : V, (3 * n + 26 +
              if μ (.inl (u, .eps)) = some (.inl (u, .xi)) then (1 : ℤ) else 0) := by
            refine Finset.sum_le_sum fun u _ => ?_
            have hb := paperVertexGadget_welfare_le_single G hst.1 u
            split_ifs with h <;> [linarith [hb.1 h]; linarith [hb.2 h]]
        _ = n * (3 * n + 26) + (I.card : ℤ) := by rw [Finset.sum_add_distrib]; simp [I, n]
    have hEbound : ∑ e : G.edgeSet, edgeGadgetWelfare G μ e ≤ m * (6 * m ^ 2 + 27) :=
      paperEdgeGadget_welfare_le G hst.1
    have hcard : k ≤ I.card := by exact_mod_cast (show (k : ℤ) ≤ (I.card : ℤ) by linarith)
    have hIndep : G.IsIndepSet (I : Set V) := by
      rw [SimpleGraph.isIndepSet_iff]
      intro u hu v hv hne hadj
      have huI : μ (.inl (u, .eps)) = some (.inl (u, .xi)) :=
        (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).2
      have hvI : μ (.inl (v, .eps)) = some (.inl (v, .xi)) :=
        (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).2
      let e : G.edgeSet := ⟨s(u, v), G.mem_edgeSet.mpr hadj⟩
      have hpair : (edgeU e = u ∧ edgeV e = v) ∨ (edgeU e = v ∧ edgeV e = u) :=
        Sym2.eq_iff.mp (Quot.out_eq e.1)
      have hεU : μ (.inl (edgeU e, .eps)) = some (.inl (edgeU e, .xi)) := by
        rcases hpair with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;> assumption
      have hεV : μ (.inl (edgeV e, .eps)) = some (.inl (edgeV e, .xi)) := by
        rcases hpair with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h2] <;> assumption
      have hltU : M.fixedBuyerPayoff (.inl (edgeU e, .eps)) (μ (.inl (edgeU e, .eps))) <
          M.fixedBuyerPayoff (.inl (edgeU e, .eps)) (some (.inr (e, .alphaU))) := by
        rw [hεU]; simp [M, paperReducedMarket, AssignmentMarket.fixedBuyerPayoff]
      have hltV : M.fixedBuyerPayoff (.inl (edgeV e, .eps)) (μ (.inl (edgeV e, .eps))) <
          M.fixedBuyerPayoff (.inl (edgeV e, .eps)) (some (.inr (e, .alphaV))) := by
        rw [hεV]; simp [M, paperReducedMarket, AssignmentMarket.fixedBuyerPayoff]
      have hElt := paperEdgeGadget_welfare_lt_of_unsatisfied G hreg hst e hltU hltV
      have hIcard : (I.card : ℤ) ≤ n := Nat.cast_le.mpr (Finset.card_le_univ I)
      linarith
    exact ⟨I, hIndep, hcard⟩

end Papers.arxiv_2205_06132
