module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shachar Lovett, Raghu Meka, Ian Mertz,
   Toniann Pitassi, Jiapeng Zhang, "Lifting with Sunflowers", lipics-itcs-2022-104, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2022.104. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2022_104.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Decision Tree, Communication, and Real Protocol Basics

This module proves basic upper bounds and structural properties for deterministic decision trees
(`Pdt`), deterministic communication protocols (`PccNat`), and real communication protocols
(`RealProtocol`, `PrccNat`) used throughout the formalization of *Lifting with Sunflowers*.

## Main results

* `Papers.«lipics-itcs-2022-104».exists_solvesDT_le_n`,
  `Papers.«lipics-itcs-2022-104».Pdt_le_depth`,
  `Papers.«lipics-itcs-2022-104».exists_solvesDT_Pdt`,
  `Papers.«lipics-itcs-2022-104».Pdt_le_n`,
  `Papers.«lipics-itcs-2022-104».dt_eval_eq_of_agrees`: basic `Pdt` bounds and certificate property.
* `Papers.«lipics-itcs-2022-104».PccNat_le_depth`,
  `Papers.«lipics-itcs-2022-104».exists_protocol_PccNat`,
  `Papers.«lipics-itcs-2022-104».PccNat_eq_toNat_Pcc`,
  `Papers.«lipics-itcs-2022-104».PccNat_liftSearch_le`,
  `Papers.«lipics-itcs-2022-104».PccNat_liftSearch_le_logb`: `PccNat` simulation upper bounds.
* `Papers.«lipics-itcs-2022-104».toRealProtocol_run`,
  `Papers.«lipics-itcs-2022-104».toRealProtocol_depth`,
  `Papers.«lipics-itcs-2022-104».RealProtocol.Solves.of_toRealProtocol`,
  `Papers.«lipics-itcs-2022-104».PrccNat_le_PccNat`,
  `Papers.«lipics-itcs-2022-104».PrccNat_liftSearch_le`,
  `Papers.«lipics-itcs-2022-104».isTriangle_branchLeftTriangle`,
  `Papers.«lipics-itcs-2022-104».isTriangle_branchRightTriangle`: real protocols and triangle
  decompositions at internal nodes.
-/

public section

namespace Papers.lipics_itcs_2022_104

open Finset

/-! ### Decision Tree Complexity `Pdt` Basics -/

/-- Any total search problem on `Fin n → Bool` is solved by a decision tree of depth at most `n`
querying all coordinates. -/
theorem exists_solvesDT_le_n {n : ℕ} {O : Type*} {f : (Fin n → Bool) → O → Prop}
    (hf : IsTotalSearch f) :
    ∃ t : Cslib.DecisionTree (Fin n) O, SolvesDT t f ∧ t.depth ≤ n := by
  obtain ⟨t, ht, hd⟩ := Cslib.DecisionTree.exists_computes fun z => (hf z).choose
  refine ⟨t, fun z => ?_, hd.trans_eq (Fintype.card_fin n)⟩
  rw [ht z]
  exact (hf z).choose_spec

/-- Any decision tree solving `f` bounds `Pdt f` from above by its depth. -/
theorem Pdt_le_depth {n : ℕ} {O : Type*} {f : (Fin n → Bool) → O → Prop}
    {t : Cslib.DecisionTree (Fin n) O} (ht : SolvesDT t f) :
    Pdt f ≤ t.depth :=
  Nat.sInf_le ⟨t, ht, le_rfl⟩

/-- When a decision tree solves `f`, some solving tree attains depth `Pdt f`. -/
theorem exists_solvesDT_Pdt {n : ℕ} {O : Type*} {f : (Fin n → Bool) → O → Prop}
    (h : ∃ t : Cslib.DecisionTree (Fin n) O, SolvesDT t f) :
    ∃ t : Cslib.DecisionTree (Fin n) O, SolvesDT t f ∧ t.depth = Pdt f := by
  obtain ⟨t₀, ht₀⟩ := h
  obtain ⟨t, ht, htd⟩ := Nat.sInf_mem
    (s := {d : ℕ | ∃ t : Cslib.DecisionTree (Fin n) O, SolvesDT t f ∧ t.depth ≤ d})
    ⟨t₀.depth, t₀, ht₀, le_rfl⟩
  exact ⟨t, ht, le_antisymm htd (Pdt_le_depth ht)⟩

/-- Any total search problem on `Fin n → Bool` has decision tree complexity at most `n`. -/
theorem Pdt_le_n {n : ℕ} {O : Type*} {f : (Fin n → Bool) → O → Prop}
    (hf : IsTotalSearch f) : Pdt f ≤ n := by
  obtain ⟨t, ht, hd⟩ := exists_solvesDT_le_n hf
  exact (Pdt_le_depth ht).trans hd

/-- If two inputs agree on all coordinates queried on the first input, the decision tree outputs
the same value on both. -/
theorem dt_eval_eq_of_agrees {n : ℕ} {O : Type*} (t : Cslib.DecisionTree (Fin n) O)
    {z₁ z₂ : Fin n → Bool} (h : ∀ i ∈ t.queries z₁, z₁ i = z₂ i) :
    t.eval z₁ = t.eval z₂ :=
  (t.eval_eq_of_forall_mem_queries fun i hi => (h i hi).symm).symm

/-! ### Communication Complexity `PccNat` & Upper Bound Basics -/

/-- Any deterministic protocol solving `F` on `univ × univ` bounds `PccNat F` from above by its
depth. -/
theorem PccNat_le_depth {X Y O : Type*} {F : X → Y → O → Prop}
    {p : Cslib.Communication.Protocol X Y O} (hp : p.Solves F Set.univ Set.univ) :
    PccNat F ≤ p.depth :=
  Nat.sInf_le ⟨p, hp, le_rfl⟩

/-- When a deterministic protocol solves `F`, some solving protocol attains depth `PccNat F`. -/
theorem exists_protocol_PccNat {X Y O : Type*} {F : X → Y → O → Prop}
    (h : ∃ p : Cslib.Communication.Protocol X Y O, p.Solves F Set.univ Set.univ) :
    ∃ p : Cslib.Communication.Protocol X Y O, p.Solves F Set.univ Set.univ ∧
      p.depth = PccNat F := by
  obtain ⟨p₀, hp₀⟩ := h
  obtain ⟨p, hp, hpd⟩ := Nat.sInf_mem
    (s := {d : ℕ | ∃ p : Cslib.Communication.Protocol X Y O,
      p.Solves F Set.univ Set.univ ∧ p.depth ≤ d})
    ⟨p₀.depth, p₀, hp₀, le_rfl⟩
  exact ⟨p, hp, le_antisymm hpd (PccNat_le_depth hp)⟩

/-- When `F` is solvable, the natural-number complexity `PccNat F` coerces to `Pcc F` in `ℕ∞`. -/
theorem PccNat_eq_toNat_Pcc {X Y O : Type*} {F : X → Y → O → Prop}
    (h : ∃ p : Cslib.Communication.Protocol X Y O, p.Solves F Set.univ Set.univ) :
    (PccNat F : ℕ∞) = Pcc F := by
  obtain ⟨p, hp, hpd⟩ := exists_protocol_PccNat h
  obtain ⟨q, hq, hqd⟩ := Cslib.Communication.Protocol.exists_solves_depth_eq_ecomplexity h
  refine le_antisymm ?_ ?_
  · calc (PccNat F : ℕ∞) ≤ (q.depth : ℕ∞) := Nat.cast_le.mpr (PccNat_le_depth hq)
      _ = Pcc F := hqd
  · calc Pcc F ≤ (p.depth : ℕ∞) := Cslib.Communication.Protocol.ecomplexity_le_depth hp
      _ = (PccNat F : ℕ∞) := by rw [hpd]

/-- Simulating an optimal decision tree gives `PccNat (liftSearch f) ≤ Pdt f * (⌈log₂ m⌉ + 1)`. -/
theorem PccNat_liftSearch_le {n m : ℕ} {O : Type*} {f : (Fin n → Bool) → O → Prop}
    (hf : IsTotalSearch f) :
    PccNat (liftSearch (m := m) f) ≤ Pdt f * (Nat.clog 2 m + 1) := by
  obtain ⟨t₀, ht₀, _⟩ := exists_solvesDT_le_n hf
  obtain ⟨t, ht, htd⟩ := exists_solvesDT_Pdt ⟨t₀, ht₀⟩
  have hp : (Cslib.Communication.Lifting.ofDecisionTree (m := m) t).Solves
      (liftSearch (m := m) f) Set.univ Set.univ := by
    intro x _ y _
    change f (indGadget x y) ((Cslib.Communication.Lifting.ofDecisionTree (m := m) t).run x y)
    rw [Cslib.Communication.Lifting.run_ofDecisionTree]
    exact ht _
  exact (PccNat_le_depth hp).trans
    ((Cslib.Communication.Lifting.depth_ofDecisionTree_le t).trans_eq (by rw [htd]))

private theorem nat_clog_two_le_logb_add_one {m : ℕ} (hm : 2 ≤ m) :
    (Nat.clog 2 m : ℝ) ≤ Real.logb 2 (m : ℝ) + 1 := by
  have hpos : 0 < Nat.clog 2 m := Nat.clog_pos (by norm_num) (by omega)
  have hlt : 2 ^ (Nat.clog 2 m - 1) < m := by
    rw [← Nat.lt_clog_iff_pow_lt (by norm_num : 1 < 2)]
    omega
  have hlt_real : (2 : ℝ) ^ (Nat.clog 2 m - 1 : ℕ) < (m : ℝ) := by
    exact_mod_cast hlt
  have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) hlt_real
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hlog
  have hcast : ((Nat.clog 2 m - 1 : ℕ) : ℝ) = (Nat.clog 2 m : ℝ) - 1 := by
    rw [Nat.cast_sub hpos, Nat.cast_one]
  linarith

/-- Real-valued communication upper bound `PccNat (liftSearch f) ≤ Pdt f * (log₂ m + 2)` for
`2 ≤ m`. -/
theorem PccNat_liftSearch_le_logb {n m : ℕ} {O : Type*} {f : (Fin n → Bool) → O → Prop}
    (hf : IsTotalSearch f) (hm : 2 ≤ m) :
    (PccNat (liftSearch (m := m) f) : ℝ) ≤ (Pdt f : ℝ) * (Real.logb 2 (m : ℝ) + 2) := by
  have hnat : (PccNat (liftSearch (m := m) f) : ℝ) ≤
      (Pdt f : ℝ) * ((Nat.clog 2 m : ℝ) + 1) := by
    exact_mod_cast PccNat_liftSearch_le (m := m) hf
  have hlog := nat_clog_two_le_logb_add_one hm
  nlinarith

/-! ### Real Communication Protocols `RealProtocol` & `PrccNat` Basics -/

/-- Embedding a deterministic Boolean protocol into a real protocol preserves output. -/
@[simp] theorem toRealProtocol_run {X Y O : Type*} (p : Cslib.Communication.Protocol X Y O)
    (x : X) (y : Y) :
    (toRealProtocol p).run x y = p.run x y := by
  induction p with
  | output o => rfl
  | alice send p₀ p₁ ih₀ ih₁ =>
    have hrun : (toRealProtocol (.alice send p₀ p₁)).run x y =
        @ite _ ((1 / 2 : ℝ) ≤ if send x then 0 else 1) (Classical.propDecidable _)
          ((toRealProtocol p₀).run x y) ((toRealProtocol p₁).run x y) := rfl
    rw [hrun, Cslib.Communication.Protocol.run_alice, ih₀, ih₁]
    cases send x with
    | false => simp; norm_num
    | true => simp
  | bob send p₀ p₁ ih₀ ih₁ =>
    have hrun : (toRealProtocol (.bob send p₀ p₁)).run x y =
        @ite _ ((if send y then (1 : ℝ) else 0) ≤ 1 / 2) (Classical.propDecidable _)
          ((toRealProtocol p₀).run x y) ((toRealProtocol p₁).run x y) := rfl
    rw [hrun, Cslib.Communication.Protocol.run_bob, ih₀, ih₁]
    cases send y with
    | false => simp
    | true => simp; norm_num

/-- Embedding a deterministic Boolean protocol into a real protocol preserves depth. -/
@[simp] theorem toRealProtocol_depth {X Y O : Type*} (p : Cslib.Communication.Protocol X Y O) :
    (toRealProtocol p).depth = p.depth := by
  induction p with
  | output o => rfl
  | alice send p₀ p₁ ih₀ ih₁ =>
    have hdep : (toRealProtocol (.alice send p₀ p₁)).depth =
        max (toRealProtocol p₀).depth (toRealProtocol p₁).depth + 1 := rfl
    rw [hdep, Cslib.Communication.Protocol.depth_alice, ih₀, ih₁]
  | bob send p₀ p₁ ih₀ ih₁ =>
    have hdep : (toRealProtocol (.bob send p₀ p₁)).depth =
        max (toRealProtocol p₀).depth (toRealProtocol p₁).depth + 1 := rfl
    rw [hdep, Cslib.Communication.Protocol.depth_bob, ih₀, ih₁]

/-- If a deterministic Boolean protocol solves `F` on `A × B`, so does its `toRealProtocol`
embedding. -/
theorem RealProtocol.Solves.of_toRealProtocol {X Y O : Type*} {F : X → Y → O → Prop}
    {A : Set X} {B : Set Y} {p : Cslib.Communication.Protocol X Y O}
    (hp : p.Solves F A B) : (toRealProtocol p).Solves F A B := by
  intro x hx y hy
  rw [toRealProtocol_run]
  exact hp x hx y hy

/-- Any real protocol solving `F` on `univ × univ` bounds `PrccNat F` from above by its depth. -/
theorem PrccNat_le_depth {X Y O : Type*} {F : X → Y → O → Prop}
    {p : RealProtocol X Y O} (hp : p.Solves F Set.univ Set.univ) :
    PrccNat F ≤ p.depth :=
  Nat.sInf_le ⟨p, hp, le_rfl⟩

/-- When a real protocol solves `F`, some solving real protocol attains depth `PrccNat F`. -/
theorem exists_realProtocol_PrccNat {X Y O : Type*} {F : X → Y → O → Prop}
    (h : ∃ p : RealProtocol X Y O, p.Solves F Set.univ Set.univ) :
    ∃ p : RealProtocol X Y O, p.Solves F Set.univ Set.univ ∧ p.depth = PrccNat F := by
  obtain ⟨p₀, hp₀⟩ := h
  obtain ⟨p, hp, hpd⟩ := Nat.sInf_mem
    (s := {d : ℕ | ∃ p : RealProtocol X Y O, p.Solves F Set.univ Set.univ ∧ p.depth ≤ d})
    ⟨p₀.depth, p₀, hp₀, le_rfl⟩
  exact ⟨p, hp, le_antisymm hpd (PrccNat_le_depth hp)⟩

/-- Real communication complexity is at most deterministic Boolean communication complexity. -/
theorem PrccNat_le_PccNat {X Y O : Type*} {F : X → Y → O → Prop}
    (h : ∃ p : Cslib.Communication.Protocol X Y O, p.Solves F Set.univ Set.univ) :
    PrccNat F ≤ PccNat F := by
  obtain ⟨p, hp, hpd⟩ := exists_protocol_PccNat h
  exact (PrccNat_le_depth (RealProtocol.Solves.of_toRealProtocol hp)).trans_eq
    ((toRealProtocol_depth p).trans hpd)

/-- Real communication upper bound for lifted total search problems. -/
theorem PrccNat_liftSearch_le {n m : ℕ} {O : Type*} {f : (Fin n → Bool) → O → Prop}
    (hf : IsTotalSearch f) :
    PrccNat (liftSearch (m := m) f) ≤ Pdt f * (Nat.clog 2 m + 1) := by
  obtain ⟨t₀, ht₀, _⟩ := exists_solvesDT_le_n hf
  have hsol : ∃ p : Cslib.Communication.Protocol (Fin n → Fin m) (Fin n → Fin m → Bool) O,
      p.Solves (liftSearch (m := m) f) Set.univ Set.univ := by
    refine ⟨Cslib.Communication.Lifting.ofDecisionTree (m := m) t₀, fun x _ y _ => ?_⟩
    change f (indGadget x y) ((Cslib.Communication.Lifting.ofDecisionTree (m := m) t₀).run x y)
    rw [Cslib.Communication.Lifting.run_ofDecisionTree]
    exact ht₀ _
  exact (PrccNat_le_PccNat hsol).trans (PccNat_liftSearch_le hf)

/-- Left branch subset of `X × Y` where `B y ≤ A x`. -/
@[expose] noncomputable def branchLeftTriangle {α β : Type*} (A : α → ℝ) (B : β → ℝ)
    (X : Finset α) (Y : Finset β) : Finset (α × β) := by
  classical
  exact (X ×ˢ Y).filter fun xy => B xy.2 ≤ A xy.1

/-- Right branch subset of `X × Y` where `A x < B y`. -/
@[expose] noncomputable def branchRightTriangle {α β : Type*} (A : α → ℝ) (B : β → ℝ)
    (X : Finset α) (Y : Finset β) : Finset (α × β) := by
  classical
  exact (X ×ˢ Y).filter fun xy => A xy.1 < B xy.2

@[simp] theorem mem_branchLeftTriangle {α β : Type*} (A : α → ℝ) (B : β → ℝ)
    (X : Finset α) (Y : Finset β) (xy : α × β) :
    xy ∈ branchLeftTriangle A B X Y ↔ xy.1 ∈ X ∧ xy.2 ∈ Y ∧ B xy.2 ≤ A xy.1 := by
  classical
  simp [branchLeftTriangle, mem_product, and_assoc]

@[simp] theorem mem_branchRightTriangle {α β : Type*} (A : α → ℝ) (B : β → ℝ)
    (X : Finset α) (Y : Finset β) (xy : α × β) :
    xy ∈ branchRightTriangle A B X Y ↔ xy.1 ∈ X ∧ xy.2 ∈ Y ∧ A xy.1 < B xy.2 := by
  classical
  simp [branchRightTriangle, mem_product, and_assoc]

/-- The left and right branch triangles partition `X × Y` disjointly. -/
theorem disjoint_branchTriangles {α β : Type*} (A : α → ℝ) (B : β → ℝ)
    (X : Finset α) (Y : Finset β) :
    Disjoint (branchLeftTriangle A B X Y) (branchRightTriangle A B X Y) := by
  rw [Finset.disjoint_left]
  intro xy hL hR
  rw [mem_branchLeftTriangle] at hL
  rw [mem_branchRightTriangle] at hR
  linarith

/-- The union of the left and right branch triangles is `X × Y`. -/
theorem union_branchTriangles {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : α → ℝ) (B : β → ℝ) (X : Finset α) (Y : Finset β) :
    branchLeftTriangle A B X Y ∪ branchRightTriangle A B X Y = X ×ˢ Y := by
  ext xy
  simp only [mem_union, mem_branchLeftTriangle, mem_branchRightTriangle, mem_product]
  constructor
  · rintro (⟨hx, hy, _⟩ | ⟨hx, hy, _⟩) <;> exact ⟨hx, hy⟩
  · rintro ⟨hx, hy⟩
    rcases le_or_gt (B xy.2) (A xy.1) with h | h
    · exact Or.inl ⟨hx, hy, h⟩
    · exact Or.inr ⟨hx, hy, h⟩

private def lexLt {γ : Type*} (f : γ → ℝ) (u v : γ) : Prop :=
  f u < f v ∨ (f u = f v ∧ WellOrderingRel u v)

private theorem lexLt_irrefl {γ : Type*} (f : γ → ℝ) (u : γ) : ¬ lexLt f u u := by
  have := WellOrderingRel.isWellOrder (α := γ)
  rintro (h | ⟨_, h⟩)
  · exact lt_irrefl _ h
  · exact irrefl u h

private theorem lexLt_trans {γ : Type*} (f : γ → ℝ) {u v w : γ}
    (huv : lexLt f u v) (hvw : lexLt f v w) : lexLt f u w := by
  have := WellOrderingRel.isWellOrder (α := γ)
  rcases huv with huv | ⟨heq1, hwo1⟩
  · rcases hvw with hvw | ⟨heq2, _⟩
    · exact Or.inl (huv.trans hvw)
    · exact Or.inl (heq2 ▸ huv)
  · rcases hvw with hvw | ⟨heq2, hwo2⟩
    · exact Or.inl (heq1 ▸ hvw)
    · exact Or.inr ⟨heq1.trans heq2, _root_.trans hwo1 hwo2⟩

private theorem lexLt_trich {γ : Type*} (f : γ → ℝ) {u v : γ} (hne : u ≠ v) :
    lexLt f u v ∨ lexLt f v u := by
  have := WellOrderingRel.isWellOrder (α := γ)
  rcases lt_trichotomy (f u) (f v) with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases trichotomous (r := WellOrderingRel) u v with hwo | rfl | hwo
    · exact Or.inl (Or.inr ⟨h, hwo⟩)
    · exact absurd rfl hne
    · exact Or.inr (Or.inr ⟨h.symm, hwo⟩)
  · exact Or.inr (Or.inl h)

private theorem lexLt_le {γ : Type*} {f : γ → ℝ} {u v : γ} (h : lexLt f u v) : f u ≤ f v := by
  rcases h with h | ⟨h, _⟩
  · exact h.le
  · exact h.le

/-- The left branch set `{ (x, y) ∈ X × Y | B y ≤ A x }` is a combinatorial triangle. -/
theorem isTriangle_branchLeftTriangle {α β : Type*} (A : α → ℝ) (B : β → ℝ)
    (X : Finset α) (Y : Finset β) :
    IsTriangle X Y (branchLeftTriangle A B X Y) := by
  refine ⟨?_, lexLt (fun x => -A x), lexLt B,
    fun x _ => lexLt_irrefl _ x,
    fun x₁ _ x₂ _ x₃ _ => lexLt_trans _,
    fun x₁ _ x₂ _ => lexLt_trich _,
    fun y _ => lexLt_irrefl _ y,
    fun y₁ _ y₂ _ y₃ _ => lexLt_trans _,
    fun y₁ _ y₂ _ => lexLt_trich _,
    ?_, ?_⟩
  · intro xy hxy
    rw [mem_branchLeftTriangle] at hxy
    exact mem_product.mpr ⟨hxy.1, hxy.2.1⟩
  · intro x₁ hx₁ x₂ _ y hy hlt hmem
    rw [mem_branchLeftTriangle] at hmem ⊢
    have hA : A x₂ ≤ A x₁ := neg_le_neg_iff.mp (lexLt_le (f := fun x => -A x) hlt)
    exact ⟨hx₁, hy, hmem.2.2.trans hA⟩
  · intro x hx y₁ hy₁ y₂ _ hlt hmem
    rw [mem_branchLeftTriangle] at hmem ⊢
    have hB : B y₁ ≤ B y₂ := lexLt_le (f := B) hlt
    exact ⟨hx, hy₁, hB.trans hmem.2.2⟩

/-- The right branch set `{ (x, y) ∈ X × Y | A x < B y }` is a combinatorial triangle. -/
theorem isTriangle_branchRightTriangle {α β : Type*} (A : α → ℝ) (B : β → ℝ)
    (X : Finset α) (Y : Finset β) :
    IsTriangle X Y (branchRightTriangle A B X Y) := by
  refine ⟨?_, lexLt A, lexLt (fun y => -B y),
    fun x _ => lexLt_irrefl _ x,
    fun x₁ _ x₂ _ x₃ _ => lexLt_trans _,
    fun x₁ _ x₂ _ => lexLt_trich _,
    fun y _ => lexLt_irrefl _ y,
    fun y₁ _ y₂ _ y₃ _ => lexLt_trans _,
    fun y₁ _ y₂ _ => lexLt_trich _,
    ?_, ?_⟩
  · intro xy hxy
    rw [mem_branchRightTriangle] at hxy
    exact mem_product.mpr ⟨hxy.1, hxy.2.1⟩
  · intro x₁ hx₁ x₂ _ y hy hlt hmem
    rw [mem_branchRightTriangle] at hmem ⊢
    have hA : A x₁ ≤ A x₂ := lexLt_le (f := A) hlt
    exact ⟨hx₁, hy, hA.trans_lt hmem.2.2⟩
  · intro x hx y₁ hy₁ y₂ _ hlt hmem
    rw [mem_branchRightTriangle] at hmem ⊢
    have hB : B y₂ ≤ B y₁ := neg_le_neg_iff.mp (lexLt_le (f := fun y => -B y) hlt)
    exact ⟨hx, hy₁, hmem.2.2.trans_le hB⟩

end Papers.lipics_itcs_2022_104
