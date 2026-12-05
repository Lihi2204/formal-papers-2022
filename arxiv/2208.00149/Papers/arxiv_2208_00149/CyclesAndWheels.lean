module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shahul Hameed K, Albin Mathew, Germina K A,
   Thomas Zaslavsky, "Vector Valued Switching in Signed Graphs", arXiv:2208.00149,
   https://arxiv.org/abs/2208.00149. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_00149.Defs
public import Papers.arxiv_2208_00149.Switching
public import Papers.arxiv_2208_00149.Bounds
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Cycles, Unicyclic Signed Graphs, Wheels, and Switching Counterexamples

This module establishes the balancing and strong balancing dimensions of unbalanced signed cycles,
finite connected unicyclic signed graphs, and antibalanced signed wheels, together with explicit
constructions demonstrating non-invariance of strong balancing dimension under ordinary switching
and non-additivity over connected components, all proved under standard Lean axioms.

## Main declarations

* **Canonical unbalanced cycles**: `negCycle`, `not_isBalanced_negCycle`,
  `exists_switchBy_negCycle_of_not_isBalanced`, `prop_lem1`, `rmk_C3_sbdim`.
* **Four-cycle and switching counterexamples**: `fig1C4`, `ex1_C4`,
  `card_omega2_neg_dotProd_eq_three`, `fig2Graph`, `fig2Signed`, `fig2Eta`,
  `rmk_fig2_fig3_sbdim_not_one_switching_invariant`.
* **Disjoint copies and component counterexamples**: `disjointCopies`,
  `rmk_three_C3_counterexample`, `rmk_sbdim_components_counterexample_C4`,
  `rmk_sbdim_components_counterexample_9C3`.
* **Unicyclic signed graphs**: `ex2_unicyclic`.
* **Antibalanced signed wheels**: `wheelGraph`, `canonicalNegWheel`, `prop1_antibalanced_wheel`,
  `rmk_W4_sbdim`.
-/

public section

namespace Papers.arxiv_2208_00149

open SimpleGraph
open SimpleGraph.SignedGraph

/-! ### 1. Canonical Unbalanced Cycles and Switching Reduction -/

section CanonicalCycles

private theorem edgeSign_switchBy_adj {V : Type*} (S : SignedGraph V) (η : V → ℤˣ)
    {u v : V} (h : (S.switchBy η).ground.Adj u v) :
    (S.switchBy η).edgeSign h = η u * S.edgeSign ((ground_switchBy S η) ▸ h) * η v :=
  S.edgeSign_switchBy η ((ground_switchBy S η) ▸ h)

private theorem edgeSign_toAllPos_adj {V : Type*} (G : SimpleGraph V) {u v : V}
    (h : G.toAllPos.ground.Adj u v) : G.toAllPos.edgeSign h = 1 :=
  edgeSign_toAllPos G (by rwa [ground_toAllPos] at h)

private theorem edgeSign_toAllNeg_adj {V : Type*} (G : SimpleGraph V) {u v : V}
    (h : G.toAllNeg.ground.Adj u v) : G.toAllNeg.edgeSign h = -1 :=
  edgeSign_toAllNeg G (by rwa [ground_toAllNeg] at h)

private theorem cycleGraph_adj_iff_val {n : ℕ} (hn : 3 ≤ n) {u v : Fin n} :
    (cycleGraph n).Adj u v ↔
      u.val + 1 = v.val ∨ v.val + 1 = u.val ∨
        (u.val = 0 ∧ v.val = n - 1) ∨ (v.val = 0 ∧ u.val = n - 1) := by
  rw [SimpleGraph.cycleGraph_adj']
  have hsub : ∀ a b : Fin n,
      (a - b).val = 1 ↔ b.val + 1 = a.val ∨ (a.val = 0 ∧ b.val = n - 1) := by
    intro a b
    rw [Fin.val_sub]
    have ha := a.isLt; have hb := b.isLt
    constructor
    · intro h
      by_cases hle : b.val ≤ a.val
      · have hmod : (n - b.val + a.val) % n = a.val - b.val := by
          have heq : n - b.val + a.val = (a.val - b.val) + n := by omega
          rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod] at h; exact Or.inl (by omega)
      · rw [Nat.mod_eq_of_lt (by omega)] at h; exact Or.inr ⟨by omega, by omega⟩
    · rintro (h | ⟨ha0, hbn⟩)
      · have heq : n - b.val + a.val = 1 + n := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · have heq : n - b.val + a.val = 1 := by omega
        rw [heq, Nat.mod_eq_of_lt (by omega)]
  rw [hsub u v, hsub v u]; tauto

/-- The canonical unbalanced cycle on `Fin n`, with ground graph `cycleGraph n`, edge `{0, n - 1}`
negative (when `0 < n`), and all other edges positive. -/
def negCycle (n : ℕ) : SignedGraph (Fin n) where
  ground := cycleGraph n
  sign e :=
    if h : 0 < n then
      if e.1 = s(⟨0, h⟩, ⟨n - 1, Nat.sub_lt h Nat.zero_lt_one⟩) then -1 else 1
    else 1

@[simp]
theorem negCycle_ground (n : ℕ) : (negCycle n).ground = cycleGraph n := by rfl

theorem edgeSign_negCycle {n : ℕ} (hn : 0 < n) {u v : Fin n} (h : (negCycle n).ground.Adj u v) :
    (negCycle n).edgeSign h =
      if s(u, v) = s(⟨0, hn⟩, ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩) then -1 else 1 := by
  simp [negCycle, edgeSign_def, hn]

private theorem cycleGraph_adj_step {n : ℕ} (hn : 3 ≤ n) (k : ℕ) (hk : k + 1 < n) :
    (cycleGraph n).Adj ⟨k, by omega⟩ ⟨k + 1, hk⟩ :=
  (cycleGraph_adj_iff_val hn).mpr (Or.inl rfl)

private theorem cycleGraph_adj_wrap {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).Adj ⟨0, by omega⟩ ⟨n - 1, by omega⟩ :=
  (cycleGraph_adj_iff_val hn).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))

private theorem edgeSign_negCycle_step {n : ℕ} (hn : 3 ≤ n) (k : ℕ) (hk : k + 1 < n)
    (h : (negCycle n).ground.Adj ⟨k, by omega⟩ ⟨k + 1, hk⟩) :
    (negCycle n).edgeSign h = 1 := by
  rw [edgeSign_negCycle (by omega)]
  refine ite_eq_right_iff.mpr fun heq ↦ False.elim ?_
  rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have h1' := congrArg Fin.val h1; have h2' := congrArg Fin.val h2; simp at h1' h2'; omega
  · have h1' := congrArg Fin.val h1; have h2' := congrArg Fin.val h2; simp at h1' h2'

private theorem edgeSign_negCycle_wrap {n : ℕ} (hn : 3 ≤ n)
    (h : (negCycle n).ground.Adj ⟨0, by omega⟩ ⟨n - 1, by omega⟩) :
    (negCycle n).edgeSign h = -1 := by
  rw [edgeSign_negCycle (by omega)]
  exact ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne

/-- For `n ≥ 3`, the canonical negative cycle `negCycle n` is unbalanced. -/
theorem not_isBalanced_negCycle {n : ℕ} (hn : 3 ≤ n) : ¬ IsBalanced (negCycle n) := by
  rw [thm1_isBalanced_iff]
  rintro ⟨η, hη⟩
  have hEq := (ext_edgeSign_iff.mp hη).2
  have hstep : ∀ k (hk : k < n), η ⟨k, hk⟩ = η ⟨0, by omega⟩ := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      have hadj : (negCycle n).ground.Adj ⟨k, by omega⟩ ⟨k + 1, hk⟩ :=
        (negCycle_ground n).symm ▸ cycleGraph_adj_step hn k hk
      have hsign := hEq (ground_switchBy _ _ ▸ hadj) (ground_toAllPos _ ▸ hadj)
      rw [edgeSign_switchBy_adj, edgeSign_negCycle_step hn k hk, edgeSign_toAllPos_adj,
        mul_one] at hsign
      have hmul : η ⟨k, by omega⟩ * (η ⟨k, by omega⟩ * η ⟨k + 1, hk⟩) = η ⟨k, by omega⟩ * 1 :=
        congrArg (η ⟨k, by omega⟩ * ·) hsign
      rw [← mul_assoc, Int.units_mul_self, one_mul, mul_one] at hmul
      exact hmul.trans hprev
  have hwrap : (negCycle n).ground.Adj ⟨0, by omega⟩ ⟨n - 1, by omega⟩ :=
    (negCycle_ground n).symm ▸ cycleGraph_adj_wrap hn
  have hsign := hEq (ground_switchBy _ _ ▸ hwrap) (ground_toAllPos _ ▸ hwrap)
  rw [edgeSign_switchBy_adj, edgeSign_negCycle_wrap hn, edgeSign_toAllPos_adj,
    hstep (n - 1) (by omega)] at hsign
  have hcalc : η ⟨0, by omega⟩ * (-1 : ℤˣ) * η ⟨0, by omega⟩ = -1 := by
    calc η ⟨0, by omega⟩ * (-1 : ℤˣ) * η ⟨0, by omega⟩
        = (η ⟨0, by omega⟩ * η ⟨0, by omega⟩) * (-1 : ℤˣ) := by ac_rfl
      _ = -1 := by rw [Int.units_mul_self, one_mul]
  rw [hcalc] at hsign
  exact absurd hsign (by decide)

private def cyclePathPot {n : ℕ} (hn : 3 ≤ n) (S : SignedGraph (Fin n))
    (hG : S.ground = cycleGraph n) : ∀ k : ℕ, k < n → ℤˣ
  | 0, _ => 1
  | k + 1, hk =>
    cyclePathPot hn S hG k (by omega) * S.edgeSign (hG.symm ▸ cycleGraph_adj_step hn k hk)

/-- Every unbalanced signed graph whose underlying graph is `cycleGraph n` (`n ≥ 3`) is
`1`-switching equivalent to `negCycle n`. -/
theorem exists_switchBy_negCycle_of_not_isBalanced {n : ℕ} (hn : 3 ≤ n)
    {S : SignedGraph (Fin n)} (hG : S.ground = cycleGraph n) (hunb : ¬ IsBalanced S) :
    ∃ η : Fin n → ℤˣ, S.switchBy η = negCycle n := by
  let η : Fin n → ℤˣ := fun v ↦ cyclePathPot hn S hG v.val v.isLt
  have hstep : ∀ (k : ℕ) (hk : k + 1 < n)
      (h : (S.switchBy η).ground.Adj ⟨k, by omega⟩ ⟨k + 1, hk⟩),
      (S.switchBy η).edgeSign h = 1 := fun k hk h ↦ by
    rw [edgeSign_switchBy_adj]
    change η ⟨k, by omega⟩ * S.edgeSign _ * (η ⟨k, by omega⟩ * S.edgeSign _) = 1
    exact Int.units_mul_self _
  have hwrap_adj : (S.switchBy η).ground.Adj ⟨0, by omega⟩ ⟨n - 1, by omega⟩ :=
    (ground_switchBy S η).symm ▸ hG.symm ▸ cycleGraph_adj_wrap hn
  have hwrap_neg : (S.switchBy η).edgeSign hwrap_adj = -1 := by
    rcases Int.units_eq_one_or ((S.switchBy η).edgeSign hwrap_adj) with h1 | hm1
    · exfalso
      apply hunb
      rw [thm1_isBalanced_iff]
      refine ⟨η, ext_edgeSign (by rw [ground_switchBy, ground_toAllPos]) ?_⟩
      intro u v h₁ h₂
      rw [edgeSign_toAllPos_adj]
      have hadj : (cycleGraph n).Adj u v := by rw [← hG, ← ground_toAllPos S.ground]; exact h₂
      rcases (cycleGraph_adj_iff_val hn).mp hadj with huv | hvu | ⟨hu, hv⟩ | ⟨hv, hu⟩
      · have hs : (S.switchBy η).ground.Adj ⟨u.val, by omega⟩ ⟨u.val + 1, by omega⟩ :=
          (ground_switchBy S η).symm ▸ hG.symm ▸ cycleGraph_adj_step hn u.val (by omega)
        exact ((S.switchBy η).edgeSign_congr (Fin.ext rfl) (Fin.ext huv.symm) h₁ hs).trans
          (hstep u.val (by omega) hs)
      · have hs : (S.switchBy η).ground.Adj ⟨v.val, by omega⟩ ⟨v.val + 1, by omega⟩ :=
          (ground_switchBy S η).symm ▸ hG.symm ▸ cycleGraph_adj_step hn v.val (by omega)
        rw [← (S.switchBy η).edgeSign_symm h₁]
        exact ((S.switchBy η).edgeSign_congr (Fin.ext rfl) (Fin.ext hvu.symm) h₁.symm hs).trans
          (hstep v.val (by omega) hs)
      · exact ((S.switchBy η).edgeSign_congr (Fin.ext hu) (Fin.ext hv) h₁ hwrap_adj).trans h1
      · rw [← (S.switchBy η).edgeSign_symm h₁]
        exact ((S.switchBy η).edgeSign_congr (Fin.ext hv) (Fin.ext hu) h₁.symm hwrap_adj).trans h1
    · exact hm1
  refine ⟨η, ext_edgeSign (by rw [ground_switchBy, hG, negCycle_ground]) ?_⟩
  intro u v h₁ h₂
  have hadj : (cycleGraph n).Adj u v := (negCycle_ground n) ▸ h₂
  rcases (cycleGraph_adj_iff_val hn).mp hadj with huv | hvu | ⟨hu, hv⟩ | ⟨hv, hu⟩
  · have hs₁ : (S.switchBy η).ground.Adj ⟨u.val, by omega⟩ ⟨u.val + 1, by omega⟩ :=
      (ground_switchBy S η).symm ▸ hG.symm ▸ cycleGraph_adj_step hn u.val (by omega)
    have hs₂ : (negCycle n).ground.Adj ⟨u.val, by omega⟩ ⟨u.val + 1, by omega⟩ :=
      (negCycle_ground n).symm ▸ cycleGraph_adj_step hn u.val (by omega)
    rw [(S.switchBy η).edgeSign_congr (Fin.ext rfl) (Fin.ext huv.symm) h₁ hs₁,
      hstep u.val (by omega) hs₁,
      (negCycle n).edgeSign_congr (Fin.ext rfl) (Fin.ext huv.symm) h₂ hs₂,
      edgeSign_negCycle_step hn u.val (by omega) hs₂]
  · have hs₁ : (S.switchBy η).ground.Adj ⟨v.val, by omega⟩ ⟨v.val + 1, by omega⟩ :=
      (ground_switchBy S η).symm ▸ hG.symm ▸ cycleGraph_adj_step hn v.val (by omega)
    have hs₂ : (negCycle n).ground.Adj ⟨v.val, by omega⟩ ⟨v.val + 1, by omega⟩ :=
      (negCycle_ground n).symm ▸ cycleGraph_adj_step hn v.val (by omega)
    rw [← (S.switchBy η).edgeSign_symm h₁, ← (negCycle n).edgeSign_symm h₂,
      (S.switchBy η).edgeSign_congr (Fin.ext rfl) (Fin.ext hvu.symm) h₁.symm hs₁,
      hstep v.val (by omega) hs₁,
      (negCycle n).edgeSign_congr (Fin.ext rfl) (Fin.ext hvu.symm) h₂.symm hs₂,
      edgeSign_negCycle_step hn v.val (by omega) hs₂]
  · have hw₂ : (negCycle n).ground.Adj ⟨0, by omega⟩ ⟨n - 1, by omega⟩ :=
      (negCycle_ground n).symm ▸ cycleGraph_adj_wrap hn
    rw [(S.switchBy η).edgeSign_congr (Fin.ext hu) (Fin.ext hv) h₁ hwrap_adj, hwrap_neg,
      (negCycle n).edgeSign_congr (Fin.ext hu) (Fin.ext hv) h₂ hw₂,
      edgeSign_negCycle_wrap hn hw₂]
  · have hw₂ : (negCycle n).ground.Adj ⟨0, by omega⟩ ⟨n - 1, by omega⟩ :=
      (negCycle_ground n).symm ▸ cycleGraph_adj_wrap hn
    rw [← (S.switchBy η).edgeSign_symm h₁, ← (negCycle n).edgeSign_symm h₂,
      (S.switchBy η).edgeSign_congr (Fin.ext hv) (Fin.ext hu) h₁.symm hwrap_adj, hwrap_neg,
      (negCycle n).edgeSign_congr (Fin.ext hv) (Fin.ext hu) h₂.symm hw₂,
      edgeSign_negCycle_wrap hn hw₂]

end CanonicalCycles

/-! ### 2. The Unbalanced Four-Cycle `C_4^-` -/

section ExampleC4

/-- The unbalanced four-cycle with negative edge `{0, 1}` and positive edges `{1, 2}`, `{2, 3}`,
`{3, 0}`. -/
def fig1C4 : SignedGraph (Fin 4) where
  ground := cycleGraph 4
  sign e := if e.1 = s((0 : Fin 4), (1 : Fin 4)) then -1 else 1

@[simp]
theorem fig1C4_ground : fig1C4.ground = cycleGraph 4 := by rfl

/-- Explicit injective `2`-positive switching function for `fig1C4`. -/
def fig1Zeta : Fin 4 → Fin 2 → ℤ
  | 0 => ![-1, 0]
  | 1 => ![1, -1]
  | 2 => ![0, -1]
  | 3 => ![-1, -1]

theorem fig1Zeta_def (v : Fin 4) :
    fig1Zeta v =
      match v with
      | 0 => ![-1, 0] | 1 => ![1, -1] | 2 => ![0, -1] | 3 => ![-1, -1] := by
  fin_cases v <;> rfl

/-- The signed four-cycle `fig1C4` admits an injective `2`-positive switching function and
satisfies `bdim fig1C4 = 2` and `sbdim fig1C4 = 2`. -/
theorem ex1_C4 :
    IsStrongKPositive fig1C4 2 fig1Zeta ∧ bdim fig1C4 = 2 ∧ sbdim fig1C4 = 2 := by
  have hinj : Function.Injective fig1Zeta := by
    intro u v huv
    fin_cases u <;> fin_cases v
    all_goals first
      | rfl
      | (exfalso; have h0 := congrFun huv 0; have h1 := congrFun huv 1
         simp [fig1Zeta] at h0 h1)
  have hstrong : IsStrongKPositive fig1C4 2 fig1Zeta := by
    rw [isStrongKPositive_def, isKPositive_iff]
    refine ⟨⟨fun v ↦ (isOmegaVec_def _).mpr fun i ↦ ?_, fun u v h ↦ ?_⟩, hinj⟩
    · fin_cases v <;> fin_cases i <;>
        first | exact isOmegaCoord_one | exact isOmegaCoord_zero | exact isOmegaCoord_neg_one
    · have hadj : u - v = 1 ∨ v - u = 1 :=
        (SimpleGraph.cycleGraph_adj (n := 2)).mp (fig1C4_ground ▸ h)
      fin_cases u <;> fin_cases v
      all_goals first
        | (exfalso; exact absurd hadj (by decide))
        | (simp [fig1C4, fig1Zeta, edgeSign_def, dotProd_def, Fin.sum_univ_two])
  have hunb : ¬ IsBalanced fig1C4 := by
    rw [thm1_isBalanced_iff]
    rintro ⟨η, hη⟩
    have hEq := (ext_edgeSign_iff.mp hη).2
    have h01 : fig1C4.ground.Adj 0 1 := by rw [fig1C4_ground, SimpleGraph.cycleGraph_adj]; decide
    have h12 : fig1C4.ground.Adj 1 2 := by rw [fig1C4_ground, SimpleGraph.cycleGraph_adj]; decide
    have h23 : fig1C4.ground.Adj 2 3 := by rw [fig1C4_ground, SimpleGraph.cycleGraph_adj]; decide
    have h30 : fig1C4.ground.Adj 3 0 := by rw [fig1C4_ground, SimpleGraph.cycleGraph_adj]; decide
    have hs : ∀ {a b : Fin 4} (h : fig1C4.ground.Adj a b),
        η a * fig1C4.edgeSign h * η b = 1 := fun {a b} h ↦ by
      have heq := hEq (ground_switchBy _ _ ▸ h) (ground_toAllPos _ ▸ h)
      rw [edgeSign_switchBy_adj, edgeSign_toAllPos_adj] at heq; exact heq
    have s01 : fig1C4.edgeSign h01 = -1 := by simp [fig1C4, edgeSign_def]
    have s12 : fig1C4.edgeSign h12 = 1 := by simp [fig1C4, edgeSign_def]
    have s23 : fig1C4.edgeSign h23 = 1 := by simp [fig1C4, edgeSign_def]
    have s30 : fig1C4.edgeSign h30 = 1 := by simp [fig1C4, edgeSign_def]
    have e01 : η 0 * (-1 : ℤˣ) * η 1 = 1 := s01 ▸ hs h01
    have e12 : η 1 * (1 : ℤˣ) * η 2 = 1 := s12 ▸ hs h12
    have e23 : η 2 * (1 : ℤˣ) * η 3 = 1 := s23 ▸ hs h23
    have e30 : η 3 * (1 : ℤˣ) * η 0 = 1 := s30 ▸ hs h30
    have hprod : (η 0 * (-1 : ℤˣ) * η 1) * (η 1 * (1 : ℤˣ) * η 2) *
        (η 2 * (1 : ℤˣ) * η 3) * (η 3 * (1 : ℤˣ) * η 0) = 1 := by
      rw [e01, e12, e23, e30]; rfl
    have hsimp : (η 0 * (-1 : ℤˣ) * η 1) * (η 1 * (1 : ℤˣ) * η 2) *
        (η 2 * (1 : ℤˣ) * η 3) * (η 3 * (1 : ℤˣ) * η 0) = -1 := by
      calc (η 0 * (-1 : ℤˣ) * η 1) * (η 1 * (1 : ℤˣ) * η 2) *
            (η 2 * (1 : ℤˣ) * η 3) * (η 3 * (1 : ℤˣ) * η 0)
          = (η 0 * η 0) * (η 1 * η 1) * (η 2 * η 2) * (η 3 * η 3) * (-1 : ℤˣ) := by
            simp only [mul_one]; ac_rfl
        _ = -1 := by simp [Int.units_mul_self]
    rw [hsimp] at hprod; exact absurd hprod (by decide)
  have hge_bdim : 2 ≤ bdim fig1C4 := by
    have h1 := one_le_bdim fig1C4
    have hne : bdim fig1C4 ≠ 1 := mt (thm4_bdim fig1C4).mp hunb
    omega
  have hle_sbdim : sbdim fig1C4 ≤ 2 :=
    sbdim_le_of_hasStrongKPositive (by decide) ((hasStrongKPositive_def _ _).mpr ⟨_, hstrong⟩)
  have hle_bdim := bdim_le_sbdim fig1C4
  exact ⟨hstrong, by omega, by omega⟩

end ExampleC4

/-! ### 3. Non-Invariance of `sbdim` Under `1`-Switching -/

section SwitchingNonInvariance

private theorem omegaFinset_two_eq :
    omegaFinset 2 =
      {![-1, -1], ![-1, 0], ![-1, 1], ![0, -1], ![0, 0], ![0, 1],
        ![1, -1], ![1, 0], ![1, 1]} := by
  ext v
  simp only [mem_omegaFinset, isOmegaVec_def, Fin.forall_fin_two, isOmegaCoord_def,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨h0, h1⟩
    rcases h0 with h0 | h0 | h0 <;> rcases h1 with h1 | h1 | h1
    · left; ext i; fin_cases i <;> simp [h0, h1]
    · right; left; ext i; fin_cases i <;> simp [h0, h1]
    · right; right; left; ext i; fin_cases i <;> simp [h0, h1]
    · right; right; right; left; ext i; fin_cases i <;> simp [h0, h1]
    · right; right; right; right; left; ext i; fin_cases i <;> simp [h0, h1]
    · right; right; right; right; right; left; ext i; fin_cases i <;> simp [h0, h1]
    · right; right; right; right; right; right; left; ext i; fin_cases i <;> simp [h0, h1]
    · right; right; right; right; right; right; right; left; ext i; fin_cases i <;> simp [h0, h1]
    · right; right; right; right; right; right; right; right; ext i; fin_cases i <;> simp [h0, h1]
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> decide

/-- For every nonzero ternary vector `α ∈ Ω^2`, exactly three vectors `β ∈ Ω^2` satisfy
`⟨α, β⟩ < 0`. -/
theorem card_omega2_neg_dotProd_eq_three {α : Fin 2 → ℤ} (hα : IsOmegaVec α) (hne : α ≠ 0) :
    ((omegaFinset 2).filter fun β ↦ dotProd α β < 0).card = 3 := by
  have hmem : α ∈ omegaFinset 2 := mem_omegaFinset.mpr hα
  rw [omegaFinset_two_eq] at hmem ⊢
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  simp only [dotProd_def, Fin.sum_univ_two]
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · exact absurd (by ext i; fin_cases i <;> rfl) hne
  · decide
  · decide
  · decide
  · decide

/-- The seven-vertex graph whose vertex `2` has four neighbors `0, 1, 3, 4` and whose vertices
`2, 3, 5, 6, 4` form a `5`-cycle. -/
def fig2Graph : SimpleGraph (Fin 7) where
  Adj u v :=
    s(u, v) = s(0, 2) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(3, 2) ∨
      s(u, v) = s(4, 2) ∨ s(u, v) = s(3, 5) ∨ s(u, v) = s(4, 6) ∨ s(u, v) = s(5, 6)
  symm := ⟨fun _ _ h ↦ by simpa [Sym2.eq_swap] using h⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp at h⟩

theorem fig2Graph_adj (u v : Fin 7) :
    fig2Graph.Adj u v ↔
      s(u, v) = s(0, 2) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(3, 2) ∨
        s(u, v) = s(4, 2) ∨ s(u, v) = s(3, 5) ∨ s(u, v) = s(4, 6) ∨ s(u, v) = s(5, 6) := by rfl

/-- The all-negative signing of `fig2Graph`. -/
def fig2Signed : SignedGraph (Fin 7) := fig2Graph.toAllNeg

theorem fig2Signed_def : fig2Signed = fig2Graph.toAllNeg := by rfl

@[simp]
theorem fig2Signed_ground : fig2Signed.ground = fig2Graph := by rfl

/-- Injective `3`-positive switching function for `fig2Signed`. -/
def fig2Zeta : Fin 7 → Fin 3 → ℤ
  | 0 => ![1, 0, 0] | 1 => ![0, 0, 1] | 2 => ![-1, -1, -1] | 3 => ![0, 1, 0]
  | 4 => ![-1, 1, 1] | 5 => ![1, -1, 1] | 6 => ![1, 1, -1]

/-- Ordinary `1`-switching function flipping vertices `0` and `1` of `fig2Signed`. -/
def fig2Eta : Fin 7 → ℤˣ
  | 0 => -1 | 1 => -1 | _ => 1

/-- Injective `2`-positive switching function for `fig2Signed.switchBy fig2Eta`. -/
def fig3Zeta : Fin 7 → Fin 2 → ℤ
  | 0 => ![1, 1] | 1 => ![1, -1] | 2 => ![1, 0] | 3 => ![-1, 1]
  | 4 => ![-1, -1] | 5 => ![0, -1] | 6 => ![0, 1]

/-- Strong balancing dimension is not `1`-switching invariant: `fig2Signed` has `sbdim = 3`,
whereas its `1`-switching `fig2Signed.switchBy fig2Eta` has `sbdim = 2`. -/
theorem rmk_fig2_fig3_sbdim_not_one_switching_invariant :
    sbdim fig2Signed = 3 ∧ sbdim (fig2Signed.switchBy fig2Eta) = 2 := by
  have hnot2 : ¬ HasStrongKPositive fig2Signed 2 := by
    rw [hasStrongKPositive_def]
    rintro ⟨ζ, hζ⟩
    obtain ⟨hζpos, hinj⟩ := (isStrongKPositive_def _ _ _).mp hζ
    have hζsw : IsKSwitching fig2Signed 2 ζ := ((isKPositive_def _ _ _).mp hζpos).1
    obtain ⟨hΩ, hpos⟩ := (isKPositive_iff _ _ _).mp hζpos
    have h20 : fig2Signed.ground.Adj 2 0 := by rw [fig2Signed_ground, fig2Graph_adj]; decide
    have hne : ζ 2 ≠ 0 := fun h0 ↦ rmk_zero hζsw h0 0 h20
    let nbrs : Finset (Fin 7) := {0, 1, 3, 4}
    have hsub : nbrs.image ζ ⊆ (omegaFinset 2).filter fun β ↦ dotProd (ζ 2) β < 0 := by
      intro β hβ
      rcases Finset.mem_image.mp hβ with ⟨u, hu, rfl⟩
      refine Finset.mem_filter.mpr ⟨mem_omegaFinset.mpr (hΩ u), ?_⟩
      have hadj : fig2Signed.ground.Adj 2 u := by
        simp only [nbrs, Finset.mem_insert, Finset.mem_singleton] at hu
        rw [fig2Signed_ground, fig2Graph_adj]
        rcases hu with rfl | rfl | rfl | rfl <;> decide
      have hp := hpos hadj
      have hsg : fig2Signed.edgeSign hadj = -1 :=
        edgeSign_toAllNeg fig2Graph (fig2Signed_ground ▸ hadj)
      rw [hsg] at hp; simp only [Units.val_neg, Units.val_one] at hp; omega
    have hcard4 : (nbrs.image ζ).card = 4 := by
      rw [Finset.card_image_of_injective _ hinj]; decide
    have hle := Finset.card_le_card hsub
    rw [hcard4, card_omega2_neg_dotProd_eq_three (hΩ 2) hne] at hle; omega
  have hfig2_sign : ∀ {u v : Fin 7} (h : fig2Signed.ground.Adj u v), fig2Signed.edgeSign h = -1 :=
    fun h ↦ edgeSign_toAllNeg fig2Graph (fig2Signed_ground ▸ h)
  have hnotpos2 : ¬ IsAllPos fig2Signed := by
    intro hall
    have h20 : fig2Signed.ground.Adj 2 0 := by rw [fig2Signed_ground, fig2Graph_adj]; decide
    have h1 := (isAllPos_iff _).mp hall h20
    rw [hfig2_sign h20] at h1
    exact absurd h1 (by decide)
  have hge3 : 3 ≤ sbdim fig2Signed := by
    by_contra hlt
    exact hnot2 ((hasStrongKPositive_sbdim_of_not_isAllPos hnotpos2).mono (by omega))
  have hstrong2 : IsStrongKPositive fig2Signed 3 fig2Zeta := by
    rw [isStrongKPositive_def, isKPositive_iff]
    refine ⟨⟨fun v ↦ (isOmegaVec_def _).mpr fun i ↦ ?_, fun u v h ↦ ?_⟩, ?_⟩
    · fin_cases v <;> fin_cases i <;>
        first | exact isOmegaCoord_one | exact isOmegaCoord_zero | exact isOmegaCoord_neg_one
    · have hadj : fig2Graph.Adj u v := fig2Signed_ground ▸ h
      rw [fig2Graph_adj] at hadj
      rw [hfig2_sign h]
      fin_cases u <;> fin_cases v
      all_goals first
        | (exfalso; exact absurd hadj (by decide))
        | (simp [fig2Zeta, dotProd_def, Fin.sum_univ_three])
    · intro u v huv
      fin_cases u <;> fin_cases v
      all_goals first
        | rfl
        | (exfalso; have h0 := congrFun huv 0; have h1 := congrFun huv 1; have h2 := congrFun huv 2
           simp [fig2Zeta] at h0 h1 h2)
  have hle3 : sbdim fig2Signed ≤ 3 :=
    sbdim_le_of_hasStrongKPositive (by decide) ((hasStrongKPositive_def _ _).mpr ⟨_, hstrong2⟩)
  have hstrong3 : IsStrongKPositive (fig2Signed.switchBy fig2Eta) 2 fig3Zeta := by
    rw [isStrongKPositive_def, isKPositive_iff]
    refine ⟨⟨fun v ↦ (isOmegaVec_def _).mpr fun i ↦ ?_, fun u v h ↦ ?_⟩, ?_⟩
    · fin_cases v <;> fin_cases i <;>
        first | exact isOmegaCoord_one | exact isOmegaCoord_zero | exact isOmegaCoord_neg_one
    · rw [edgeSign_switchBy_adj]
      have h' : fig2Signed.ground.Adj u v := (ground_switchBy _ _) ▸ h
      have hadj : fig2Graph.Adj u v := fig2Signed_ground ▸ h'
      rw [fig2Graph_adj] at hadj
      rw [hfig2_sign h']
      fin_cases u <;> fin_cases v
      all_goals first
        | (exfalso; exact absurd hadj (by decide))
        | (simp [fig2Eta, fig3Zeta, dotProd_def, Fin.sum_univ_two])
    · intro u v huv
      fin_cases u <;> fin_cases v
      all_goals first
        | rfl
        | (exfalso; have h0 := congrFun huv 0; have h1 := congrFun huv 1
           simp [fig3Zeta] at h0 h1)
  have hle2' : sbdim (fig2Signed.switchBy fig2Eta) ≤ 2 :=
    sbdim_le_of_hasStrongKPositive (by decide) ((hasStrongKPositive_def _ _).mpr ⟨_, hstrong3⟩)
  have hnotpos3 : ¬ IsAllPos (fig2Signed.switchBy fig2Eta) := by
    intro hall
    have h32 : (fig2Signed.switchBy fig2Eta).ground.Adj 3 2 := by
      rw [ground_switchBy, fig2Signed_ground, fig2Graph_adj]; decide
    have h1 := (isAllPos_iff _).mp hall h32
    rw [edgeSign_switchBy_adj, hfig2_sign] at h1
    exact absurd h1 (by decide)
  have hnoiso3 : ∀ v : Fin 7, ∃ w : Fin 7, (fig2Signed.switchBy fig2Eta).ground.Adj v w := by
    intro v
    fin_cases v
    · exact ⟨2, by rw [ground_switchBy, fig2Signed_ground, fig2Graph_adj]; decide⟩
    · exact ⟨2, by rw [ground_switchBy, fig2Signed_ground, fig2Graph_adj]; decide⟩
    · exact ⟨0, by rw [ground_switchBy, fig2Signed_ground, fig2Graph_adj]; decide⟩
    · exact ⟨2, by rw [ground_switchBy, fig2Signed_ground, fig2Graph_adj]; decide⟩
    · exact ⟨2, by rw [ground_switchBy, fig2Signed_ground, fig2Graph_adj]; decide⟩
    · exact ⟨3, by rw [ground_switchBy, fig2Signed_ground, fig2Graph_adj]; decide⟩
    · exact ⟨4, by rw [ground_switchBy, fig2Signed_ground, fig2Graph_adj]; decide⟩
  have hge2' : 2 ≤ sbdim (fig2Signed.switchBy fig2Eta) := by
    have hnat := logbound_nat_pureSbdim (fig2Signed.switchBy fig2Eta) hnoiso3
    rw [← sbdim_of_not_isAllPos hnotpos3, Fintype.card_fin] at hnat
    by_contra hlt
    have h1 : sbdim (fig2Signed.switchBy fig2Eta) ≤ 1 := by omega
    have hpow := Nat.pow_le_pow_right (by decide : 1 ≤ 3) h1
    omega
  exact ⟨le_antisymm hle3 hge3, le_antisymm hle2' hge2'⟩

end SwitchingNonInvariance

/-! ### 4. Disjoint Copies and Component Non-Additivity of `sbdim` -/

section DisjointCopies

/-- The graph consisting of `r` vertex-disjoint copies of `G`. -/
def disjointCopiesGraph (r : ℕ) {V : Type*} (G : SimpleGraph V) : SimpleGraph (Fin r × V) where
  Adj p q := p.1 = q.1 ∧ G.Adj p.2 q.2
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun p h ↦ G.loopless.irrefl p.2 h.2⟩

/-- The signed graph consisting of `r` vertex-disjoint copies of `S`. -/
def disjointCopies (r : ℕ) {V : Type*} (S : SignedGraph V) : SignedGraph (Fin r × V) where
  ground := disjointCopiesGraph r S.ground
  sign e := S.sign ⟨e.1.map Prod.snd, by
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ p q => exact he.2⟩

@[simp]
theorem disjointCopies_ground (r : ℕ) {V : Type*} (S : SignedGraph V) :
    (disjointCopies r S).ground = disjointCopiesGraph r S.ground := by rfl

theorem disjointCopies_adj {r : ℕ} {V : Type*} {S : SignedGraph V} {p q : Fin r × V} :
    (disjointCopies r S).ground.Adj p q ↔ p.1 = q.1 ∧ S.ground.Adj p.2 q.2 := by exact Iff.rfl

theorem edgeSign_disjointCopies {r : ℕ} {V : Type*} {S : SignedGraph V} {p q : Fin r × V}
    (h : (disjointCopies r S).ground.Adj p q) :
    (disjointCopies r S).edgeSign h = S.edgeSign (disjointCopies_adj.mp h).2 := by rfl

/-- Canonical signed subgraph embedding of `S` as the `i`-th copy in `disjointCopies r S`. -/
def SignedEmb.ofDisjointCopy (r : ℕ) {V : Type*} (S : SignedGraph V) (i : Fin r) :
    SignedEmb S (disjointCopies r S) where
  toEmbedding := ⟨fun v ↦ (i, v), fun _ _ h ↦ (Prod.mk.inj h).2⟩
  map_adj' _ _ h := disjointCopies_adj.mpr ⟨rfl, h⟩
  map_edgeSign' _ _ _ := by rw [edgeSign_disjointCopies]

/-- Explicit injective `3`-positive switching function for three disjoint copies of `negCycle 3`. -/
def threeC3Zeta : Fin 3 × Fin 3 → Fin 3 → ℤ
  | (0, 0) => ![1, 0, 0] | (0, 1) => ![1, 1, 1] | (0, 2) => ![-1, 1, 1]
  | (1, 0) => ![-1, 0, 0] | (1, 1) => ![-1, -1, -1] | (1, 2) => ![1, -1, -1]
  | (2, 0) => ![1, -1, 0] | (2, 1) => ![0, -1, 1] | (2, 2) => ![-1, 0, 1]

/-- Counterexample showing that three disjoint copies of `negCycle 3` still admit an injective
`3`-positive switching function, so `sbdim (disjointCopies 3 (negCycle 3)) = 3`. -/
theorem rmk_three_C3_counterexample :
    sbdim (disjointCopies 3 (negCycle 3)) = 3 := by
  have hstrong : IsStrongKPositive (disjointCopies 3 (negCycle 3)) 3 threeC3Zeta := by
    rw [isStrongKPositive_def, isKPositive_iff]
    refine ⟨⟨fun p ↦ (isOmegaVec_def _).mpr fun i ↦ ?_, fun p q h ↦ ?_⟩, ?_⟩
    · rcases p with ⟨c, v⟩
      fin_cases c <;> fin_cases v <;> fin_cases i <;>
        first | exact isOmegaCoord_one | exact isOmegaCoord_zero | exact isOmegaCoord_neg_one
    · rw [edgeSign_disjointCopies]
      rcases p with ⟨c₁, u⟩; rcases q with ⟨c₂, v⟩
      obtain ⟨hc, hadj⟩ := disjointCopies_adj.mp h
      dsimp only at hc hadj; subst hc
      have hadj' : u - v = 1 ∨ v - u = 1 :=
        (SimpleGraph.cycleGraph_adj (n := 1)).mp (negCycle_ground 3 ▸ hadj)
      fin_cases c₁ <;> fin_cases u <;> fin_cases v
      all_goals first
        | (exfalso; exact absurd hadj' (by decide))
        | (simp [negCycle, threeC3Zeta, edgeSign_def, dotProd_def, Fin.sum_univ_three])
    · intro p q hpq
      rcases p with ⟨c₁, u⟩; rcases q with ⟨c₂, v⟩
      fin_cases c₁ <;> fin_cases u <;> fin_cases c₂ <;> fin_cases v
      all_goals first
        | rfl
        | (exfalso; have h0 := congrFun hpq 0; have h1 := congrFun hpq 1; have h2 := congrFun hpq 2
           simp [threeC3Zeta] at h0 h1 h2)
  have hle : sbdim (disjointCopies 3 (negCycle 3)) ≤ 3 :=
    sbdim_le_of_hasStrongKPositive (by decide) ((hasStrongKPositive_def _ _).mpr ⟨_, hstrong⟩)
  have hge : 3 ≤ sbdim (disjointCopies 3 (negCycle 3)) := by
    have h01 : (disjointCopies 3 (negCycle 3)).ground.Adj (0, 0) (0, 1) :=
      disjointCopies_adj.mpr ⟨rfl, by rw [negCycle_ground, SimpleGraph.cycleGraph_adj]; decide⟩
    have h12 : (disjointCopies 3 (negCycle 3)).ground.Adj (0, 1) (0, 2) :=
      disjointCopies_adj.mpr ⟨rfl, by rw [negCycle_ground, SimpleGraph.cycleGraph_adj]; decide⟩
    have h20 : (disjointCopies 3 (negCycle 3)).ground.Adj (0, 2) (0, 0) :=
      disjointCopies_adj.mpr ⟨rfl, by rw [negCycle_ground, SimpleGraph.cycleGraph_adj]; decide⟩
    have hneg : (disjointCopies 3 (negCycle 3)).edgeSign h01 *
        (disjointCopies 3 (negCycle 3)).edgeSign h12 *
        (disjointCopies 3 (negCycle 3)).edgeSign h20 = -1 := by
      rw [edgeSign_disjointCopies, edgeSign_disjointCopies, edgeSign_disjointCopies]
      simp [negCycle, edgeSign_def]
    exact (negtriangle h01 h12 h20 hneg).trans (bdim_le_sbdim _)
  exact le_antisymm hle hge

/-- Repaired component non-additivity counterexample using four-cycles: each component `fig1C4` has
`sbdim = 2`, while three disjoint copies have `sbdim ≥ 3`. -/
theorem rmk_sbdim_components_counterexample_C4 :
    sbdim fig1C4 = 2 ∧ 3 ≤ sbdim (disjointCopies 3 fig1C4) := by
  refine ⟨ex1_C4.2.2, ?_⟩
  have hnotpos : ¬ IsAllPos (disjointCopies 3 fig1C4) := by
    intro hall
    have h01 : (disjointCopies 3 fig1C4).ground.Adj (0, 0) (0, 1) :=
      disjointCopies_adj.mpr ⟨rfl, by rw [fig1C4_ground, SimpleGraph.cycleGraph_adj]; decide⟩
    have h1 := (isAllPos_iff _).mp hall h01
    rw [edgeSign_disjointCopies] at h1
    have h2 : fig1C4.edgeSign (disjointCopies_adj.mp h01).2 = -1 := by simp [fig1C4, edgeSign_def]
    rw [h2] at h1; exact absurd h1 (by decide)
  have hnoiso : ∀ p : Fin 3 × Fin 4, ∃ q : Fin 3 × Fin 4,
      (disjointCopies 3 fig1C4).ground.Adj p q := fun ⟨i, v⟩ ↦
    ⟨(i, v + 1), disjointCopies_adj.mpr ⟨rfl, by
      rw [fig1C4_ground, SimpleGraph.cycleGraph_adj]; simp⟩⟩
  have hnat := logbound_nat_pureSbdim (disjointCopies 3 fig1C4) hnoiso
  rw [← sbdim_of_not_isAllPos hnotpos, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    at hnat
  by_contra hlt
  have h2 : sbdim (disjointCopies 3 fig1C4) ≤ 2 := by omega
  have hpow := Nat.pow_le_pow_right (by decide : 1 ≤ 3) h2
  omega

end DisjointCopies

/-! ### 5. Balancing and Strong Balancing Dimensions of Unbalanced Cycles -/

section UnbalancedCycles

/-- Explicit injective `3`-positive switching function for `negCycle 3`. -/
def negCycle3Zeta : Fin 3 → Fin 3 → ℤ
  | 0 => ![1, 0, 0] | 1 => ![1, 1, 1] | 2 => ![-1, 1, 1]

/-- Explicit `2`-positive switching function for `negCycle n` with `n ≥ 4`. -/
def negCycleGt3Zeta (n : ℕ) (v : Fin n) : Fin 2 → ℤ :=
  if v.val = 0 then ![1, 0]
  else if v.val = 1 then ![1, 1]
  else if v.val = n - 1 then ![-1, 1]
  else ![0, 1]

private theorem isStrongKPositive_negCycle3 :
    IsStrongKPositive (negCycle 3) 3 negCycle3Zeta := by
  rw [isStrongKPositive_def, isKPositive_iff]
  refine ⟨⟨fun v ↦ (isOmegaVec_def _).mpr fun i ↦ ?_, fun u v h ↦ ?_⟩, ?_⟩
  · fin_cases v <;> fin_cases i <;>
      first | exact isOmegaCoord_one | exact isOmegaCoord_zero | exact isOmegaCoord_neg_one
  · have hadj : u - v = 1 ∨ v - u = 1 :=
      (SimpleGraph.cycleGraph_adj (n := 1)).mp (negCycle_ground 3 ▸ h)
    fin_cases u <;> fin_cases v
    all_goals first
      | (exfalso; exact absurd hadj (by decide))
      | (simp [negCycle, negCycle3Zeta, edgeSign_def, dotProd_def, Fin.sum_univ_three])
  · intro u v huv
    fin_cases u <;> fin_cases v
    all_goals first
      | rfl
      | (exfalso; have h0 := congrFun huv 0; have h1 := congrFun huv 1; have h2 := congrFun huv 2
         simp [negCycle3Zeta] at h0 h1 h2)

private theorem isKPositive_negCycleGt3 {n : ℕ} (hn : 4 ≤ n) :
    IsKPositive (negCycle n) 2 (negCycleGt3Zeta n) := by
  rw [isKPositive_iff]
  refine ⟨fun v ↦ (isOmegaVec_def _).mpr fun i ↦ ?_, fun u v h ↦ ?_⟩
  · unfold negCycleGt3Zeta
    split_ifs <;> fin_cases i <;>
      first | exact isOmegaCoord_one | exact isOmegaCoord_zero | exact isOmegaCoord_neg_one
  · have hadj : (cycleGraph n).Adj u v := (negCycle_ground n) ▸ h
    have hn10 : n - 1 ≠ 0 := by omega
    have hn2 : n ≠ 2 := by omega
    have h2n : 2 ≠ n - 1 := by omega
    have hstep_pos : ∀ (a b : Fin n) (hab : a.val + 1 = b.val)
        (h' : (negCycle n).ground.Adj a b),
        0 < ((negCycle n).edgeSign h' : ℤ) *
          dotProd (negCycleGt3Zeta n a) (negCycleGt3Zeta n b) := by
      intro a b hab h'
      have ha_lt := a.isLt; have hb_lt := b.isLt
      have hsign : (negCycle n).edgeSign h' = 1 := by
        rw [edgeSign_negCycle (by omega)]
        refine ite_eq_right_iff.mpr fun heq ↦ False.elim ?_
        rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have h1' := congrArg Fin.val h1; have h2' := congrArg Fin.val h2; simp at h1' h2'; omega
        · have h1' := congrArg Fin.val h1; have h2' := congrArg Fin.val h2; simp at h1' h2'; omega
      rw [hsign, Units.val_one, one_mul, dotProd_def, Fin.sum_univ_two]
      unfold negCycleGt3Zeta
      by_cases ha0 : a.val = 0
      · have hb1 : b.val = 1 := by omega
        simp [ha0, hb1]
      · by_cases ha1 : a.val = 1
        · have hb2 : b.val = 2 := by omega
          simp [ha1, hb2, h2n]
        · have han : a.val ≠ n - 1 := by omega
          have hb0 : b.val ≠ 0 := by omega
          have hb1' : b.val ≠ 1 := by omega
          by_cases hbn : b.val = n - 1
          · simp [ha0, ha1, han, hbn, hn10, hn2]
          · simp [ha0, ha1, han, hb0, hb1', hbn]
    rcases (cycleGraph_adj_iff_val (by omega)).mp hadj with huv | hvu | ⟨hu, hv⟩ | ⟨hv, hu⟩
    · exact hstep_pos u v huv h
    · rw [edgeSign_symm, dotProd_comm]; exact hstep_pos v u hvu h.symm
    · have hsign : (negCycle n).edgeSign h = -1 := by
        rw [edgeSign_negCycle (by omega)]
        exact ite_eq_left_iff.mpr fun hne ↦
          absurd (by rw [Sym2.eq_iff]; exact Or.inl ⟨Fin.ext hu, Fin.ext hv⟩) hne
      rw [hsign, Units.val_neg, Units.val_one, dotProd_def, Fin.sum_univ_two]
      unfold negCycleGt3Zeta; simp [hu, hv, hn10, hn2]
    · have hsign : (negCycle n).edgeSign h = -1 := by
        rw [edgeSign_negCycle (by omega)]
        exact ite_eq_left_iff.mpr fun hne ↦
          absurd (by rw [Sym2.eq_iff]; exact Or.inr ⟨Fin.ext hu, Fin.ext hv⟩) hne
      rw [hsign, Units.val_neg, Units.val_one, dotProd_def, Fin.sum_univ_two]
      unfold negCycleGt3Zeta; simp [hu, hv, hn10, hn2]

/-- For `n ≥ 3`, every unbalanced signed cycle on `Fin n` has balancing dimension `3` when `n = 3`
and `2` when `n > 3`. -/
theorem prop_lem1 {n : ℕ} (hn : 3 ≤ n) {S : SignedGraph (Fin n)}
    (hG : S.ground = cycleGraph n) (hunb : ¬ IsBalanced S) :
    bdim S = if n = 3 then 3 else 2 := by
  obtain ⟨η, hη⟩ := exists_switchBy_negCycle_of_not_isBalanced hn hG hunb
  have hbd : bdim S = bdim (negCycle n) := by rw [← hη, thm5_bdim_switchBy]
  rw [hbd]
  split_ifs with h3
  · subst h3
    have h01 : (negCycle 3).ground.Adj 0 1 := by
      rw [negCycle_ground, SimpleGraph.cycleGraph_adj]; decide
    have h12 : (negCycle 3).ground.Adj 1 2 := by
      rw [negCycle_ground, SimpleGraph.cycleGraph_adj]; decide
    have h20 : (negCycle 3).ground.Adj 2 0 := by
      rw [negCycle_ground, SimpleGraph.cycleGraph_adj]; decide
    have hneg : (negCycle 3).edgeSign h01 * (negCycle 3).edgeSign h12 *
        (negCycle 3).edgeSign h20 = -1 := by simp [negCycle, edgeSign_def]
    have hge : 3 ≤ bdim (negCycle 3) := negtriangle h01 h12 h20 hneg
    have hle : bdim (negCycle 3) ≤ 3 :=
      bdim_le_of_hasKPositive (by decide)
        ((hasKPositive_def _ _).mpr ⟨_, ((isStrongKPositive_def _ _ _).mp
          isStrongKPositive_negCycle3).1⟩)
    exact le_antisymm hle hge
  · have hge : 2 ≤ bdim (negCycle n) := by
      have h1 := one_le_bdim (negCycle n)
      have hne : bdim (negCycle n) ≠ 1 :=
        mt (thm4_bdim (negCycle n)).mp (not_isBalanced_negCycle hn)
      omega
    have hle : bdim (negCycle n) ≤ 2 :=
      bdim_le_of_hasKPositive (by decide)
        ((hasKPositive_def _ _).mpr ⟨_, isKPositive_negCycleGt3 (by omega)⟩)
    exact le_antisymm hle hge

/-- Explicit injective `3`-positive switching function for the all-negative triangle. -/
def allNegC3Zeta : Fin 3 → Fin 3 → ℤ
  | 0 => ![-1, 1, 1] | 1 => ![1, -1, 1] | 2 => ![1, 1, -1]

/-- Both `negCycle 3` and the all-negative triangle `(cycleGraph 3).toAllNeg` have strong balancing
dimension `3`, attaining the edge-count upper bound `m = 3`. -/
theorem rmk_C3_sbdim :
    sbdim (negCycle 3) = 3 ∧
      sbdim (cycleGraph 3).toAllNeg = 3 ∧
      Fintype.card (cycleGraph 3).edgeSet = 3 := by
  have hge1 : 3 ≤ sbdim (negCycle 3) := by
    have hbd : bdim (negCycle 3) = 3 :=
      prop_lem1 (by decide) rfl (not_isBalanced_negCycle (by decide))
    exact hbd.symm.trans_le (bdim_le_sbdim (negCycle 3))
  have hle1 : sbdim (negCycle 3) ≤ 3 :=
    sbdim_le_of_hasStrongKPositive (by decide)
      ((hasStrongKPositive_def _ _).mpr ⟨_, isStrongKPositive_negCycle3⟩)
  have hstrong_all : IsStrongKPositive (cycleGraph 3).toAllNeg 3 allNegC3Zeta := by
    rw [isStrongKPositive_def, isKPositive_iff]
    refine ⟨⟨fun v ↦ (isOmegaVec_def _).mpr fun i ↦ ?_, fun u v h ↦ ?_⟩, ?_⟩
    · fin_cases v <;> fin_cases i <;>
        first | exact isOmegaCoord_one | exact isOmegaCoord_neg_one
    · rw [edgeSign_toAllNeg_adj]
      have h' : (cycleGraph 3).Adj u v := by rwa [ground_toAllNeg] at h
      have hadj : u - v = 1 ∨ v - u = 1 := (SimpleGraph.cycleGraph_adj (n := 1)).mp h'
      fin_cases u <;> fin_cases v
      all_goals first
        | (exfalso; exact absurd hadj (by decide))
        | (simp [allNegC3Zeta, dotProd_def, Fin.sum_univ_three])
    · intro u v huv
      fin_cases u <;> fin_cases v
      all_goals first
        | rfl
        | (exfalso; have h0 := congrFun huv 0; have h1 := congrFun huv 1; have h2 := congrFun huv 2
           simp [allNegC3Zeta] at h0 h1 h2)
  have hge2 : 3 ≤ sbdim (cycleGraph 3).toAllNeg := by
    have h01 : (cycleGraph 3).toAllNeg.ground.Adj 0 1 := by
      rw [ground_toAllNeg, SimpleGraph.cycleGraph_adj]; decide
    have h12 : (cycleGraph 3).toAllNeg.ground.Adj 1 2 := by
      rw [ground_toAllNeg, SimpleGraph.cycleGraph_adj]; decide
    have h20 : (cycleGraph 3).toAllNeg.ground.Adj 2 0 := by
      rw [ground_toAllNeg, SimpleGraph.cycleGraph_adj]; decide
    have hneg : (cycleGraph 3).toAllNeg.edgeSign h01 *
        (cycleGraph 3).toAllNeg.edgeSign h12 *
        (cycleGraph 3).toAllNeg.edgeSign h20 = -1 := by
      rw [edgeSign_toAllNeg_adj, edgeSign_toAllNeg_adj, edgeSign_toAllNeg_adj]; decide
    exact (negtriangle h01 h12 h20 hneg).trans (bdim_le_sbdim _)
  have hle2 : sbdim (cycleGraph 3).toAllNeg ≤ 3 :=
    sbdim_le_of_hasStrongKPositive (by decide)
      ((hasStrongKPositive_def _ _).mpr ⟨_, hstrong_all⟩)
  have hcard : Fintype.card (cycleGraph 3).edgeSet = 3 := by rw [← Set.toFinset_card]; decide
  exact ⟨le_antisymm hle1 hge1, le_antisymm hle2 hge2, hcard⟩

/-- Repaired component non-additivity counterexample using negative triangles: `negCycle 3` has
`sbdim = 3`, while nine disjoint copies have `sbdim ≥ 4`. -/
theorem rmk_sbdim_components_counterexample_9C3 :
    sbdim (negCycle 3) = 3 ∧ 4 ≤ sbdim (disjointCopies 9 (negCycle 3)) := by
  refine ⟨rmk_C3_sbdim.1, ?_⟩
  have hnotpos : ¬ IsAllPos (disjointCopies 9 (negCycle 3)) := by
    intro hall
    have h02 : (disjointCopies 9 (negCycle 3)).ground.Adj (0, 0) (0, 2) :=
      disjointCopies_adj.mpr ⟨rfl, by rw [negCycle_ground, SimpleGraph.cycleGraph_adj]; decide⟩
    have h1 := (isAllPos_iff _).mp hall h02
    rw [edgeSign_disjointCopies] at h1
    have h2 : (negCycle 3).edgeSign (disjointCopies_adj.mp h02).2 = -1 := by
      simp [negCycle, edgeSign_def]
    rw [h2] at h1; exact absurd h1 (by decide)
  have hnoiso : ∀ p : Fin 9 × Fin 3, ∃ q : Fin 9 × Fin 3,
      (disjointCopies 9 (negCycle 3)).ground.Adj p q := fun ⟨i, v⟩ ↦
    ⟨(i, v + 1), disjointCopies_adj.mpr ⟨rfl, by
      rw [negCycle_ground, SimpleGraph.cycleGraph_adj]; simp⟩⟩
  have hnat := logbound_nat_pureSbdim (disjointCopies 9 (negCycle 3)) hnoiso
  rw [← sbdim_of_not_isAllPos hnotpos, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    at hnat
  by_contra hlt
  have h3 : sbdim (disjointCopies 9 (negCycle 3)) ≤ 3 := by omega
  have hpow := Nat.pow_le_pow_right (by decide : 1 ≤ 3) h3
  omega

end UnbalancedCycles

/-! ### 6. Signed Unicyclic Graphs -/

section Unicyclic

private lemma cycle_two_neighbors {V : Type*} {G : SimpleGraph V} {v₀ : V}
    {c : G.Walk v₀ v₀} (hc : c.IsCycle) {v : V} (hv : v ∈ c.support) :
    ∃ w₁ w₂ : V, w₁ ≠ w₂ ∧ w₁ ∈ c.support ∧ w₂ ∈ c.support ∧ G.Adj v w₁ ∧ G.Adj v w₂ := by
  classical
  let c' := c.rotate v hv
  have hc' : c'.IsCycle := hc.rotate hv
  have hlen : 3 ≤ c'.length := hc'.three_le_length
  have hsupp_sub : ∀ x ∈ c'.support, x ∈ c.support := fun x hx ↦
    (Walk.mem_support_rotate_iff c v hv).mp hx
  cases hce : c' with
  | nil => simp [hce] at hlen
  | @cons _ w₁ _ h₁ p =>
    have hplen : 2 ≤ p.length := by simp [hce] at hlen; omega
    have hrev_len : 2 ≤ p.reverse.length := by simpa using hplen
    cases hpe : p.reverse with
    | nil => simp [hpe] at hrev_len
    | @cons _ w₂ _ h₂ q =>
      have hne : w₁ ≠ w₂ := by
        intro heq; subst heq
        have hnodup : (Walk.cons h₁ p).edges.Nodup := by rw [← hce]; exact hc'.edges_nodup
        rw [Walk.edges_cons, List.nodup_cons] at hnodup
        have hmem_rev : s(v, w₁) ∈ p.reverse.edges := by
          rw [hpe, Walk.edges_cons]; exact List.mem_cons_self
        rw [Walk.edges_reverse, List.mem_reverse] at hmem_rev
        exact hnodup.1 hmem_rev
      have hw₁ : w₁ ∈ c'.support := by
        rw [hce, Walk.support_cons]; exact List.mem_cons_of_mem _ (Walk.start_mem_support p)
      have hw₂ : w₂ ∈ c'.support := by
        rw [hce, Walk.support_cons]
        apply List.mem_cons_of_mem
        have : w₂ ∈ p.reverse.support := by
          rw [hpe, Walk.support_cons]; exact List.mem_cons_of_mem _ (Walk.start_mem_support q)
        simpa [Walk.support_reverse] using this
      exact ⟨w₁, w₂, hne, hsupp_sub _ hw₁, hsupp_sub _ hw₂, h₁, h₂⟩

private lemma exists_boundary_edge {V : Type*} {G : SimpleGraph V} {s : Set V}
    {a b : V} (p : G.Walk a b) (ha : a ∈ s) (hb : b ∉ s) :
    ∃ x ∈ s, ∃ y ∉ s, G.Adj x y := by
  induction p with
  | nil => exact absurd ha hb
  | @cons u v w h q ih =>
    by_cases hv : v ∈ s
    · exact ih hv hb
    · exact ⟨u, ha, v, hv, h⟩

private def liftWalk {V : Type*} {G : SimpleGraph V} {s : Set V} :
    ∀ {a b : V} (p : G.Walk a b) (ha : a ∈ s) (hb : b ∈ s),
      (∀ x ∈ p.support, x ∈ s) → (G.induce s).Walk ⟨a, ha⟩ ⟨b, hb⟩
  | _, _, .nil, ha, hb, _ => by
    have : (⟨_, ha⟩ : s) = ⟨_, hb⟩ := Subtype.ext rfl
    exact this ▸ .nil
  | a, _, .cons (v := v) h q, ha, hb, hall =>
    have hv : v ∈ s := hall v (by simp)
    .cons (v := ⟨v, hv⟩) (show (G.induce s).Adj ⟨a, ha⟩ ⟨v, hv⟩ from h)
      (liftWalk q hv hb fun x hx ↦ hall x (by simp [hx]))

private lemma liftWalk_support_map {V : Type*} {G : SimpleGraph V} {s : Set V}
    {a b : V} (p : G.Walk a b) (ha : a ∈ s) (hb : b ∈ s) (hall : ∀ x ∈ p.support, x ∈ s) :
    (liftWalk p ha hb hall).support.map Subtype.val = p.support := by
  induction p with
  | nil => rfl
  | cons _ q ih => simp only [liftWalk, Walk.support_cons, List.map_cons]; congr 1; exact ih _ hb _

private lemma liftWalk_edges_map {V : Type*} {G : SimpleGraph V} {s : Set V}
    {a b : V} (p : G.Walk a b) (ha : a ∈ s) (hb : b ∈ s) (hall : ∀ x ∈ p.support, x ∈ s) :
    (liftWalk p ha hb hall).edges.map (Sym2.map Subtype.val) = p.edges := by
  induction p with
  | nil => rfl
  | cons _ q ih => simp only [liftWalk, Walk.edges_cons, List.map_cons]; congr 1; exact ih _ hb _

private lemma liftWalk_isCycle {V : Type*} {G : SimpleGraph V} {s : Set V}
    {v₀ : V} {c : G.Walk v₀ v₀} (hc : c.IsCycle) (hv₀ : v₀ ∈ s)
    (hall : ∀ x ∈ c.support, x ∈ s) : (liftWalk c hv₀ hv₀ hall).IsCycle := by
  have hne : liftWalk c hv₀ hv₀ hall ≠ .nil := by
    intro hnil
    have hmap := liftWalk_edges_map c hv₀ hv₀ hall
    rw [hnil] at hmap
    cases c with
    | nil => exact hc.ne_nil rfl
    | cons _ _ => simp at hmap
  have he : (liftWalk c hv₀ hv₀ hall).edges.Nodup :=
    List.Nodup.of_map (Sym2.map Subtype.val) (by rw [liftWalk_edges_map]; exact hc.edges_nodup)
  have hsupp : (liftWalk c hv₀ hv₀ hall).support.tail.Nodup := by
    apply List.Nodup.of_map Subtype.val
    rw [List.map_tail, liftWalk_support_map]
    exact hc.support_nodup
  exact ⟨⟨⟨he⟩, hne⟩, hsupp⟩

private def isoAddPendantOfUniqueNeighbor {V : Type*} [DecidableEq V] (S : SignedGraph V)
    {u w : V} (huw : S.ground.Adj u w) (huniq : ∀ y, S.ground.Adj u y → y = w) :
    SignedIso S (addPendant (S.induce {v | v ≠ u}) ⟨w, (S.ground.ne_of_adj huw).symm⟩
      (S.edgeSign huw)) := by
  let S' := S.induce {v | v ≠ u}
  let w' : {v : V // v ≠ u} := ⟨w, (S.ground.ne_of_adj huw).symm⟩
  let s := S.edgeSign huw
  let e : V ≃ Option {v : V // v ≠ u} :=
    { toFun := fun v ↦ if hv : v = u then none else some ⟨v, hv⟩
      invFun := fun o ↦ match o with | none => u | some x => x.1
      left_inv := fun v ↦ by by_cases hv : v = u <;> simp [hv]
      right_inv := fun o ↦ by cases o with | none => simp | some x => simp [x.2] }
  refine ⟨⟨e, ?_⟩, ?_⟩
  · intro a b
    change (addPendant S' w' s).ground.Adj (e a) (e b) ↔ S.ground.Adj a b
    by_cases ha : a = u <;> by_cases hb : b = u
    · rcases ha.symm with rfl; rcases hb.symm with rfl
      rw [show e u = none by simp [e]]
      exact ⟨fun h ↦ absurd h ((addPendant S' w' s).ground.loopless.irrefl none),
        fun h ↦ absurd h (S.ground.loopless.irrefl u)⟩
    · rcases ha.symm with rfl
      rw [show e u = none by simp [e], show e b = some ⟨b, hb⟩ by simp [e, hb],
        addPendant_adj_none_some]
      exact ⟨fun h ↦ by have hb' : b = w := congrArg Subtype.val h; exact hb' ▸ huw,
        fun h ↦ Subtype.ext (huniq b h)⟩
    · rcases hb.symm with rfl
      rw [show e a = some ⟨a, ha⟩ by simp [e, ha], show e u = none by simp [e],
        addPendant_adj_some_none]
      exact ⟨fun h ↦ by have ha' : a = w := congrArg Subtype.val h; exact ha' ▸ huw.symm,
        fun h ↦ Subtype.ext (huniq a h.symm)⟩
    · rw [show e a = some ⟨a, ha⟩ by simp [e, ha], show e b = some ⟨b, hb⟩ by simp [e, hb],
        addPendant_adj_some_some]
      exact Iff.rfl
  · intro a b hab
    by_cases ha : a = u <;> by_cases hb : b = u
    · rcases ha.symm with rfl; rcases hb.symm with rfl
      exact absurd hab (S.ground.loopless.irrefl u)
    · rcases ha.symm with rfl
      have hbw : b = w := huniq b hab
      rcases hbw.symm with rfl
      have h1 : e u = none := by simp [e]
      have h2 : e w = some w' := by simp [e, w', (S.ground.ne_of_adj huw).symm]
      rw [edgeSign_congr _ h1 h2 _ ((addPendant_adj_none_some S' w' w' s).mpr rfl),
        edgeSign_addPendant_none_some]
    · rcases hb.symm with rfl
      have haw : a = w := huniq a hab.symm
      rcases haw.symm with rfl
      have h1 : e w = some w' := by simp [e, w', (S.ground.ne_of_adj huw).symm]
      have h2 : e u = none := by simp [e]
      rw [edgeSign_congr _ h1 h2 _ ((addPendant_adj_some_none S' w' w' s).mpr rfl),
        edgeSign_addPendant_some_none]
      exact S.edgeSign_symm hab
    · have h1 : e a = some ⟨a, ha⟩ := by simp [e, ha]
      have h2 : e b = some ⟨b, hb⟩ := by simp [e, hb]
      have hab' : S'.ground.Adj ⟨a, ha⟩ ⟨b, hb⟩ := hab
      rw [edgeSign_congr _ h1 h2 _ ((addPendant_adj_some_some S' w' ⟨a, ha⟩ ⟨b, hb⟩ s).mpr hab'),
        edgeSign_addPendant_some_some S' w' s hab']
      rfl

private lemma card_edgeSet_addPendant {V : Type*} [Fintype V]
    (S : SignedGraph V) [DecidableRel S.ground.Adj] (u : V) (s : ℤˣ)
    [DecidableRel (addPendant S u s).ground.Adj] :
    Fintype.card (addPendant S u s).ground.edgeSet = Fintype.card S.ground.edgeSet + 1 := by
  classical
  let e : Option S.ground.edgeSet ≃ (addPendant S u s).ground.edgeSet :=
    { toFun := fun o ↦ match o with
        | none => ⟨s(none, some u), (addPendant_adj_none_some S u u s).mpr rfl⟩
        | some x => ⟨x.1.map some, by
            rcases x with ⟨x, hx⟩
            induction x using Sym2.ind with
            | _ a b => exact (addPendant_adj_some_some S u a b s).mpr hx⟩
      invFun := fun y ↦
        if hy : y.1 = s(none, some u) then none
        else some ⟨Sym2.lift ⟨fun p q ↦ match p, q with
            | some a, some b => s(a, b) | _, _ => s(u, u),
          fun p q ↦ by cases p <;> cases q <;> simp [Sym2.eq_swap]⟩ y.1, by
          rcases y with ⟨y, hye⟩
          induction y using Sym2.ind with
          | _ p q =>
            cases p with
            | none => cases q with
              | none => exact absurd hye ((addPendant S u s).ground.loopless.irrefl none)
              | some b =>
                have hbu : b = u := (addPendant_adj_none_some S u b s).mp hye
                subst hbu; exact absurd rfl hy
            | some a => cases q with
              | none =>
                have hau : a = u := (addPendant_adj_some_none S u a s).mp hye
                subst hau; exact absurd Sym2.eq_swap hy
              | some b => exact (addPendant_adj_some_some S u a b s).mp hye⟩
      left_inv := fun o ↦ by
        cases o with
        | none => simp
        | some x =>
          rcases x with ⟨x, hx⟩
          induction x using Sym2.ind with
          | _ a b =>
            have hne : s(some a, some b) ≠ s(none, some u) := fun heq ↦ by
              rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨_, h⟩ <;> cases h
            simp [hne]
      right_inv := fun y ↦ by
        rcases y with ⟨y, hye⟩
        induction y using Sym2.ind with
        | _ p q =>
          cases p with
          | none => cases q with
            | none => exact absurd hye ((addPendant S u s).ground.loopless.irrefl none)
            | some b =>
              have hbu : b = u := (addPendant_adj_none_some S u b s).mp hye
              subst hbu; simp
          | some a => cases q with
            | none =>
              have hau : a = u := (addPendant_adj_some_none S u a s).mp hye
              subst hau; simp [Sym2.eq_swap]
            | some b =>
              have hne : s(some a, some b) ≠ s(none, some u) := fun heq ↦ by
                rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨_, h⟩ <;> cases h
              simp [hne] }
  rw [← Fintype.card_congr e, Fintype.card_option]

private theorem ex2_unicyclic_aux :
    ∀ (n : ℕ) {V : Type*} [Fintype V] (S : SignedGraph V) [DecidableRel S.ground.Adj],
      Fintype.card V = n → S.ground.Connected →
      Fintype.card S.ground.edgeSet = Fintype.card V →
      ∀ {v₀ : V} (c : S.ground.Walk v₀ v₀), c.IsCycle →
        bdim S = bdim (S.induce {v | v ∈ c.support}) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro V _ S _ hn hconn huni v₀ c hc
    classical
    by_cases hall : ∀ v : V, v ∈ c.support
    · let φ : SignedIso S (S.induce {v | v ∈ c.support}) :=
        ⟨⟨⟨fun v ↦ ⟨v, hall v⟩, Subtype.val, fun _ ↦ rfl, fun _ ↦ rfl⟩,
          fun {_ _} ↦ Iff.rfl⟩, fun _ ↦ rfl⟩
      exact bdim_eq_of_signedIso φ
    · push Not at hall
      obtain ⟨y₀, hy₀⟩ := hall
      let C : Finset V := c.support.toFinset
      have hC_deg : ∀ v ∈ C, 2 ≤ S.ground.degree v := by
        intro v hv
        obtain ⟨w₁, w₂, hne, _, _, h₁, h₂⟩ := cycle_two_neighbors hc (List.mem_toFinset.mp hv)
        have hsub : ({w₁, w₂} : Finset V) ⊆ S.ground.neighborFinset v := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> exact (SimpleGraph.mem_neighborFinset _ _ _).mpr ‹_›
        rw [← S.ground.card_neighborFinset_eq_degree]
        exact (Finset.card_pair hne) ▸ Finset.card_le_card hsub
      obtain ⟨p⟩ := hconn v₀ y₀
      obtain ⟨x, hx_supp, z, hz_nsupp, hxz⟩ :=
        exists_boundary_edge (s := {v | v ∈ c.support}) p (Walk.start_mem_support c) hy₀
      have hx_deg3 : 3 ≤ S.ground.degree x := by
        obtain ⟨w₁, w₂, hne, hw₁, hw₂, h₁, h₂⟩ := cycle_two_neighbors hc hx_supp
        have hz₁ : z ≠ w₁ := fun h ↦ hz_nsupp (h ▸ hw₁)
        have hz₂ : z ≠ w₂ := fun h ↦ hz_nsupp (h ▸ hw₂)
        have hsub : ({z, w₁, w₂} : Finset V) ⊆ S.ground.neighborFinset x := by
          intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl | rfl <;> exact (SimpleGraph.mem_neighborFinset _ _ _).mpr ‹_›
        have hcard : ({z, w₁, w₂} : Finset V).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hz₁, hz₂]), Finset.card_pair hne]
        rw [← S.ground.card_neighborFinset_eq_degree]
        exact hcard ▸ Finset.card_le_card hsub
      have hsum_all : ∑ v : V, S.ground.degree v = 2 * Fintype.card V := by
        rw [SimpleGraph.sum_degrees_eq_twice_card_edges, SimpleGraph.edgeFinset,
          Set.toFinset_card, huni]
      have hsum_C : 2 * C.card < ∑ v ∈ C, S.ground.degree v := by
        have hlt := Finset.sum_lt_sum (f := fun _ ↦ 2) (g := fun v ↦ S.ground.degree v)
          (fun v hv ↦ hC_deg v hv) ⟨x, List.mem_toFinset.mpr hx_supp, by omega⟩
        simpa [mul_comm] using hlt
      have hsplit : ∑ v ∈ C, S.ground.degree v + ∑ v ∈ Cᶜ, S.ground.degree v =
          2 * C.card + 2 * Cᶜ.card := by
        rw [Finset.sum_add_sum_compl, hsum_all, ← mul_add, Finset.card_add_card_compl]
      have hex_lt2 : ∃ u ∈ Cᶜ, S.ground.degree u < 2 := by
        by_contra hno; push Not at hno
        have hge : ∑ _ ∈ Cᶜ, 2 ≤ ∑ v ∈ Cᶜ, S.ground.degree v := Finset.sum_le_sum hno
        simp [mul_comm] at hge; omega
      obtain ⟨u, huCc, hu_lt2⟩ := hex_lt2
      have hu_nsupp : u ∉ c.support := fun hmem ↦
        (Finset.mem_compl.mp huCc) (List.mem_toFinset.mpr hmem)
      have hu_pos : 1 ≤ S.ground.degree u := by
        obtain ⟨q⟩ := hconn u v₀
        cases q with
        | nil => exact absurd (Walk.start_mem_support c) hu_nsupp
        | @cons _ w _ huw _ =>
          rw [← S.ground.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨w, (SimpleGraph.mem_neighborFinset _ _ _).mpr huw⟩
      have hu_deg1 : S.ground.degree u = 1 := by omega
      obtain ⟨w, huw, huniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hu_deg1
      let s : Set V := {v | v ≠ u}
      let S' : SignedGraph s := S.induce s
      let w' : s := ⟨w, (S.ground.ne_of_adj huw).symm⟩
      let φ := isoAddPendantOfUniqueNeighbor S huw huniq
      have hcard_s : Fintype.card s + 1 = Fintype.card V := by
        have := Fintype.card_congr φ.toIso.toEquiv; rw [Fintype.card_option] at this
        exact this.symm
      have hconn' : S'.ground.Connected :=
        SimpleGraph.Connected.induce_compl_singleton_of_degree_eq_one hconn hu_deg1
      have huni' : Fintype.card S'.ground.edgeSet = Fintype.card s := by
        have hedge_iso : Fintype.card S.ground.edgeSet =
            Fintype.card (addPendant S' w' (S.edgeSign huw)).ground.edgeSet :=
          Fintype.card_congr φ.toIso.mapEdgeSet
        rw [card_edgeSet_addPendant] at hedge_iso; omega
      have hc_in_s : ∀ v ∈ c.support, v ∈ s := fun v hv heq ↦ hu_nsupp (heq ▸ hv)
      have hv₀_s : v₀ ∈ s := hc_in_s v₀ (Walk.start_mem_support c)
      let c' : S'.ground.Walk ⟨v₀, hv₀_s⟩ ⟨v₀, hv₀_s⟩ := liftWalk c hv₀_s hv₀_s hc_in_s
      have hsupp_c' : c'.support.map Subtype.val = c.support :=
        liftWalk_support_map c hv₀_s hv₀_s hc_in_s
      have hmem_c' : ∀ x : s, x ∈ c'.support ↔ x.1 ∈ c.support := by
        intro x
        constructor
        · intro hx
          have hmap := List.mem_map_of_mem (f := Subtype.val) hx
          rwa [hsupp_c'] at hmap
        · intro hx
          rw [← hsupp_c', List.mem_map] at hx
          rcases hx with ⟨y, hy, hyx⟩
          exact (Subtype.ext hyx) ▸ hy
      let ψ : SignedIso (S'.induce {x : s | x ∈ c'.support}) (S.induce {v | v ∈ c.support}) :=
        ⟨⟨⟨fun x ↦ ⟨x.1.1, (hmem_c' x.1).mp x.2⟩,
           fun v ↦ ⟨⟨v.1, hc_in_s v.1 v.2⟩, (hmem_c' ⟨v.1, hc_in_s v.1 v.2⟩).mpr v.2⟩,
           fun _ ↦ rfl, fun _ ↦ rfl⟩,
          fun {_ _} ↦ Iff.rfl⟩, fun _ ↦ rfl⟩
      calc bdim S = bdim (addPendant S' w' (S.edgeSign huw)) := bdim_eq_of_signedIso φ
        _ = bdim S' := thm9_add_pendant S' w' (S.edgeSign huw)
        _ = bdim (S'.induce {x : s | x ∈ c'.support}) :=
            ih (Fintype.card s) (by omega) S' rfl hconn' huni' c'
              (liftWalk_isCycle hc hv₀_s hc_in_s)
        _ = bdim (S.induce {v | v ∈ c.support}) := bdim_eq_of_signedIso ψ

/-- The balancing dimension of a finite connected unicyclic signed graph equals the balancing
dimension of its induced cycle. -/
theorem ex2_unicyclic {V : Type*} [Fintype V] (S : SignedGraph V)
    [DecidableRel S.ground.Adj] (hconn : S.ground.Connected)
    (huni : Fintype.card S.ground.edgeSet = Fintype.card V)
    {v₀ : V} (c : S.ground.Walk v₀ v₀) (hc : c.IsCycle) :
    bdim S = bdim (S.induce {v | v ∈ c.support}) :=
  ex2_unicyclic_aux (Fintype.card V) S rfl hconn huni c hc

end Unicyclic

/-! ### 7. Antibalanced Signed Wheels -/

section Wheels

/-- The wheel graph `W_{n+1} = C_n ∨ K_1` on `Option (Fin n)` with hub `none` and `n`-cycle rim
`some i`. -/
def wheelGraph (n : ℕ) : SimpleGraph (Option (Fin n)) where
  Adj
    | none, none => False
    | none, some _ => True
    | some _, none => True
    | some i, some j => (cycleGraph n).Adj i j
  symm := ⟨fun a b h ↦ by
    cases a <;> cases b
    · exact h
    · trivial
    · trivial
    · exact SimpleGraph.Adj.symm h⟩
  loopless := ⟨fun a h ↦ by
    cases a
    · exact h
    · exact (cycleGraph n).loopless.irrefl _ h⟩

/-- The canonical antibalanced signed wheel on `Option (Fin n)` with all rim edges negative and
all spoke edges positive. -/
def canonicalNegWheel (n : ℕ) : SignedGraph (Option (Fin n)) where
  ground := wheelGraph n
  sign e := Sym2.lift
    ⟨fun a b ↦ match a, b with
      | some _, some _ => -1
      | _, _ => 1,
     fun a b ↦ by cases a <;> cases b <;> rfl⟩ e.1

@[simp]
theorem canonicalNegWheel_ground (n : ℕ) : (canonicalNegWheel n).ground = wheelGraph n := by rfl

theorem edgeSign_canonicalNegWheel_rim {n : ℕ} {i j : Fin n}
    (h : (canonicalNegWheel n).ground.Adj (some i) (some j)) :
    (canonicalNegWheel n).edgeSign h = -1 := by rfl

theorem edgeSign_canonicalNegWheel_spoke_left {n : ℕ} (i : Fin n)
    (h : (canonicalNegWheel n).ground.Adj none (some i)) :
    (canonicalNegWheel n).edgeSign h = 1 := by rfl

theorem edgeSign_canonicalNegWheel_spoke_right {n : ℕ} (i : Fin n)
    (h : (canonicalNegWheel n).ground.Adj (some i) none) :
    (canonicalNegWheel n).edgeSign h = 1 := by rfl

/-- Cyclic shift vector in `Ω^3` indexed modulo `3`. -/
def wheelShift (r : ℕ) : Fin 3 → ℤ :=
  if r % 3 = 0 then ![-1, 1, 1]
  else if r % 3 = 1 then ![1, 1, -1]
  else ![1, -1, 1]

/-- Explicit `3`-positive switching function for `canonicalNegWheel n` (`n ≥ 3`). -/
def wheelZeta (n : ℕ) : Option (Fin n) → Fin 3 → ℤ
  | none => ![1, 1, 1]
  | some i => if n % 3 = 1 ∧ i.val = n - 1 then ![1, 1, -1] else wheelShift i.val

private lemma wheelShift_isOmegaVec (r : ℕ) : IsOmegaVec (wheelShift r) := by
  refine (isOmegaVec_def _).mpr fun k ↦ ?_
  unfold wheelShift
  split_ifs <;> fin_cases k <;> first | exact isOmegaCoord_one | exact isOmegaCoord_neg_one

private lemma dotProd_ones_wheelShift (r : ℕ) : dotProd ![1, 1, 1] (wheelShift r) = 1 := by
  unfold wheelShift; split_ifs <;> simp [dotProd_def, Fin.sum_univ_three]

private lemma dotProd_wheelShift_of_mod_ne {a b : ℕ} (h : a % 3 ≠ b % 3) :
    dotProd (wheelShift a) (wheelShift b) = -1 := by
  have ha : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  have hb : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
  unfold wheelShift
  rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb
  all_goals first | (exfalso; omega) | (simp [ha, hb, dotProd_def, Fin.sum_univ_three])

private lemma isKPositive_canonicalNegWheel {n : ℕ} (hn : 3 ≤ n) :
    IsKPositive (canonicalNegWheel n) 3 (wheelZeta n) := by
  rw [isKPositive_iff]
  refine ⟨fun v ↦ ?_, fun u v h ↦ ?_⟩
  · cases v with
    | none => exact (isOmegaVec_def _).mpr fun k ↦ by fin_cases k <;> exact isOmegaCoord_one
    | some i =>
      dsimp only [wheelZeta]; split_ifs
      · exact (isOmegaVec_def _).mpr fun k ↦ by
          fin_cases k <;> first | exact isOmegaCoord_one | exact isOmegaCoord_neg_one
      · exact wheelShift_isOmegaVec i.val
  · cases u with
    | none => cases v with
      | none => exact absurd h ((canonicalNegWheel n).ground.loopless.irrefl none)
      | some j =>
        rw [edgeSign_canonicalNegWheel_spoke_left, Units.val_one, one_mul]
        dsimp only [wheelZeta]; split_ifs
        · simp [dotProd_def, Fin.sum_univ_three]
        · rw [dotProd_ones_wheelShift]; omega
    | some i => cases v with
      | none =>
        rw [edgeSign_canonicalNegWheel_spoke_right, Units.val_one, one_mul, dotProd_comm]
        dsimp only [wheelZeta]; split_ifs
        · simp [dotProd_def, Fin.sum_univ_three]
        · rw [dotProd_ones_wheelShift]; omega
      | some j =>
        rw [edgeSign_canonicalNegWheel_rim, Units.val_neg, Units.val_one]
        have hadj : (cycleGraph n).Adj i j := by rwa [canonicalNegWheel_ground] at h
        suffices hneg : dotProd (wheelZeta n (some i)) (wheelZeta n (some j)) = -1 by
          rw [hneg]; omega
        have hrim_step : ∀ a b : Fin n, a.val + 1 = b.val →
            dotProd (wheelZeta n (some a)) (wheelZeta n (some b)) = -1 := by
          intro a b hab
          have ha_lt := a.isLt; have hb_lt := b.isLt; have han : a.val ≠ n - 1 := by omega
          by_cases hcond : n % 3 = 1 ∧ b.val = n - 1
          · rw [show wheelZeta n (some a) = wheelShift a.val by simp [wheelZeta, han],
              show wheelZeta n (some b) = wheelShift 1 by simp [wheelZeta, hcond, wheelShift]]
            exact dotProd_wheelShift_of_mod_ne (by omega)
          · rw [show wheelZeta n (some a) = wheelShift a.val by simp [wheelZeta, han],
              show wheelZeta n (some b) = wheelShift b.val by simp [wheelZeta, hcond]]
            exact dotProd_wheelShift_of_mod_ne (by omega)
        have hrim_wrap : ∀ a b : Fin n, a.val = 0 → b.val = n - 1 →
            dotProd (wheelZeta n (some a)) (wheelZeta n (some b)) = -1 := by
          intro a b ha0 hbn
          have h0 : ¬ (n % 3 = 1 ∧ 0 = n - 1) := by omega
          have heq_a : wheelZeta n (some a) = wheelShift 0 := by simp [wheelZeta, ha0, h0]
          by_cases hmod1 : n % 3 = 1
          · rw [heq_a, show wheelZeta n (some b) = wheelShift 1 by
              simp [wheelZeta, hmod1, hbn, wheelShift]]
            exact dotProd_wheelShift_of_mod_ne (by omega)
          · rw [heq_a, show wheelZeta n (some b) = wheelShift (n - 1) by
              simp [wheelZeta, hmod1, hbn]]
            exact dotProd_wheelShift_of_mod_ne (by omega)
        rcases (cycleGraph_adj_iff_val hn).mp hadj with hij | hji | ⟨hi, hj⟩ | ⟨hj, hi⟩
        · exact hrim_step i j hij
        · rw [dotProd_comm]; exact hrim_step j i hji
        · exact hrim_wrap i j hi hj
        · rw [dotProd_comm]; exact hrim_wrap j i hj hi

/-- Every antibalanced signed wheel `W_{n+1}` with `n ≥ 3` has balancing dimension `3`. -/
theorem prop1_antibalanced_wheel {n : ℕ} (hn : 3 ≤ n) {S : SignedGraph (Option (Fin n))}
    (hG : S.ground = wheelGraph n) (hanti : IsAntibalanced S) : bdim S = 3 := by
  obtain ⟨η, hη⟩ := (isAntibalanced_iff_exists_switchBy_toAllNeg S).mp hanti
  let flipHub : Option (Fin n) → ℤˣ | none => -1 | some _ => 1
  have hsw : S.switchBy (η * flipHub) = canonicalNegWheel n := by
    rw [← switchBy_switchBy, hη]
    refine ext_edgeSign (by rw [ground_switchBy, ground_toAllNeg, hG, canonicalNegWheel_ground]) ?_
    intro u v h₁ h₂
    rw [edgeSign_switchBy_adj, edgeSign_toAllNeg_adj]
    cases u with
    | none => cases v with
      | none => exact absurd h₂ ((canonicalNegWheel n).ground.loopless.irrefl none)
      | some j => rw [edgeSign_canonicalNegWheel_spoke_left]; simp [flipHub]
    | some i => cases v with
      | none => rw [edgeSign_canonicalNegWheel_spoke_right]; simp [flipHub]
      | some j => rw [edgeSign_canonicalNegWheel_rim]; simp [flipHub]
  rw [show bdim S = bdim (canonicalNegWheel n) by rw [← hsw, thm5_bdim_switchBy]]
  have h01 : (canonicalNegWheel n).ground.Adj none (some ⟨0, by omega⟩) :=
    (canonicalNegWheel_ground n).symm ▸ trivial
  have h12 : (canonicalNegWheel n).ground.Adj (some ⟨0, by omega⟩) (some ⟨1, by omega⟩) := by
    rw [canonicalNegWheel_ground]; exact cycleGraph_adj_step hn 0 (by omega)
  have h20 : (canonicalNegWheel n).ground.Adj (some ⟨1, by omega⟩) none :=
    (canonicalNegWheel_ground n).symm ▸ trivial
  have hneg : (canonicalNegWheel n).edgeSign h01 * (canonicalNegWheel n).edgeSign h12 *
      (canonicalNegWheel n).edgeSign h20 = -1 := by
    rw [edgeSign_canonicalNegWheel_spoke_left, edgeSign_canonicalNegWheel_rim,
      edgeSign_canonicalNegWheel_spoke_right]; rfl
  exact le_antisymm
    (bdim_le_of_hasKPositive (by decide)
      ((hasKPositive_def _ _).mpr ⟨_, isKPositive_canonicalNegWheel hn⟩))
    (negtriangle h01 h12 h20 hneg)

/-- The canonical antibalanced wheel `W_4^-` satisfies `sbdim (canonicalNegWheel 3) = 3`. -/
theorem rmk_W4_sbdim : sbdim (canonicalNegWheel 3) = 3 := by
  have hinj : Function.Injective (wheelZeta 3) := by
    intro u v huv
    cases u with
    | none => cases v with
      | none => rfl
      | some j =>
        fin_cases j
        all_goals
          exfalso
          have h0 := congrFun huv 0
          have h1 := congrFun huv 1
          have h2 := congrFun huv 2
          simp [wheelZeta, wheelShift] at h0 h1 h2
    | some i => cases v with
      | none =>
        fin_cases i
        all_goals
          exfalso
          have h0 := congrFun huv 0
          have h1 := congrFun huv 1
          have h2 := congrFun huv 2
          simp [wheelZeta, wheelShift] at h0 h1 h2
      | some j =>
        congr 1
        fin_cases i <;> fin_cases j
        all_goals first
          | rfl
          | (exfalso; have h0 := congrFun huv 0; have h1 := congrFun huv 1
             have h2 := congrFun huv 2; simp [wheelZeta, wheelShift] at h0 h1 h2)
  have hstrong : IsStrongKPositive (canonicalNegWheel 3) 3 (wheelZeta 3) :=
    (isStrongKPositive_def _ _ _).mpr ⟨isKPositive_canonicalNegWheel (by decide), hinj⟩
  have h01 : (canonicalNegWheel 3).ground.Adj none (some 0) :=
    (canonicalNegWheel_ground 3).symm ▸ trivial
  have h12 : (canonicalNegWheel 3).ground.Adj (some 0) (some 1) := by
    rw [canonicalNegWheel_ground]; exact cycleGraph_adj_step (n := 3) (by decide) 0 (by decide)
  have h20 : (canonicalNegWheel 3).ground.Adj (some 1) none :=
    (canonicalNegWheel_ground 3).symm ▸ trivial
  have hneg : (canonicalNegWheel 3).edgeSign h01 * (canonicalNegWheel 3).edgeSign h12 *
      (canonicalNegWheel 3).edgeSign h20 = -1 := by
    rw [edgeSign_canonicalNegWheel_spoke_left, edgeSign_canonicalNegWheel_rim,
      edgeSign_canonicalNegWheel_spoke_right]; rfl
  exact le_antisymm
    (sbdim_le_of_hasStrongKPositive (by decide) ((hasStrongKPositive_def _ _).mpr ⟨_, hstrong⟩))
    ((negtriangle h01 h12 h20 hneg).trans (bdim_le_sbdim _))

end Wheels

end Papers.arxiv_2208_00149

end
