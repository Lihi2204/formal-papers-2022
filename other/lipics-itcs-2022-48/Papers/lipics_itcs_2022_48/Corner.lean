module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Christandl, Omar Fawzi, Hoang Ta,
   and Jeroen Zuiddam, "Larger Corner-Free Sets from Combinatorial Degenerations",
   lipics-itcs-2022-48, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2022.48. Original paper copyright
   (c) the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Communication.NOF.Leaf
public import CslibFrontier.Computability.Communication.NOF.Protocol
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.Additive.AP.Three.Defs
public import Mathlib.Combinatorics.Additive.Corner.Defs
public import Mathlib.Data.ZMod.Basic
public import Papers.lipics_itcs_2022_48.CombinatorialDegeneration

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Nat.Log

/-!
# The Corner Problem, 3-APs, Cap Sets, and NOF Complexity of Eval

This module formalizes the corner hypergraphs `H_{cor, G}` and `H_{k, cor, G}`, corner-free
numbers `r_∠` and `r_{k, ∠}`, corner chromatic numbers `c_∠` and `c_{k, ∠}`, three-term arithmetic
progression numbers `r_3` and the cap-set hypergraph `H_{cap}`, and the NOF communication
complexity of `Eval_{G^n}`, corresponding to Section 2.1 and the coloring/Eval infrastructure of
Section 2.2 (Lemmas 14, 17, 18; Example 15; Proposition 16; Remark 20) of *Larger Corner-Free Sets
from Combinatorial Degenerations* (LIPIcs ITCS 2022, 48).

## Main definitions

- `cornerHypergraph`, `kCornerHypergraph`: `H_{cor, G}` and `H_{k, cor, G}` (`k ≥ 1`).
- `cornerFreeNum`, `kCornerFreeNum`: `r_∠` and `r_{k, ∠}`.
- `cornerColorNum`, `kCornerColorNum`: `c_∠` and `c_{k, ∠}`.
- `threeAPFreeNum`, `capHypergraph`: `r_3` and `H_{cap}`.
- `evalFun`, `kEvalFun`: the `3`-player and `(k + 1)`-player `Eval` Boolean functions.

## Main results

- `cornerFreeNum_pow_eq_indepNum_strongPow`, `kCornerFreeNum_pow_eq_indepNum_strongPow`: Lemma 14.
- `threeAPFreeNum_zmod3_pow_eq_indepNum_cap`: `r_3((Fin n → ZMod 3)) = α(H_{cap}^{⊠ n})`.
- `example15_iso`: Example 15.
- `kCornerColorNum_bounds`, `cornerColorNum_bounds`: Proposition 16 and Remark 20 coloring bounds.
- `logb_kCornerColorNum_le_nof_kEval`, `nof_kEval_le_clog_kCornerColorNum`,
  `lemma17_eval_bounds`: Lemma 17 and its `(k + 1)`-player generalization.
- `card_mul_threeAPFreeNum_le_cornerFreeNum`, `lemma18_threeAP_le_cornerFree`: Lemma 18.
-/

namespace Papers.lipics_itcs_2022_48

open Finset Filter Topology Cslib.Communication.NOF

section CornerHypergraphs

/-- **Definition (Section 2.1)**: The directed `3`-uniform corner hypergraph `H_{cor, G}` on
vertex set `G × G` with hyperedges `((x, y), (x + λ, y), (x, y + λ))` for `λ ≠ 0`. -/
@[expose] public def cornerHypergraph (G : Type*) [AddCommGroup G] :
    DirectedUniformHypergraph 3 (G × G) where
  edges := {e | ∃ x y lam : G, lam ≠ 0 ∧
    e 0 = (x, y) ∧ e 1 = (x + lam, y) ∧ e 2 = (x, y + lam)}
  loopless := by
    rintro e ⟨x, y, lam, hlam, h0, h1, -⟩
    refine ⟨0, 1, fun heq => hlam ?_⟩
    have hx : x = x + lam := congrArg Prod.fst (h0.symm.trans (heq.trans h1))
    exact (add_left_cancel (a := x) (b := 0) (c := lam) (by simpa using hx)).symm

/-- **Definition (Section 2.2, Remark 20)**: The directed `(k + 1)`-uniform `k`-dimensional corner
hypergraph `H_{k, cor, G}` (`k ≥ 1`) on vertex set `Fin k → G`, with hyperedges
`(p, p + λ e_0, …, p + λ e_{k-1})` for `λ ≠ 0`. -/
@[expose] public def kCornerHypergraph (k : ℕ) (hk : 1 ≤ k) (G : Type*) [AddCommGroup G] :
    DirectedUniformHypergraph (k + 1) (Fin k → G) where
  edges := {e | ∃ (p : Fin k → G) (lam : G), lam ≠ 0 ∧
    e 0 = p ∧ ∀ j : Fin k, e j.succ = Function.update p j (p j + lam)}
  loopless := by
    rintro e ⟨p, lam, hlam, h0, hsucc⟩
    let j0 : Fin k := ⟨0, hk⟩
    refine ⟨0, j0.succ, fun heq => hlam ?_⟩
    have h1 := congrFun (h0.symm.trans (heq.trans (hsucc j0))) j0
    simp only [Function.update_self] at h1
    exact (add_left_cancel (a := p j0) (b := 0) (c := lam) (by simpa using h1)).symm

/-- Canonical isomorphism between `cornerHypergraph G` and `kCornerHypergraph 2 _ G`. -/
public def cornerHypergraphIsoTwo (G : Type*) [AddCommGroup G] :
    (cornerHypergraph G).Iso (kCornerHypergraph 2 (by omega) G) where
  toEquiv :=
    { toFun := fun p => ![p.1, p.2]
      invFun := fun f => (f 0, f 1)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun f => by ext i; fin_cases i <;> rfl }
  map_mem_edges_iff := fun e => by
    constructor
    · rintro ⟨p, lam, hlam, h0, hsucc⟩
      refine ⟨p 0, p 1, lam, hlam, ?_, ?_, ?_⟩
      · have h := congrFun h0
        exact Prod.ext (by simpa using h 0) (by simpa using h 1)
      · have h := congrFun (hsucc 0)
        exact Prod.ext (by simpa using h 0) (by simpa using h 1)
      · have h := congrFun (hsucc 1)
        exact Prod.ext (by simpa using h 0) (by simpa using h 1)
    · rintro ⟨x, y, lam, hlam, h0, h1, h2⟩
      refine ⟨![x, y], lam, hlam, ?_, ?_⟩
      · ext i; fin_cases i <;> simp [h0]
      · intro j; fin_cases j
        · ext i; fin_cases i <;> simp [h1]
        · ext i; fin_cases i <;> simp [h2]

/-- A subset `S ⊆ (Fin k → G)` is `k`-corner-free if it contains no nontrivial `k`-dimensional
corner. -/
@[expose] public def IsKCornerFree {k : ℕ} {G : Type*} [AddCommGroup G]
    (S : Set (Fin k → G)) : Prop :=
  ∀ (p : Fin k → G) (lam : G),
    p ∈ S → (∀ j : Fin k, Function.update p j (p j + lam) ∈ S) → lam = 0

/-- For `k ≥ 1`, `IsKCornerFree S` coincides with independence in `kCornerHypergraph k hk G`. -/
public lemma isKCornerFree_iff_isIndepSet {k : ℕ} (hk : 1 ≤ k) {G : Type*} [AddCommGroup G]
    (S : Set (Fin k → G)) :
    IsKCornerFree S ↔ (kCornerHypergraph k hk G).IsIndepSet S := by
  constructor
  · intro hS e ⟨p, lam, hlam, h0, hsucc⟩
    by_contra hall
    push Not at hall
    apply hlam
    refine hS p lam (h0 ▸ hall 0) fun j => ?_
    exact hsucc j ▸ hall j.succ
  · intro hS p lam hp hsucc
    by_contra hlam
    let e : Fin (k + 1) → (Fin k → G) :=
      Fin.cons p (fun j : Fin k => Function.update p j (p j + lam))
    have he : e ∈ (kCornerHypergraph k hk G).edges := ⟨p, lam, hlam, rfl, fun _ => rfl⟩
    obtain ⟨i, hi⟩ := hS e he
    refine Fin.cases ?_ ?_ i hi
    · exact fun h => h hp
    · intro j hj; exact hj (hsucc j)

/-- Mathlib's `IsCornerFree S` coincides with independence in `cornerHypergraph G`. -/
public lemma isCornerFree_iff_isIndepSet {G : Type*} [AddCommGroup G] (S : Set (G × G)) :
    IsCornerFree S ↔ (cornerHypergraph G).IsIndepSet S := by
  constructor
  · intro hS e ⟨x, y, lam, hlam, h0, h1, h2⟩
    by_contra hall
    push Not at hall
    have hmem0 : (x, y) ∈ S := h0 ▸ hall 0
    have hmem1 : (x + lam, y) ∈ S := h1 ▸ hall 1
    have hmem2 : (x, y + lam) ∈ S := h2 ▸ hall 2
    have hcor : IsCorner S x y (x + lam) (y + lam) :=
      ⟨hmem0, hmem2, hmem1, by abel⟩
    have hx := hS hcor
    exact hlam (add_left_cancel (a := x) (b := lam) (c := 0) (by simpa using hx.symm))
  · intro hS x₁ y₁ x₂ y₂ ⟨h11, h12, h21, hadd⟩
    by_contra hne
    let lam : G := x₂ - x₁
    have hlam : lam ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    have hx2 : x₁ + lam = x₂ := add_sub_cancel x₁ x₂
    have hy2 : y₁ + lam = y₂ := by
      have : x₁ + (y₁ + lam) = x₁ + y₂ := by
        calc x₁ + (y₁ + lam) = (x₁ + lam) + y₁ := by abel
          _ = x₂ + y₁ := by rw [hx2]
          _ = x₁ + y₂ := hadd.symm
      exact add_left_cancel this
    let e : Fin 3 → G × G := ![(x₁, y₁), (x₂, y₁), (x₁, y₂)]
    have he : e ∈ (cornerHypergraph G).edges :=
      ⟨x₁, y₁, lam, hlam, rfl, by simp [e, hx2], by simp [e, hy2]⟩
    obtain ⟨i, hi⟩ := hS e he
    fin_cases i
    · exact hi h11
    · exact hi h21
    · exact hi h12

/-- **Definition (Section 2.1)**: `r_∠(G)` is the maximum cardinality of a corner-free subset of
`G × G`. -/
@[expose] public noncomputable def cornerFreeNum (G : Type*) [AddCommGroup G] : ℕ :=
  sSup {s : ℕ | ∃ S : Finset (G × G), IsCornerFree (S : Set (G × G)) ∧ S.card = s}

/-- **Definition (Section 2.2, Remark 20)**: `r_{k, ∠}(G)` is the maximum cardinality of a
`k`-dimensional corner-free subset of `Fin k → G`. -/
@[expose] public noncomputable def kCornerFreeNum (k : ℕ) (G : Type*) [AddCommGroup G] : ℕ :=
  sSup {s : ℕ | ∃ S : Finset (Fin k → G), IsKCornerFree (S : Set (Fin k → G)) ∧ S.card = s}

public lemma cornerFreeNum_eq_indepNum (G : Type*) [AddCommGroup G] :
    cornerFreeNum G = (cornerHypergraph G).indepNum := by
  rw [DirectedUniformHypergraph.indepNum_eq_sSup]
  simp only [cornerFreeNum, isCornerFree_iff_isIndepSet]

public lemma kCornerFreeNum_eq_indepNum {k : ℕ} (hk : 1 ≤ k) (G : Type*) [AddCommGroup G] :
    kCornerFreeNum k G = (kCornerHypergraph k hk G).indepNum := by
  rw [DirectedUniformHypergraph.indepNum_eq_sSup]
  simp only [kCornerFreeNum, isKCornerFree_iff_isIndepSet hk]

public lemma cornerFreeNum_eq_kCornerFreeNum_two (G : Type*) [AddCommGroup G] [Finite G] :
    cornerFreeNum G = kCornerFreeNum 2 G := by
  rw [cornerFreeNum_eq_indepNum, kCornerFreeNum_eq_indepNum (by omega)]
  exact (cornerHypergraphIsoTwo G).indepNum_eq

/-- **Lemma 14 (general `k`-dimensional version)**:
`H_{k, cor, G^n} ≃ H_{k, cor, G}^{⊠ n}`. -/
public def kCornerHypergraphPowIso (k : ℕ) (hk : 1 ≤ k) (G : Type*) [AddCommGroup G] (n : ℕ) :
    (kCornerHypergraph k hk (Fin n → G)).Iso ((kCornerHypergraph k hk G).strongPow n) where
  toEquiv := Equiv.piComm (fun _ _ => G)
  map_mem_edges_iff := fun e => by
    rw [DirectedUniformHypergraph.mem_strongPow_edges_iff]
    constructor
    · rintro ⟨hall, t₀, ht₀⟩
      have hcoord : ∀ t : Fin n, ∃ (pt : Fin k → G) (lamt : G),
          (∀ j : Fin k, e 0 j t = pt j) ∧
          (∀ j : Fin k, ∀ j' : Fin k,
            e j.succ j' t = Function.update pt j (pt j + lamt) j') := by
        intro t
        rcases hall t with ⟨pt, lamt, -, h0, hsucc⟩ | ⟨pt, hconst⟩
        · refine ⟨pt, lamt, fun j => congrFun h0 j, fun j j' => congrFun (hsucc j) j'⟩
        · refine ⟨pt, 0, fun j => congrFun (hconst 0) j, fun j j' => ?_⟩
          have h0_eq : (fun j' => e j.succ j' t) = pt := hconst j.succ
          have h1 := congrFun h0_eq j'
          by_cases hjj : j' = j
          · subst hjj; simp [h1]
          · simp [Function.update_of_ne hjj, h1]
      choose pt lamt hpt hupd using hcoord
      refine ⟨fun j t => pt t j, fun t => lamt t, ?_, ?_, ?_⟩
      · intro hzero
        obtain ⟨p0, lam0, hlam0, h0, hsucc⟩ := ht₀
        apply hlam0
        let j0 : Fin k := ⟨0, hk⟩
        have ha : e 0 j0 t₀ = pt t₀ j0 := hpt t₀ j0
        have hb : e 0 j0 t₀ = p0 j0 := congrFun h0 j0
        have hc : e j0.succ j0 t₀ = pt t₀ j0 + lamt t₀ := by
          simpa using hupd t₀ j0 j0
        have hd : e j0.succ j0 t₀ = p0 j0 + lam0 := by
          simpa using congrFun (hsucc j0) j0
        have hl0 : lamt t₀ = 0 := congrFun hzero t₀
        rw [hl0, add_zero] at hc
        have hEq : p0 j0 + lam0 = p0 j0 := by rw [← hd, hc, ← ha, hb]
        exact add_left_cancel (a := p0 j0) (b := lam0) (c := 0) (by simpa using hEq)
      · ext j t; exact hpt t j
      · intro j; ext j' t
        by_cases hjj : j' = j
        · rw [hjj, Function.update_self]
          have hjj' := hupd t j j
          simp only [Function.update_self] at hjj'
          exact hjj'
        · rw [Function.update_of_ne hjj]
          have hne := hupd t j j'
          simp only [Function.update_of_ne hjj] at hne
          exact hne
    · rintro ⟨p, lam, hlam, h0, hsucc⟩
      have hex : ∃ t₀ : Fin n, lam t₀ ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hlam (funext hall)
      obtain ⟨t₀, ht₀⟩ := hex
      refine ⟨fun t => ?_, t₀, ?_⟩
      · by_cases hlt : lam t = 0
        · refine Or.inr ⟨fun j => p j t, fun i => ?_⟩
          refine Fin.cases ?_ ?_ i
          · ext j; exact congrFun (congrFun h0 j) t
          · intro j; ext j'
            have h := congrFun (congrFun (hsucc j) j') t
            by_cases hjj : j' = j
            · subst hjj; simpa [hlt] using h
            · simpa [Function.update_of_ne hjj] using h
        · refine Or.inl ⟨fun j => p j t, lam t, hlt, ?_, ?_⟩
          · ext j; exact congrFun (congrFun h0 j) t
          · intro j; ext j'
            have h := congrFun (congrFun (hsucc j) j') t
            by_cases hjj : j' = j
            · subst hjj; simpa using h
            · simpa [Function.update_of_ne hjj] using h
      · refine ⟨fun j => p j t₀, lam t₀, ht₀, ?_, ?_⟩
        · ext j; exact congrFun (congrFun h0 j) t₀
        · intro j; ext j'
          have h := congrFun (congrFun (hsucc j) j') t₀
          by_cases hjj : j' = j
          · subst hjj; simpa using h
          · simpa [Function.update_of_ne hjj] using h

/-- **Lemma 14 (`k`-dimensional version)**: `r_{k, ∠}(G^n) = α(H_{k, cor, G}^{⊠ n})`. -/
public theorem kCornerFreeNum_pow_eq_indepNum_strongPow {k : ℕ} (hk : 1 ≤ k) (G : Type*)
    [AddCommGroup G] [Finite G] (n : ℕ) :
    kCornerFreeNum k (Fin n → G) = ((kCornerHypergraph k hk G).strongPow n).indepNum := by
  rw [kCornerFreeNum_eq_indepNum hk]
  exact (kCornerHypergraphPowIso k hk G n).indepNum_eq

/-- Canonical isomorphism `H_{cor, G^n} ≃ H_{cor, G}^{⊠ n}`. -/
public def cornerHypergraphPowIso (G : Type*) [AddCommGroup G] (n : ℕ) :
    (cornerHypergraph (Fin n → G)).Iso ((cornerHypergraph G).strongPow n) where
  toEquiv := (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => G) (fun _ => G)).symm
  map_mem_edges_iff := fun e => by
    rw [DirectedUniformHypergraph.mem_strongPow_edges_iff]
    constructor
    · rintro ⟨hall, t₀, ht₀⟩
      have hcoord : ∀ t : Fin n, ∃ xt yt lamt : G,
          (e 0).1 t = xt ∧ (e 0).2 t = yt ∧
          (e 1).1 t = xt + lamt ∧ (e 1).2 t = yt ∧
          (e 2).1 t = xt ∧ (e 2).2 t = yt + lamt := by
        intro t
        rcases hall t with ⟨xt, yt, lamt, -, h0, h1, h2⟩ | ⟨⟨xt, yt⟩, hconst⟩
        · exact ⟨xt, yt, lamt, congrArg Prod.fst h0, congrArg Prod.snd h0,
            congrArg Prod.fst h1, congrArg Prod.snd h1,
            congrArg Prod.fst h2, congrArg Prod.snd h2⟩
        · exact ⟨xt, yt, 0, congrArg Prod.fst (hconst 0), congrArg Prod.snd (hconst 0),
            by simpa using congrArg Prod.fst (hconst 1), congrArg Prod.snd (hconst 1),
            congrArg Prod.fst (hconst 2), by simpa using congrArg Prod.snd (hconst 2)⟩
      choose xt yt lamt h01 h02 h11 h12 h21 h22 using hcoord
      refine ⟨xt, yt, lamt, ?_, ?_, ?_, ?_⟩
      · intro hzero
        obtain ⟨x0, y0, lam0, hlam0, h0, h1, -⟩ := ht₀
        apply hlam0
        have ha : (e 0).1 t₀ = x0 := congrArg Prod.fst h0
        have hb : (e 1).1 t₀ = x0 + lam0 := congrArg Prod.fst h1
        have hl0 : lamt t₀ = 0 := congrFun hzero t₀
        have hc : (e 1).1 t₀ = xt t₀ := by simpa [hl0] using h11 t₀
        have hEq : x0 + lam0 = x0 := by rw [← hb, hc, ← h01 t₀, ha]
        exact add_left_cancel (a := x0) (b := lam0) (c := 0) (by simpa using hEq)
      · exact Prod.ext (funext h01) (funext h02)
      · exact Prod.ext (funext h11) (funext h12)
      · exact Prod.ext (funext h21) (funext h22)
    · rintro ⟨x, y, lam, hlam, h0, h1, h2⟩
      have hex : ∃ t₀ : Fin n, lam t₀ ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hlam (funext hall)
      obtain ⟨t₀, ht₀⟩ := hex
      refine ⟨fun t => ?_, t₀, ?_⟩
      · by_cases hlt : lam t = 0
        · refine Or.inr ⟨(x t, y t), fun i => ?_⟩
          fin_cases i
          · exact Prod.ext (congrFun (congrArg Prod.fst h0) t) (congrFun (congrArg Prod.snd h0) t)
          · exact Prod.ext (by simpa [hlt] using congrFun (congrArg Prod.fst h1) t)
              (congrFun (congrArg Prod.snd h1) t)
          · exact Prod.ext (congrFun (congrArg Prod.fst h2) t)
              (by simpa [hlt] using congrFun (congrArg Prod.snd h2) t)
        · refine Or.inl ⟨x t, y t, lam t, hlt, ?_, ?_, ?_⟩
          · exact Prod.ext (congrFun (congrArg Prod.fst h0) t) (congrFun (congrArg Prod.snd h0) t)
          · exact Prod.ext (congrFun (congrArg Prod.fst h1) t) (congrFun (congrArg Prod.snd h1) t)
          · exact Prod.ext (congrFun (congrArg Prod.fst h2) t) (congrFun (congrArg Prod.snd h2) t)
      · refine ⟨x t₀, y t₀, lam t₀, ht₀, ?_, ?_, ?_⟩
        · exact Prod.ext (congrFun (congrArg Prod.fst h0) t₀) (congrFun (congrArg Prod.snd h0) t₀)
        · exact Prod.ext (congrFun (congrArg Prod.fst h1) t₀) (congrFun (congrArg Prod.snd h1) t₀)
        · exact Prod.ext (congrFun (congrArg Prod.fst h2) t₀) (congrFun (congrArg Prod.snd h2) t₀)

/-- **Lemma 14**: For every finite abelian group `G` and `n : ℕ`,
`r_∠((Fin n → G)) = α(H_{cor, G}^{⊠ n})`. -/
public theorem cornerFreeNum_pow_eq_indepNum_strongPow (G : Type*) [AddCommGroup G] [Finite G]
    (n : ℕ) :
    cornerFreeNum (Fin n → G) = ((cornerHypergraph G).strongPow n).indepNum := by
  rw [cornerFreeNum_eq_indepNum]
  exact (cornerHypergraphPowIso G n).indepNum_eq

/-- **Example 15**: The explicit 4-vertex representation of `H_{cor, F_2}` with vertices
`{0, 1, 2, 3}` and edges `{(0,2,1), (1,3,0), (2,0,3), (3,1,2)}`. -/
@[expose] public def example15Hypergraph : DirectedUniformHypergraph 3 (Fin 4) where
  edges := {![0, 2, 1], ![1, 3, 0], ![2, 0, 3], ![3, 1, 2]}
  loopless := by
    intro e he
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he
    rcases he with rfl | rfl | rfl | rfl <;> exact ⟨0, 1, by decide⟩

public lemma mem_example15Hypergraph_edges_iff (e : Fin 3 → Fin 4) :
    e ∈ example15Hypergraph.edges ↔
      e = ![0, 2, 1] ∨ e = ![1, 3, 0] ∨ e = ![2, 0, 3] ∨ e = ![3, 1, 2] := by
  simp only [example15Hypergraph, Set.mem_insert_iff, Set.mem_singleton_iff]

/-- **Example 15**: Under `(0,0) ↦ 0, (0,1) ↦ 1, (1,0) ↦ 2, (1,1) ↦ 3`,
`H_{cor, ZMod 2}` is isomorphic to `example15Hypergraph`. -/
public def example15_iso : (cornerHypergraph (ZMod 2)).Iso example15Hypergraph :=
  let toF : ZMod 2 × ZMod 2 → Fin 4 := fun p =>
    ⟨2 * p.1.val + p.2.val, by have := p.1.val_lt; have := p.2.val_lt; omega⟩
  let invF : Fin 4 → ZMod 2 × ZMod 2 :=
    fun i => (((i.1 / 2 : ℕ) : ZMod 2), ((i.1 % 2 : ℕ) : ZMod 2))
  let hleft : ∀ p : ZMod 2 × ZMod 2, invF (toF p) = p := by decide
  let hright : ∀ i : Fin 4, toF (invF i) = i := by decide
  { toEquiv :=
      { toFun := toF
        invFun := invF
        left_inv := hleft
        right_inv := hright }
    map_mem_edges_iff := fun e => by
      have heq_of : ∀ (p : ZMod 2 × ZMod 2) (v : Fin 4), toF p = v → p = invF v := fun p v h => by
        rw [← h, hleft]
      constructor
      · intro he
        simp only [example15Hypergraph, Set.mem_insert_iff, Set.mem_singleton_iff] at he
        rcases he with h | h | h | h
        · exact ⟨0, 0, 1, by decide, heq_of _ 0 (congrFun h 0),
            heq_of _ 2 (congrFun h 1), heq_of _ 1 (congrFun h 2)⟩
        · exact ⟨0, 1, 1, by decide, heq_of _ 1 (congrFun h 0),
            heq_of _ 3 (congrFun h 1), heq_of _ 0 (congrFun h 2)⟩
        · exact ⟨1, 0, 1, by decide, heq_of _ 2 (congrFun h 0),
            heq_of _ 0 (congrFun h 1), heq_of _ 3 (congrFun h 2)⟩
        · exact ⟨1, 1, 1, by decide, heq_of _ 3 (congrFun h 0),
            heq_of _ 1 (congrFun h 1), heq_of _ 2 (congrFun h 2)⟩
      · rintro ⟨x, y, lam, hlam, h0, h1, h2⟩
        have hlam1 : lam = 1 := by
          fin_cases lam
          · exact absurd rfl hlam
          · rfl
        subst hlam1
        have hcomp : ∀ (x y : ZMod 2),
            (![toF (x, y), toF (x + 1, y), toF (x, y + 1)] : Fin 3 → Fin 4) ∈
              ({![0, 2, 1], ![1, 3, 0], ![2, 0, 3], ![3, 1, 2]} : Set (Fin 3 → Fin 4)) := by
          intro a b
          fin_cases a <;> fin_cases b
          · left; decide
          · right; left; decide
          · right; right; left; decide
          · right; right; right; decide
        have he_eq : (toF ∘ e) = ![toF (x, y), toF (x + 1, y), toF (x, y + 1)] := by
          ext i
          fin_cases i
          · exact congrArg Fin.val (congrArg toF h0)
          · exact congrArg Fin.val (congrArg toF h1)
          · exact congrArg Fin.val (congrArg toF h2)
        change (toF ∘ e) ∈ example15Hypergraph.edges
        rw [he_eq]
        exact hcomp x y }

end CornerHypergraphs

section ColoringAndNOF

/-- A proper `k`-corner-free `c`-coloring of `Fin k → G`: every color class is `k`-corner-free. -/
@[expose] public def IsKCornerColoring {k : ℕ} {G : Type*} [AddCommGroup G] (c : ℕ)
    (χ : (Fin k → G) → Fin c) : Prop :=
  ∀ color : Fin c, IsKCornerFree {p : Fin k → G | χ p = color}

/-- A proper corner-free `c`-coloring of `G × G`: every color class is corner-free. -/
@[expose] public def IsCornerColoring {G : Type*} [AddCommGroup G] (c : ℕ)
    (χ : G × G → Fin c) : Prop :=
  ∀ color : Fin c, IsCornerFree {p : G × G | χ p = color}

/-- **Definition (Section 2.1)**: `c_∠(G)` is the minimum number of colors needed to color `G × G`
with no monochromatic nontrivial corner. -/
@[expose] public noncomputable def cornerColorNum (G : Type*) [AddCommGroup G] : ℕ :=
  sInf {c : ℕ | ∃ χ : G × G → Fin c, IsCornerColoring c χ}

/-- **Definition (Section 2.2, Remark 20)**: `c_{k, ∠}(G)` is the minimum number of colors needed
to color `Fin k → G` with no monochromatic nontrivial `k`-dimensional corner. -/
@[expose] public noncomputable def kCornerColorNum (k : ℕ) (G : Type*) [AddCommGroup G] : ℕ :=
  sInf {c : ℕ | ∃ χ : (Fin k → G) → Fin c, IsKCornerColoring c χ}

public lemma kCornerColorNum_set_nonempty {k : ℕ} (hk : 1 ≤ k) (G : Type*) [AddCommGroup G]
    [Finite G] :
    {c : ℕ | ∃ χ : (Fin k → G) → Fin c, IsKCornerColoring c χ}.Nonempty := by
  let _ := Fintype.ofFinite G
  refine ⟨Fintype.card (Fin k → G), Fintype.equivFin (Fin k → G), ?_⟩
  intro color p lam hp hsucc
  let j0 : Fin k := ⟨0, hk⟩
  have h0 : Fintype.equivFin (Fin k → G) p = color := hp
  have h1 : Fintype.equivFin (Fin k → G) (Function.update p j0 (p j0 + lam)) = color := hsucc j0
  have heq : Function.update p j0 (p j0 + lam) = p :=
    (Fintype.equivFin (Fin k → G)).injective (h1.trans h0.symm)
  have hval := congrFun heq j0
  simp only [Function.update_self] at hval
  exact add_left_cancel (a := p j0) (b := lam) (c := 0) (by simpa using hval)

public lemma cornerColorNum_set_nonempty (G : Type*) [AddCommGroup G] [Finite G] :
    {c : ℕ | ∃ χ : G × G → Fin c, IsCornerColoring c χ}.Nonempty := by
  let _ := Fintype.ofFinite G
  refine ⟨Fintype.card (G × G), Fintype.equivFin (G × G), ?_⟩
  intro color x₁ y₁ x₂ y₂ hcor
  have h1 : (Fintype.equivFin (G × G)) (x₁, y₁) = color := hcor.fst_fst_mem
  have h2 : (Fintype.equivFin (G × G)) (x₂, y₁) = color := hcor.snd_fst_mem
  exact congrArg Prod.fst ((Fintype.equivFin (G × G)).injective (h1.trans h2.symm))

public lemma exists_isKCornerColoring_card_eq {k : ℕ} (hk : 1 ≤ k) (G : Type*) [AddCommGroup G]
    [Finite G] :
    ∃ χ : (Fin k → G) → Fin (kCornerColorNum k G), IsKCornerColoring (kCornerColorNum k G) χ :=
  Nat.sInf_mem (kCornerColorNum_set_nonempty hk G)

public lemma exists_isCornerColoring_card_eq (G : Type*) [AddCommGroup G] [Finite G] :
    ∃ χ : G × G → Fin (cornerColorNum G), IsCornerColoring (cornerColorNum G) χ :=
  Nat.sInf_mem (cornerColorNum_set_nonempty G)

public lemma kCornerColorNum_le {k : ℕ} {G : Type*} [AddCommGroup G] {c : ℕ}
    {χ : (Fin k → G) → Fin c} (hχ : IsKCornerColoring c χ) :
    kCornerColorNum k G ≤ c :=
  Nat.sInf_le ⟨χ, hχ⟩

public lemma cornerColorNum_le {G : Type*} [AddCommGroup G] {c : ℕ}
    {χ : G × G → Fin c} (hχ : IsCornerColoring c χ) :
    cornerColorNum G ≤ c :=
  Nat.sInf_le ⟨χ, hχ⟩

public lemma one_le_kCornerColorNum {k : ℕ} (hk : 1 ≤ k) (G : Type*) [AddCommGroup G]
    [Finite G] : 1 ≤ kCornerColorNum k G := by
  obtain ⟨χ, -⟩ := exists_isKCornerColoring_card_eq hk G
  by_contra hlt
  have h0 : kCornerColorNum k G = 0 := by omega
  have hfin : Fin (kCornerColorNum k G) := χ (fun _ => 0)
  rw [h0] at hfin
  exact Fin.elim0 hfin

public lemma one_le_cornerColorNum (G : Type*) [AddCommGroup G] [Finite G] :
    1 ≤ cornerColorNum G := by
  obtain ⟨χ, -⟩ := exists_isCornerColoring_card_eq G
  by_contra hlt
  have h0 : cornerColorNum G = 0 := by omega
  have hfin : Fin (cornerColorNum G) := χ (0, 0)
  rw [h0] at hfin
  exact Fin.elim0 hfin

public lemma cornerColorNum_eq_kCornerColorNum_two (G : Type*) [AddCommGroup G] :
    cornerColorNum G = kCornerColorNum 2 G := by
  have hset : {c : ℕ | ∃ χ : G × G → Fin c, IsCornerColoring c χ} =
      {c : ℕ | ∃ χ : (Fin 2 → G) → Fin c, IsKCornerColoring c χ} := by
    ext c
    let e := cornerHypergraphIsoTwo G
    constructor
    · rintro ⟨χ, hχ⟩
      refine ⟨fun p => χ (e.toEquiv.symm p), fun color => ?_⟩
      rw [isKCornerFree_iff_isIndepSet (by omega)]
      intro ed hed
      have hpre : (e.toEquiv.symm ∘ ed) ∈ (cornerHypergraph G).edges := by
        rw [← e.map_mem_edges_iff]
        have : e.toEquiv ∘ (e.toEquiv.symm ∘ ed) = ed := by ext i; simp
        rwa [this]
      have hind := (isCornerFree_iff_isIndepSet _).mp (hχ color)
      obtain ⟨i, hi⟩ := hind _ hpre
      exact ⟨i, hi⟩
    · rintro ⟨χ, hχ⟩
      refine ⟨fun p => χ (e.toEquiv p), fun color => ?_⟩
      rw [isCornerFree_iff_isIndepSet]
      intro ed hed
      have himg : (e.toEquiv ∘ ed) ∈ (kCornerHypergraph 2 (by omega) G).edges :=
        (e.map_mem_edges_iff ed).mpr hed
      have hind := (isKCornerFree_iff_isIndepSet (by omega) _).mp (hχ color)
      obtain ⟨i, hi⟩ := hind _ himg
      exact ⟨i, hi⟩
  simp only [cornerColorNum, kCornerColorNum, hset]

/-! ### Proposition 16 and Remark 20 coloring-vs-independence bounds -/

private lemma isKCornerFree_translate {k : ℕ} {H : Type*} [AddCommGroup H]
    {S : Set (Fin k → H)} (hS : IsKCornerFree S) (t : Fin k → H) :
    IsKCornerFree ((fun x => x + t) '' S) := by
  rintro p lam ⟨x, hx, rfl⟩ hsucc
  refine hS x lam hx fun j => ?_
  obtain ⟨y, hy, hyEq⟩ := hsucc j
  have hxy : y = Function.update x j (x j + lam) := by
    ext i
    have hi := congrFun hyEq i
    by_cases hij : i = j
    · subst hij
      simp only [Pi.add_apply, Function.update_self] at hi ⊢
      have : y i + t i = (x i + lam) + t i := by rw [hi]; abel
      exact add_right_cancel this
    · simp only [Pi.add_apply, Function.update_of_ne hij] at hi ⊢
      exact add_right_cancel hi
  rwa [← hxy]

/-- Covering lemma by greedy translates of a largest `k`-corner-free set in any finite abelian
group `H`. -/
private lemma exists_translate_cover_kCorner {k : ℕ} (hk : 1 ≤ k) (H : Type*) [AddCommGroup H]
    [Fintype H] :
    ∃ (m : ℕ), (m : ℝ) ≤ ((Fintype.card (Fin k → H) : ℝ) *
        Real.log (Fintype.card (Fin k → H) : ℝ)) / (kCornerFreeNum k H : ℝ) + 1 ∧
      kCornerColorNum k H ≤ m := by
  classical
  let U := Fin k → H
  let N : ℕ := Fintype.card U
  have hNpos : 1 ≤ N := Fintype.card_pos_iff.mpr ⟨fun _ => 0⟩
  have hNposR : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
  obtain ⟨S₀, hS₀_ind, hS₀_card⟩ :=
    DirectedUniformHypergraph.exists_isIndepSet_card_eq_indepNum (kCornerHypergraph k hk H)
  rw [← kCornerFreeNum_eq_indepNum hk] at hS₀_card
  have hS₀_free : IsKCornerFree (S₀ : Set U) := (isKCornerFree_iff_isIndepSet hk _).mpr hS₀_ind
  let r : ℕ := kCornerFreeNum k H
  have hrpos : 1 ≤ r := by
    rw [show r = (kCornerHypergraph k hk H).indepNum from kCornerFreeNum_eq_indepNum hk H]
    exact DirectedUniformHypergraph.one_le_indepNum (kCornerHypergraph k hk H)
  have hrposR : (0 : ℝ) < r := Nat.cast_pos.mpr hrpos
  have hrleN : r ≤ N := by
    change kCornerFreeNum k H ≤ N
    rw [← hS₀_card]
    exact S₀.card_le_univ
  have hstep : ∀ A : Finset U, ∃ t : U,
      ((A \ S₀.image (fun x => x + t)).card : ℝ) ≤ (A.card : ℝ) * (1 - (r : ℝ) / (N : ℝ)) := by
    intro A
    let hit : U → Finset U := fun t => A ∩ S₀.image (fun x => x + t)
    have hsum : ∑ t : U, (hit t).card = A.card * r := by
      calc ∑ t : U, (hit t).card
          = ∑ t : U, ∑ a ∈ A, if a ∈ S₀.image (fun x => x + t) then 1 else 0 := by
              refine Finset.sum_congr rfl fun t _ => ?_
              rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
              congr 1
        _ = ∑ a ∈ A, ∑ t : U, if a ∈ S₀.image (fun x => x + t) then 1 else 0 :=
              Finset.sum_comm
        _ = ∑ a ∈ A, r := by
              refine Finset.sum_congr rfl fun a _ => ?_
              have hcard : (Finset.univ.filter fun t : U =>
                  a ∈ S₀.image (fun x => x + t)).card = S₀.card := by
                refine Finset.card_bij (fun t _ => a - t) ?_ ?_ ?_
                · intro t ht
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image] at ht
                  obtain ⟨x, hx, hxt⟩ := ht
                  have : a - t = x := sub_eq_iff_eq_add.mpr hxt.symm
                  rwa [this]
                · intro t₁ _ t₂ _ heq
                  exact sub_right_inj.mp heq
                · intro x hx
                  refine ⟨a - x, ?_, sub_sub_cancel a x⟩
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
                  exact ⟨x, hx, add_sub_cancel x a⟩
              rw [← Finset.card_filter, hcard, hS₀_card]
        _ = A.card * r := by simp [Finset.sum_const, smul_eq_mul]
    have hex : ∃ t : U, (A.card : ℝ) * ((r : ℝ) / (N : ℝ)) ≤ ((hit t).card : ℝ) := by
      have hne : (Finset.univ : Finset U).Nonempty := ⟨fun _ => 0, Finset.mem_univ _⟩
      obtain ⟨t, -, ht⟩ := Finset.exists_max_image (Finset.univ : Finset U)
        (fun t => (hit t).card) hne
      refine ⟨t, ?_⟩
      have hle : A.card * r ≤ N * (hit t).card := by
        rw [← hsum]
        calc ∑ s : U, (hit s).card
            ≤ ∑ _s : U, (hit t).card := Finset.sum_le_sum fun s _ => ht s (Finset.mem_univ s)
          _ = N * (hit t).card := by simp [N, Finset.sum_const, smul_eq_mul]
      have hleR : (A.card : ℝ) * (r : ℝ) ≤ (N : ℝ) * ((hit t).card : ℝ) := by exact_mod_cast hle
      rw [mul_div_assoc', div_le_iff₀ hNposR]
      linarith
    obtain ⟨t, ht⟩ := hex
    refine ⟨t, ?_⟩
    have hcard_sdiff : (A \ S₀.image (fun x => x + t)).card + (hit t).card = A.card := by
      rw [Finset.card_sdiff_add_card_inter]
    have hcardR : ((A \ S₀.image (fun x => x + t)).card : ℝ) + ((hit t).card : ℝ) =
        (A.card : ℝ) := by exact_mod_cast hcard_sdiff
    linarith
  have hiter : ∀ m : ℕ, ∃ (ts : Fin m → U),
      let uncovered : Finset U := Finset.univ.filter fun u =>
        ∀ i : Fin m, u ∉ S₀.image (fun x => x + ts i)
      (uncovered.card : ℝ) ≤ (N : ℝ) * (1 - (r : ℝ) / (N : ℝ)) ^ m := by
    intro m
    induction m with
    | zero =>
      refine ⟨Fin.elim0, ?_⟩
      simp [N]
    | succ m ih =>
      obtain ⟨ts, hts⟩ := ih
      let A : Finset U := Finset.univ.filter fun u => ∀ i : Fin m, u ∉ S₀.image (fun x => x + ts i)
      obtain ⟨t, ht⟩ := hstep A
      refine ⟨Fin.snoc (α := fun _ : Fin (m + 1) => U) ts t, ?_⟩
      let B : Finset U := Finset.univ.filter fun u =>
        ∀ i : Fin (m + 1), u ∉ S₀.image (fun x => x + Fin.snoc (α := fun _ => U) ts t i)
      have hBeq : B = A \ S₀.image (fun x => x + t) := by
        ext u
        simp only [B, A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
        constructor
        · intro hall
          refine ⟨fun i => ?_, ?_⟩
          · simpa [Fin.snoc_castSucc] using hall i.castSucc
          · simpa [Fin.snoc_last] using hall (Fin.last m)
        · rintro ⟨hA, htnot⟩ i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simpa [Fin.snoc_last] using htnot
          · simpa [Fin.snoc_castSucc] using hA j
      rw [show (Finset.univ.filter fun u =>
          ∀ i : Fin (m + 1), u ∉ S₀.image (fun x => x + Fin.snoc (α := fun _ => U) ts t i)) =
          B from rfl, hBeq]
      have h1m : 0 ≤ 1 - (r : ℝ) / (N : ℝ) := by
        rw [sub_nonneg, div_le_one hNposR]
        exact_mod_cast hrleN
      calc ((A \ S₀.image (fun x => x + t)).card : ℝ)
          ≤ (A.card : ℝ) * (1 - (r : ℝ) / (N : ℝ)) := ht
        _ ≤ ((N : ℝ) * (1 - (r : ℝ) / (N : ℝ)) ^ m) * (1 - (r : ℝ) / (N : ℝ)) :=
            mul_le_mul_of_nonneg_right hts h1m
        _ = (N : ℝ) * (1 - (r : ℝ) / (N : ℝ)) ^ (m + 1) := by rw [pow_succ, mul_assoc]
  let m : ℕ := Nat.floor ((N : ℝ) * Real.log (N : ℝ) / (r : ℝ)) + 1
  have hm_le : (m : ℝ) ≤ (N : ℝ) * Real.log (N : ℝ) / (r : ℝ) + 1 := by
    have hlognn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hNpos)
    have hnn : 0 ≤ (N : ℝ) * Real.log (N : ℝ) / (r : ℝ) := by positivity
    push_cast [m]
    linarith [Nat.floor_le hnn]
  have hm_gt : (N : ℝ) * Real.log (N : ℝ) / (r : ℝ) < (m : ℝ) := by
    push_cast [m]
    exact Nat.lt_floor_add_one _
  obtain ⟨ts, hts⟩ := hiter m
  have hlt1 : (N : ℝ) * (1 - (r : ℝ) / (N : ℝ)) ^ m < 1 := by
    have h1m_le : 1 - (r : ℝ) / (N : ℝ) ≤ Real.exp (-(r : ℝ) / (N : ℝ)) := by
      rw [sub_eq_add_neg, add_comm, ← neg_div]
      exact Real.add_one_le_exp (-(r : ℝ) / (N : ℝ))
    have h1m_nn : 0 ≤ 1 - (r : ℝ) / (N : ℝ) := by
      rw [sub_nonneg, div_le_one hNposR]
      exact_mod_cast hrleN
    have hpow : (1 - (r : ℝ) / (N : ℝ)) ^ m ≤ Real.exp (-(m : ℝ) * ((r : ℝ) / (N : ℝ))) := by
      calc (1 - (r : ℝ) / (N : ℝ)) ^ m
          ≤ (Real.exp (-(r : ℝ) / (N : ℝ))) ^ m := pow_le_pow_left₀ h1m_nn h1m_le m
        _ = Real.exp ((m : ℝ) * (-(r : ℝ) / (N : ℝ))) := by rw [← Real.exp_nat_mul]
        _ = Real.exp (-(m : ℝ) * ((r : ℝ) / (N : ℝ))) := by congr 1; ring
    have hexp_lt : Real.exp (-(m : ℝ) * ((r : ℝ) / (N : ℝ))) < (N : ℝ)⁻¹ := by
      have harg : -(m : ℝ) * ((r : ℝ) / (N : ℝ)) < -Real.log (N : ℝ) := by
        have h1 : Real.log (N : ℝ) < (m : ℝ) * ((r : ℝ) / (N : ℝ)) := by
          rw [div_lt_iff₀ hrposR] at hm_gt
          have h2 : (N : ℝ) * Real.log (N : ℝ) < (m : ℝ) * (r : ℝ) := by linarith
          rw [← mul_div_assoc, lt_div_iff₀ hNposR]
          linarith
        linarith
      calc Real.exp (-(m : ℝ) * ((r : ℝ) / (N : ℝ)))
          < Real.exp (-Real.log (N : ℝ)) := Real.exp_lt_exp.mpr harg
        _ = (N : ℝ)⁻¹ := by rw [Real.exp_neg, Real.exp_log hNposR]
    calc (N : ℝ) * (1 - (r : ℝ) / (N : ℝ)) ^ m
        ≤ (N : ℝ) * Real.exp (-(m : ℝ) * ((r : ℝ) / (N : ℝ))) :=
          mul_le_mul_of_nonneg_left hpow hNposR.le
      _ < (N : ℝ) * (N : ℝ)⁻¹ := mul_lt_mul_of_pos_left hexp_lt hNposR
      _ = 1 := mul_inv_cancel₀ hNposR.ne'
  have hcov : ∀ u : U, ∃ i : Fin m, u ∈ S₀.image (fun x => x + ts i) := by
    intro u
    by_contra hnot
    push Not at hnot
    have hmem : u ∈ Finset.univ.filter fun u =>
        ∀ i : Fin m, u ∉ S₀.image (fun x => x + ts i) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ u, hnot⟩
    have hge1 : 1 ≤ (Finset.univ.filter fun u =>
        ∀ i : Fin m, u ∉ S₀.image (fun x => x + ts i)).card :=
      Finset.card_pos.mpr ⟨u, hmem⟩
    have hge1R : (1 : ℝ) ≤ ((Finset.univ.filter fun u =>
        ∀ i : Fin m, u ∉ S₀.image (fun x => x + ts i)).card : ℝ) := by exact_mod_cast hge1
    linarith
  choose χ hχ using hcov
  have hcol : IsKCornerColoring m χ := by
    intro color
    have hsub : {u : U | χ u = color} ⊆ (fun x => x + ts color) '' (S₀ : Set U) := by
      intro u hu
      have hmem := hχ u
      rw [hu] at hmem
      simpa using hmem
    exact fun p lam hp hsucc =>
      isKCornerFree_translate hS₀_free (ts color) p lam (hsub hp) fun j => hsub (hsucc j)
  exact ⟨m, hm_le, kCornerColorNum_le hcol⟩

/-- **Remark 20 (`k`-dimensional coloring bounds)**: For any nontrivial finite abelian group `G`
and `k ≥ 1`, `n ≥ 1`,
`|G|^{k n} / r_{k, ∠}(G^n) ≤ c_{k, ∠}(G^n) ≤ 2 * (n * k * |G|^{k n} * log₂ |G|) / r_{k, ∠}(G^n)`.
(Note that `paper.md:292` omits the factor `k` in the exponent of
`|G|^{kn}`; see `README.md` `## Formalization Notes`.) -/
public theorem kCornerColorNum_bounds {k : ℕ} (hk : 1 ≤ k) (G : Type*) [AddCommGroup G]
    [Fintype G] [Nontrivial G] {n : ℕ} (hn : 1 ≤ n) :
    ((Fintype.card G : ℝ) ^ (k * n)) / (kCornerFreeNum k (Fin n → G) : ℝ) ≤
      (kCornerColorNum k (Fin n → G) : ℝ) ∧
    (kCornerColorNum k (Fin n → G) : ℝ) ≤
      2 * ((n : ℝ) * (k : ℝ) * (Fintype.card G : ℝ) ^ (k * n) * Real.logb 2 (Fintype.card G)) /
        (kCornerFreeNum k (Fin n → G) : ℝ) := by
  classical
  let H := Fin n → G
  let U := Fin k → H
  have hcardU : Fintype.card U = (Fintype.card G) ^ (k * n) := by
    simp only [U, H, Fintype.card_fun, Fintype.card_fin, ← pow_mul, Nat.mul_comm]
  have hG2 : 2 ≤ Fintype.card G := Fintype.one_lt_card
  have hGpos : (0 : ℝ) < Fintype.card G := by exact_mod_cast (by omega : 0 < Fintype.card G)
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hrpos : 1 ≤ kCornerFreeNum k H := by
    rw [kCornerFreeNum_eq_indepNum hk]
    exact DirectedUniformHypergraph.one_le_indepNum _
  have hrposR : (0 : ℝ) < kCornerFreeNum k H := Nat.cast_pos.mpr hrpos
  have hrle : (kCornerFreeNum k H : ℝ) ≤ (Fintype.card G : ℝ) ^ (k * n) := by
    rw [kCornerFreeNum_eq_indepNum hk]
    have hle := DirectedUniformHypergraph.indepNum_le_card (kCornerHypergraph k hk H)
    change (kCornerHypergraph k hk H).indepNum ≤ Fintype.card U at hle
    rw [hcardU] at hle
    exact_mod_cast hle
  constructor
  · obtain ⟨χ, hχ⟩ := exists_isKCornerColoring_card_eq hk H
    have hsum : Fintype.card U =
        ∑ c : Fin (kCornerColorNum k H), (Finset.univ.filter fun u : U => χ u = c).card := by
      have h := Finset.card_eq_sum_card_fiberwise (f := χ) (s := (Finset.univ : Finset U))
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
      exact h
    have hle_sum : Fintype.card U ≤ kCornerColorNum k H * kCornerFreeNum k H := by
      rw [hsum]
      calc ∑ c : Fin (kCornerColorNum k H), (Finset.univ.filter fun u : U => χ u = c).card
          ≤ ∑ _c : Fin (kCornerColorNum k H), kCornerFreeNum k H := by
            refine Finset.sum_le_sum fun c _ => ?_
            rw [kCornerFreeNum_eq_indepNum hk]
            refine DirectedUniformHypergraph.card_le_indepNum ?_
            rw [← isKCornerFree_iff_isIndepSet hk]
            have hsub : ((Finset.univ.filter fun u : U => χ u = c : Finset U) : Set U) =
                {u : U | χ u = c} := by ext u; simp
            rw [hsub]
            exact hχ c
        _ = kCornerColorNum k H * kCornerFreeNum k H := by simp [Finset.sum_const, smul_eq_mul]
    rw [hcardU] at hle_sum
    have hleR : ((Fintype.card G : ℝ) ^ (k * n)) ≤
        (kCornerColorNum k H : ℝ) * (kCornerFreeNum k H : ℝ) := by exact_mod_cast hle_sum
    exact (div_le_iff₀ hrposR).mpr hleR
  · obtain ⟨m, hm_le, hcol_le⟩ := exists_translate_cover_kCorner hk H
    have hcardUR : (Fintype.card U : ℝ) = (Fintype.card G : ℝ) ^ (k * n) := by exact_mod_cast hcardU
    rw [hcardUR] at hm_le
    have hlog_eq : Real.log ((Fintype.card G : ℝ) ^ (k * n)) =
        (n : ℝ) * (k : ℝ) * Real.logb 2 (Fintype.card G) * Real.log 2 := by
      rw [Real.log_pow, Real.logb]
      have hne : Real.log 2 ≠ 0 := hlog2pos.ne'
      push_cast
      field_simp [hne]
    have hlog2_le : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have hlogb_ge1 : (1 : ℝ) ≤ Real.logb 2 (Fintype.card G) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) hGpos, Real.rpow_one]
      exact_mod_cast hG2
    have hnk_ge1 : (1 : ℝ) ≤ (n : ℝ) * (k : ℝ) := by
      have : 1 ≤ n * k := Nat.mul_pos hn hk
      exact_mod_cast this
    have hmain_ge1 : (1 : ℝ) ≤
        ((n : ℝ) * (k : ℝ) * (Fintype.card G : ℝ) ^ (k * n) * Real.logb 2 (Fintype.card G)) /
          (kCornerFreeNum k H : ℝ) := by
      rw [le_div_iff₀ hrposR, one_mul]
      have h1 : (1 : ℝ) ≤ (n : ℝ) * (k : ℝ) * Real.logb 2 (Fintype.card G) :=
        one_le_mul_of_one_le_of_one_le hnk_ge1 hlogb_ge1
      have h2 : (Fintype.card G : ℝ) ^ (k * n) ≤
          (n : ℝ) * (k : ℝ) * Real.logb 2 (Fintype.card G) * (Fintype.card G : ℝ) ^ (k * n) := by
        simpa using
          mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (Fintype.card G : ℝ) ^ (k * n))
      linarith
    have hterm1 : (Fintype.card G : ℝ) ^ (k * n) * Real.log ((Fintype.card G : ℝ) ^ (k * n)) /
        (kCornerFreeNum k H : ℝ) ≤
        ((n : ℝ) * (k : ℝ) * (Fintype.card G : ℝ) ^ (k * n) * Real.logb 2 (Fintype.card G)) /
          (kCornerFreeNum k H : ℝ) := by
      rw [hlog_eq]
      refine div_le_div_of_nonneg_right ?_ hrposR.le
      have hnn : 0 ≤ (n : ℝ) * (k : ℝ) * (Fintype.card G : ℝ) ^ (k * n) *
          Real.logb 2 (Fintype.card G) := by positivity
      calc (Fintype.card G : ℝ) ^ (k * n) *
            ((n : ℝ) * (k : ℝ) * Real.logb 2 (Fintype.card G) * Real.log 2)
          = ((n : ℝ) * (k : ℝ) * (Fintype.card G : ℝ) ^ (k * n) * Real.logb 2 (Fintype.card G)) *
              Real.log 2 := by ring
        _ ≤ ((n : ℝ) * (k : ℝ) * (Fintype.card G : ℝ) ^ (k * n) * Real.logb 2 (Fintype.card G)) *
              1 := mul_le_mul_of_nonneg_left hlog2_le hnn
        _ = (n : ℝ) * (k : ℝ) * (Fintype.card G : ℝ) ^ (k * n) * Real.logb 2 (Fintype.card G) :=
            mul_one _
    have hcolR : (kCornerColorNum k H : ℝ) ≤ (m : ℝ) := by exact_mod_cast hcol_le
    calc (kCornerColorNum k H : ℝ) ≤ (m : ℝ) := hcolR
      _ ≤ (Fintype.card G : ℝ) ^ (k * n) * Real.log ((Fintype.card G : ℝ) ^ (k * n)) /
            (kCornerFreeNum k H : ℝ) + 1 := hm_le
      _ ≤ ((n : ℝ) * (k : ℝ) * (Fintype.card G : ℝ) ^ (k * n) * Real.logb 2 (Fintype.card G)) /
            (kCornerFreeNum k H : ℝ) +
          ((n : ℝ) * (k : ℝ) * (Fintype.card G : ℝ) ^ (k * n) * Real.logb 2 (Fintype.card G)) /
            (kCornerFreeNum k H : ℝ) := add_le_add hterm1 hmain_ge1
      _ = 2 * ((n : ℝ) * (k : ℝ) * (Fintype.card G : ℝ) ^ (k * n) *
            Real.logb 2 (Fintype.card G)) / (kCornerFreeNum k H : ℝ) := by ring

/-- **Proposition 16**: For any nontrivial finite abelian group `G` and `n ≥ 1`,
`|G|^{2 n} / r_∠(G^n) ≤ c_∠(G^n) ≤ 4 * (n * |G|^{2 n} * log₂ |G|) / r_∠(G^n)`.
(Here the explicit absolute constant is `c = 4`; `[Nontrivial G]` and `1 ≤ n` rule out the
degenerate `log |G| = 0` / `n = 0` cases.) -/
public theorem cornerColorNum_bounds (G : Type*) [AddCommGroup G] [Fintype G] [Nontrivial G]
    {n : ℕ} (hn : 1 ≤ n) :
    ((Fintype.card G : ℝ) ^ (2 * n)) / (cornerFreeNum (Fin n → G) : ℝ) ≤
      (cornerColorNum (Fin n → G) : ℝ) ∧
    (cornerColorNum (Fin n → G) : ℝ) ≤
      4 * ((n : ℝ) * (Fintype.card G : ℝ) ^ (2 * n) * Real.logb 2 (Fintype.card G)) /
        (cornerFreeNum (Fin n → G) : ℝ) := by
  rw [cornerColorNum_eq_kCornerColorNum_two, cornerFreeNum_eq_kCornerFreeNum_two]
  have h := kCornerColorNum_bounds (k := 2) (by omega) G hn
  refine ⟨h.1, ?_⟩
  simpa only [Nat.cast_ofNat] using h.2.trans_eq (by ring)

/-! ### NOF communication complexity of `Eval` (Lemma 17 and Remark 20) -/

/-- **Definition (Sections 2.1–2.2)**: The `(k + 1)`-player `Eval` Boolean function on an abelian
group `H`: outputs `true` iff `∑ i : Fin (k + 1), x i = 0`. -/
@[expose] public noncomputable def kEvalFun (k : ℕ) (H : Type*) [AddCommGroup H]
    (x : Fin (k + 1) → H) : Bool := by
  classical
  exact decide (∑ i : Fin (k + 1), x i = 0)

/-- The 3-player `Eval_H` Boolean function (`k = 2`): outputs `true` iff `x 0 + x 1 + x 2 = 0`. -/
public noncomputable abbrev evalFun (H : Type*) [AddCommGroup H] : (Fin 3 → H) → Bool :=
  kEvalFun 2 H

public lemma kEvalFun_eq_true_iff {k : ℕ} {H : Type*} [AddCommGroup H] (x : Fin (k + 1) → H) :
    kEvalFun k H x = true ↔ ∑ i : Fin (k + 1), x i = 0 := by
  classical
  change decide (∑ i : Fin (k + 1), x i = 0) = true ↔ _
  simp only [decide_eq_true_eq]

/-- Encode a `Fin c` value (`1 ≤ c`) into a `BitString (Nat.clog 2 c)` and decode it back. -/
private lemma exists_bitString_encode_decode {c : ℕ} (hcpos : 1 ≤ c) :
    ∃ (enc : Fin c → Cslib.BitString (Nat.clog 2 c))
      (dec : Cslib.BitString (Nat.clog 2 c) → Fin c),
      ∀ a : Fin c, dec (enc a) = a := by
  let b := Nat.clog 2 c
  have hlt : c ≤ 2 ^ b := Nat.le_pow_clog (by omega) c
  let enc : Fin c → Cslib.BitString b := fun a i => Nat.testBit a.1 i.1
  let decNat : Cslib.BitString b → ℕ := fun bs =>
    ∑ i : Fin b, if bs i then 2 ^ i.1 else 0
  have hdecNat : ∀ a : Fin c, decNat (enc a) = a.1 := by
    intro a
    have ha_lt : a.1 < 2 ^ b := lt_of_lt_of_le a.2 hlt
    have hgen : ∀ (m n : ℕ), n < 2 ^ m →
        (∑ i : Fin m, if Nat.testBit n i.1 then 2 ^ i.1 else 0) = n := by
      intro m
      induction m with
      | zero =>
        intro n hn
        simp only [pow_zero] at hn
        simp [show n = 0 by omega]
      | succ m ih =>
        intro n hn
        rw [Fin.sum_univ_succ]
        have hdiv : n / 2 < 2 ^ m := by
          rw [pow_succ'] at hn; omega
        have htail : (∑ i : Fin m, if Nat.testBit n i.succ.1 then 2 ^ i.succ.1 else 0) =
            2 * (∑ i : Fin m, if Nat.testBit (n / 2) i.1 then 2 ^ i.1 else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [Fin.val_succ, Nat.testBit_succ, pow_succ']
          split_ifs <;> ring
        rw [htail, ih (n / 2) hdiv]
        simp only [Fin.val_zero, pow_zero, Nat.testBit_zero]
        have hmod : n % 2 = 0 ∨ n % 2 = 1 := Nat.mod_two_eq_zero_or_one n
        rcases hmod with h0 | h1
        · simp [h0]; omega
        · simp [h1]; omega
    exact hgen b a.1 ha_lt
  let dec : Cslib.BitString b → Fin c := fun bs =>
    if h : decNat bs < c then ⟨decNat bs, h⟩ else ⟨0, hcpos⟩
  refine ⟨enc, dec, fun a => ?_⟩
  simp [dec, hdecNat a]

/-- **Trivial upper bound (Section 2.1, p. 255)**:
`D_{k+1}(Eval_H) ≤ ⌈log₂ |H|⌉ + 1` for every finite abelian group `H` and `k ≥ 1`. -/
public theorem nof_kEval_le_trivial {k : ℕ} (hk : 1 ≤ k) (H : Type*) [AddCommGroup H] [Finite H] :
    Protocol.ecomplexityFun (kEvalFun k H) ≤ (Nat.clog 2 (Nat.card H) + 1 : ℕ) := by
  classical
  let _ := Fintype.ofFinite H
  have hcard : Nat.card H = Fintype.card H := Nat.card_eq_fintype_card
  rw [hcard]
  let e : H ≃ Fin (Fintype.card H) := Fintype.equivFin H
  have hHpos : 1 ≤ Fintype.card H := Fintype.card_pos_iff.mpr ⟨0⟩
  obtain ⟨enc, dec, hdec⟩ := exists_bitString_encode_decode hHpos
  let i0 : Fin (k + 1) := ⟨0, by omega⟩
  let i1 : Fin (k + 1) := ⟨1, by omega⟩
  have hne : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have h := Protocol.ecomplexityFun_le_succ (X := fun _ : Fin (k + 1) => H) hne
    (n := Nat.clog 2 (Fintype.card H))
    (fun v => enc (e (v ⟨i0, hne⟩)))
    (fun m => e.symm (dec m))
    (fun x => by simp [hdec])
    (kEvalFun k H)
  exact_mod_cast h

/-- **Lemma 17 (lower bound, `(k + 1)`-player version)**: Every NOF protocol computing
`kEvalFun k H` has at least `c_{k, ∠}(H)` leaves, hence depth at least `log₂ c_{k, ∠}(H)`. -/
public theorem kCornerColorNum_le_leafCount_of_run_eq_kEval {k : ℕ} (_hk : 1 ≤ k) {H : Type*}
    [AddCommGroup H] (p : Protocol (fun _ : Fin (k + 1) => H) Bool)
    (hp : p.run = kEvalFun k H) :
    kCornerColorNum k H ≤ p.leafCount := by
  let yesInput : (Fin k → H) → (Fin (k + 1) → H) :=
    fun q => Fin.snoc (α := fun _ : Fin (k + 1) => H) q (- ∑ j : Fin k, q j)
  have hyes : ∀ q : Fin k → H, kEvalFun k H (yesInput q) = true := by
    intro q
    rw [kEvalFun_eq_true_iff, Fin.sum_univ_castSucc]
    simp [yesInput]
  let χ : (Fin k → H) → Fin p.leafCount := fun q => p.leaf (yesInput q)
  refine kCornerColorNum_le (χ := χ) fun color q lam hq hsucc => ?_
  let q' : Fin (k + 1) → H :=
    Fin.snoc (α := fun _ : Fin (k + 1) => H) q (- lam - ∑ j : Fin k, q j)
  let y : Fin (k + 1) → (Fin (k + 1) → H) :=
    Fin.snoc (α := fun _ : Fin (k + 1) => Fin (k + 1) → H)
      (fun j : Fin k => yesInput (Function.update q j (q j + lam))) (yesInput q)
  have hview : ∀ i : Fin (k + 1), view i (y i) = view i q' := by
    intro i
    ext ⟨r, hr⟩
    simp only [view_apply]
    cases i using Fin.lastCases with
    | last =>
      obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hr
      simp [y, q', yesInput]
    | cast j =>
      cases r using Fin.lastCases with
      | last =>
        simp only [y, q', yesInput, Fin.snoc_castSucc, Fin.snoc_last]
        have hsum_upd : ∑ t : Fin k, Function.update q j (q j + lam) t =
            (∑ t : Fin k, q t) + lam := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
            ← Finset.add_sum_erase Finset.univ q (Finset.mem_univ j)]
          have hrest : ∑ t ∈ Finset.univ.erase j, Function.update q j (q j + lam) t =
              ∑ t ∈ Finset.univ.erase j, q t := by
            refine Finset.sum_congr rfl fun t ht => ?_
            exact Function.update_of_ne (Finset.mem_erase.mp ht).1 _ _
          rw [hrest, Function.update_self]
          abel
        rw [hsum_upd]
        abel
      | cast r' =>
        simp [y, q', yesInput, Fin.snoc_castSucc, hr]
  have hleaf : ∀ i : Fin (k + 1), p.leaf (y i) = color := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [y, χ] using hq
    · simpa [y, χ] using hsucc j
  have hq'_leaf : p.leaf q' = p.leaf (y (Fin.last k)) :=
    p.leaf_eq_of_view_eq hview (fun i j => (hleaf i).trans (hleaf j).symm) (Fin.last k)
  have hrun_q' : kEvalFun k H q' = true := by
    rw [← hp, p.run_eq_of_leaf_eq hq'_leaf, hp]
    simpa [y] using hyes q
  rw [kEvalFun_eq_true_iff, Fin.sum_univ_castSucc] at hrun_q'
  simp only [q', Fin.snoc_castSucc, Fin.snoc_last] at hrun_q'
  have hneg : -lam = 0 := by
    have hsum : (∑ i : Fin k, q i) + (-lam - ∑ i : Fin k, q i) = -lam := by abel
    rw [← hsum]
    exact hrun_q'
  exact neg_eq_zero.mp hneg

/-- **Lemma 17 (lower bound, `(k + 1)`-player version)**:
`log₂ c_{k, ∠}(H) ≤ D_{k + 1}(Eval_H)`. -/
public theorem logb_kCornerColorNum_le_nof_kEval {k : ℕ} (hk : 1 ≤ k) (H : Type*) [AddCommGroup H]
    [Finite H] :
    Real.logb 2 (kCornerColorNum k H) ≤ ((Protocol.ecomplexityFun (kEvalFun k H)).toNat : ℝ) := by
  have hfin : Protocol.ecomplexityFun (kEvalFun k H) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) (nof_kEval_le_trivial hk H)
  obtain ⟨p, hp_run, hp_depth⟩ :=
    Protocol.exists_solves_depth_eq_ecomplexity (Protocol.ecomplexity_ne_top_iff.mp hfin)
  rw [Protocol.solves_univ_iff] at hp_run
  have htoNat : (Protocol.ecomplexityFun (kEvalFun k H)).toNat = p.depth := by
    change (Protocol.ecomplexity (fun x z => kEvalFun k H x = z) Set.univ).toNat = p.depth
    rw [← hp_depth, ENat.toNat_natCast]
  rw [htoNat]
  have hcol_le : kCornerColorNum k H ≤ 2 ^ p.depth :=
    (kCornerColorNum_le_leafCount_of_run_eq_kEval hk p hp_run).trans p.leafCount_le_two_pow_depth
  have hpos : (0 : ℝ) < (kCornerColorNum k H : ℝ) :=
    Nat.cast_pos.mpr (one_le_kCornerColorNum hk H)
  rw [Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) hpos, Real.rpow_natCast]
  exact_mod_cast hcol_le

/-- **Lemma 17 (upper bound, `(k + 1)`-player version)**:
`D_{k + 1}(Eval_H) ≤ ⌈log₂ c_{k, ∠}(H)⌉ + k` in the broadcast-output NOF protocol model. -/
public theorem nof_kEval_le_clog_kCornerColorNum {k : ℕ} (hk : 1 ≤ k) (H : Type*) [AddCommGroup H]
    [Finite H] :
    Protocol.ecomplexityFun (kEvalFun k H) ≤ (Nat.clog 2 (kCornerColorNum k H) + k : ℕ) := by
  classical
  let c := kCornerColorNum k H
  obtain ⟨χ, hχ⟩ := exists_isKCornerColoring_card_eq hk H
  obtain ⟨enc, dec, hdec⟩ := exists_bitString_encode_decode (one_le_kCornerColorNum hk H)
  let b := Nat.clog 2 c
  let viewLastToTuple : View (fun _ : Fin (k + 1) => H) (Fin.last k) → (Fin k → H) :=
    fun v j => v ⟨j.castSucc, Fin.castSucc_ne_last j⟩
  let msgLast : View (fun _ : Fin (k + 1) => H) (Fin.last k) → Cslib.BitString b :=
    fun v => enc (χ (viewLastToTuple v))
  let playerTuple (j : Fin k) (v : View (fun _ : Fin (k + 1) => H) j.castSucc) : Fin k → H :=
    fun r =>
      if h : r = j then
        - (v ⟨Fin.last k, (Fin.castSucc_ne_last j).symm⟩ +
          ∑ t : Fin k, if ht : t = j then 0
            else v ⟨t.castSucc, fun heq => ht (Fin.castSucc_inj.mp heq)⟩)
      else v ⟨r.castSucc, fun heq => h (Fin.castSucc_inj.mp heq)⟩
  let checkBit (color : Fin c) (j : Fin k)
      (v : View (fun _ : Fin (k + 1) => H) j.castSucc) : Bool :=
    decide (χ (playerTuple j v) = color)
  let proto : Protocol (fun _ : Fin (k + 1) => H) Bool :=
    Protocol.sendBits (Fin.last k) b msgLast fun bs =>
      let color := dec bs
      Protocol.sendEach k (fun j => j.castSucc) (checkBit color) fun bits =>
        Protocol.output (decide (∀ j : Fin k, bits j = true))
  have hdepth : proto.depth ≤ b + k := by
    refine Protocol.depth_sendBits_le fun bs => ?_
    simpa using Protocol.depth_sendEach_le (d := 0) (fun _ => le_refl 0)
  have hrun : proto.run = kEvalFun k H := by
    funext x
    simp only [proto, Protocol.run_sendBits, Protocol.run_sendEach, Protocol.run_output]
    let p : Fin k → H := fun j => x j.castSucc
    have hlast : viewLastToTuple (view (Fin.last k) x) = p := rfl
    have hdec_eq : dec (msgLast (view (Fin.last k) x)) = χ p := by
      simp [msgLast, hlast, hdec]
    rw [hdec_eq]
    let lam : H := - (∑ i : Fin (k + 1), x i)
    have hpt : ∀ j : Fin k, playerTuple j (view j.castSucc x) =
        Function.update p j (p j + lam) := by
      intro j
      ext r
      dsimp only [playerTuple, view_apply]
      by_cases hr : r = j
      · subst hr
        simp only [↓reduceDIte, Function.update_self, p, lam]
        have hsum_er : (∑ t : Fin k, if t = r then (0 : H) else x t.castSucc) =
            ∑ t ∈ Finset.univ.erase r, x t.castSucc := by
          rw [← Finset.add_sum_erase Finset.univ (fun t : Fin k => if t = r then (0 : H)
            else x t.castSucc) (Finset.mem_univ r)]
          simp only [↓reduceIte, zero_add]
          refine Finset.sum_congr rfl fun t ht => ?_
          simp [(Finset.mem_erase.mp ht).1]
        have hsum_dite : (∑ t : Fin k, if ht : t = r then (0 : H) else x t.castSucc) =
            ∑ t ∈ Finset.univ.erase r, x t.castSucc := by
          simpa only [dite_eq_ite] using hsum_er
        rw [hsum_dite, Fin.sum_univ_castSucc,
          ← Finset.add_sum_erase Finset.univ (fun t : Fin k => x t.castSucc) (Finset.mem_univ r)]
        abel
      · simp only [hr, ↓reduceDIte, Function.update_of_ne hr, p]
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, checkBit, hpt, kEvalFun_eq_true_iff]
    constructor
    · intro hall
      have hlam0 : lam = 0 := hχ (χ p) p lam rfl hall
      exact neg_eq_zero.mp hlam0
    · intro hsum j
      have hlam0 : lam = 0 := by simp [lam, hsum]
      rw [hlam0, add_zero, Function.update_eq_self]
  exact Protocol.ecomplexityFun_le_iff.mpr ⟨proto, hrun, hdepth⟩

/-- Real-valued form of the `(k + 1)`-player Lemma 17 upper bound:
`D_{k + 1}(Eval_H) ≤ k + 1 + log₂ c_{k, ∠}(H)` (and `≤ k + log₂ c_{k, ∠}(H)` whenever
`c_{k, ∠}(H)` is a power of `2`). -/
public theorem nof_kEval_toNat_le_add_logb {k : ℕ} (hk : 1 ≤ k) (H : Type*) [AddCommGroup H]
    [Finite H] :
    ((Protocol.ecomplexityFun (kEvalFun k H)).toNat : ℝ) ≤
      (k : ℝ) + 1 + Real.logb 2 (kCornerColorNum k H) := by
  have hle := nof_kEval_le_clog_kCornerColorNum hk H
  have htoNat : (Protocol.ecomplexityFun (kEvalFun k H)).toNat ≤
      Nat.clog 2 (kCornerColorNum k H) + k :=
    ENat.toNat_le_of_le_natCast hle
  have hc1 : 1 ≤ kCornerColorNum k H := one_le_kCornerColorNum hk H
  have hclog : (Nat.clog 2 (kCornerColorNum k H) : ℝ) ≤ Real.logb 2 (kCornerColorNum k H) + 1 := by
    by_cases h1 : kCornerColorNum k H = 1
    · simp [h1]
    · have hc2 : 2 ≤ kCornerColorNum k H := by omega
      have hclog_pos : 1 ≤ Nat.clog 2 (kCornerColorNum k H) :=
        Nat.clog_pos (by omega) (by omega)
      have hlt : 2 ^ (Nat.clog 2 (kCornerColorNum k H) - 1) < kCornerColorNum k H :=
        Nat.pow_pred_clog_lt_self 2 (by omega : 1 < kCornerColorNum k H)
      have hltR : (2 : ℝ) ^ ((Nat.clog 2 (kCornerColorNum k H) - 1 : ℕ) : ℝ) <
          (kCornerColorNum k H : ℝ) := by
        rw [Real.rpow_natCast]
        exact_mod_cast hlt
      have hlog := (Real.lt_logb_iff_rpow_lt (by norm_num : (1 : ℝ) < 2)
        (by exact_mod_cast (by omega : 0 < kCornerColorNum k H))).mpr hltR
      have hcast : ((Nat.clog 2 (kCornerColorNum k H) - 1 : ℕ) : ℝ) =
          (Nat.clog 2 (kCornerColorNum k H) : ℝ) - 1 := by
        rw [Nat.cast_sub hclog_pos, Nat.cast_one]
      linarith
  have htoNatR : ((Protocol.ecomplexityFun (kEvalFun k H)).toNat : ℝ) ≤
      (Nat.clog 2 (kCornerColorNum k H) : ℝ) + (k : ℝ) := by exact_mod_cast htoNat
  linarith

/-- **Lemma 17 (3-player `Eval_H` bounds)**:
`log₂ c_∠(H) ≤ D_3(Eval_H) ≤ ⌈log₂ c_∠(H)⌉ + 2 ≤ 3 + log₂ c_∠(H)`. -/
public theorem lemma17_eval_bounds (H : Type*) [AddCommGroup H] [Finite H] :
    Real.logb 2 (cornerColorNum H) ≤ ((Protocol.ecomplexityFun (evalFun H)).toNat : ℝ) ∧
    Protocol.ecomplexityFun (evalFun H) ≤ (Nat.clog 2 (cornerColorNum H) + 2 : ℕ) ∧
    ((Protocol.ecomplexityFun (evalFun H)).toNat : ℝ) ≤
      3 + Real.logb 2 (cornerColorNum H) := by
  rw [cornerColorNum_eq_kCornerColorNum_two]
  refine ⟨logb_kCornerColorNum_le_nof_kEval (by omega) H,
    nof_kEval_le_clog_kCornerColorNum (by omega) H, ?_⟩
  have h := nof_kEval_toNat_le_add_logb (k := 2) (by omega) H
  simpa only [Nat.cast_ofNat] using h.trans_eq (by ring)

end ColoringAndNOF

section ThreeAPAndCapSet

/-- **Definition (Section 2.1)**: `r_3(G)` is the maximum cardinality of a 3-AP-free subset of a
finite abelian group `G` (using Mathlib's `ThreeAPFree`). -/
@[expose] public noncomputable def threeAPFreeNum (G : Type*) [AddCommGroup G] : ℕ :=
  sSup {s : ℕ | ∃ S : Finset G, ThreeAPFree (S : Set G) ∧ S.card = s}

public lemma bddAbove_threeAPFreeNum_set (G : Type*) [AddCommGroup G] [Finite G] :
    BddAbove {s : ℕ | ∃ S : Finset G, ThreeAPFree (S : Set G) ∧ S.card = s} := by
  let _ := Fintype.ofFinite G
  refine ⟨Fintype.card G, ?_⟩
  rintro s ⟨S, -, rfl⟩
  exact S.card_le_univ

public lemma card_le_threeAPFreeNum {G : Type*} [AddCommGroup G] [Finite G] {S : Finset G}
    (hS : ThreeAPFree (S : Set G)) : S.card ≤ threeAPFreeNum G :=
  le_csSup (bddAbove_threeAPFreeNum_set G) ⟨S, hS, rfl⟩

public lemma exists_threeAPFree_card_eq (G : Type*) [AddCommGroup G] [Finite G] :
    ∃ S : Finset G, ThreeAPFree (S : Set G) ∧ S.card = threeAPFreeNum G := by
  have hne : {s : ℕ | ∃ S : Finset G, ThreeAPFree (S : Set G) ∧ S.card = s}.Nonempty :=
    ⟨0, ∅, by simp, Finset.card_empty⟩
  exact Nat.sSup_mem hne (bddAbove_threeAPFreeNum_set G)

public lemma threeAPFreeNum_eq_addRothNumber (G : Type*) [AddCommGroup G] [Fintype G]
    [DecidableEq G] :
    threeAPFreeNum G = addRothNumber (Finset.univ : Finset G) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hS, hcard⟩ := exists_threeAPFree_card_eq G
    rw [← hcard]
    exact hS.le_addRothNumber (Finset.subset_univ S)
  · obtain ⟨S, -, hcard, hS⟩ := addRothNumber_spec (Finset.univ : Finset G)
    rw [← hcard]
    exact card_le_threeAPFreeNum hS

/-- In any finite abelian group of odd order, Mathlib's `ThreeAPFree` is equivalent to containing no
three-element arithmetic progression `{x, x + λ, x + 2λ}` (with all three elements distinct). -/
public lemma threeAPFree_iff_no_three_step {G : Type*} [AddCommGroup G] [Fintype G]
    (hodd : Odd (Fintype.card G)) (S : Set G) :
    ThreeAPFree S ↔ ∀ x lam : G,
      x ≠ x + lam → x ≠ x + (lam + lam) → x + lam ≠ x + (lam + lam) →
      x ∈ S → x + lam ∈ S → x + (lam + lam) ∉ S := by
  have htwo : ∀ g : G, g + g = 0 → g = 0 := by
    intro g hg
    rcases hodd with ⟨m, hm⟩
    have hcard_zero : Fintype.card G • g = 0 := card_nsmul_eq_zero
    rw [hm, add_nsmul, mul_nsmul, two_nsmul, hg, smul_zero, zero_add, one_nsmul] at hcard_zero
    exact hcard_zero
  constructor
  · intro hS x lam h1 _ _ hx hxl hx2l
    exact h1 (hS hx hxl hx2l (by abel))
  · intro h a ha b hb c hc habc
    by_contra hne
    let lam : G := b - a
    have hlam : lam ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    have h2lam : lam + lam ≠ 0 := fun h0 => hlam (htwo lam h0)
    have hxl : a + lam = b := add_sub_cancel a b
    have hx2l : a + (lam + lam) = c := by
      have : a + (a + (lam + lam)) = a + c := by
        rw [habc]; dsimp [lam]; abel
      exact add_left_cancel this
    have h1 : a ≠ a + lam := fun heq =>
      hlam (add_left_cancel (a := a) (b := 0) (c := lam) (by simpa using heq)).symm
    have h2 : a ≠ a + (lam + lam) := fun heq =>
      h2lam (add_left_cancel (a := a) (b := 0) (c := lam + lam) (by simpa using heq)).symm
    have h3 : a + lam ≠ a + (lam + lam) := fun heq => by
      have h' : (a + lam) + 0 = (a + lam) + lam := by simpa [add_assoc] using heq
      exact hlam (add_left_cancel h').symm
    exact h a lam h1 h2 h3 ha (hxl.symm ▸ hb) (hx2l.symm ▸ hc)

/-- **Lemma 18 (general finite abelian group version)**:
For every finite abelian group `G`, `|G| · r_3(G) ≤ r_∠(G)`. -/
public theorem card_mul_threeAPFreeNum_le_cornerFreeNum (G : Type*) [AddCommGroup G] [Fintype G] :
    Fintype.card G * threeAPFreeNum G ≤ cornerFreeNum G := by
  classical
  obtain ⟨A, hA, hAcard⟩ := exists_threeAPFree_card_eq G
  let S : Finset (G × G) := (Finset.univ ×ˢ A).image fun p => (p.1, p.1 - p.2)
  have hScard : S.card = Fintype.card G * A.card := by
    rw [Finset.card_image_of_injective]
    · simp [Finset.card_product]
    · rintro ⟨x₁, a₁⟩ ⟨x₂, a₂⟩ heq
      simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, hsub⟩ := heq
      exact Prod.ext rfl (sub_right_inj.mp hsub)
  have hSfree : IsCornerFree (S : Set (G × G)) := by
    rw [isCornerFree_iff_isIndepSet]
    intro e ⟨x, y, lam, hlam, h0, h1, h2⟩
    by_contra hall
    push Not at hall
    have hmem : ∀ p : G × G, p ∈ S → p.1 - p.2 ∈ A := by
      intro p hp
      obtain ⟨⟨u, a⟩, hua, rfl⟩ := Finset.mem_image.mp hp
      have ha : a ∈ A := (Finset.mem_product.mp hua).2
      simpa using ha
    have ha : (x - y) - lam ∈ A := by
      have := hmem (x, y + lam) (h2 ▸ hall 2)
      rwa [show x - (y + lam) = (x - y) - lam by abel] at this
    have hb : x - y ∈ A := hmem (x, y) (h0 ▸ hall 0)
    have hc : (x - y) + lam ∈ A := by
      have := hmem (x + lam, y) (h1 ▸ hall 1)
      rwa [show (x + lam) - y = (x - y) + lam by abel] at this
    have heq := hA ha hb hc (by abel)
    exact hlam (sub_eq_self.mp heq)
  rw [← hAcard, ← hScard, cornerFreeNum_eq_indepNum]
  exact DirectedUniformHypergraph.card_le_indepNum ((isCornerFree_iff_isIndepSet _).mp hSfree)

/-- **Lemma 18 (`𝔽_p^n` specialization)**: `p^n · r_3(𝔽_p^n) ≤ r_∠(𝔽_p^n)`. -/
public theorem lemma18_threeAP_le_cornerFree (p n : ℕ) [NeZero p] :
    p ^ n * threeAPFreeNum (Fin n → ZMod p) ≤ cornerFreeNum (Fin n → ZMod p) := by
  have h := card_mul_threeAPFreeNum_le_cornerFreeNum (Fin n → ZMod p)
  simpa [Fintype.card_fin, ZMod.card] using h

/-- **Definition (Section 2.1)**: The undirected 3-uniform cap set hypergraph `H_{cap}` on
vertex set `ZMod 3` with edges consisting of all permutations of `(0, 1, 2)`. -/
@[expose] public def capHypergraph : DirectedUniformHypergraph 3 (ZMod 3) where
  edges := {e | Function.Injective e}
  loopless := fun e he => ⟨0, 1, fun h => by have := he h; exact absurd this (by decide)⟩

public lemma capHypergraph_isUndirected : capHypergraph.IsUndirected :=
  fun σ _ he => he.comp σ.injective

/-- In `ZMod 3`, `a + c = b + b` holds iff `(a, b, c) ∈ Φ_{H_{cap}}`. -/
private lemma zmod3_ap_iff_mem_cap_support (e : Fin 3 → ZMod 3) :
    e 0 + e 2 = e 1 + e 1 ↔ e ∈ capHypergraph.support := by
  simp only [DirectedUniformHypergraph.mem_support_iff, capHypergraph, Set.mem_ofPred_eq,
    isConstTuple_iff_forall_eq]
  have hdec : ∀ f : Fin 3 → ZMod 3,
      f 0 + f 2 = f 1 + f 1 ↔ (∀ i j : Fin 3, f i = f j → i = j) ∨ ∀ i j : Fin 3, f i = f j := by
    decide
  exact hdec e

/-- **Section 2.1 (cap set hypergraph)**: `r_3(𝔽_3^n) = α(H_{cap}^{⊠ n})`. -/
public theorem threeAPFreeNum_zmod3_pow_eq_indepNum_cap (n : ℕ) :
    threeAPFreeNum (Fin n → ZMod 3) = (capHypergraph.strongPow n).indepNum := by
  have hiff : ∀ S : Set (Fin n → ZMod 3),
      ThreeAPFree S ↔ (capHypergraph.strongPow n).IsIndepSet S := by
    intro S
    constructor
    · intro hS e he
      by_contra hall
      push Not at hall
      have hap : e 0 + e 2 = e 1 + e 1 := by
        ext t
        exact (zmod3_ap_iff_mem_cap_support (fun i => e i t)).mpr (he.1 t)
      have heq := hS (hall 0) (hall 1) (hall 2) hap
      obtain ⟨t, ht⟩ := he.2
      have ht01 : e 0 t = e 1 t := congrFun heq t
      exact absurd (ht ht01) (by decide)
    · intro hS a ha b hb c hc habc
      by_contra hne
      let e : Fin 3 → (Fin n → ZMod 3) := ![a, b, c]
      have hsupp : ∀ t : Fin n, (fun i => e i t) ∈ capHypergraph.support := by
        intro t
        exact (zmod3_ap_iff_mem_cap_support (fun i => e i t)).mp (congrFun habc t)
      have hex : ∃ t : Fin n, e 0 t ≠ e 1 t := by
        by_contra hall
        push Not at hall
        exact hne (funext hall)
      obtain ⟨t₀, ht₀⟩ := hex
      have hedge : (fun i => e i t₀) ∈ capHypergraph.edges := by
        rcases hsupp t₀ with hE | ⟨v, hv⟩
        · exact hE
        · exact absurd ((hv 0).trans (hv 1).symm) ht₀
      obtain ⟨i, hi⟩ := hS e ⟨hsupp, t₀, hedge⟩
      fin_cases i
      · exact hi ha
      · exact hi hb
      · exact hi hc
  rw [DirectedUniformHypergraph.indepNum_eq_sSup]
  simp only [threeAPFreeNum, hiff]

end ThreeAPAndCapSet

end Papers.lipics_itcs_2022_48

