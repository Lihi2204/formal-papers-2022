/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-
Source paper attribution (adapted work): Deepak Bal, Alan Frieze, and Paweł Prałat,
"Rainbow spanning trees in randomly coloured $G_{k-out}$", arXiv:2210.01327 (v1),
https://arxiv.org/abs/2210.01327. Copyright © 2022 Deepak Bal, Alan Frieze, and Paweł Prałat.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode). This Lean 4 formalization is an
AI-generated adaptation with modifications of the original preprint, provided without warranties
(CC BY 4.0 Section 5) and without endorsement by the authors.
-/

public import Papers.arxiv_2210_01327.Defs
public import PaperLib.Probability.ConfigurationModel.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.Moments.Variance

import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Configuration-Model Bipartite $2$-Regular Graph $\Gamma_2(n)$ and Cycle Counts (Lemma 3)

Formalization of the configuration-model bipartite $2$-regular multigraph $\Gamma_2(n)$ and
Lemma `\ref{lem:cycles_G2}` (Lemma 3) of Deepak Bal, Alan Frieze, and Paweł Prałat,
*Rainbow spanning trees in randomly coloured $G_{k-out}$* (`arXiv:2210.01327v1`):

- `instMeasurableSpacePermFinProdTwo`, `instMeasurableSingletonClassPermFinProdTwo`:
  discrete measurable space instances on `Equiv.Perm (Fin n × Fin 2)`.
- `bipartite2RegGraph`, `bipartite2RegProb`, `tokenToRightStub`,
  `gamma2Equiv`, `map_gamma2Equiv_colorAssignProb`, `gamma2Equiv_color_eq`:
  construction of $\Gamma_2(n)$ and its token-routing bijection from `ColorAssign n 2`.
- `flipLeft`, `toFPFI`, `orbitSetoid`, `orbitCount`,
  `simpleGraphComponentLift`, `componentCount_bipartite2RegGraph`:
  exact bijection between connected components of $\Gamma_2(n)$ and joint orbits of two
  fixed-point-free involutions.
- `integral_componentCount_bipartite2RegProb`,
  `integral_componentCount_bipartite2RegProb_le`,
  `variance_componentCount_bipartite2RegProb_le`,
  `measureReal_compl_lt`, `gamma2_componentCount_le_log_sq_whp`:
  exact expectation $\sum_{i=1}^n (2i - 1)^{-1}$, logarithmic bound
  $\frac{1}{2}\log n + 2$, variance bound, and Lemma 3 ($\kappa(\Gamma_2(n)) \le (\log n)^2$ whp).

## Source correspondence

- `Rkout.tex`: Section 2.2 (lines 278–288) and
  Lemma `\ref{lem:cycles_G2}` (lines 437–448).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace Papers.arxiv_2210_01327

open Graph ProbabilityTheory.ConfigurationModel
open scoped Papers.arxiv_2210_01327

/-- Discrete measurable space on `Equiv.Perm (Fin n × Fin 2)`. -/
scoped instance instMeasurableSpacePermFinProdTwo (n : ℕ) :
    MeasurableSpace (Equiv.Perm (Fin n × Fin 2)) := ⊤

/-- Singleton measurability on `Equiv.Perm (Fin n × Fin 2)`. -/
scoped instance instMeasurableSingletonClassPermFinProdTwo (n : ℕ) :
    MeasurableSingletonClass (Equiv.Perm (Fin n × Fin 2)) :=
  ⟨fun _ ↦ trivial⟩

/-- The bipartite $2$-regular multigraph on `Fin n ⊕ Fin n` with edge set `Fin n × Fin 2`
determined by a stub-pairing permutation `π : Equiv.Perm (Fin n × Fin 2)`, where edge `e`
links left vertex `Sum.inl e.1` to right vertex `Sum.inr (π e).1`. -/
def bipartite2RegGraph {n : ℕ} (π : Equiv.Perm (Fin n × Fin 2)) :
    Graph (Fin n ⊕ Fin n) (Fin n × Fin 2) where
  vertexSet := Set.univ
  IsLink e x y :=
    (x = Sum.inl e.1 ∧ y = Sum.inr (π e).1) ∨ (y = Sum.inl e.1 ∧ x = Sum.inr (π e).1)
  isLink_symm _ _ := ⟨fun _ _ h ↦ h.symm⟩
  eq_or_eq_of_isLink_of_isLink e x y x' y' h₁ h₂ := by
    rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h₂ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl h1.symm
    · exact Or.inr h1.symm
    · exact Or.inr h2.symm
    · exact Or.inl h2.symm
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

/-- Unfolding of `IsLink` in `bipartite2RegGraph π`. -/
@[simp]
theorem bipartite2RegGraph_isLink {n : ℕ} (π : Equiv.Perm (Fin n × Fin 2))
    (e : Fin n × Fin 2) (x y : Fin n ⊕ Fin n) :
    (bipartite2RegGraph π).IsLink e x y ↔
      (x = Sum.inl e.1 ∧ y = Sum.inr (π e).1) ∨ (y = Sum.inl e.1 ∧ x = Sum.inr (π e).1) :=
  Iff.rfl

/-- Vertex set of `bipartite2RegGraph π` is `Set.univ`. -/
@[simp]
theorem vertexSet_bipartite2RegGraph {n : ℕ} (π : Equiv.Perm (Fin n × Fin 2)) :
    V(bipartite2RegGraph π) = Set.univ := rfl

/-- Edge set of `bipartite2RegGraph π` is `Set.univ`. -/
@[simp]
theorem edgeSet_bipartite2RegGraph {n : ℕ} (π : Equiv.Perm (Fin n × Fin 2)) :
    E(bipartite2RegGraph π) = Set.univ := by
  ext e; simp only [Set.mem_univ, iff_true]
  exact ⟨Sum.inl e.1, Sum.inr (π e).1, (bipartite2RegGraph_isLink π e _ _).mpr (Or.inl ⟨rfl, rfl⟩)⟩

/-- Uniform probability measure on `Equiv.Perm (Fin n × Fin 2)` defining the configuration-model
bipartite $2$-regular multigraph $\Gamma_2(n)$. -/
noncomputable def bipartite2RegProb (n : ℕ) : Measure (Equiv.Perm (Fin n × Fin 2)) :=
  ProbabilityTheory.uniformOn Set.univ

/-- Definitional unfolding of `bipartite2RegProb n`. -/
theorem bipartite2RegProb_def (n : ℕ) :
    bipartite2RegProb n = ProbabilityTheory.uniformOn Set.univ := rfl

/-- `bipartite2RegProb n` is a probability measure for all `n : ℕ`. -/
instance instIsProbabilityMeasureBipartite2RegProb (n : ℕ) :
    IsProbabilityMeasure (bipartite2RegProb n) :=
  ProbabilityTheory.isProbabilityMeasure_uniformOn (Set.toFinite _) Set.univ_nonempty

/-- Bijection identifying the `2 * n` colour tokens of $G_{2, n-1}(n)$ with the right stubs
`Fin n × Fin 2` of $\Gamma_2(n)$ (`4 ≤ n`), routing the two special copies of popular colours
to the dummy vertex `n - 1`. -/
def tokenToRightStub (n : ℕ) (hn : 4 ≤ n) : Fin (2 * n) ≃ Fin n × Fin 2 where
  toFun i :=
    if h : i.1 < 2 * (n - 1) then
      (⟨i.1 % (n - 1), Nat.lt_trans (Nat.mod_lt _ (by omega)) (by omega)⟩,
        ⟨i.1 / (n - 1), Nat.div_lt_of_lt_mul (by omega)⟩)
    else
      (⟨n - 1, by omega⟩, ⟨i.1 - 2 * (n - 1), by omega⟩)
  invFun p :=
    if h : p.1.1 < n - 1 then
      ⟨p.2.1 * (n - 1) + p.1.1, by
        have h1 : p.2.1 ≤ 1 := by omega
        have h2 := Nat.mul_le_mul_right (n - 1) h1
        omega⟩
    else
      ⟨2 * (n - 1) + p.2.1, by have := p.2.2; omega⟩
  left_inv i := Fin.ext <| by
    dsimp only
    by_cases h : i.1 < 2 * (n - 1)
    · rw [dite_eq_left h, dite_eq_left (Nat.mod_lt _ (by omega))]
      exact Nat.div_add_mod' i.1 (n - 1)
    · rw [dite_eq_right h, dite_eq_right (Nat.lt_irrefl _)]
      dsimp only; omega
  right_inv p := Prod.ext (Fin.ext <| by
    dsimp only
    by_cases h : p.1.1 < n - 1
    · have h1 : p.2.1 ≤ 1 := by omega
      have hle := Nat.mul_le_mul_right (n - 1) h1
      have hlt : p.2.1 * (n - 1) + p.1.1 < 2 * (n - 1) := by omega
      rw [dite_eq_left h, dite_eq_left hlt]
      exact (Nat.mul_add_mod' p.2.1 (n - 1) p.1.1).trans (Nat.mod_eq_of_lt h)
    · have hge : ¬ (2 * (n - 1) + p.2.1 < 2 * (n - 1)) := by omega
      rw [dite_eq_right h, dite_eq_right hge]
      dsimp only; omega) (Fin.ext <| by
    dsimp only
    by_cases h : p.1.1 < n - 1
    · have h1 : p.2.1 ≤ 1 := by omega
      have hle := Nat.mul_le_mul_right (n - 1) h1
      have hlt : p.2.1 * (n - 1) + p.1.1 < 2 * (n - 1) := by omega
      rw [dite_eq_left h, dite_eq_left hlt]
      change (p.2.1 * (n - 1) + p.1.1) / (n - 1) = p.2.1
      rw [mul_comm p.2.1 (n - 1), Nat.mul_add_div (by omega : 0 < n - 1), Nat.div_eq_of_lt h,
        add_zero]
    · have hge : ¬ (2 * (n - 1) + p.2.1 < 2 * (n - 1)) := by omega
      rw [dite_eq_right h, dite_eq_right hge]
      dsimp only; omega)

/-- Equivalence transporting token assignments `ColorAssign n 2` to right-stub matchings
`Equiv.Perm (Fin n × Fin 2)` realizing $\Gamma_2(n)$. -/
def gamma2Equiv (n : ℕ) (hn : 4 ≤ n) : ColorAssign n 2 ≃ Equiv.Perm (Fin n × Fin 2) where
  toFun π := π.symm.trans (tokenToRightStub n hn)
  invFun ρ := (tokenToRightStub n hn).trans ρ.symm
  left_inv π := Equiv.ext fun i ↦ by simp
  right_inv ρ := Equiv.ext fun e ↦ by simp

/-- Evaluation of `gamma2Equiv n hn π` on edge `e`. -/
@[simp]
theorem gamma2Equiv_apply {n : ℕ} (hn : 4 ≤ n) (π : ColorAssign n 2) (e : Fin n × Fin 2) :
    gamma2Equiv n hn π e = tokenToRightStub n hn (π.symm e) := rfl

/-- Pushing forward `colorAssignProb n 2` along `gamma2Equiv n hn` yields `bipartite2RegProb n`. -/
theorem map_gamma2Equiv_colorAssignProb (n : ℕ) (hn : 4 ≤ n) :
    (colorAssignProb n 2).map (gamma2Equiv n hn) = bipartite2RegProb n := by
  rw [colorAssignProb_def, bipartite2RegProb_def]
  exact (gamma2Equiv n hn).map_uniformOn_univ

/-- Non-dummy right endpoints in `gamma2Equiv n hn π` recover `equitableColor (2 * n) (n - 1)`,
and at most `2` edges land on the dummy vertex `n - 1`. -/
theorem gamma2Equiv_color_eq (n : ℕ) (hn : 4 ≤ n) (π : ColorAssign n 2) :
    (∀ e : Fin n × Fin 2, ((gamma2Equiv n hn π) e).1.1 < n - 1 →
      ((gamma2Equiv n hn π) e).1.1 = (equitableColor (2 * n) (n - 1) (by omega) (π.symm e)).1) ∧
    (Finset.univ.filter fun e : Fin n × Fin 2 ↦
      ((gamma2Equiv n hn π) e).1.1 = n - 1).card ≤ 2 := by
  refine ⟨fun e he ↦ ?_, ?_⟩
  · rw [gamma2Equiv_apply, equitableColor_val]
    have hlt : (π.symm e).1 < 2 * (n - 1) := by
      by_contra hge
      have heq : (tokenToRightStub n hn (π.symm e)).1.1 = n - 1 := by
        dsimp [tokenToRightStub]; rw [dite_eq_right hge]
      rw [gamma2Equiv_apply, heq] at he; omega
    dsimp [tokenToRightStub]; rw [dite_eq_left hlt]
  · have hbij :
        (Finset.univ.filter fun e : Fin n × Fin 2 ↦ ((gamma2Equiv n hn π) e).1.1 = n - 1).card =
          (Finset.univ.filter fun p : Fin n × Fin 2 ↦ p.1.1 = n - 1).card :=
      Finset.card_bij (fun e _ ↦ (gamma2Equiv n hn π) e)
        (fun e he ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩)
        (fun _ _ _ _ h ↦ (gamma2Equiv n hn π).injective h)
        (fun p hp ↦ ⟨(gamma2Equiv n hn π).symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by simp [(Finset.mem_filter.mp hp).2]⟩, by simp⟩)
    rw [hbij]
    have hsub : Finset.univ.filter (fun p : Fin n × Fin 2 ↦ p.1.1 = n - 1) =
        Finset.univ.image fun s : Fin 2 ↦ (⟨n - 1, by omega⟩, s) := by
      ext ⟨v, s⟩; simp [Fin.ext_iff, eq_comm]
    rw [hsub]
    exact Finset.card_image_le.trans (by simp)

/-- Fixed-point-free involution pairing the two half-edges `(v, 0)` and `(v, 1)` at each vertex
`v : Fin n`. -/
def flipLeft (n : ℕ) : FixedPointFreeInvolution (Fin n × Fin 2) :=
  FixedPointFreeInvolution.ofFun (fun p ↦ (p.1, 1 - p.2))
    (fun ⟨v, b⟩ ↦ by fin_cases b <;> rfl)
    (fun ⟨v, b⟩ h ↦ by have hb := congrArg Prod.snd h; fin_cases b <;> simp at hb)

/-- Evaluation of `flipLeft n` at stub `(v, b)`. -/
@[simp]
theorem flipLeft_apply {n : ℕ} (p : Fin n × Fin 2) :
    flipLeft n p = (p.1, 1 - p.2) := rfl

/-- The fixed-point-free involution `π⁻¹ ∘ flipLeft n ∘ π` pairing edges incident to each right
vertex in `bipartite2RegGraph π`. -/
def toFPFI {n : ℕ} (π : Equiv.Perm (Fin n × Fin 2)) :
    FixedPointFreeInvolution (Fin n × Fin 2) :=
  FixedPointFreeInvolution.ofFun (fun e ↦ π.symm (flipLeft n (π e)))
    (fun e ↦ by simp)
    (fun e h ↦ (flipLeft n).apply_ne_self (π e) (by
      have := congrArg π h; simpa using this))

/-- Evaluation of `toFPFI π` at stub `e`. -/
@[simp]
theorem toFPFI_apply {n : ℕ} (π : Equiv.Perm (Fin n × Fin 2)) (e : Fin n × Fin 2) :
    toFPFI π e = π.symm (flipLeft n (π e)) := rfl

/-- Orbit equivalence relation generated by two fixed-point-free involutions `α₀, τ` on `α`. -/
def orbitSetoid {α : Type*} (α₀ τ : FixedPointFreeInvolution α) : Setoid α :=
  ⟨Relation.EqvGen (fun x y ↦ y = α₀ x ∨ y = τ x), Relation.EqvGen.is_equivalence _⟩

/-- Characterization of the relation `orbitSetoid α₀ τ`. -/
@[simp]
theorem orbitSetoid_r {α : Type*} (α₀ τ : FixedPointFreeInvolution α) (x y : α) :
    (orbitSetoid α₀ τ).r x y ↔ Relation.EqvGen (fun a b ↦ b = α₀ a ∨ b = τ a) x y :=
  Iff.rfl

/-- Number of orbits generated by two fixed-point-free involutions `α₀, τ` on `α`. -/
noncomputable def orbitCount {α : Type*} (α₀ τ : FixedPointFreeInvolution α) : ℕ :=
  Nat.card (Quotient (orbitSetoid α₀ τ))

/-- Definitional unfolding of `orbitCount α₀ τ`. -/
theorem orbitCount_def {α : Type*} (α₀ τ : FixedPointFreeInvolution α) :
    orbitCount α₀ τ = Nat.card (Quotient (orbitSetoid α₀ τ)) := rfl

private lemma orbitSetoid_step_left {α : Type*} (α₀ τ : FixedPointFreeInvolution α) (x : α) :
    (orbitSetoid α₀ τ).r x (α₀ x) :=
  Relation.EqvGen.rel x (α₀ x) (Or.inl rfl)

private lemma orbitSetoid_step_right {α : Type*} (α₀ τ : FixedPointFreeInvolution α) (x : α) :
    (orbitSetoid α₀ τ).r x (τ x) :=
  Relation.EqvGen.rel x (τ x) (Or.inr rfl)

private def quotientLift_orbitSetoid {α β : Type*} (α₀ τ : FixedPointFreeInvolution α)
    (f : α → β) (hα : ∀ x, f (α₀ x) = f x) (hτ : ∀ x, f (τ x) = f x) :
    Quotient (orbitSetoid α₀ τ) → β :=
  Quotient.lift f fun _ _ h ↦ by
    induction h with
    | rel _ _ hab => rcases hab with rfl | rfl <;> [exact (hα _).symm; exact (hτ _).symm]
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

/-- Lift a vertex-invariant function `f : V → β` along `SimpleGraph.ConnectedComponent`. -/
def simpleGraphComponentLift {V : Type*} {G : SimpleGraph V} {β : Type*}
    (f : V → β) (hf : ∀ u v, G.Adj u v → f u = f v) : G.ConnectedComponent → β :=
  Quot.lift f fun _ _ ⟨p⟩ ↦
    p.rec (motive := fun {x y} _ ↦ f x = f y) rfl (fun hadj _ ih ↦ (hf _ _ hadj).trans ih)

/-- Evaluation of `simpleGraphComponentLift` on `G.connectedComponentMk x`. -/
@[simp]
theorem simpleGraphComponentLift_mk {V : Type*} {G : SimpleGraph V} {β : Type*}
    (f : V → β) (hf : ∀ u v, G.Adj u v → f u = f v) (x : V) :
    simpleGraphComponentLift f hf (G.connectedComponentMk x) = f x := rfl

/-- Connected components of `bipartite2RegGraph π` are in exact bijection with the joint orbits
of `flipLeft n` and `toFPFI π`. -/
theorem componentCount_bipartite2RegGraph {n : ℕ} (π : Equiv.Perm (Fin n × Fin 2)) :
    (bipartite2RegGraph π).componentCount = orbitCount (flipLeft n) (toFPFI π) := by
  rw [componentCount_eq_natCard_toSimpleGraph, orbitCount_def]
  let S := orbitSetoid (flipLeft n) (toFPFI π)
  let mkQ : Fin n × Fin 2 → Quotient S := Quotient.mk S
  let fVert : V(bipartite2RegGraph π) → Quotient S := fun x ↦
    match x.1 with | Sum.inl v => mkQ (v, 0) | Sum.inr u => mkQ (π.symm (u, 0))
  have hfVert : ∀ u v : V(bipartite2RegGraph π),
      (bipartite2RegGraph π).toSimpleGraph.Adj u v → fVert u = fVert v := by
    intro u v hadj; rw [Graph.toSimpleGraph_adj] at hadj; obtain ⟨_, e, hel⟩ := hadj
    have hlink (a b : Fin n) (he : (bipartite2RegGraph π).IsLink e (Sum.inl a) (Sum.inr b)) :
        mkQ (a, 0) = mkQ (π.symm (b, 0)) := by
      rcases (bipartite2RegGraph_isLink π e _ _).mp he with ⟨ha, hb⟩ | ⟨_, ha⟩
      · have ha' : a = e.1 := Sum.inl.inj ha
        have hb' : b = (π e).1 := Sum.inr.inj hb
        have h1 : S.r (a, 0) e := by
          have he2 : e.2 = 0 ∨ e.2 = 1 := by obtain ⟨_, e2⟩ := e; fin_cases e2 <;> simp
          rcases he2 with h0 | h1'
          · exact ha' ▸ (by have he0 : (e.1, (0 : Fin 2)) = e := Prod.ext rfl h0.symm; rw [he0])
          · exact ha' ▸ (by
              have hfl : e = flipLeft n (e.1, 0) := Prod.ext rfl (by simp [h1'])
              rw [hfl]; exact orbitSetoid_step_left _ _ _)
        have h2 : S.r e (π.symm (b, 0)) := by
          have hp2 : (π e).2 = 0 ∨ (π e).2 = 1 := by obtain ⟨_, p2⟩ := π e; fin_cases p2 <;> simp
          rcases hp2 with h0 | h1'
          · have hp : (b, (0 : Fin 2)) = π e := Prod.ext hb' h0.symm
            rw [hp, Equiv.symm_apply_apply]
          · have hp : π.symm (b, (0 : Fin 2)) = toFPFI π e := by
              rw [toFPFI_apply, flipLeft_apply]; congr 1; exact Prod.ext hb' (by simp [h1'])
            rw [hp]; exact orbitSetoid_step_right _ _ _
        exact Quotient.sound (Relation.EqvGen.trans _ _ _ h1 h2)
      · exact absurd ha (by simp)
    rcases u with ⟨u | u, _⟩ <;> rcases v with ⟨v | v, _⟩
    · rcases (bipartite2RegGraph_isLink π e _ _).mp hel with ⟨_, h⟩ | ⟨_, h⟩ <;>
        exact absurd h (by simp)
    · exact hlink u v hel
    · exact (hlink v u hel.symm).symm
    · rcases (bipartite2RegGraph_isLink π e _ _).mp hel with ⟨h, _⟩ | ⟨h, _⟩ <;>
        exact absurd h (by simp)
  let gEdge : Fin n × Fin 2 → (bipartite2RegGraph π).toSimpleGraph.ConnectedComponent := fun e ↦
    (bipartite2RegGraph π).toSimpleGraph.connectedComponentMk ⟨Sum.inl e.1, Set.mem_univ _⟩
  let bwd := quotientLift_orbitSetoid (flipLeft n) (toFPFI π) gEdge (fun _ ↦ rfl) fun a ↦ by
    apply SimpleGraph.ConnectedComponent.sound; apply Graph.Reachable.toSimpleGraph_reachable
    have h1 : (bipartite2RegGraph π).IsLink a (Sum.inl a.1) (Sum.inr (π a).1) :=
      (bipartite2RegGraph_isLink π _ _ _).mpr (Or.inl ⟨rfl, rfl⟩)
    have h2 : (bipartite2RegGraph π).IsLink (toFPFI π a) (Sum.inl (toFPFI π a).1)
        (Sum.inr (π a).1) := by
      rw [bipartite2RegGraph_isLink]; left
      exact ⟨rfl, by rw [toFPFI_apply, Equiv.apply_symm_apply, flipLeft_apply]⟩
    exact (h1.reachable.trans h2.reachable.symm).symm
  refine Nat.card_congr
    { toFun := simpleGraphComponentLift fVert hfVert
      invFun := bwd
      left_inv := fun C ↦ C.ind fun x ↦ by
        rcases x with ⟨v | u, _⟩
        · rfl
        · apply SimpleGraph.ConnectedComponent.sound; apply Graph.Reachable.toSimpleGraph_reachable
          exact ((bipartite2RegGraph_isLink π (π.symm (u, 0)) _ _).mpr
            (Or.inl ⟨rfl, by simp⟩)).reachable
      right_inv := Quotient.ind fun ⟨e1, e2⟩ ↦ by
        dsimp [simpleGraphComponentLift, bwd, quotientLift_orbitSetoid, gEdge, fVert, mkQ]
        apply Quotient.sound
        by_cases h0 : e2 = 0
        · rw [h0]
        · have h1 : e2 = 1 :=
            Fin.ext (by have := e2.2; have : e2.1 ≠ 0 := fun h ↦ h0 (Fin.ext h); omega)
          have hfl : (e1, e2) = flipLeft n (e1, 0) := Prod.ext rfl (by simp [h1])
          rw [hfl]; exact orbitSetoid_step_left (flipLeft n) (toFPFI π) (e1, 0) }

private def restrictFPFI {α : Type*} (α₀ : FixedPointFreeInvolution α) (a₀ : α) :
    FixedPointFreeInvolution {x : α // x ≠ a₀ ∧ x ≠ α₀ a₀} :=
  FixedPointFreeInvolution.ofFun (fun x ↦ ⟨α₀ x.1,
    ⟨fun h ↦ x.2.2 (by have h2 := congrArg α₀ h; rw [α₀.apply_apply] at h2; exact h2),
     fun h ↦ x.2.1 (α₀.injective h)⟩⟩)
    (fun x ↦ Subtype.ext (α₀.apply_apply x.1))
    (fun x h ↦ α₀.apply_ne_self x.1 (congrArg Subtype.val h))

private lemma restrictFPFI_apply {α : Type*} (α₀ : FixedPointFreeInvolution α) (a₀ : α)
    (x : {x : α // x ≠ a₀ ∧ x ≠ α₀ a₀}) : ((restrictFPFI α₀ a₀) x).1 = α₀ x.1 := rfl

private lemma orbitCount_peel_eq {α : Type*} [Finite α] [DecidableEq α]
    (α₀ : FixedPointFreeInvolution α) (a₀ : α)
    (τ' : FixedPointFreeInvolution {x : α // x ≠ a₀ ∧ x ≠ α₀ a₀}) :
    orbitCount α₀ (FixedPointFreeInvolution.extendPair a₀ (α₀ a₀) (α₀.apply_ne_self a₀) τ') =
      1 + orbitCount (restrictFPFI α₀ a₀) τ' := by
  classical
  let a₁ := α₀ a₀
  let τ := FixedPointFreeInvolution.extendPair a₀ a₁ (α₀.apply_ne_self a₀) τ'
  let α' := restrictFPFI α₀ a₀
  let R := orbitSetoid α₀ τ
  let R' := orbitSetoid α' τ'
  have : Finite (Quotient R') := Quotient.finite _
  have hfix : τ a₀ = a₁ := FixedPointFreeInvolution.extendPair_apply_left _ _ _ _
  have hfix' : τ a₁ = a₀ := FixedPointFreeInvolution.extendPair_apply_right _ _ _ _
  let fwd : α → Unit ⊕ Quotient R' := fun x ↦
    if hx : x ≠ a₀ ∧ x ≠ a₁ then Sum.inr (Quotient.mk R' ⟨x, hx⟩) else Sum.inl ()
  have hfwd_α (a : α) : fwd (α₀ a) = fwd a := by
    by_cases ha : a ≠ a₀ ∧ a ≠ a₁
    · have ha' : α₀ a ≠ a₀ ∧ α₀ a ≠ a₁ :=
        ⟨fun h ↦ ha.2 (by have h2 := congrArg α₀ h; rw [α₀.apply_apply] at h2; exact h2),
         fun h ↦ ha.1 (α₀.injective h)⟩
      simp only [fwd, dite_eq_left ha, dite_eq_left ha']
      exact congrArg Sum.inr (Quotient.sound (orbitSetoid_step_left α' τ' ⟨a, ha⟩)).symm
    · have ha' : ¬ (α₀ a ≠ a₀ ∧ α₀ a ≠ a₁) := by
        have hor : a = a₀ ∨ a = a₁ := by by_contra h; push Not at h; exact ha h
        intro hα; rcases hor with rfl | rfl <;> [exact hα.2 rfl; exact hα.1 (α₀.apply_apply a₀)]
      simp only [fwd, dite_eq_right ha, dite_eq_right ha']
  have hfwd_τ (a : α) : fwd (τ a) = fwd a := by
    by_cases ha : a ≠ a₀ ∧ a ≠ a₁
    · have hτa : τ a = (τ' ⟨a, ha⟩).1 := FixedPointFreeInvolution.extendPair_apply_of_ne _ _ _ _ ha
      have ha' : τ a ≠ a₀ ∧ τ a ≠ a₁ := hτa ▸ (τ' ⟨a, ha⟩).2
      simp only [fwd, dite_eq_left ha, dite_eq_left ha']
      have heq' : τ' ⟨a, ha⟩ = ⟨τ a, ha'⟩ := Subtype.ext hτa.symm
      rw [← heq']
      exact congrArg Sum.inr (Quotient.sound (orbitSetoid_step_right α' τ' ⟨a, ha⟩)).symm
    · have ha' : ¬ (τ a ≠ a₀ ∧ τ a ≠ a₁) := by
        have hor : a = a₀ ∨ a = a₁ := by by_contra h; push Not at h; exact ha h
        intro hτ; rcases hor with rfl | rfl <;> [exact hτ.2 hfix; exact hτ.1 hfix']
      simp only [fwd, dite_eq_right ha, dite_eq_right ha']
  let bwd : Unit ⊕ Quotient R' → Quotient R :=
    Sum.elim (fun _ ↦ Quotient.mk R a₀)
      (quotientLift_orbitSetoid α' τ' (fun x ↦ Quotient.mk R x.1)
        (fun a ↦ by
          have hα : (α' a).1 = α₀ a.1 := restrictFPFI_apply α₀ a₀ a
          rw [hα]; exact (Quotient.sound (orbitSetoid_step_left α₀ τ a.1)).symm)
        (fun a ↦ by
          have hτ : τ a.1 = (τ' a).1 := FixedPointFreeInvolution.extendPair_apply_of_ne _ _ _ _ a.2
          rw [← hτ]; exact (Quotient.sound (orbitSetoid_step_right α₀ τ a.1)).symm))
  have heq : Quotient R ≃ Unit ⊕ Quotient R' :=
    { toFun := quotientLift_orbitSetoid α₀ τ fwd hfwd_α hfwd_τ
      invFun := bwd
      left_inv := Quotient.ind fun x ↦ by
        change bwd (fwd x) = Quotient.mk R x
        dsimp [fwd, bwd]
        split_ifs with hx
        · rfl
        · have hor : x = a₀ ∨ x = a₁ := by by_contra h; push Not at h; exact hx h
          rcases hor with rfl | rfl <;> [rfl; exact Quotient.sound (orbitSetoid_step_left α₀ τ a₀)]
      right_inv := fun s ↦ by
        rcases s with ⟨⟩ | C
        · change fwd a₀ = Sum.inl ()
          dsimp [fwd]; rw [dite_eq_right (fun h ↦ h.1 rfl)]
        · induction C using Quotient.ind with
          | _ x =>
            change fwd x.1 = Sum.inr (Quotient.mk R' x)
            dsimp [fwd]; rw [dite_eq_left x.2] }
  rw [orbitCount_def, orbitCount_def, Nat.card_congr heq, Nat.card_sum, Nat.card_unique]

private def contractFPFI {α : Type*} [DecidableEq α]
    (α₀ : FixedPointFreeInvolution α) (a₀ b : α) (hb0 : b ≠ a₀) (hb1 : b ≠ α₀ a₀) :
    FixedPointFreeInvolution {x : α // x ≠ a₀ ∧ x ≠ b} :=
  let a₁ := α₀ a₀
  let c := α₀ b
  have ha₁ : a₁ ≠ a₀ ∧ a₁ ≠ b := ⟨α₀.apply_ne_self a₀, hb1.symm⟩
  have hc : c ≠ a₀ ∧ c ≠ b :=
    ⟨fun h ↦ hb1 (by have h2 := congrArg α₀ h; rw [α₀.apply_apply] at h2; exact h2),
     α₀.apply_ne_self b⟩
  have ha₁c : a₁ ≠ c := fun h ↦ hb0 (α₀.injective h).symm
  FixedPointFreeInvolution.ofFun
    (fun x ↦ if hx1 : x.1 = a₁ then ⟨c, hc⟩ else if hxc : x.1 = c then ⟨a₁, ha₁⟩ else
      ⟨α₀ x.1, ⟨fun h ↦ hx1 (by have h2 := congrArg α₀ h; rw [α₀.apply_apply] at h2; exact h2),
        fun h ↦ hxc (by have h2 := congrArg α₀ h; rw [α₀.apply_apply] at h2; exact h2)⟩⟩)
    (fun x ↦ Subtype.ext <| by
      by_cases h1 : x.1 = a₁
      · simp [h1, ha₁c.symm]
      · by_cases h2 : x.1 = c
        · simp [h2, ha₁c.symm]
        · have hα1 : α₀ x.1 ≠ a₁ := fun h ↦ x.2.1 (α₀.injective h)
          have hα2 : α₀ x.1 ≠ c := fun h ↦ x.2.2 (α₀.injective h)
          simp [h1, h2, hα1, hα2, α₀.apply_apply])
    (fun x h ↦ by
      have hv := congrArg Subtype.val h
      by_cases h1 : x.1 = a₁
      · simp only [dite_eq_left h1] at hv; exact ha₁c (h1.symm.trans hv.symm)
      · by_cases h2 : x.1 = c
        · simp only [dite_eq_right h1, dite_eq_left h2] at hv; exact ha₁c (hv.trans h2)
        · simp only [dite_eq_right h1, dite_eq_right h2] at hv; exact α₀.apply_ne_self x.1 hv)

private lemma contractFPFI_apply_left {α : Type*} [DecidableEq α]
    (α₀ : FixedPointFreeInvolution α) (a₀ b : α) (hb0 : b ≠ a₀) (hb1 : b ≠ α₀ a₀)
    (ha₁ : α₀ a₀ ≠ a₀ ∧ α₀ a₀ ≠ b) :
    ((contractFPFI α₀ a₀ b hb0 hb1) ⟨α₀ a₀, ha₁⟩).1 = α₀ b := by
  simp [contractFPFI]

private lemma contractFPFI_apply_of_ne {α : Type*} [DecidableEq α]
    (α₀ : FixedPointFreeInvolution α) (a₀ b : α) (hb0 : b ≠ a₀) (hb1 : b ≠ α₀ a₀)
    (x : {x : α // x ≠ a₀ ∧ x ≠ b}) (hx1 : x.1 ≠ α₀ a₀) (hxc : x.1 ≠ α₀ b) :
    ((contractFPFI α₀ a₀ b hb0 hb1) x).1 = α₀ x.1 := by
  simp [contractFPFI, hx1, hxc]

private lemma orbitCount_peel_ne {α : Type*} [DecidableEq α]
    (α₀ : FixedPointFreeInvolution α) (a₀ : α) (b : {x : α // x ≠ a₀})
    (hb1 : b.1 ≠ α₀ a₀) (τ' : FixedPointFreeInvolution {x : α // x ≠ a₀ ∧ x ≠ b.1}) :
    orbitCount α₀ (FixedPointFreeInvolution.extendPair a₀ b.1 b.2 τ') =
      orbitCount (contractFPFI α₀ a₀ b.1 b.2 hb1) τ' := by
  classical
  let τ := FixedPointFreeInvolution.extendPair a₀ b.1 b.2 τ'
  let α' := contractFPFI α₀ a₀ b.1 b.2 hb1
  let R := orbitSetoid α₀ τ
  let R' := orbitSetoid α' τ'
  let a₁ := α₀ a₀
  let c := α₀ b.1
  have ha₁ : a₁ ≠ a₀ ∧ a₁ ≠ b.1 := ⟨α₀.apply_ne_self a₀, hb1.symm⟩
  have hc : c ≠ a₀ ∧ c ≠ b.1 :=
    ⟨fun h ↦ hb1 (by have h2 := congrArg α₀ h; rw [α₀.apply_apply] at h2; exact h2),
     α₀.apply_ne_self b.1⟩
  have hα'_l : α' ⟨a₁, ha₁⟩ = ⟨c, hc⟩ :=
    Subtype.ext (contractFPFI_apply_left α₀ a₀ b.1 b.2 hb1 ha₁)
  have hrel_a₁c : R'.r ⟨a₁, ha₁⟩ ⟨c, hc⟩ := hα'_l ▸ orbitSetoid_step_left α' τ' ⟨a₁, ha₁⟩
  let fwd : α → Quotient R' := fun x ↦
    if hx0 : x = a₀ then Quotient.mk R' ⟨a₁, ha₁⟩
    else if hxb : x = b.1 then Quotient.mk R' ⟨c, hc⟩
    else Quotient.mk R' ⟨x, hx0, hxb⟩
  have hfwd_of (x : α) (hx : x ≠ a₀ ∧ x ≠ b.1) : fwd x = Quotient.mk R' ⟨x, hx⟩ := by
    dsimp [fwd]; rw [dite_eq_right hx.1, dite_eq_right hx.2]
  have hfwd_α (a : α) : fwd (α₀ a) = fwd a := by
    by_cases ha0 : a = a₀
    · have h1 : fwd a = Quotient.mk R' ⟨a₁, ha₁⟩ := by dsimp [fwd]; rw [dite_eq_left ha0]
      have hα : α₀ a = a₁ := by rw [ha0]
      rw [hfwd_of _ (hα ▸ ha₁), h1]; congr 1; exact Subtype.ext hα
    · by_cases hab' : a = b.1
      · have h1 : fwd a = Quotient.mk R' ⟨c, hc⟩ := by
          dsimp [fwd]; rw [dite_eq_right ha0, dite_eq_left hab']
        have hα : α₀ a = c := by rw [hab']
        rw [hfwd_of _ (hα ▸ hc), h1]; congr 1; exact Subtype.ext hα
      · by_cases ha1 : a = a₁
        · have hα : α₀ a = a₀ := by rw [ha1, α₀.apply_apply]
          have h2 : fwd (α₀ a) = Quotient.mk R' ⟨a₁, ha₁⟩ := by dsimp [fwd]; rw [dite_eq_left hα]
          rw [hfwd_of _ ⟨ha0, hab'⟩, h2]; congr 1; exact Subtype.ext ha1.symm
        · by_cases hac : a = c
          · have hα : α₀ a = b.1 := by rw [hac, α₀.apply_apply]
            have h2 : fwd (α₀ a) = Quotient.mk R' ⟨c, hc⟩ := by
              dsimp [fwd]; rw [dite_eq_right (hα ▸ b.2), dite_eq_left hα]
            rw [hfwd_of _ ⟨ha0, hab'⟩, h2]; congr 1; exact Subtype.ext hac.symm
          · have hx0 : α₀ a ≠ a₀ := fun h ↦
              ha1 (by have h2 := congrArg α₀ h; rw [α₀.apply_apply] at h2; exact h2)
            have hxb : α₀ a ≠ b.1 := fun h ↦
              hac (by have h2 := congrArg α₀ h; rw [α₀.apply_apply] at h2; exact h2)
            rw [hfwd_of a ⟨ha0, hab'⟩, hfwd_of (α₀ a) ⟨hx0, hxb⟩]
            have heq' : α' ⟨a, ha0, hab'⟩ = ⟨α₀ a, hx0, hxb⟩ :=
              Subtype.ext (contractFPFI_apply_of_ne α₀ a₀ b.1 b.2 hb1 ⟨a, ha0, hab'⟩ ha1 hac)
            rw [← heq']; exact (Quotient.sound (orbitSetoid_step_left α' τ' ⟨a, ha0, hab'⟩)).symm
  have hfwd_τ (a : α) : fwd (τ a) = fwd a := by
    by_cases ha0 : a = a₀
    · have hτa : τ a = b.1 := by
        rw [ha0]; exact FixedPointFreeInvolution.extendPair_apply_left _ _ _ _
      have h1 : fwd a = Quotient.mk R' ⟨a₁, ha₁⟩ := by dsimp [fwd]; rw [dite_eq_left ha0]
      have h2 : fwd (τ a) = Quotient.mk R' ⟨c, hc⟩ := by
        dsimp [fwd]; rw [dite_eq_right (hτa ▸ b.2), dite_eq_left hτa]
      rw [h1, h2]; exact (Quotient.sound hrel_a₁c).symm
    · by_cases hab' : a = b.1
      · have hτb : τ a = a₀ := by
          rw [hab']; exact FixedPointFreeInvolution.extendPair_apply_right _ _ _ _
        have h1 : fwd a = Quotient.mk R' ⟨c, hc⟩ := by
          dsimp [fwd]; rw [dite_eq_right ha0, dite_eq_left hab']
        have h2 : fwd (τ a) = Quotient.mk R' ⟨a₁, ha₁⟩ := by dsimp [fwd]; rw [dite_eq_left hτb]
        rw [h1, h2]; exact Quotient.sound hrel_a₁c
      · have hτ : τ a = (τ' ⟨a, ha0, hab'⟩).1 :=
          FixedPointFreeInvolution.extendPair_apply_of_ne _ _ _ _ ⟨ha0, hab'⟩
        have hτ_mem : τ a ≠ a₀ ∧ τ a ≠ b.1 := hτ ▸ (τ' ⟨a, ha0, hab'⟩).2
        rw [hfwd_of a ⟨ha0, hab'⟩, hfwd_of (τ a) hτ_mem]
        have heq' : τ' ⟨a, ha0, hab'⟩ = ⟨τ a, hτ_mem⟩ := Subtype.ext hτ.symm
        rw [← heq']; exact (Quotient.sound (orbitSetoid_step_right α' τ' ⟨a, ha0, hab'⟩)).symm
  have hrel_ac : R.r a₁ c := Relation.EqvGen.trans _ _ _
    (Relation.EqvGen.symm _ _ (orbitSetoid_step_left α₀ τ a₀))
    (Relation.EqvGen.trans _ _ _
      ((FixedPointFreeInvolution.extendPair_apply_left a₀ b.1 b.2 τ' : τ a₀ = b.1) ▸
        orbitSetoid_step_right α₀ τ a₀) (orbitSetoid_step_left α₀ τ b.1))
  let bwd := quotientLift_orbitSetoid α' τ'
    (fun x : {x : α // x ≠ a₀ ∧ x ≠ b.1} ↦ Quotient.mk R x.1)
    (fun u ↦ by
      dsimp [α', contractFPFI]
      split_ifs with h1 h2
      · rw [h1]; exact (Quotient.sound hrel_ac).symm
      · rw [h2]; exact Quotient.sound hrel_ac
      · exact (Quotient.sound (orbitSetoid_step_left α₀ τ u.1)).symm)
    (fun u ↦ by
      have hτ : τ u.1 = (τ' u).1 :=
        FixedPointFreeInvolution.extendPair_apply_of_ne a₀ b.1 b.2 τ' u.2
      rw [← hτ]; exact (Quotient.sound (orbitSetoid_step_right α₀ τ u.1)).symm)
  have heq : Quotient R ≃ Quotient R' :=
    { toFun := quotientLift_orbitSetoid α₀ τ fwd hfwd_α hfwd_τ
      invFun := bwd
      left_inv := Quotient.ind fun x ↦ by
        change bwd (fwd x) = Quotient.mk R x
        dsimp [fwd]
        split_ifs with hx0 hx1
        · subst hx0; exact Quotient.sound (Relation.EqvGen.symm _ _ (orbitSetoid_step_left α₀ τ _))
        · subst hx1; exact Quotient.sound (Relation.EqvGen.symm _ _ (orbitSetoid_step_left α₀ τ _))
        · rfl
      right_inv := Quotient.ind fun x ↦ by
        change fwd x.1 = Quotient.mk R' x
        exact hfwd_of x.1 x.2 }
  rw [orbitCount_def, orbitCount_def, Nat.card_congr heq]

private lemma sum_orbitCount_fpfi :
    ∀ (m : ℕ) {α : Type*} [Fintype α] [DecidableEq α],
      Fintype.card α = 2 * m → ∀ (α₀ : FixedPointFreeInvolution α),
      (∑ τ : FixedPointFreeInvolution α, (orbitCount α₀ τ : ℝ) =
        (ProbabilityTheory.ConfigurationModel.pairingCount m : ℝ) *
          ∑ i ∈ Finset.Icc 1 m, (1 : ℝ) / (2 * i - 1)) ∧
      (∑ τ : FixedPointFreeInvolution α, (orbitCount α₀ τ : ℝ) ^ 2 =
        (ProbabilityTheory.ConfigurationModel.pairingCount m : ℝ) *
          ((∑ i ∈ Finset.Icc 1 m, (1 : ℝ) / (2 * i - 1)) ^ 2 +
            ∑ i ∈ Finset.Icc 1 m, ((1 : ℝ) / (2 * i - 1) - ((1 : ℝ) / (2 * i - 1)) ^ 2))) := by
  intro m
  induction m with
  | zero =>
    intro α _ _ hcard α₀
    have hempty : IsEmpty α := Fintype.card_eq_zero_iff.mp hcard
    have hzero (τ : FixedPointFreeInvolution α) : orbitCount α₀ τ = 0 := by
      rw [orbitCount_def, Nat.card_eq_zero]
      exact Or.inl ⟨fun q ↦ Quotient.inductionOn q fun x ↦ hempty.false x⟩
    simp [hzero]
  | succ m ih =>
    intro α _ _ hcard α₀
    obtain ⟨a₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card α)
    let a₁ := α₀ a₀
    have ha₁ : a₁ ∈ Finset.univ.erase a₀ :=
      Finset.mem_erase.mpr ⟨α₀.apply_ne_self a₀, Finset.mem_univ _⟩
    let b₁ : ↥(Finset.univ.erase a₀) := ⟨a₁, ha₁⟩
    let μ := ∑ i ∈ Finset.Icc 1 m, (1 : ℝ) / (2 * i - 1)
    let v := ∑ i ∈ Finset.Icc 1 m, ((1 : ℝ) / (2 * i - 1) - ((1 : ℝ) / (2 * i - 1)) ^ 2)
    let P := (ProbabilityTheory.ConfigurationModel.pairingCount m : ℝ)
    let α' : FixedPointFreeInvolution {x : α // x ≠ a₀ ∧ x ≠ a₁} := restrictFPFI α₀ a₀
    have hcard_pair (b : Finset.univ.erase a₀) :
        Fintype.card {x : α // x ≠ a₀ ∧ x ≠ b.1} = 2 * m := by
      rw [FixedPointFreeInvolution.card_compl_pair a₀ ⟨b.1, Finset.ne_of_mem_erase b.2⟩, hcard]
      omega
    have ih1 := ih (hcard_pair b₁) α'
    have hcard_fpfi : (Fintype.card (FixedPointFreeInvolution {x : α // x ≠ a₀ ∧ x ≠ a₁}) : ℝ) =
        P := by
      change (Fintype.card (FixedPointFreeInvolution {x : α // x ≠ a₀ ∧ x ≠ b₁.1}) : ℝ) = P
      dsimp [P]; exact_mod_cast FixedPointFreeInvolution.card_of_card_eq_two_mul m (hcard_pair b₁)
    have hrest_card : ((Finset.univ.erase a₀).attach.erase b₁).card = 2 * m := by
      rw [Finset.card_erase_of_mem (Finset.mem_attach _ b₁), Finset.card_attach,
        Finset.card_erase_of_mem (Finset.mem_univ a₀), Finset.card_univ, hcard]; omega
    have hterm_ne (b : ↥(Finset.univ.erase a₀)) (hb : b ∈ (Finset.univ.erase a₀).attach.erase b₁) :
        b.1 ≠ a₁ := fun h ↦ (Finset.mem_erase.mp hb).1 (Subtype.ext h)
    have hsplit (f : FixedPointFreeInvolution α → ℝ) :
        ∑ τ : FixedPointFreeInvolution α, f τ =
          (∑ τ' : FixedPointFreeInvolution {x : α // x ≠ a₀ ∧ x ≠ a₁},
            f (FixedPointFreeInvolution.extendPair a₀ a₁ (Finset.ne_of_mem_erase ha₁) τ')) +
          ∑ b ∈ (Finset.univ.erase a₀).attach.erase b₁,
            ∑ τ' : FixedPointFreeInvolution {x : α // x ≠ a₀ ∧ x ≠ b.1},
              f (FixedPointFreeInvolution.extendPair a₀ b.1 (Finset.ne_of_mem_erase b.2) τ') := by
      rw [ProbabilityTheory.ConfigurationModel.sum_fixedPointFreeInvolution_eq_sum_partner a₀ f,
        ← Finset.add_sum_erase _ _ (Finset.mem_attach _ b₁)]
    have hIcc_succ :
        ∑ i ∈ Finset.Icc 1 (m + 1), (1 : ℝ) / (2 * i - 1) = μ + 1 / (2 * (m : ℝ) + 1) := by
      rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m)]; simp only [μ, Nat.cast_add, Nat.cast_one]
      ring
    have hv_succ :
        ∑ i ∈ Finset.Icc 1 (m + 1), ((1 : ℝ) / (2 * i - 1) - ((1 : ℝ) / (2 * i - 1)) ^ 2) =
          v + (1 / (2 * (m : ℝ) + 1) - (1 / (2 * (m : ℝ) + 1)) ^ 2) := by
      rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m)]; simp only [v, Nat.cast_add, Nat.cast_one]
      ring
    have hP_succ : (ProbabilityTheory.ConfigurationModel.pairingCount (m + 1) : ℝ) =
        (2 * (m : ℝ) + 1) * P := by
      rw [ProbabilityTheory.ConfigurationModel.pairingCount_succ, Nat.cast_mul]; push_cast; ring
    have hpeel (τ' : FixedPointFreeInvolution {x : α // x ≠ a₀ ∧ x ≠ a₁}) :
        orbitCount α₀ (FixedPointFreeInvolution.extendPair a₀ a₁ (Finset.ne_of_mem_erase ha₁) τ') =
          1 + orbitCount α' τ' := orbitCount_peel_eq α₀ a₀ τ'
    have hrow_sum (g : ℕ → ℝ) (val : ℝ)
        (hval : ∀ (b : {x : α // x ≠ a₀}) (hb1 : b.1 ≠ a₁),
          ∑ τ' : FixedPointFreeInvolution {x : α // x ≠ a₀ ∧ x ≠ b.1},
            g (orbitCount (contractFPFI α₀ a₀ b.1 b.2 hb1) τ') = val) :
        ∑ b ∈ (Finset.univ.erase a₀).attach.erase b₁,
          ∑ τ' : FixedPointFreeInvolution {x : α // x ≠ a₀ ∧ x ≠ b.1},
            g (orbitCount α₀ (FixedPointFreeInvolution.extendPair a₀ b.1
              (Finset.ne_of_mem_erase b.2) τ')) = (2 * m : ℝ) * val := by
      have hrow : ∀ b ∈ (Finset.univ.erase a₀).attach.erase b₁,
          ∑ τ' : FixedPointFreeInvolution {x : α // x ≠ a₀ ∧ x ≠ b.1},
            g (orbitCount α₀ (FixedPointFreeInvolution.extendPair a₀ b.1
              (Finset.ne_of_mem_erase b.2) τ')) = val := fun b hb ↦ by
        have hb1 := hterm_ne b hb
        simp_rw [orbitCount_peel_ne α₀ a₀ ⟨b.1, Finset.ne_of_mem_erase b.2⟩ hb1]
        exact hval ⟨b.1, Finset.ne_of_mem_erase b.2⟩ hb1
      rw [Finset.sum_congr rfl hrow, Finset.sum_const, hrest_card, nsmul_eq_mul]; push_cast; ring
    have hnz : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
    refine ⟨?_, ?_⟩
    · rw [hsplit (fun τ ↦ (orbitCount α₀ τ : ℝ))]
      have h1 : ∑ τ', (orbitCount α₀ (FixedPointFreeInvolution.extendPair a₀ a₁
          (Finset.ne_of_mem_erase ha₁) τ') : ℝ) = P * (1 + μ) := by
        simp_rw [hpeel, Nat.cast_add, Nat.cast_one, Finset.sum_add_distrib]
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hcard_fpfi, ih1.1]; ring
      have h2 := hrow_sum (fun k ↦ (k : ℝ)) (P * μ)
        fun b hb1 ↦ (ih (hcard_pair ⟨b.1, Finset.mem_erase.mpr ⟨b.2, Finset.mem_univ _⟩⟩)
          (contractFPFI α₀ a₀ b.1 b.2 hb1)).1
      rw [h1, h2, hIcc_succ, hP_succ]; field_simp [hnz]; ring
    · rw [hsplit (fun τ ↦ (orbitCount α₀ τ : ℝ) ^ 2)]
      have h1 : ∑ τ', (orbitCount α₀ (FixedPointFreeInvolution.extendPair a₀ a₁
          (Finset.ne_of_mem_erase ha₁) τ') : ℝ) ^ 2 = P * (1 + 2 * μ + (μ ^ 2 + v)) := by
        have hsq (τ' : FixedPointFreeInvolution {x : α // x ≠ a₀ ∧ x ≠ a₁}) :
            (orbitCount α₀ (FixedPointFreeInvolution.extendPair a₀ a₁
              (Finset.ne_of_mem_erase ha₁) τ') : ℝ) ^ 2 =
              1 + 2 * (orbitCount α' τ' : ℝ) + (orbitCount α' τ' : ℝ) ^ 2 := by
          rw [hpeel]; push_cast; ring
        simp_rw [hsq, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hcard_fpfi]
        have hs1 : ∑ x, (orbitCount α' x : ℝ) = P * μ := ih1.1
        have hs2 : ∑ x, (orbitCount α' x : ℝ) ^ 2 = P * (μ ^ 2 + v) := ih1.2
        rw [hs1, hs2]; ring
      have h2 := hrow_sum (fun k ↦ (k : ℝ) ^ 2) (P * (μ ^ 2 + v))
        fun b hb1 ↦ (ih (hcard_pair ⟨b.1, Finset.mem_erase.mpr ⟨b.2, Finset.mem_univ _⟩⟩)
          (contractFPFI α₀ a₀ b.1 b.2 hb1)).2
      rw [h1, h2, hIcc_succ, hv_succ, hP_succ]; field_simp [hnz]; ring

private lemma exists_perm_toFPFI_eq (n : ℕ) (τ : FixedPointFreeInvolution (Fin n × Fin 2)) :
    ∃ π₀ : Equiv.Perm (Fin n × Fin 2), toFPFI π₀ = τ := by
  let ι := Fintype.equivFin (Fin n × Fin 2)
  let S := Finset.univ.filter fun x : Fin n × Fin 2 ↦ (ι x).1 < (ι (τ x)).1
  have hS_card : S.card = n := by
    let Sc := Finset.univ.filter fun x : Fin n × Fin 2 ↦ (ι (τ x)).1 < (ι x).1
    have hdisj : Disjoint S Sc := Finset.disjoint_left.mpr fun x h1 h2 ↦ by
      simp only [S, Sc, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
    have huniv : S ∪ Sc = Finset.univ := by
      ext x; simp only [S, Sc, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      have hne : (ι x).1 ≠ (ι (τ x)).1 := fun h ↦
        τ.apply_ne_self x (ι.injective (Fin.ext h)).symm
      omega
    have hbij : S.card = Sc.card := Finset.card_bij (fun x _ ↦ τ x)
      (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa [τ.apply_apply] using (Finset.mem_filter.mp hx).2⟩)
      (fun _ _ _ _ h ↦ τ.injective h)
      (fun y hy ↦ ⟨τ y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa [τ.apply_apply] using (Finset.mem_filter.mp hy).2⟩, τ.apply_apply y⟩)
    have hsum : S.card + Sc.card = 2 * n := by
      rw [← Finset.card_union_of_disjoint hdisj, huniv, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin, mul_comm]
    omega
  let e : Fin n ≃ S := Fintype.equivOfCardEq (by simp [hS_card])
  let g : Fin n × Fin 2 → Fin n × Fin 2 := fun p ↦ if p.2 = 0 then (e p.1).1 else τ (e p.1).1
  have hg_inj : Function.Injective g := fun ⟨v₁, b₁⟩ ⟨v₂, b₂⟩ h ↦ by
    have hmem (v : Fin n) : (ι (e v).1).1 < (ι (τ (e v).1)).1 :=
      (Finset.mem_filter.mp (e v).2).2
    by_cases hb1 : b₁ = 0 <;> by_cases hb2 : b₂ = 0
    · simp only [g, ite_eq_left hb1, ite_eq_left hb2] at h
      exact Prod.ext (e.injective (Subtype.ext h)) (hb1.trans hb2.symm)
    · simp only [g, ite_eq_left hb1, ite_eq_right hb2] at h
      have h1 := hmem v₁; have h2 := hmem v₂; rw [h, τ.apply_apply] at h1; omega
    · simp only [g, ite_eq_right hb1, ite_eq_left hb2] at h
      have h1 := hmem v₁; have h2 := hmem v₂; rw [← h, τ.apply_apply] at h2; omega
    · have hb1' : b₁ = 1 :=
        Fin.ext (by have := b₁.2; have : b₁.1 ≠ 0 := fun k ↦ hb1 (Fin.ext k); omega)
      have hb2' : b₂ = 1 :=
        Fin.ext (by have := b₂.2; have : b₂.1 ≠ 0 := fun k ↦ hb2 (Fin.ext k); omega)
      simp only [g, ite_eq_right hb1, ite_eq_right hb2] at h
      exact Prod.ext (e.injective (Subtype.ext (τ.injective h))) (hb1'.trans hb2'.symm)
  let ρ : Equiv.Perm (Fin n × Fin 2) :=
    Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, rfl⟩)
  refine ⟨ρ.symm, FixedPointFreeInvolution.ext fun x ↦ ?_⟩
  rw [toFPFI_apply, Equiv.symm_symm]
  obtain ⟨⟨v, b⟩, hvb⟩ := ρ.surjective x
  change ρ (flipLeft n (ρ.symm x)) = τ x
  rw [← hvb, Equiv.symm_apply_apply]
  by_cases hb : b = 0
  · have hfl : flipLeft n (v, b) = (v, 1) := Prod.ext rfl (by simp [hb])
    change g (flipLeft n (v, b)) = τ (g (v, b))
    rw [hfl]; simp [g, hb]
  · have hb1 : b = 1 :=
      Fin.ext (by have := b.2; have : b.1 ≠ 0 := fun k ↦ hb (Fin.ext k); omega)
    have hfl : flipLeft n (v, b) = (v, 0) := Prod.ext rfl (by simp [hb1])
    change g (flipLeft n (v, b)) = τ (g (v, b))
    rw [hfl]; simp [g, hb, τ.apply_apply]

private lemma sum_perm_comp_toFPFI (n : ℕ) (g : FixedPointFreeInvolution (Fin n × Fin 2) → ℝ) :
    ∑ π : Equiv.Perm (Fin n × Fin 2), g (toFPFI π) =
      ((2 ^ n * n.factorial : ℕ) : ℝ) *
        ∑ τ : FixedPointFreeInvolution (Fin n × Fin 2), g τ := by
  classical
  let stab := Finset.univ.filter fun ρ : Equiv.Perm (Fin n × Fin 2) ↦ toFPFI ρ = flipLeft n
  have hfib (τ : FixedPointFreeInvolution (Fin n × Fin 2)) :
      (Finset.univ.filter fun π : Equiv.Perm (Fin n × Fin 2) ↦ toFPFI π = τ).card = stab.card := by
    obtain ⟨π₀, hto₀⟩ := exists_perm_toFPFI_eq n τ
    refine Finset.card_bij (fun π _ ↦ π * π₀⁻¹) (fun π hπ ↦ ?_) (fun _ _ _ _ h ↦ by simpa using h)
      (fun ρ hρ ↦ ⟨ρ * π₀, ?_, by simp⟩)
    · have hπ' : toFPFI π = τ := (Finset.mem_filter.mp hπ).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, FixedPointFreeInvolution.ext fun x ↦ ?_⟩
      have h12 : π.symm (flipLeft n (π (π₀.symm x))) = π₀.symm (flipLeft n x) := by
        have h1 := FixedPointFreeInvolution.ext_iff.mp hπ' (π₀.symm x)
        have h2 := FixedPointFreeInvolution.ext_iff.mp hto₀ (π₀.symm x)
        simp only [toFPFI_apply] at h1 h2; simpa using h1.trans h2.symm
      have hmul_inv : (π * π₀⁻¹).symm = π₀ * π.symm := by
        change (π * π₀⁻¹)⁻¹ = π₀ * π⁻¹; rw [mul_inv_rev, inv_inv]
      change (π * π₀⁻¹).symm (flipLeft n ((π * π₀⁻¹) x)) = flipLeft n x
      rw [hmul_inv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
      change π₀ (π.symm (flipLeft n (π (π₀.symm x)))) = flipLeft n x
      rw [h12]; simp
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, FixedPointFreeInvolution.ext fun x ↦ ?_⟩
      have hρ' := FixedPointFreeInvolution.ext_iff.mp (Finset.mem_filter.mp hρ).2 (π₀ x)
      simp only [toFPFI_apply] at hρ'
      have hmul_inv : (ρ * π₀).symm = π₀.symm * ρ.symm := by
        change (ρ * π₀)⁻¹ = π₀⁻¹ * ρ⁻¹; rw [mul_inv_rev]
      rw [← hto₀]
      change (ρ * π₀).symm (flipLeft n ((ρ * π₀) x)) = π₀.symm (flipLeft n (π₀ x))
      rw [hmul_inv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
      change π₀.symm (ρ.symm (flipLeft n (ρ (π₀ x)))) = π₀.symm (flipLeft n (π₀ x))
      rw [hρ']
  have hsum_eq (f : FixedPointFreeInvolution (Fin n × Fin 2) → ℝ) :
      ∑ π : Equiv.Perm (Fin n × Fin 2), f (toFPFI π) =
      (stab.card : ℝ) * ∑ τ : FixedPointFreeInvolution (Fin n × Fin 2), f τ := by
    have hmaps : Set.MapsTo (toFPFI (n := n))
        ((Finset.univ : Finset (Equiv.Perm (Fin n × Fin 2))) : Set _)
        ((Finset.univ : Finset (FixedPointFreeInvolution (Fin n × Fin 2))) : Set _) :=
      fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _)
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    have hconst : ∀ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n × Fin 2) ↦ toFPFI π = τ),
        f (toFPFI π) = f τ := fun _ hπ ↦ congrArg f (Finset.mem_filter.mp hπ).2
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, hfib τ, nsmul_eq_mul]
  have hstab_card : stab.card = 2 ^ n * n.factorial := by
    have htot := hsum_eq (fun _ ↦ (1 : ℝ))
    have h1 : (∑ _π : Equiv.Perm (Fin n × Fin 2), (1 : ℝ)) = ((2 * n).factorial : ℝ) := by
      simp [Fintype.card_perm, mul_comm]
    have h2 : (∑ _τ : FixedPointFreeInvolution (Fin n × Fin 2), (1 : ℝ)) =
        (ProbabilityTheory.ConfigurationModel.pairingCount n : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
        FixedPointFreeInvolution.card_of_card_eq_two_mul n (by simp [mul_comm])]
    have h3 : ((2 * n).factorial : ℝ) =
        (ProbabilityTheory.ConfigurationModel.pairingCount n : ℝ) *
          ((2 ^ n * n.factorial : ℕ) : ℝ) := by
      exact_mod_cast
        (ProbabilityTheory.ConfigurationModel.pairingCount_mul_two_pow_mul_factorial n).symm
    have hpos : (ProbabilityTheory.ConfigurationModel.pairingCount n : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (ProbabilityTheory.ConfigurationModel.pairingCount_pos n).ne'
    have hmul : (stab.card : ℝ) * (ProbabilityTheory.ConfigurationModel.pairingCount n : ℝ) =
        ((2 ^ n * n.factorial : ℕ) : ℝ) *
          (ProbabilityTheory.ConfigurationModel.pairingCount n : ℝ) := by
      nlinarith [htot, h1, h2, h3]
    exact Nat.cast_injective (mul_right_cancel₀ hpos hmul)
  rw [hsum_eq g, hstab_card]

private lemma bipartite2RegProb_moment_eq (n : ℕ) (f : ℕ → ℝ) :
    ∫ π, f (bipartite2RegGraph π).componentCount ∂bipartite2RegProb n =
      (ProbabilityTheory.ConfigurationModel.pairingCount n : ℝ)⁻¹ *
        ∑ τ : FixedPointFreeInvolution (Fin n × Fin 2), f (orbitCount (flipLeft n) τ) := by
  simp_rw [componentCount_bipartite2RegGraph]
  rw [bipartite2RegProb_def, TauCeti.Probability.integral_uniformOn_univ, smul_eq_mul,
    sum_perm_comp_toFPFI n (fun τ ↦ f (orbitCount (flipLeft n) τ))]
  have hfac : ((2 * n).factorial : ℝ) =
      (ProbabilityTheory.ConfigurationModel.pairingCount n : ℝ) *
        ((2 ^ n * n.factorial : ℕ) : ℝ) := by
    exact_mod_cast
      (ProbabilityTheory.ConfigurationModel.pairingCount_mul_two_pow_mul_factorial n).symm
  rw [Fintype.card_perm, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm n 2, hfac]
  have hp : (ProbabilityTheory.ConfigurationModel.pairingCount n : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ProbabilityTheory.ConfigurationModel.pairingCount_pos n).ne'
  have h2n : ((2 ^ n * n.factorial : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hp, h2n]

/-- Exact expected cycle (connected-component) count of $\Gamma_2(n)$:
$\mathbb{E}[\kappa(\Gamma_2(n))] = \sum_{i=1}^n \frac{1}{2i - 1}$. -/
theorem integral_componentCount_bipartite2RegProb (n : ℕ) :
    ∫ π, ((bipartite2RegGraph π).componentCount : ℝ) ∂bipartite2RegProb n =
      ∑ i ∈ Finset.Icc 1 n, (1 : ℝ) / (2 * i - 1) := by
  rw [bipartite2RegProb_moment_eq n (fun k ↦ (k : ℝ)),
    (sum_orbitCount_fpfi n (by simp [mul_comm] : Fintype.card (Fin n × Fin 2) = 2 * n)
      (flipLeft n)).1]
  have hp : (ProbabilityTheory.ConfigurationModel.pairingCount n : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ProbabilityTheory.ConfigurationModel.pairingCount_pos n).ne'
  field_simp [hp]

/-- Logarithmic upper bound on the expected cycle count of $\Gamma_2(n)$ for `1 ≤ n`:
$\mathbb{E}[\kappa(\Gamma_2(n))] \le \frac{1}{2} \log n + 2$. -/
theorem integral_componentCount_bipartite2RegProb_le {n : ℕ} (hn : 1 ≤ n) :
    ∫ π, ((bipartite2RegGraph π).componentCount : ℝ) ∂bipartite2RegProb n ≤
      (1 / 2 : ℝ) * Real.log n + 2 := by
  rw [integral_componentCount_bipartite2RegProb]
  by_cases hn1 : n = 1
  · subst hn1; simp; norm_num
  have hn2 : 2 ≤ n := by omega
  have hsplit : ∑ i ∈ Finset.Icc 1 n, (1 : ℝ) / (2 * i - 1) =
      1 + ∑ i ∈ Finset.Icc 2 n, (1 : ℝ) / (2 * i - 1) := by
    rw [← Finset.add_sum_erase _ _ (Finset.left_mem_Icc.mpr hn)]
    have her : (Finset.Icc 1 n).erase 1 = Finset.Icc 2 n := by
      ext i; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
    rw [her]; norm_num
  have hbound : ∑ i ∈ Finset.Icc 2 n, (1 : ℝ) / (2 * i - 1) ≤
      (1 / 2 : ℝ) * ∑ j ∈ Finset.Icc 1 (n - 1), (1 : ℝ) / j := by
    have himg : Finset.Icc 2 n = (Finset.Icc 1 (n - 1)).image (· + 1) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_image]
      exact ⟨fun ⟨h2, hn'⟩ ↦ ⟨i - 1, ⟨by omega, by omega⟩, by omega⟩,
        fun ⟨j, ⟨h1, hj⟩, _⟩ ↦ by omega⟩
    rw [himg, Finset.sum_image (fun _ _ _ _ h ↦ by omega), Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have h1 : (0 : ℝ) < 2 * (j : ℝ) := by positivity
    have h2 : (2 : ℝ) * (j : ℝ) ≤ 2 * ((j + 1 : ℕ) : ℝ) - 1 := by push_cast; linarith
    calc (1 : ℝ) / (2 * ((j + 1 : ℕ) : ℝ) - 1) ≤ 1 / (2 * (j : ℝ)) :=
          one_div_le_one_div_of_le h1 h2
      _ = (1 / 2 : ℝ) * ((1 : ℝ) / (j : ℝ)) := by ring
  have hharm : ∑ j ∈ Finset.Icc 1 (n - 1), (1 : ℝ) / j = (harmonic (n - 1) : ℝ) := by
    rw [harmonic_eq_sum_Icc, Rat.cast_sum]; simp [one_div]
  have hlog_le : Real.log ((n - 1 : ℕ) : ℝ) ≤ Real.log n :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < n - 1))
      (by exact_mod_cast (by omega : n - 1 ≤ n))
  rw [hsplit]; linarith [hbound, hharm, harmonic_le_one_add_log (n - 1), hlog_le]

/-- Upper bound on the variance of the cycle count of $\Gamma_2(n)$:
$\mathrm{Var}[\kappa(\Gamma_2(n))] \le \sum_{i=1}^n \frac{1}{2i - 1}$. -/
theorem variance_componentCount_bipartite2RegProb_le (n : ℕ) :
    ProbabilityTheory.variance
        (fun π ↦ ((bipartite2RegGraph π).componentCount : ℝ)) (bipartite2RegProb n) ≤
      ∑ i ∈ Finset.Icc 1 n, (1 : ℝ) / (2 * i - 1) := by
  rw [ProbabilityTheory.variance_eq_sub MemLp.of_discrete]
  change (∫ π, ((bipartite2RegGraph π).componentCount : ℝ) ^ 2 ∂bipartite2RegProb n) -
      (∫ π, ((bipartite2RegGraph π).componentCount : ℝ) ∂bipartite2RegProb n) ^ 2 ≤ _
  rw [integral_componentCount_bipartite2RegProb,
    bipartite2RegProb_moment_eq n (fun k ↦ (k : ℝ) ^ 2),
    (sum_orbitCount_fpfi n (by simp [mul_comm] : Fintype.card (Fin n × Fin 2) = 2 * n)
      (flipLeft n)).2]
  have hp : (ProbabilityTheory.ConfigurationModel.pairingCount n : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ProbabilityTheory.ConfigurationModel.pairingCount_pos n).ne'
  rw [← mul_assoc, inv_mul_cancel₀ hp, one_mul]
  linarith [Finset.sum_le_sum fun i (_ : i ∈ Finset.Icc 1 n) ↦
    sub_le_self ((1 : ℝ) / (2 * i - 1)) (sq_nonneg ((1 : ℝ) / (2 * i - 1)))]

/-- Complement identity for finite probability measures:
$1 - \mu\{f \le t\} = \mu\{t < f\}$. -/
theorem measureReal_compl_lt {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → ℝ) (t : ℝ) :
    1 - μ.real {ω | f ω ≤ t} = μ.real {ω | t < f ω} := by
  have hc : {ω | t < f ω} = {ω | f ω ≤ t}ᶜ := by ext ω; simp [not_le]
  rw [hc, measureReal_compl (Set.Finite.measurableSet (Set.toFinite _)), measureReal_def,
    measureReal_def, measure_univ, ENNReal.toReal_one]

/-- **Lemma 3**: with high probability, $\Gamma_2(n)$ has at most
$(\log n)^2$ cycles. -/
theorem gamma2_componentCount_le_log_sq_whp :
    Whp (fun n ↦ (bipartite2RegProb n).real
      {π | ((bipartite2RegGraph π).componentCount : ℝ) ≤ (Real.log n) ^ 2}) := by
  apply Whp.of_one_sub_tendsto_zero
  have hlog : Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hinv : Filter.Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ))⁻¹) Filter.atTop (nhds 0) :=
    hlog.inv_tendsto_atTop
  have hbound_lim : Filter.Tendsto
      (fun n : ℕ ↦ ((1 / 2 : ℝ) * Real.log n + 2) / (Real.log n) ^ 2)
      Filter.atTop (nhds 0) := by
    have hrew : (fun n : ℕ ↦ ((1 / 2 : ℝ) * Real.log n + 2) / (Real.log n) ^ 2) =ᶠ[Filter.atTop]
        (fun n : ℕ ↦ (1 / 2 : ℝ) * (Real.log n)⁻¹ + 2 * ((Real.log n)⁻¹) ^ 2) := by
      filter_upwards [hlog.eventually_gt_atTop 1] with n hn
      have hne : Real.log n ≠ 0 := by linarith
      field_simp [hne]
    refine Filter.Tendsto.congr' hrew.symm ?_
    simpa using ((tendsto_const_nhds.mul hinv).add (tendsto_const_nhds.mul (hinv.pow 2)))
  have hle : ∀ᶠ n in Filter.atTop,
      0 ≤ 1 - (bipartite2RegProb n).real
        {π | ((bipartite2RegGraph π).componentCount : ℝ) ≤ (Real.log n) ^ 2} ∧
      1 - (bipartite2RegProb n).real
        {π | ((bipartite2RegGraph π).componentCount : ℝ) ≤ (Real.log n) ^ 2} ≤
        ((1 / 2 : ℝ) * Real.log n + 2) / (Real.log n) ^ 2 := by
    filter_upwards [Filter.eventually_ge_atTop 3, hlog.eventually_gt_atTop 1] with n hn3 hln1
    rw [measureReal_compl_lt]
    refine ⟨measureReal_nonneg, ?_⟩
    let A : Set (Equiv.Perm (Fin n × Fin 2)) :=
      {π | (Real.log n) ^ 2 < ((bipartite2RegGraph π).componentCount : ℝ)}
    have hpos : 0 < (Real.log n) ^ 2 := sq_pos_of_pos (by linarith)
    have hint_le : (Real.log n) ^ 2 * (bipartite2RegProb n).real A ≤
        ∫ π, ((bipartite2RegGraph π).componentCount : ℝ) ∂bipartite2RegProb n := by
      calc (Real.log n) ^ 2 * (bipartite2RegProb n).real A
          = ∫ π, A.indicator (fun _ ↦ (Real.log n) ^ 2) π ∂bipartite2RegProb n := by
            rw [integral_indicator (Set.Finite.measurableSet (Set.toFinite _)),
              setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ π, ((bipartite2RegGraph π).componentCount : ℝ) ∂bipartite2RegProb n := by
            refine integral_mono Integrable.of_finite Integrable.of_finite fun π ↦ ?_
            by_cases hπ : π ∈ A
            · simp only [A, Set.indicator_of_mem hπ]; exact le_of_lt hπ
            · simp only [Set.indicator_of_notMem hπ]; exact Nat.cast_nonneg _
    rw [le_div_iff₀ hpos, mul_comm]
    exact hint_le.trans (integral_componentCount_bipartite2RegProb_le (by omega))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound_lim
    (hle.mono fun _ h ↦ h.1) (hle.mono fun _ h ↦ h.2)

end Papers.arxiv_2210_01327
