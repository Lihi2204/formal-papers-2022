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
public import Papers.arxiv_2210_01327.GammaTwo
public import PaperLib.Probability.Combinatorics.RandomPermutation.Cycles

import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Union of Two Perfect Matchings $M_1 \oplus M_2$ and Non-Contiguity to $\Gamma_2(n)$

Formalization of the random two-matching multigraph $M_1 \oplus M_2$, the harmonic cycle-count
variance bound for uniform permutations, and the Section 2.2 non-contiguity theorem refuting
contiguity between $\Gamma_2(n)$ and $M_1 \oplus M_2$ from Deepak Bal, Alan Frieze, and Paweł
Prałat, *Rainbow spanning trees in randomly coloured $G_{k-out}$* (`arXiv:2210.01327v2`):

- `instMeasurableSpacePermFin`, `instMeasurableSingletonClassPermFin`: discrete
  measurable space instances on `Equiv.Perm (Fin n)`.
- `sumTwoMatchingsGraph`, `sumTwoMatchingsProb`,
  `componentCount_sumTwoMatchingsGraph`, `map_sumTwoMatchingsProb`:
  $M_1 \oplus M_2$ model, component count
  $\kappa(M_1 \oplus M_2) = \mathrm{totalCycleCount}(\sigma_2^{-1}\sigma_1)$,
  and pushforward to `Equiv.Perm.uniformMeasure (Fin n)`.
- `variance_totalCycleCount_uniformMeasure_le`: upper bound
  $\mathrm{Var}[\mathrm{totalCycleCount}] \le H_{|\alpha|}$ for any finite type `α`.
- `section2_2_not_contiguous`: $\Gamma_2(n)$ has $\le \frac{3}{4}\log n$ cycles whp,
  $M_1 \oplus M_2$ has $\le \frac{3}{4}\log n$ cycles with probability $\to 0$, and no constant
  likelihood-ratio bound `P_n ≤ C · Q_n` holds eventually in either direction.

## Source correspondence

- `Rkout.tex`: Section 2.2 (lines 278–288).

## Formalization Notes

- Section 2.2: the configuration-model bipartite $2$-regular multigraph $\Gamma_2$ is not
  contiguous to the union $M_1 \oplus M_2$ of two independent random perfect matchings (their
  cycle counts concentrate around $\frac{1}{2}\log n$ and $\log n$ respectively).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace Papers.arxiv_2210_01327

open Graph
open scoped Papers.arxiv_2210_01327

/-- Discrete measurable space on `Equiv.Perm (Fin n)`. -/
scoped instance instMeasurableSpacePermFin (n : ℕ) : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤

/-- Singleton measurability on `Equiv.Perm (Fin n)`. -/
scoped instance instMeasurableSingletonClassPermFin (n : ℕ) :
    MeasurableSingletonClass (Equiv.Perm (Fin n)) :=
  ⟨fun _ ↦ trivial⟩

/-- The union $M_1 \oplus M_2$ of two perfect matchings `σ₁, σ₂ : Equiv.Perm (Fin n)` on
`Fin n ⊕ Fin n`, where edge `(v, 0)` links `Sum.inl v` to `Sum.inr (σ₁ v)` and edge `(v, 1)`
links `Sum.inl v` to `Sum.inr (σ₂ v)`. -/
def sumTwoMatchingsGraph {n : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin n)) :
    Graph (Fin n ⊕ Fin n) (Fin n × Fin 2) where
  vertexSet := Set.univ
  IsLink e x y :=
    (x = Sum.inl e.1 ∧ y = Sum.inr (if e.2 = 0 then σ₁ e.1 else σ₂ e.1)) ∨
      (y = Sum.inl e.1 ∧ x = Sum.inr (if e.2 = 0 then σ₁ e.1 else σ₂ e.1))
  isLink_symm _ _ := ⟨fun _ _ h ↦ h.symm⟩
  eq_or_eq_of_isLink_of_isLink e x y x' y' h₁ h₂ := by
    rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h₂ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl h1.symm
    · exact Or.inr h1.symm
    · exact Or.inr h2.symm
    · exact Or.inl h2.symm
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

/-- Unfolding of `IsLink` in `sumTwoMatchingsGraph σ₁ σ₂`. -/
@[simp]
theorem sumTwoMatchingsGraph_isLink {n : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin n))
    (e : Fin n × Fin 2) (x y : Fin n ⊕ Fin n) :
    (sumTwoMatchingsGraph σ₁ σ₂).IsLink e x y ↔
      (x = Sum.inl e.1 ∧ y = Sum.inr (if e.2 = 0 then σ₁ e.1 else σ₂ e.1)) ∨
        (y = Sum.inl e.1 ∧ x = Sum.inr (if e.2 = 0 then σ₁ e.1 else σ₂ e.1)) :=
  Iff.rfl

/-- Vertex set of `sumTwoMatchingsGraph σ₁ σ₂` is `Set.univ`. -/
@[simp]
theorem vertexSet_sumTwoMatchingsGraph {n : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin n)) :
    V(sumTwoMatchingsGraph σ₁ σ₂) = Set.univ := rfl

/-- Edge set of `sumTwoMatchingsGraph σ₁ σ₂` is `Set.univ`. -/
@[simp]
theorem edgeSet_sumTwoMatchingsGraph {n : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin n)) :
    E(sumTwoMatchingsGraph σ₁ σ₂) = Set.univ := by
  ext e; simp only [Set.mem_univ, iff_true]
  exact ⟨Sum.inl e.1, Sum.inr _, (sumTwoMatchingsGraph_isLink σ₁ σ₂ e _ _).mpr (Or.inl ⟨rfl, rfl⟩)⟩

/-- Uniform probability measure on `Equiv.Perm (Fin n) × Equiv.Perm (Fin n)` defining
$M_1 \oplus M_2$. -/
noncomputable def sumTwoMatchingsProb (n : ℕ) :
    Measure (Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) :=
  ProbabilityTheory.uniformOn Set.univ

/-- Definitional unfolding of `sumTwoMatchingsProb n`. -/
theorem sumTwoMatchingsProb_def (n : ℕ) :
    sumTwoMatchingsProb n = ProbabilityTheory.uniformOn Set.univ := rfl

/-- `sumTwoMatchingsProb n` is a probability measure for all `n : ℕ`. -/
instance instIsProbabilityMeasureSumTwoMatchingsProb (n : ℕ) :
    IsProbabilityMeasure (sumTwoMatchingsProb n) :=
  ProbabilityTheory.isProbabilityMeasure_uniformOn (Set.toFinite _) Set.univ_nonempty

private lemma sameCycle_lift {α β : Type*} (σ : Equiv.Perm α) (f : α → β)
    (hstep : ∀ u, f (σ u) = f u) : ∀ a b, σ.SameCycle a b → f a = f b := by
  rintro a b ⟨k, rfl⟩
  have hstep_inv (u : α) : f (σ⁻¹ u) = f u := by simpa using (hstep (σ⁻¹ u)).symm
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih => rw [add_comm (k : ℤ) 1, zpow_add, zpow_one, Equiv.Perm.mul_apply, ih, hstep]
  | pred k ih =>
    rw [show (- (k : ℤ) - 1) = -1 + - (k : ℤ) by ring, zpow_add, zpow_neg_one,
      Equiv.Perm.mul_apply, hstep_inv, ih]

/-- Connected-component count of `sumTwoMatchingsGraph σ₁ σ₂` equals
`(σ₂⁻¹ * σ₁).totalCycleCount`. -/
theorem componentCount_sumTwoMatchingsGraph {n : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin n)) :
    (sumTwoMatchingsGraph σ₁ σ₂).componentCount = (σ₂⁻¹ * σ₁).totalCycleCount := by
  rw [componentCount_eq_natCard_toSimpleGraph, ← Equiv.Perm.natCard_quotient_sameCycle]
  let ρ := σ₂⁻¹ * σ₁
  let S := Equiv.Perm.SameCycle.setoid ρ
  let fVert : V(sumTwoMatchingsGraph σ₁ σ₂) → Quotient S := fun x ↦
    match x.1 with | Sum.inl v => Quotient.mk S v | Sum.inr u => Quotient.mk S (σ₂⁻¹ u)
  have hfVert : ∀ u v : V(sumTwoMatchingsGraph σ₁ σ₂),
      (sumTwoMatchingsGraph σ₁ σ₂).toSimpleGraph.Adj u v → fVert u = fVert v := by
    intro u v hadj; rw [Graph.toSimpleGraph_adj] at hadj; obtain ⟨_, e, hel⟩ := hadj
    have hlink (a b : Fin n) (he : (sumTwoMatchingsGraph σ₁ σ₂).IsLink e (Sum.inl a) (Sum.inr b)) :
        Quotient.mk S a = Quotient.mk S (σ₂⁻¹ b) := by
      rcases (sumTwoMatchingsGraph_isLink σ₁ σ₂ e _ _).mp he with ⟨ha, hb⟩ | ⟨_, ha⟩
      · have ha' : a = e.1 := Sum.inl.inj ha
        have hb' : b = if e.2 = 0 then σ₁ e.1 else σ₂ e.1 := Sum.inr.inj hb
        have he2 : e.2 = 0 ∨ e.2 = 1 := by obtain ⟨_, e2⟩ := e; fin_cases e2 <;> simp
        rcases he2 with h0 | h1
        · rw [show σ₂⁻¹ b = ρ a by simp [hb', h0, ha', ρ]]; exact Quotient.sound ⟨1, by simp⟩
        · rw [show σ₂⁻¹ b = a by simp [hb', h1, ha']]
      · exact absurd ha (by simp)
    rcases u with ⟨u | u, _⟩ <;> rcases v with ⟨v | v, _⟩
    · rcases (sumTwoMatchingsGraph_isLink σ₁ σ₂ e _ _).mp hel with ⟨_, h⟩ | ⟨_, h⟩ <;>
        exact absurd h (by simp)
    · exact hlink u v hel
    · exact (hlink v u hel.symm).symm
    · rcases (sumTwoMatchingsGraph_isLink σ₁ σ₂ e _ _).mp hel with ⟨h, _⟩ | ⟨h, _⟩ <;>
        exact absurd h (by simp)
  let gVert : Fin n → (sumTwoMatchingsGraph σ₁ σ₂).toSimpleGraph.ConnectedComponent := fun v ↦
    (sumTwoMatchingsGraph σ₁ σ₂).toSimpleGraph.connectedComponentMk ⟨Sum.inl v, Set.mem_univ _⟩
  have hgVert : ∀ v w : Fin n, S.r v w → gVert v = gVert w := sameCycle_lift ρ gVert fun x ↦ by
    apply SimpleGraph.ConnectedComponent.sound; apply Graph.Reachable.toSimpleGraph_reachable
    have h1 := ((sumTwoMatchingsGraph_isLink σ₁ σ₂ (x, 0) (Sum.inl x)
      (Sum.inr (σ₁ x))).mpr (Or.inl ⟨rfl, by simp⟩)).reachable
    have h2 := ((sumTwoMatchingsGraph_isLink σ₁ σ₂ (ρ x, 1) (Sum.inl (ρ x))
      (Sum.inr (σ₁ x))).mpr (Or.inl ⟨rfl, by simp [ρ]⟩)).reachable
    exact h2.trans h1.symm
  refine Nat.card_congr
    { toFun := simpleGraphComponentLift fVert hfVert
      invFun := Quotient.lift gVert hgVert
      left_inv := fun C ↦ C.ind fun x ↦ by
        rcases x with ⟨v | u, _⟩
        · rfl
        · apply SimpleGraph.ConnectedComponent.sound; apply Graph.Reachable.toSimpleGraph_reachable
          exact ((sumTwoMatchingsGraph_isLink σ₁ σ₂ (σ₂⁻¹ u, 1) _ _).mpr
            (Or.inl ⟨rfl, by simp⟩)).reachable
      right_inv := Quotient.ind fun _ ↦ rfl }

/-- Pushing forward `sumTwoMatchingsProb n` along `(σ₁, σ₂) ↦ σ₂⁻¹ * σ₁` yields
`Equiv.Perm.uniformMeasure (Fin n)`. -/
theorem map_sumTwoMatchingsProb (n : ℕ) :
    (sumTwoMatchingsProb n).map
        (fun p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) ↦ p.2⁻¹ * p.1) =
      Equiv.Perm.uniformMeasure (Fin n) := by
  classical
  let φ : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) → Equiv.Perm (Fin n) := fun p ↦ p.2⁻¹ * p.1
  ext A hA; rw [Measure.map_apply (measurable_of_finite _) hA]
  have hreal : ((sumTwoMatchingsProb n) (φ ⁻¹' A)).toReal =
      (Equiv.Perm.uniformMeasure (Fin n) A).toReal := by
    rw [← measureReal_def, ← measureReal_def]
    have hpre : φ ⁻¹' A = ((Finset.univ.filter fun p ↦ φ p ∈ A : Finset _) : Set _) := by ext; simp
    have hA_fin : A = ((Finset.univ.filter fun ρ ↦ ρ ∈ A : Finset _) : Set _) := by ext; simp
    have hcard_pre :
        (Finset.univ.filter fun p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) ↦ φ p ∈ A).card =
          (Finset.univ.filter fun ρ : Equiv.Perm (Fin n) ↦ ρ ∈ A).card *
            Fintype.card (Equiv.Perm (Fin n)) := by
      rw [← Finset.card_univ (α := Equiv.Perm (Fin n)), ← Finset.card_product]
      refine Finset.card_bij (fun p _ ↦ (φ p, p.2))
        (fun p hp ↦ Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _⟩)
        (fun p₁ _ p₂ _ h ↦ Prod.ext (by
          have hp2 : p₁.2 = p₂.2 := (Prod.mk.inj h).2
          have hphi : p₁.2⁻¹ * p₁.1 = p₂.2⁻¹ * p₂.1 := (Prod.mk.inj h).1
          rw [hp2] at hphi; exact mul_left_cancel hphi) (Prod.mk.inj h).2)
        (fun ⟨ρ, σ₂⟩ h ↦ ⟨(σ₂ * ρ, σ₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by simpa [φ] using (Finset.mem_filter.mp (Finset.mem_product.mp h).1).2⟩, by simp [φ]⟩)
    conv_lhs => rw [hpre]
    conv_rhs => rw [hA_fin]
    rw [sumTwoMatchingsProb_def, Finset.uniformOn_univ_real_finset,
      Equiv.Perm.uniformMeasure_real_finset, hcard_pre, Fintype.card_prod, Fintype.card_perm,
      Fintype.card_fin, Nat.cast_mul, Nat.cast_mul]
    exact mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hreal

private def peelPermEquiv {α : Type*} [DecidableEq α] (x₀ : α) :
    Equiv.Perm α ≃ α × Equiv.Perm {z : α // z ≠ x₀} where
  toFun σ := (σ x₀, (Equiv.swap x₀ (σ x₀) * σ).subtypePerm fun z ↦ by
    have hfix : (Equiv.swap x₀ (σ x₀) * σ) x₀ = x₀ := by simp
    exact ⟨fun hz hzx ↦ hz (hzx ▸ hfix), fun hz htz ↦ hz ((Equiv.swap x₀ (σ x₀) * σ).injective
      (htz.trans hfix.symm))⟩)
  invFun p := Equiv.swap x₀ p.1 * Equiv.Perm.ofSubtype p.2
  left_inv σ := by
    ext z; by_cases hz : z = x₀
    · subst hz; simp [Equiv.Perm.ofSubtype_apply_of_not_mem (p := (· ≠ z)) _ (not_not.mpr rfl)]
    · simp [Equiv.Perm.ofSubtype_apply_of_mem (p := (· ≠ x₀)) _ hz]
  right_inv p := by
    rcases p with ⟨y, τ⟩
    have hsx : (Equiv.swap x₀ y * Equiv.Perm.ofSubtype τ) x₀ = y := by
      rw [Equiv.Perm.mul_apply, Equiv.Perm.ofSubtype_apply_of_not_mem (p := (· ≠ x₀)) τ
        (not_not.mpr rfl), Equiv.swap_apply_left]
    refine Prod.ext hsx (Equiv.ext fun ⟨z, hz⟩ ↦ by simp [hsx])

private lemma totalCycleCount_peelPermEquiv {α : Type*} [Fintype α] [DecidableEq α]
    (x₀ : α) (y : α) (τ : Equiv.Perm {z : α // z ≠ x₀}) :
    ((peelPermEquiv x₀).symm (y, τ)).totalCycleCount =
      (if y = x₀ then 1 else 0) + τ.totalCycleCount := by
  let σ := (peelPermEquiv x₀).symm (y, τ)
  have hσ_def : σ = Equiv.swap x₀ y * Equiv.Perm.ofSubtype τ := rfl
  rw [← Equiv.Perm.natCard_quotient_sameCycle, ← Equiv.Perm.natCard_quotient_sameCycle]
  by_cases hy : y = x₀
  · have hσeq : σ = Equiv.Perm.ofSubtype τ := by ext; simp [hσ_def, hy]
    let fwd : α → Unit ⊕ Quotient (Equiv.Perm.SameCycle.setoid τ) := fun z ↦
      if hz : z = x₀ then Sum.inl () else Sum.inr (Quotient.mk _ ⟨z, hz⟩)
    have hfwd := sameCycle_lift σ fwd fun u ↦ by
      rw [hσeq]
      by_cases hu : u = x₀
      · rw [hu, Equiv.Perm.ofSubtype_apply_of_not_mem (p := (· ≠ x₀)) τ (not_not.mpr rfl)]
      · have hu' : Equiv.Perm.ofSubtype τ u ≠ x₀ := by
          rw [Equiv.Perm.ofSubtype_apply_of_mem (p := (· ≠ x₀)) _ hu]; exact (τ ⟨u, hu⟩).2
        simp only [fwd, dite_eq_right hu, dite_eq_right hu']
        exact congrArg Sum.inr (Quotient.sound ⟨-1, Subtype.ext
          (by simp [Equiv.Perm.ofSubtype_apply_of_mem (p := (· ≠ x₀)) _ hu])⟩)
    let bwd : Unit ⊕ Quotient (Equiv.Perm.SameCycle.setoid τ) →
        Quotient (Equiv.Perm.SameCycle.setoid σ) :=
      Sum.elim (fun _ ↦ Quotient.mk _ x₀) (Quotient.lift (fun z ↦ Quotient.mk _ z.1)
        fun a _ ⟨k, hab⟩ ↦ Quotient.sound ⟨k, by
          rw [hσeq, ← map_zpow (Equiv.Perm.ofSubtype (p := (· ≠ x₀))),
            Equiv.Perm.ofSubtype_apply_of_mem (p := (· ≠ x₀)) _ a.2, hab]⟩)
    have heq : Quotient (Equiv.Perm.SameCycle.setoid σ) ≃
        Unit ⊕ Quotient (Equiv.Perm.SameCycle.setoid τ) :=
      { toFun := Quotient.lift fwd hfwd
        invFun := bwd
        left_inv := Quotient.ind fun z ↦ by dsimp [fwd, bwd]; by_cases hz : z = x₀ <;> simp [hz]
        right_inv := fun s ↦ by
          rcases s with ⟨⟩ | C
          · simp [bwd, fwd]
          · induction C using Quotient.ind with | _ z => simp [bwd, fwd, z.2] }
    rw [ite_eq_left hy, Nat.card_congr heq, Nat.card_sum, Nat.card_unique]
  · rw [ite_eq_right hy, zero_add]
    let y' : {z : α // z ≠ x₀} := ⟨y, hy⟩
    let fwd : α → Quotient (Equiv.Perm.SameCycle.setoid τ) := fun z ↦
      if hz : z = x₀ then Quotient.mk _ y' else Quotient.mk _ ⟨z, hz⟩
    have hσx : σ x₀ = y := by
      rw [hσ_def, Equiv.Perm.mul_apply,
        Equiv.Perm.ofSubtype_apply_of_not_mem (p := (· ≠ x₀)) τ (not_not.mpr rfl),
        Equiv.swap_apply_left]
    have hfwd := sameCycle_lift σ fwd fun u ↦ by
      by_cases hu : u = x₀
      · rw [hu]; simp [fwd, hσx, hy, y']
      · have ho : Equiv.Perm.ofSubtype τ u = (τ ⟨u, hu⟩).1 :=
          Equiv.Perm.ofSubtype_apply_of_mem (p := (· ≠ x₀)) τ hu
        by_cases hoy : τ ⟨u, hu⟩ = y'
        · have hσu : σ u = x₀ := by rw [hσ_def, Equiv.Perm.mul_apply, ho, hoy]; simp [y']
          simp only [fwd, dite_eq_left hσu, dite_eq_right hu]
          exact Quotient.sound (by rw [← hoy]; exact ⟨-1, by simp⟩)
        · have hσu : σ u = (τ ⟨u, hu⟩).1 := by
            rw [hσ_def, Equiv.Perm.mul_apply, ho,
              Equiv.swap_apply_of_ne_of_ne (τ ⟨u, hu⟩).2 (fun h ↦ hoy (Subtype.ext h))]
          simp only [fwd, dite_eq_right (hσu ▸ (τ ⟨u, hu⟩).2), dite_eq_right hu]
          exact Quotient.sound ⟨-1, Subtype.ext (by simp [hσu])⟩
    have hbwd_step (u : {z : α // z ≠ x₀}) : σ.SameCycle u.1 (τ u).1 := by
      by_cases huy : τ u = y'
      · have h1 : σ u.1 = x₀ := by
          rw [hσ_def, Equiv.Perm.mul_apply, Equiv.Perm.ofSubtype_apply_of_mem (p := (· ≠ x₀)) τ u.2,
            huy]; simp [y']
        exact ⟨2, by simp only [zpow_ofNat, pow_two, Equiv.Perm.mul_apply, h1, hσx, huy, y']⟩
      · refine ⟨1, ?_⟩
        rw [zpow_one, hσ_def, Equiv.Perm.mul_apply]
        have ho : Equiv.Perm.ofSubtype τ u.1 = (τ u).1 :=
          Equiv.Perm.ofSubtype_apply_of_mem (p := (· ≠ x₀)) τ u.2
        rw [ho, Equiv.swap_apply_of_ne_of_ne (τ u).2 (fun h ↦ huy (Subtype.ext h))]
    have hbwd_pow (a : {z : α // z ≠ x₀}) (k : ℤ) : σ.SameCycle a.1 ((τ ^ k) a).1 := by
      induction k using Int.induction_on with
      | zero => exact Equiv.Perm.SameCycle.refl σ a.1
      | succ k ih =>
        rw [add_comm (k : ℤ) 1, zpow_add, zpow_one, Equiv.Perm.mul_apply]
        exact ih.trans (hbwd_step _)
      | pred k ih =>
        rw [show (- (k : ℤ) - 1) = -1 + - (k : ℤ) by ring, zpow_add, zpow_neg_one,
          Equiv.Perm.mul_apply]
        have hback := hbwd_step (τ⁻¹ ((τ ^ (- (k : ℤ))) a))
        have hinv_id : τ (τ⁻¹ ((τ ^ (- (k : ℤ))) a)) = (τ ^ (- (k : ℤ))) a :=
          Equiv.apply_symm_apply τ _
        rw [hinv_id] at hback; exact ih.trans hback.symm
    let bwd : Quotient (Equiv.Perm.SameCycle.setoid τ) →
        Quotient (Equiv.Perm.SameCycle.setoid σ) :=
      Quotient.lift (fun z ↦ Quotient.mk _ z.1)
        fun a _ ⟨k, hab⟩ ↦ Quotient.sound (hab ▸ hbwd_pow a k)
    have heq : Quotient (Equiv.Perm.SameCycle.setoid σ) ≃
        Quotient (Equiv.Perm.SameCycle.setoid τ) :=
      { toFun := Quotient.lift fwd hfwd
        invFun := bwd
        left_inv := Quotient.ind fun z ↦ by
          dsimp [fwd, bwd]; by_cases hz : z = x₀
          · rw [dite_eq_left hz]; exact Quotient.sound ⟨-1, by rw [hz]; simp [y', ← hσx]⟩
          · simp [hz]
        right_inv := Quotient.ind fun z ↦ by simp [bwd, fwd, z.2] }
    exact Nat.card_congr heq

private lemma variance_totalCycleCount_uniformMeasure_le_aux :
    ∀ (n : ℕ) {α : Type*} [Fintype α] [DecidableEq α]
      [MeasurableSpace (Equiv.Perm α)] [MeasurableSingletonClass (Equiv.Perm α)],
      Fintype.card α = n →
      ProbabilityTheory.variance (fun σ : Equiv.Perm α ↦ (σ.totalCycleCount : ℝ))
        (Equiv.Perm.uniformMeasure α) ≤ (harmonic n : ℝ) := by
  intro n; induction n with
  | zero =>
    intro α _ _ _ _ hcard
    have hempty : IsEmpty α := Fintype.card_eq_zero_iff.mp hcard
    have hsub : Subsingleton (Equiv.Perm α) := inferInstance
    rw [ProbabilityTheory.variance_eq_sub MemLp.of_discrete]
    have hconst : ∀ σ : Equiv.Perm α, (σ.totalCycleCount : ℝ) = 0 := fun σ ↦ by
      rw [Subsingleton.elim σ 1, Equiv.Perm.totalCycleCount_one, hcard]; simp
    simp [hconst]
  | succ n ih =>
    intro α _ _ _ _ hcard
    obtain ⟨x₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card α)
    let α' := {z : α // z ≠ x₀}
    let _ : MeasurableSpace (Equiv.Perm α') := ⊤
    let _ : MeasurableSingletonClass (Equiv.Perm α') := ⟨fun _ ↦ trivial⟩
    have hcard' : Fintype.card α' = n := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcard, Nat.add_sub_cancel]
    have hvar' := ih (α := α') hcard'
    rw [ProbabilityTheory.variance_eq_sub MemLp.of_discrete] at hvar' ⊢
    change (∫ σ, ((σ.totalCycleCount : ℝ)) ^ 2 ∂Equiv.Perm.uniformMeasure α) -
        (∫ σ, (σ.totalCycleCount : ℝ) ∂Equiv.Perm.uniformMeasure α) ^ 2 ≤ _
    change (∫ τ, ((τ.totalCycleCount : ℝ)) ^ 2 ∂Equiv.Perm.uniformMeasure α') -
        (∫ τ, (τ.totalCycleCount : ℝ) ∂Equiv.Perm.uniformMeasure α') ^ 2 ≤ _ at hvar'
    simp only [Equiv.Perm.integral_uniformMeasure, smul_eq_mul, hcard, hcard'] at hvar' ⊢
    let S₁ : ℝ := ∑ τ : Equiv.Perm α', (τ.totalCycleCount : ℝ)
    let S₂ : ℝ := ∑ τ : Equiv.Perm α', (τ.totalCycleCount : ℝ) ^ 2
    have hsum1 : ∑ σ : Equiv.Perm α, (σ.totalCycleCount : ℝ) =
        (n.factorial : ℝ) + ((n + 1 : ℕ) : ℝ) * S₁ := by
      rw [← (peelPermEquiv x₀).symm.sum_comp, Fintype.sum_prod_type]
      have hrow (y : α) : ∑ τ : Equiv.Perm α',
          (((if y = x₀ then 1 else 0) + τ.totalCycleCount : ℕ) : ℝ) =
          (if y = x₀ then (n.factorial : ℝ) else 0) + S₁ := by
        simp_rw [Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Finset.sum_add_distrib,
          Finset.sum_const, Finset.card_univ, Fintype.card_perm, hcard', nsmul_eq_mul]
        by_cases hy : y = x₀ <;> simp [hy, S₁]
      simp_rw [totalCycleCount_peelPermEquiv]
      rw [Finset.sum_congr rfl fun y _ ↦ hrow y, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, hcard, nsmul_eq_mul, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
    have hsum2 : ∑ σ : Equiv.Perm α, (σ.totalCycleCount : ℝ) ^ 2 =
        (n.factorial : ℝ) + 2 * S₁ + ((n + 1 : ℕ) : ℝ) * S₂ := by
      rw [← (peelPermEquiv x₀).symm.sum_comp, Fintype.sum_prod_type]
      have hterm (y : α) (τ : Equiv.Perm α') :
          (((if y = x₀ then 1 else 0) + τ.totalCycleCount : ℕ) : ℝ) ^ 2 =
            (if y = x₀ then (1 : ℝ) else 0) +
              2 * (if y = x₀ then (1 : ℝ) else 0) * (τ.totalCycleCount : ℝ) +
              (τ.totalCycleCount : ℝ) ^ 2 := by
        push_cast; split_ifs <;> ring
      have hrow (y : α) : ∑ τ : Equiv.Perm α',
          (((if y = x₀ then 1 else 0) + τ.totalCycleCount : ℕ) : ℝ) ^ 2 =
          (if y = x₀ then (n.factorial : ℝ) + 2 * S₁ else 0) + S₂ := by
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_univ, Fintype.card_perm, hcard', nsmul_eq_mul]
        by_cases hy : y = x₀ <;> simp [hy, S₁, S₂, add_assoc]
      simp_rw [totalCycleCount_peelPermEquiv]
      rw [Finset.sum_congr rfl fun y _ ↦ hrow y, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, hcard, nsmul_eq_mul, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
    rw [hsum1, hsum2, Nat.factorial_succ, Nat.cast_mul, harmonic_succ, Rat.cast_add, Rat.cast_inv,
      Rat.cast_natCast]
    have hF : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hN : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hdiff :
        ((((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ))⁻¹ *
            ((n.factorial : ℝ) + 2 * S₁ + ((n + 1 : ℕ) : ℝ) * S₂) -
          ((((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ))⁻¹ *
            ((n.factorial : ℝ) + ((n + 1 : ℕ) : ℝ) * S₁)) ^ 2) =
        (((n + 1 : ℕ) : ℝ)⁻¹ - (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹) +
          ((n.factorial : ℝ)⁻¹ * S₂ - ((n.factorial : ℝ)⁻¹ * S₁) ^ 2) := by
      field_simp [hF, hN]; ring
    rw [hdiff]
    linarith [inv_nonneg.mpr (sq_nonneg ((n + 1 : ℕ) : ℝ)), hvar']

/-- Variance of `totalCycleCount` under `Equiv.Perm.uniformMeasure α` is bounded above by the
harmonic number $H_{|\alpha|}$. -/
theorem variance_totalCycleCount_uniformMeasure_le (α : Type*) [Fintype α] [DecidableEq α]
    [MeasurableSpace (Equiv.Perm α)] [MeasurableSingletonClass (Equiv.Perm α)] :
    ProbabilityTheory.variance (fun σ : Equiv.Perm α ↦ (σ.totalCycleCount : ℝ))
      (Equiv.Perm.uniformMeasure α) ≤ (harmonic (Fintype.card α) : ℝ) :=
  variance_totalCycleCount_uniformMeasure_le_aux (Fintype.card α) rfl

private lemma chebyshev_abs_ge_le {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → ℝ} {A : Set Ω} {c : ℝ} (hc : 0 < c) (hsub : A ⊆ {ω | c ≤ |X ω - ∫ ω', X ω' ∂μ|}) :
    μ.real A ≤ ProbabilityTheory.variance X μ / c ^ 2 := by
  have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq (μ := μ) (X := X) MemLp.of_discrete hc
  have hreal : μ.real {ω | c ≤ |X ω - ∫ ω', X ω' ∂μ|} ≤ ProbabilityTheory.variance X μ / c ^ 2 := by
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal (div_nonneg (ProbabilityTheory.variance_nonneg _ _)
      (sq_nonneg _)) hcheb
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans hreal

private lemma tendsto_log_div_sq_zero (a b c d : ℝ) (hc : c ≠ 0) :
    Filter.Tendsto (fun n : ℕ ↦ (a * Real.log n + b) / (c * Real.log n - d) ^ 2)
      Filter.atTop (nhds 0) := by
  have hlog : Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hinv : Filter.Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ))⁻¹) Filter.atTop (nhds 0) :=
    hlog.inv_tendsto_atTop
  have hrew : (fun n : ℕ ↦ (a * Real.log n + b) / (c * Real.log n - d) ^ 2) =ᶠ[Filter.atTop]
      (fun n : ℕ ↦ (a * (Real.log n)⁻¹ + b * ((Real.log n)⁻¹) ^ 2) /
        (c - d * (Real.log n)⁻¹) ^ 2) := by
    filter_upwards [hlog.eventually_gt_atTop (|d| / |c| + 1)] with n hn
    have hne : Real.log n ≠ 0 := by
      have : 0 < |d| / |c| + 1 := by positivity
      linarith
    field_simp [hne]
  refine Filter.Tendsto.congr' hrew.symm ?_
  have hnum := (tendsto_const_nhds (x := a) |>.mul hinv).add
    (tendsto_const_nhds (x := b) |>.mul (hinv.pow 2))
  have hden := ((tendsto_const_nhds (x := c)).sub (tendsto_const_nhds (x := d) |>.mul hinv)).pow 2
  simpa [Pi.div_def] using hnum.div hden (by simp [hc])

/-- **Non-contiguity of $\Gamma_2$ and $M_1 \oplus M_2$** (Section 2.2):
under `bipartite2RegProb n`, the cycle count is at most $\frac{3}{4} \log n$ with high
probability, whereas under `sumTwoMatchingsProb n` the same event has probability tending to `0`.
Consequently, no constant likelihood-ratio bound `P_n ≤ C · Q_n` holds eventually in either
direction. -/
theorem section2_2_not_contiguous :
    Whp (fun n ↦ (bipartite2RegProb n).real
      {π | ((bipartite2RegGraph π).componentCount : ℝ) ≤ 3 / 4 * Real.log n}) ∧
    Filter.Tendsto (fun n ↦ (sumTwoMatchingsProb n).real
      {p | ((sumTwoMatchingsGraph p.1 p.2).componentCount : ℝ) ≤ 3 / 4 * Real.log n})
      Filter.atTop (nhds 0) ∧
    (¬ ∃ C : ℝ, ∀ᶠ n in Filter.atTop,
      (bipartite2RegProb n).real
          {π | ((bipartite2RegGraph π).componentCount : ℝ) ≤ 3 / 4 * Real.log n} ≤
        C * (sumTwoMatchingsProb n).real
          {p | ((sumTwoMatchingsGraph p.1 p.2).componentCount : ℝ) ≤ 3 / 4 * Real.log n}) ∧
    (¬ ∃ C : ℝ, ∀ᶠ n in Filter.atTop,
      (sumTwoMatchingsProb n).real
          {p | 3 / 4 * Real.log n < ((sumTwoMatchingsGraph p.1 p.2).componentCount : ℝ)} ≤
        C * (bipartite2RegProb n).real
          {π | 3 / 4 * Real.log n < ((bipartite2RegGraph π).componentCount : ℝ)}) := by
  have hlog : Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hwhp : Whp (fun n ↦ (bipartite2RegProb n).real
      {π | ((bipartite2RegGraph π).componentCount : ℝ) ≤ 3 / 4 * Real.log n}) := by
    apply Whp.of_one_sub_tendsto_zero
    have hle : ∀ᶠ n in Filter.atTop,
        0 ≤ 1 - (bipartite2RegProb n).real
          {π | ((bipartite2RegGraph π).componentCount : ℝ) ≤ 3 / 4 * Real.log n} ∧
        1 - (bipartite2RegProb n).real
          {π | ((bipartite2RegGraph π).componentCount : ℝ) ≤ 3 / 4 * Real.log n} ≤
          ((1 / 2 : ℝ) * Real.log n + 2) / ((1 / 4 : ℝ) * Real.log n - 2) ^ 2 := by
      filter_upwards [Filter.eventually_ge_atTop 1, hlog.eventually_gt_atTop 12] with n hn1 hln
      rw [measureReal_compl_lt]
      refine ⟨measureReal_nonneg, ?_⟩
      let X : Equiv.Perm (Fin n × Fin 2) → ℝ := fun π ↦ ((bipartite2RegGraph π).componentCount : ℝ)
      let c : ℝ := (1 / 4 : ℝ) * Real.log n - 2
      have hμ : ∫ π, X π ∂bipartite2RegProb n ≤ (1 / 2 : ℝ) * Real.log n + 2 :=
        integral_componentCount_bipartite2RegProb_le hn1
      have hsub : {π | 3 / 4 * Real.log n < X π} ⊆
          {π | c ≤ |X π - ∫ π', X π' ∂bipartite2RegProb n|} := fun π hπ ↦ by
        simp only [Set.mem_ofPred_eq] at hπ ⊢
        exact (show c ≤ X π - ∫ π', X π' ∂bipartite2RegProb n by dsimp [c]; linarith).trans
          (le_abs_self _)
      have hvar_le :
          ProbabilityTheory.variance X (bipartite2RegProb n) ≤ (1 / 2 : ℝ) * Real.log n + 2 :=
        (variance_componentCount_bipartite2RegProb_le n).trans
          ((integral_componentCount_bipartite2RegProb n).symm ▸ hμ)
      exact (chebyshev_abs_ge_le (bipartite2RegProb n) (by dsimp [c]; linarith) hsub).trans
        (div_le_div_of_nonneg_right hvar_le (sq_nonneg _))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_log_div_sq_zero (1 / 2) 2 (1 / 4) 2 (by norm_num))
      (hle.mono fun _ h ↦ h.1) (hle.mono fun _ h ↦ h.2)
  have ht0 : Filter.Tendsto (fun n ↦ (sumTwoMatchingsProb n).real
      {p | ((sumTwoMatchingsGraph p.1 p.2).componentCount : ℝ) ≤ 3 / 4 * Real.log n})
      Filter.atTop (nhds 0) := by
    have hle : ∀ᶠ n in Filter.atTop,
        0 ≤ (sumTwoMatchingsProb n).real
          {p | ((sumTwoMatchingsGraph p.1 p.2).componentCount : ℝ) ≤ 3 / 4 * Real.log n} ∧
        (sumTwoMatchingsProb n).real
          {p | ((sumTwoMatchingsGraph p.1 p.2).componentCount : ℝ) ≤ 3 / 4 * Real.log n} ≤
          (1 * Real.log (n : ℝ) + 1) / ((1 / 4 : ℝ) * Real.log n - 0) ^ 2 := by
      filter_upwards [Filter.eventually_ge_atTop 2, hlog.eventually_gt_atTop 0] with n hn2 hln
      refine ⟨measureReal_nonneg, ?_⟩
      let φ : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) → Equiv.Perm (Fin n) := fun p ↦ p.2⁻¹ * p.1
      let Y : Equiv.Perm (Fin n) → ℝ := fun σ ↦ (σ.totalCycleCount : ℝ)
      have hmap :
          (sumTwoMatchingsProb n).real
              {p | ((sumTwoMatchingsGraph p.1 p.2).componentCount : ℝ) ≤ 3 / 4 * Real.log n} =
            (Equiv.Perm.uniformMeasure (Fin n)).real {σ | Y σ ≤ 3 / 4 * Real.log n} := by
        have hpre : {p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) |
            ((sumTwoMatchingsGraph p.1 p.2).componentCount : ℝ) ≤ 3 / 4 * Real.log n} =
            φ ⁻¹' {σ | Y σ ≤ 3 / 4 * Real.log n} := by
          ext p; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Y, φ,
            componentCount_sumTwoMatchingsGraph]
        rw [hpre, measureReal_def, ← Measure.map_apply (measurable_of_finite _)
          (Set.Finite.measurableSet (Set.toFinite _)), map_sumTwoMatchingsProb n, ← measureReal_def]
      rw [hmap, sub_zero, one_mul]
      let c : ℝ := (1 / 4 : ℝ) * Real.log n
      have hμ : Real.log n ≤ ∫ σ, Y σ ∂Equiv.Perm.uniformMeasure (Fin n) := by
        have h1 : Real.log (n : ℝ) ≤ Real.log ((n : ℝ) + 1) :=
          Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) (by linarith)
        have h2 : Real.log ((n : ℝ) + 1) ≤ ∫ σ, Y σ ∂Equiv.Perm.uniformMeasure (Fin n) := by
          simpa [Fintype.card_fin] using
            (Equiv.Perm.log_add_one_le_integral_totalCycleCount_uniformMeasure (α := Fin n))
        exact h1.trans h2
      have hsub : {σ | Y σ ≤ 3 / 4 * Real.log n} ⊆
          {σ | c ≤ |Y σ - ∫ σ', Y σ' ∂Equiv.Perm.uniformMeasure (Fin n)|} := fun σ hσ ↦ by
        simp only [Set.mem_ofPred_eq] at hσ ⊢
        have h1 : c ≤ (∫ σ', Y σ' ∂Equiv.Perm.uniformMeasure (Fin n)) - Y σ := by
          dsimp [c]; linarith
        linarith [neg_le_abs (Y σ - ∫ σ', Y σ' ∂Equiv.Perm.uniformMeasure (Fin n))]
      have hvar_le :
          ProbabilityTheory.variance Y (Equiv.Perm.uniformMeasure (Fin n)) ≤ Real.log n + 1 := by
        have hv : ProbabilityTheory.variance Y (Equiv.Perm.uniformMeasure (Fin n)) ≤
            (harmonic n : ℝ) := by
          simpa [Fintype.card_fin] using (variance_totalCycleCount_uniformMeasure_le (Fin n))
        linarith [hv, harmonic_le_one_add_log n]
      exact (chebyshev_abs_ge_le (Equiv.Perm.uniformMeasure (Fin n)) (by dsimp [c]; linarith)
        hsub).trans (div_le_div_of_nonneg_right hvar_le (sq_nonneg _))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_log_div_sq_zero 1 1 (1 / 4) 0 (by norm_num))
      (hle.mono fun _ h ↦ h.1) (hle.mono fun _ h ↦ h.2)
  refine ⟨hwhp, ht0, ?_, ?_⟩
  · rintro ⟨C, hC⟩
    have hlimC : Filter.Tendsto (fun n ↦ C * (sumTwoMatchingsProb n).real
        {p | ((sumTwoMatchingsGraph p.1 p.2).componentCount : ℝ) ≤ 3 / 4 * Real.log n})
        Filter.atTop (nhds 0) := by simpa using tendsto_const_nhds.mul ht0
    linarith [le_of_tendsto_of_tendsto hwhp hlimC hC]
  · rintro ⟨C, hC⟩
    have hq1 : Filter.Tendsto (fun n ↦ (bipartite2RegProb n).real
        {π | 3 / 4 * Real.log n < ((bipartite2RegGraph π).componentCount : ℝ)})
        Filter.atTop (nhds 0) := by
      have hrew : (fun n ↦ (bipartite2RegProb n).real
          {π | 3 / 4 * Real.log n < ((bipartite2RegGraph π).componentCount : ℝ)}) =
          (fun n ↦ 1 - (bipartite2RegProb n).real
            {π | ((bipartite2RegGraph π).componentCount : ℝ) ≤ 3 / 4 * Real.log n}) := by
        ext n; exact (measureReal_compl_lt (bipartite2RegProb n) _ _).symm
      rw [hrew]; simpa using tendsto_const_nhds (x := (1 : ℝ)) |>.sub hwhp
    have hq2 : Filter.Tendsto (fun n ↦ (sumTwoMatchingsProb n).real
        {p | 3 / 4 * Real.log n < ((sumTwoMatchingsGraph p.1 p.2).componentCount : ℝ)})
        Filter.atTop (nhds 1) := by
      have hrew : (fun n ↦ (sumTwoMatchingsProb n).real
          {p | 3 / 4 * Real.log n < ((sumTwoMatchingsGraph p.1 p.2).componentCount : ℝ)}) =
          (fun n ↦ 1 - (sumTwoMatchingsProb n).real
            {p | ((sumTwoMatchingsGraph p.1 p.2).componentCount : ℝ) ≤ 3 / 4 * Real.log n}) := by
        ext n; exact (measureReal_compl_lt (sumTwoMatchingsProb n) _ _).symm
      rw [hrew]; simpa using tendsto_const_nhds (x := (1 : ℝ)) |>.sub ht0
    have hlimC : Filter.Tendsto (fun n ↦ C * (bipartite2RegProb n).real
        {π | 3 / 4 * Real.log n < ((bipartite2RegGraph π).componentCount : ℝ)})
        Filter.atTop (nhds 0) := by simpa using tendsto_const_nhds.mul hq1
    linarith [le_of_tendsto_of_tendsto hq2 hlimC hC]

end Papers.arxiv_2210_01327
