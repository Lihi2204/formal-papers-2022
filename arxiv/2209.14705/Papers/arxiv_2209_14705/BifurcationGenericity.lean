module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicola Vassena, "Structural conditions for
   saddle-node bifurcations in chemical reaction networks", arXiv:2209.14705,
   https://arxiv.org/abs/2209.14705v2, DOI: https://doi.org/10.1137/22M1527933. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_14705.BifurcationTheorem

import PaperLib.LinearAlgebra.Charpoly.Algebraic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import TauCeti.Analysis.Polynomial.ContinuityOfRoots.Basic

/-!
# Openness and Density of Saddle-Node Bifurcations

This module formalizes the genericity part of the saddle-node bifurcation theorem
(`arXiv:2209.14705`) for `C^∞` one-parameter families of vector fields on `M → ℝ` admitting an
equilibrium `(x₀, λ₀)` with a zero eigenvalue:

- `HasEquilibriumZeroEig`: `C^∞` one-parameter family `g` with `g x₀ lam₀ = 0` and
  `det D_x g(x₀, lam₀) = 0`.
- `IsSaddleNodeFamily`: `HasEquilibriumZeroEig` together with `(SN1)`, `(SN2)`, and `(SN3)`.
- `isOpen_saddleNode_C2_jet` and `isOpen_saddleNode_C2_uniform`: openness of `(SN1)–(SN3)` (with
  the same negative-real-part eigenvalue count `κ`) in `C^2`-jet and uniform `C^2` neighborhoods
  within the class of `C^∞` families having an equilibrium with zero eigenvalue at `(x₀, λ₀)`.
- `exists_saddleNode_perturbation_arbitrarily_close`: local `C^∞` density — any `C^∞` family `g`
  having an equilibrium with zero eigenvalue at `(x₀, λ₀)` can be perturbed arbitrarily closely in
  `C^k` (for every `k : ℕ`), with perturbation supported inside any prescribed open neighborhood
  `U` of `(x₀, λ₀)`, to a family satisfying `(SN1)–(SN3)`.

All results are proved under standard Lean axioms.
-/

public section

open Filter Metric NormedSpace Polynomial Set Topology
open scoped ContDiff Matrix

namespace Papers.arxiv_2209_14705

section Definitions

variable {M : Type*} [Fintype M] [DecidableEq M]

/-- A `C^∞` one-parameter family of vector fields `g : (M → ℝ) → ℝ → (M → ℝ)` having an
equilibrium at `(x₀, lam₀)` whose spatial Jacobian has a zero eigenvalue. -/
@[expose] def HasEquilibriumZeroEig (x₀ : M → ℝ) (lam₀ : ℝ)
    (g : (M → ℝ) → ℝ → (M → ℝ)) : Prop :=
  ContDiff ℝ ∞ (Function.uncurry g) ∧ g x₀ lam₀ = 0 ∧ (spatialJacobian g x₀ lam₀).det = 0

/-- Definitional unfolding of `HasEquilibriumZeroEig`. -/
theorem hasEquilibriumZeroEig_def (x₀ : M → ℝ) (lam₀ : ℝ) (g : (M → ℝ) → ℝ → (M → ℝ)) :
    HasEquilibriumZeroEig x₀ lam₀ g =
      (ContDiff ℝ ∞ (Function.uncurry g) ∧ g x₀ lam₀ = 0 ∧
        (spatialJacobian g x₀ lam₀).det = 0) := rfl

/-- Characterization of `HasEquilibriumZeroEig`. -/
@[simp, grind =] theorem hasEquilibriumZeroEig_iff {x₀ : M → ℝ} {lam₀ : ℝ}
    {g : (M → ℝ) → ℝ → (M → ℝ)} :
    HasEquilibriumZeroEig x₀ lam₀ g ↔
      ContDiff ℝ ∞ (Function.uncurry g) ∧ g x₀ lam₀ = 0 ∧
        (spatialJacobian g x₀ lam₀).det = 0 := Iff.rfl

/-- A `C^∞` one-parameter family `g` undergoing a nondegenerate saddle-node bifurcation at
`(x₀, lam₀)` satisfying `(SN1)–(SN3)`. -/
@[expose] def IsSaddleNodeFamily (x₀ : M → ℝ) (lam₀ : ℝ)
    (g : (M → ℝ) → ℝ → (M → ℝ)) : Prop :=
  HasEquilibriumZeroEig x₀ lam₀ g ∧
    ∃ κ v w, IsSN1 (spatialJacobian g x₀ lam₀) κ v w ∧
      IsSN2 g x₀ lam₀ w ∧ IsSN3 g x₀ lam₀ v w

/-- Definitional unfolding of `IsSaddleNodeFamily`. -/
theorem isSaddleNodeFamily_def (x₀ : M → ℝ) (lam₀ : ℝ) (g : (M → ℝ) → ℝ → (M → ℝ)) :
    IsSaddleNodeFamily x₀ lam₀ g =
      (HasEquilibriumZeroEig x₀ lam₀ g ∧
        ∃ κ v w, IsSN1 (spatialJacobian g x₀ lam₀) κ v w ∧
          IsSN2 g x₀ lam₀ w ∧ IsSN3 g x₀ lam₀ v w) := rfl

/-- Characterization of `IsSaddleNodeFamily`. -/
@[simp, grind =] theorem isSaddleNodeFamily_iff {x₀ : M → ℝ} {lam₀ : ℝ}
    {g : (M → ℝ) → ℝ → (M → ℝ)} :
    IsSaddleNodeFamily x₀ lam₀ g ↔
      HasEquilibriumZeroEig x₀ lam₀ g ∧
        ∃ κ v w, IsSN1 (spatialJacobian g x₀ lam₀) κ v w ∧
          IsSN2 g x₀ lam₀ w ∧ IsSN3 g x₀ lam₀ v w := Iff.rfl

/-- Any `IsSaddleNodeFamily` satisfies the local fold-curve and stability-exchange conclusions of
`saddleNodeBifurcation`. -/
theorem IsSaddleNodeFamily.exists_saddleNodeBifurcation {x₀ : M → ℝ} {lam₀ : ℝ}
    {g : (M → ℝ) → ℝ → (M → ℝ)} (hg : IsSaddleNodeFamily x₀ lam₀ g) :
    ∃ (κ : ℕ) (v w : M → ℝ),
      IsSN1 (spatialJacobian g x₀ lam₀) κ v w ∧ IsSN2 g x₀ lam₀ w ∧ IsSN3 g x₀ lam₀ v w ∧
      let turnDir : ℝ :=
        -(w ⬝ᵥ fderiv ℝ (fun x ↦ fderiv ℝ (fun y ↦ g y lam₀) x) x₀ v v) /
          (w ⬝ᵥ deriv (fun lam ↦ g x₀ lam) lam₀)
      ∃ (δ ε η η₀ : ℝ), 0 < δ ∧ 0 < ε ∧ 0 < η ∧ η₀ ∈ Ioo 0 η ∧
        ∃ (xCurve : ℝ → (M → ℝ)) (lamCurve : ℝ → ℝ),
          ContDiffOn ℝ (⊤ : ℕ∞) xCurve (Ioo (-ε) ε) ∧
          ContDiffOn ℝ (⊤ : ℕ∞) lamCurve (Ioo (-ε) ε) ∧
          xCurve 0 = x₀ ∧ lamCurve 0 = lam₀ ∧
          deriv xCurve 0 = v ∧ deriv lamCurve 0 = 0 ∧
          deriv (deriv lamCurve) 0 ≠ 0 ∧
          (∀ s ∈ Ioo (-ε) ε, xCurve s ∈ ball x₀ δ ∧
            lamCurve s ∈ Ioo (lam₀ - η) (lam₀ + η) ∧ g (xCurve s) (lamCurve s) = 0) ∧
          (∀ x ∈ ball x₀ δ, ∀ lam ∈ Ioo (lam₀ - η₀) (lam₀ + η₀),
            g x lam = 0 ↔ ∃ s ∈ Ioo (-ε) ε, x = xCurve s ∧ lam = lamCurve s) ∧
          (∀ s₁ ∈ Ioo (-ε) ε, ∀ s₂ ∈ Ioo (-ε) ε, xCurve s₁ = xCurve s₂ → s₁ = s₂) ∧
          {x ∈ ball x₀ δ | g x lam₀ = 0} = {x₀} ∧
          (0 < turnDir →
            0 < deriv (deriv lamCurve) 0 ∧
            (∀ lam ∈ Ioo (lam₀ - η) lam₀, ∀ x ∈ ball x₀ δ, g x lam ≠ 0) ∧
            (∀ lam ∈ Ioo lam₀ (lam₀ + η₀), ∃ s₁ ∈ Ioo (-ε) 0, ∃ s₂ ∈ Ioo 0 ε,
              lamCurve s₁ = lam ∧ lamCurve s₂ = lam ∧
              {x ∈ ball x₀ δ | g x lam = 0} = {xCurve s₁, xCurve s₂} ∧
              xCurve s₁ ≠ xCurve s₂ ∧
              ((HasHyperbolicStableDim g lam (xCurve s₁) κ ∧
                HasHyperbolicStableDim g lam (xCurve s₂) (κ + 1)) ∨
               (HasHyperbolicStableDim g lam (xCurve s₁) (κ + 1) ∧
                HasHyperbolicStableDim g lam (xCurve s₂) κ)))) ∧
          (turnDir < 0 →
            deriv (deriv lamCurve) 0 < 0 ∧
            (∀ lam ∈ Ioo lam₀ (lam₀ + η), ∀ x ∈ ball x₀ δ, g x lam ≠ 0) ∧
            (∀ lam ∈ Ioo (lam₀ - η₀) lam₀, ∃ s₁ ∈ Ioo (-ε) 0, ∃ s₂ ∈ Ioo 0 ε,
              lamCurve s₁ = lam ∧ lamCurve s₂ = lam ∧
              {x ∈ ball x₀ δ | g x lam = 0} = {xCurve s₁, xCurve s₂} ∧
              xCurve s₁ ≠ xCurve s₂ ∧
              ((HasHyperbolicStableDim g lam (xCurve s₁) κ ∧
                HasHyperbolicStableDim g lam (xCurve s₂) (κ + 1)) ∨
               (HasHyperbolicStableDim g lam (xCurve s₁) (κ + 1) ∧
                HasHyperbolicStableDim g lam (xCurve s₂) κ)))) := by
  rcases hg with ⟨⟨hcd, heq, _⟩, κ, v, w, hSN1, hSN2, hSN3⟩
  have hcd_top : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : (M → ℝ) × ℝ ↦ g p.1 p.2) univ :=
    (hcd.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn
  obtain ⟨δ, ε, η, η₀, hδ, hε, hη, hη₀, _, xCurve, lamCurve, hxC, hlamC, hx0, hlam0,
      hxd1, hlamd1, hlamd2, hcurve, hsol, hinj, huniq, hpos, hneg⟩ :=
    saddleNodeBifurcation isOpen_univ (mem_univ _) (by norm_num : (2 : ℕ∞) ≤ ⊤)
      hcd_top heq hSN1 hSN2 hSN3
  exact ⟨κ, v, w, hSN1, hSN2, hSN3, δ, ε, η, η₀, hδ, hε, hη, hη₀, xCurve, lamCurve,
    hxC, hlamC, hx0, hlam0, hxd1, hlamd1, hlamd2, hcurve, hsol, hinj, huniq, hpos, hneg⟩

end Definitions

section OpennessHelpers

variable {M : Type*} [Fintype M] [DecidableEq M]

private lemma finset_sum_coeff {R ι : Type*} [CommSemiring R]
    (s : Finset ι) (p : ι → R[X]) (k : ℕ) :
    (∑ i ∈ s, p i).coeff k = ∑ i ∈ s, (p i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, coeff_add, ih]

private lemma continuous_finset_sum' {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_finset_prod' {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have heq : (fun x ↦ ∏ i ∈ insert a s, f i x) = fun x ↦ f a x * ∏ i ∈ s, f i x := by
      funext x; exact Finset.prod_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_matrix_det {α n : Type*} [TopologicalSpace α]
    [Fintype n] [DecidableEq n] {A : α → Matrix n n ℝ}
    (hA : ∀ i j, Continuous (fun x ↦ A x i j)) :
    Continuous (fun x ↦ (A x).det) := by
  have heq : (fun x ↦ (A x).det) = fun x ↦ ∑ σ : Equiv.Perm n,
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ j : n, A x (σ j) j := by
    funext x; rw [Matrix.det_apply]; simp [Units.smul_def, zsmul_eq_mul]
  rw [heq]
  refine continuous_finset_sum' _ _ fun σ _ ↦ continuous_const.mul ?_
  exact continuous_finset_prod' _ _ fun j _ ↦ hA (σ j) j

private lemma continuous_adjugate_apply (i j : M) :
    Continuous (fun H : Matrix M M ℝ ↦ H.adjugate i j) := by
  have heq : (fun H : Matrix M M ℝ ↦ H.adjugate i j) =
      fun H ↦ (H.updateRow j (Pi.single i 1)).det := by
    funext H; rw [Matrix.adjugate_apply]
  rw [heq]
  refine continuous_matrix_det fun k l ↦ ?_
  by_cases h : k = j
  · subst h
    simpa [Matrix.updateRow_self] using continuous_const
  · simp only [Matrix.updateRow_ne h]
    exact (continuous_apply l).comp (continuous_apply k)

private lemma continuous_finset_prod_coeff {α ι : Type*} [TopologicalSpace α]
    {s : Finset ι} {f : ι → α → ℝ[X]}
    (hf : ∀ i ∈ s, ∀ k : ℕ, Continuous (fun x ↦ (f i x).coeff k)) :
    ∀ k : ℕ, Continuous (fun x ↦ (∏ i ∈ s, f i x).coeff k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro k
    simpa using continuous_const
  | @insert a s ha ih =>
    intro k
    have hfa : ∀ j, Continuous (fun x ↦ (f a x).coeff j) := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ j, Continuous (fun x ↦ (∏ i ∈ s, f i x).coeff j) :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun x ↦ (∏ i ∈ insert a s, f i x).coeff k) =
        fun x ↦ ∑ p ∈ Finset.antidiagonal k, (f a x).coeff p.1 * (∏ i ∈ s, f i x).coeff p.2 := by
      funext x
      rw [Finset.prod_insert ha, Polynomial.coeff_mul]
    rw [heq]
    exact continuous_finset_sum' _ _ fun p _ ↦ (hfa p.1).mul (hfs p.2)

private lemma continuous_charpoly_coeff (k : ℕ) :
    Continuous (fun H : Matrix M M ℝ ↦ H.charpoly.coeff k) := by
  have heq : (fun H : Matrix M M ℝ ↦ H.charpoly.coeff k) =
      fun H ↦ ∑ σ : Equiv.Perm M,
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * (∏ j : M, (Matrix.charmatrix H) (σ j) j).coeff k := by
    funext H
    rw [Matrix.charpoly, Matrix.det_apply, finset_sum_coeff]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Units.smul_def, zsmul_eq_mul, Polynomial.coeff_intCast_mul]
  rw [heq]
  refine continuous_finset_sum' _ _ fun σ _ ↦ continuous_const.mul ?_
  refine continuous_finset_prod_coeff (fun j _ m ↦ ?_) k
  have hcomp : Continuous (fun H : Matrix M M ℝ ↦ H (σ j) j) :=
    (continuous_apply j).comp (continuous_apply (σ j))
  by_cases h : σ j = j
  · have h0 : (fun H : Matrix M M ℝ ↦ ((Matrix.charmatrix H) (σ j) j).coeff m) =
        if m = 0 then fun H ↦ -H j j else fun _ ↦ (Polynomial.X : ℝ[X]).coeff m := by
      funext H
      rcases m with _ | m <;> simp [h]
    rw [h0]
    split_ifs
    · exact by simpa [h] using hcomp.neg
    · exact continuous_const
  · have h0 : (fun H : Matrix M M ℝ ↦ ((Matrix.charmatrix H) (σ j) j).coeff m) =
        if m = 0 then fun H ↦ -H (σ j) j else fun _ ↦ 0 := by
      funext H
      rcases m with _ | m <;> simp [h]
    rw [h0]
    split_ifs
    · exact hcomp.neg
    · exact continuous_const

private lemma multiset_rel_countP_eq {α β : Type*} {r : α → β → Prop}
    {m₁ : Multiset α} {m₂ : Multiset β} (hrel : m₁.Rel r m₂)
    {p : α → Prop} {q : β → Prop} [DecidablePred p] [DecidablePred q]
    (hpq : ∀ a ∈ m₁, ∀ b ∈ m₂, r a b → (p a ↔ q b)) :
    m₁.countP p = m₂.countP q := by
  obtain ⟨k, a, b, hm₁, hm₂, hab⟩ := Multiset.rel_iff_exists_fin.mp hrel
  rw [hm₁, hm₂, Multiset.countP_map, Multiset.countP_map]
  congr 1
  refine Multiset.filter_congr fun i _ ↦ ?_
  have ha : a i ∈ m₁ := hm₁ ▸ Multiset.mem_map.mpr ⟨i, by simp, rfl⟩
  have hb : b i ∈ m₂ := hm₂ ▸ Multiset.mem_map.mpr ⟨i, by simp, rfl⟩
  simp [hpq (a i) ha (b i) hb (hab i)]

private lemma eventually_isSN1_of_det_eq_zero {G₀ : Matrix M M ℝ} {κ : ℕ} {v w : M → ℝ}
    (hSN1 : IsSN1 G₀ κ v w) {i₀ : M} (hi₀ : G₀.adjugate i₀ i₀ ≠ 0) :
    ∀ᶠ H in 𝓝 G₀, H.det = 0 → IsSN1 H κ (fun i ↦ H.adjugate i i₀) (fun j ↦ H.adjugate i₀ j) := by
  classical
  obtain ⟨hdet0, htr0⟩ := (rootMultiplicity_charpoly_zero_eq_one_iff G₀).mp hSN1.1
  let v_mat : Matrix M M ℝ → (M → ℝ) := fun H i ↦ H.adjugate i i₀
  let w_mat : Matrix M M ℝ → (M → ℝ) := fun H j ↦ H.adjugate i₀ j
  have htr_cont : Continuous (fun H : Matrix M M ℝ ↦ H.adjugate.trace) :=
    continuous_finset_sum' _ _ fun i _ ↦ continuous_adjugate_apply i i
  let P : Matrix M M ℝ → ℂ[X] := fun H ↦ H.charpoly.map (algebraMap ℝ ℂ)
  let roots₀ := (P G₀).roots
  have hroot0 : G₀.charpoly.IsRoot 0 := by
    rw [← Polynomial.rootMultiplicity_pos (Matrix.charpoly_monic G₀).ne_zero, hSN1.1]
    exact one_pos
  have hmem0 : (0 : ℂ) ∈ roots₀ := by
    rw [Polynomial.mem_roots ((Matrix.charpoly_monic G₀).map _).ne_zero, Polynomial.IsRoot,
      Polynomial.eval_map, Polynomial.eval₂_at_zero, Polynomial.coeff_zero_eq_eval_zero,
      Polynomial.IsRoot.eq_zero hroot0, map_zero]
  let roots₀' := roots₀.erase 0
  have hcons0 : 0 ::ₘ roots₀' = roots₀ := Multiset.cons_erase hmem0
  have hcount0 : roots₀.count 0 = 1 := by
    rw [Polynomial.count_roots,
      show (0 : ℂ) = algebraMap ℝ ℂ 0 from (map_zero _).symm,
      ← Polynomial.eq_rootMultiplicity_map (FaithfulSMul.algebraMap_injective ℝ ℂ), hSN1.1]
  have h0_not_mem : (0 : ℂ) ∉ roots₀' := by
    intro h
    have he := Multiset.count_erase_self (0 : ℂ) roots₀
    have hc : 0 < roots₀'.count 0 := Multiset.count_pos.mpr h
    rw [hcount0] at he
    change roots₀'.count 0 = 1 - 1 at he
    omega
  have hnz_roots₀' : ∀ z ∈ roots₀', z ≠ 0 ∧ z.re ≠ 0 := fun z hz ↦ by
    have hne : z ≠ 0 := fun h0 ↦ h0_not_mem (h0 ▸ hz)
    have hmem : z ∈ roots₀ := hcons0 ▸ Multiset.mem_cons_of_mem hz
    rw [Polynomial.mem_roots ((Matrix.charpoly_monic G₀).map _).ne_zero, Polynomial.IsRoot,
      Polynomial.eval_map] at hmem
    exact ⟨hne, hSN1.2.2.2.2.2.1 z hmem hne⟩
  let r_sep : ℝ :=
    if hne : roots₀'.toFinset.Nonempty then roots₀'.toFinset.inf' hne (fun z ↦ |z.re| / 3) else 1
  have hr_sep_pos : 0 < r_sep := by
    dsimp only [r_sep]
    split_ifs with hne
    · exact (Finset.lt_inf'_iff hne).mpr fun z hz ↦
        div_pos (abs_pos.mpr (hnz_roots₀' z (Multiset.mem_toFinset.mp hz)).2) (by norm_num)
    · exact one_pos
  have hr_sep_bound : ∀ z ∈ roots₀', 3 * r_sep ≤ |z.re| := fun z hz ↦ by
    have hmem := Multiset.mem_toFinset.mpr hz
    have hinf : r_sep ≤ |z.re| / 3 := by
      dsimp only [r_sep]
      split_ifs with hne
      · exact Finset.inf'_le (fun w ↦ |w.re| / 3) hmem
      · exact absurd ⟨z, hmem⟩ hne
    linarith
  have hP_cont : ∀ i ≤ Fintype.card M, ContinuousAt (fun H ↦ (P H).coeff i) G₀ := fun i _ ↦ by
    have heq : (fun H ↦ (P H).coeff i) = fun H ↦ Complex.ofReal (H.charpoly.coeff i) := by
      funext H; simp [P]
    rw [heq]
    exact Complex.continuous_ofReal.continuousAt.comp (continuous_charpoly_coeff i).continuousAt
  have hP_deg : ∀ᶠ H in 𝓝 G₀, (P H).degree = Fintype.card M :=
    Filter.Eventually.of_forall fun H ↦ by
      rw [show P H = H.charpoly.map (algebraMap ℝ ℂ) from rfl,
        (Matrix.charpoly_monic H).degree_map, Matrix.charpoly_degree_eq_dim]
  have hev_rel := Polynomial.eventually_rel_roots_norm_sub_lt hP_cont hP_deg hr_sep_pos
  have hev_tr : ∀ᶠ H in 𝓝 G₀, H.adjugate.trace ≠ 0 :=
    htr_cont.continuousAt.eventually_ne htr0
  have hev_diag : ∀ᶠ H in 𝓝 G₀, H.adjugate i₀ i₀ ≠ 0 :=
    (continuous_adjugate_apply i₀ i₀).continuousAt.eventually_ne hi₀
  filter_upwards [hev_rel, hev_tr, hev_diag] with H hrel0 htrH hdiagH hdetH
  have hrmH : H.charpoly.rootMultiplicity 0 = 1 :=
    (rootMultiplicity_charpoly_zero_eq_one_iff H).mpr ⟨hdetH, htrH⟩
  have hvH_ne : v_mat H ≠ 0 := fun h0 ↦ hdiagH (congrFun h0 i₀)
  have hwH_ne : w_mat H ≠ 0 := fun h0 ↦ hdiagH (congrFun h0 i₀)
  have hvH_ker : H *ᵥ v_mat H = 0 := by
    ext i
    have hmul := congrFun (congrFun (Matrix.mul_adjugate H) i) i₀
    simpa [v_mat, Matrix.mul_apply, Matrix.mulVec, dotProduct, hdetH] using hmul
  have hwH_ker : w_mat H ᵥ* H = 0 := by
    ext j
    have hmul := congrFun (congrFun (Matrix.adjugate_mul H) i₀) j
    simpa [w_mat, Matrix.mul_apply, Matrix.vecMul, dotProduct, hdetH] using hmul
  change Multiset.Rel (fun z w ↦ ‖z - w‖ < r_sep) roots₀ (P H).roots at hrel0
  rw [← hcons0] at hrel0
  obtain ⟨μc, rs', hμc, hrs', heq_rs⟩ := Multiset.rel_cons_left.mp hrel0
  have hnorm_rs' : ∀ z ∈ roots₀', ∀ w ∈ rs', ‖z - w‖ < r_sep →
      (z.re < 0 ↔ w.re < 0) ∧ (0 < z.re ↔ 0 < w.re) ∧ w.re ≠ 0 ∧ 2 * r_sep < ‖w‖ := by
    intro z hz w _ hzw
    have hre : |w.re - z.re| < r_sep := by
      calc |w.re - z.re| = |(w - z).re| := by simp
        _ ≤ ‖w - z‖ := Complex.abs_re_le_norm _
        _ = ‖z - w‖ := norm_sub_rev _ _
        _ < r_sep := hzw
    have hz_re := hr_sep_bound z hz
    have hle_abs : 2 * r_sep < |w.re| := by
      have := abs_sub_abs_le_abs_sub z.re w.re
      rw [abs_sub_comm] at this
      linarith
    have hw_nz : w.re ≠ 0 := fun h0 ↦ by simp [h0] at hle_abs; linarith
    have hw_norm : 2 * r_sep < ‖w‖ := hle_abs.trans_le (Complex.abs_re_le_norm w)
    have hneg_iff : z.re < 0 ↔ w.re < 0 := by
      constructor
      · intro hz_neg
        have : |z.re| = -z.re := abs_of_neg hz_neg
        linarith [abs_lt.mp hre]
      · intro hw_neg
        by_contra hz_not
        have : |z.re| = z.re := abs_of_nonneg (not_lt.mp hz_not)
        linarith [abs_lt.mp hre]
    have hpos_iff : 0 < z.re ↔ 0 < w.re := by
      constructor
      · intro hz_pos
        have : |z.re| = z.re := abs_of_pos hz_pos
        linarith [abs_lt.mp hre]
      · intro hw_pos
        by_contra hz_not
        have : |z.re| = -z.re := abs_of_nonpos (not_lt.mp hz_not)
        linarith [abs_lt.mp hre]
    exact ⟨hneg_iff, hpos_iff, hw_nz, hw_norm⟩
  have hw_big : ∀ w ∈ rs', 2 * r_sep < ‖w‖ ∧ w.re ≠ 0 := by
    intro w hw
    obtain ⟨k, a, b, ha, hb, hab⟩ := Multiset.rel_iff_exists_fin.mp hrs'
    rw [hb] at hw
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hw
    have hz : a i ∈ roots₀' := ha ▸ Multiset.mem_map.mpr ⟨i, by simp, rfl⟩
    have hb_mem : b i ∈ rs' := hb ▸ Multiset.mem_map.mpr ⟨i, by simp, rfl⟩
    have h3 := hnorm_rs' (a i) hz (b i) hb_mem (hab i)
    exact ⟨h3.2.2.2, h3.2.2.1⟩
  have hroot0H : H.charpoly.IsRoot 0 := by
    rw [← Polynomial.rootMultiplicity_pos (Matrix.charpoly_monic H).ne_zero, hrmH]
    exact one_pos
  have hmem0H : (0 : ℂ) ∈ (P H).roots := by
    rw [Polynomial.mem_roots ((Matrix.charpoly_monic H).map _).ne_zero, Polynomial.IsRoot,
      Polynomial.eval_map, Polynomial.eval₂_at_zero, Polynomial.coeff_zero_eq_eval_zero,
      Polynomial.IsRoot.eq_zero hroot0H, map_zero]
  rw [heq_rs, Multiset.mem_cons] at hmem0H
  have hμ0 : μc = 0 := by
    rcases hmem0H with h | h
    · exact h.symm
    · exfalso
      have h1 := (hw_big 0 h).1
      simp at h1
      linarith
  have hrootsH : (P H).roots = (0 : ℂ) ::ₘ rs' := hμ0 ▸ heq_rs
  have hnzH : ∀ z : ℂ, Polynomial.aeval z H.charpoly = 0 → z ≠ 0 → z.re ≠ 0 := by
    intro z hz hzne
    have hz_mem : z ∈ (P H).roots := by
      rw [Polynomial.mem_roots ((Matrix.charpoly_monic H).map _).ne_zero, Polynomial.IsRoot,
        Polynomial.eval_map]
      exact hz
    rw [hrootsH, Multiset.mem_cons] at hz_mem
    rcases hz_mem with rfl | hz'
    · exact absurd rfl hzne
    · exact (hw_big z hz').2
  have hcount_neg : (P H).roots.countP (fun z : ℂ ↦ z.re < 0) = κ := by
    rw [hrootsH, Multiset.countP_cons_of_neg (p := fun z : ℂ ↦ z.re < 0) rs'
      (show ¬ ((0 : ℂ).re < 0) by norm_num)]
    have heq_p := multiset_rel_countP_eq hrs' (p := fun z : ℂ ↦ z.re < 0)
      (q := fun z : ℂ ↦ z.re < 0) fun z hz w hw hzw ↦ (hnorm_rs' z hz w hw hzw).1
    rw [← heq_p]
    have hk_eq := hSN1.2.2.2.2.2.2.1
    change roots₀.countP (fun z : ℂ ↦ z.re < 0) = κ at hk_eq
    rw [← hcons0, Multiset.countP_cons_of_neg (p := fun z : ℂ ↦ z.re < 0) roots₀'
      (show ¬ ((0 : ℂ).re < 0) by norm_num)] at hk_eq
    exact hk_eq
  have hcount_pos : (P H).roots.countP (fun z : ℂ ↦ 0 < z.re) = Fintype.card M - κ - 1 := by
    rw [hrootsH, Multiset.countP_cons_of_neg (p := fun z : ℂ ↦ 0 < z.re) rs'
      (show ¬ ((0 : ℝ) < (0 : ℂ).re) by norm_num)]
    have heq_p := multiset_rel_countP_eq hrs' (p := fun z : ℂ ↦ 0 < z.re)
      (q := fun z : ℂ ↦ 0 < z.re) fun z hz w hw hzw ↦ (hnorm_rs' z hz w hw hzw).2.1
    rw [← heq_p]
    have hk_eq := hSN1.2.2.2.2.2.2.2
    change roots₀.countP (fun z : ℂ ↦ 0 < z.re) = Fintype.card M - κ - 1 at hk_eq
    rw [← hcons0, Multiset.countP_cons_of_neg (p := fun z : ℂ ↦ 0 < z.re) roots₀'
      (show ¬ ((0 : ℝ) < (0 : ℂ).re) by norm_num)] at hk_eq
    exact hk_eq
  exact ⟨hrmH, hvH_ne, hvH_ker, hwH_ne, hwH_ker, hnzH, hcount_neg, hcount_pos⟩

end OpennessHelpers

section Openness

variable {M : Type*} [Fintype M] [DecidableEq M]

/-- **Openness of `(SN1)–(SN3)` in the `2`-jet topology**: if `g` satisfies `IsSaddleNodeFamily`
at `(x₀, lam₀)` with negative-real-part eigenvalue count `κ`, then every `C^∞` family `h` having
an equilibrium with zero eigenvalue at `(x₀, lam₀)` whose `1`- and `2`-jets at `(x₀, lam₀)` are
sufficiently close to those of `g` also satisfies `IsSaddleNodeFamily` at `(x₀, lam₀)` with the
same `κ`. -/
theorem isOpen_saddleNode_C2_jet {x₀ : M → ℝ} {lam₀ : ℝ} {g : (M → ℝ) → ℝ → (M → ℝ)}
    (hg : IsSaddleNodeFamily x₀ lam₀ g) :
    ∃ δ > 0, ∀ (h : (M → ℝ) → ℝ → (M → ℝ)),
      HasEquilibriumZeroEig x₀ lam₀ h →
      ‖fderiv ℝ (fun x ↦ h x lam₀) x₀ - fderiv ℝ (fun x ↦ g x lam₀) x₀‖ < δ →
      ‖deriv (fun lam ↦ h x₀ lam) lam₀ - deriv (fun lam ↦ g x₀ lam) lam₀‖ < δ →
      ‖fderiv ℝ (fun x ↦ fderiv ℝ (fun y ↦ h y lam₀) x) x₀ -
        fderiv ℝ (fun x ↦ fderiv ℝ (fun y ↦ g y lam₀) x) x₀‖ < δ →
      IsSaddleNodeFamily x₀ lam₀ h ∧
        ∀ {κ v w}, IsSN1 (spatialJacobian g x₀ lam₀) κ v w →
          ∃ v' w', IsSN1 (spatialJacobian h x₀ lam₀) κ v' w' ∧
            IsSN2 h x₀ lam₀ w' ∧ IsSN3 h x₀ lam₀ v' w' := by
  classical
  rcases hg with ⟨hg_eq, κ₀, v₀, w₀, hSN1₀, hSN2₀, hSN3₀⟩
  let G₀ : Matrix M M ℝ := spatialJacobian g x₀ lam₀
  let L₁₀ : (M → ℝ) →L[ℝ] (M → ℝ) := fderiv ℝ (fun x ↦ g x lam₀) x₀
  let b₀ : M → ℝ := deriv (fun lam ↦ g x₀ lam) lam₀
  let Q₀ : (M → ℝ) →L[ℝ] (M → ℝ) →L[ℝ] (M → ℝ) :=
    fderiv ℝ (fun x ↦ fderiv ℝ (fun y ↦ g y lam₀) x) x₀
  let toMat : ((M → ℝ) →L[ℝ] (M → ℝ)) → Matrix M M ℝ := fun L ↦
    LinearMap.toMatrix (Pi.basisFun ℝ M) (Pi.basisFun ℝ M) L.toLinearMap
  have htoMat_cont : Continuous toMat := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    have heq : (fun L : (M → ℝ) →L[ℝ] (M → ℝ) ↦ toMat L i j) =
        fun L ↦ L (Pi.single j 1) i := by
      funext L; simp [toMat]
    rw [heq]
    exact (continuous_apply i).comp (ContinuousLinearMap.apply ℝ (M → ℝ) (Pi.single j 1)).continuous
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : M, G₀.adjugate i₀ i₀ ≠ 0 := by
    have htr0 := (rootMultiplicity_charpoly_zero_eq_one_iff G₀).mp hSN1₀.1 |>.2
    by_contra hall; push Not at hall; exact htr0 (Finset.sum_eq_zero fun i _ ↦ hall i)
  have hev_sn1 := htoMat_cont.continuousAt.eventually (eventually_isSN1_of_det_eq_zero hSN1₀ hi₀)
  let v_mat : Matrix M M ℝ → (M → ℝ) := fun H i ↦ H.adjugate i i₀
  let w_mat : Matrix M M ℝ → (M → ℝ) := fun H j ↦ H.adjugate i₀ j
  have hv_cont : Continuous v_mat := continuous_pi fun i ↦ continuous_adjugate_apply i i₀
  have hw_cont : Continuous w_mat := continuous_pi fun j ↦ continuous_adjugate_apply i₀ j
  have hv0_ker : G₀ *ᵥ v_mat G₀ = 0 := by
    ext i
    have hmul := congrFun (congrFun (Matrix.mul_adjugate G₀) i) i₀
    rw [hg_eq.2.2, zero_smul, Matrix.zero_apply] at hmul
    exact hmul
  have hw0_ker : w_mat G₀ ᵥ* G₀ = 0 := by
    ext j
    have hmul := congrFun (congrFun (Matrix.adjugate_mul G₀) i₀) j
    rw [hg_eq.2.2, zero_smul, Matrix.zero_apply] at hmul
    exact hmul
  have hker_dim : Module.finrank ℝ (LinearMap.ker G₀.mulVecLin) = 1 := by
    have hrank := hSN1₀.rank_add_one_eq_card
    change G₀.rank + 1 = Fintype.card M at hrank
    have hbal := G₀.mulVecLin.finrank_range_add_finrank_ker
    rw [Module.finrank_fintype_fun_eq_card] at hbal
    change G₀.rank + Module.finrank ℝ (LinearMap.ker G₀.mulVecLin) = Fintype.card M at hbal
    omega
  have hkerT_dim : Module.finrank ℝ (LinearMap.ker G₀ᵀ.mulVecLin) = 1 := by
    have hrank := hSN1₀.rank_add_one_eq_card
    change G₀.rank + 1 = Fintype.card M at hrank
    have hbal := G₀ᵀ.mulVecLin.finrank_range_add_finrank_ker
    rw [Module.finrank_fintype_fun_eq_card] at hbal
    change G₀ᵀ.rank + Module.finrank ℝ (LinearMap.ker G₀ᵀ.mulVecLin) = Fintype.card M at hbal
    rw [Matrix.rank_transpose] at hbal
    omega
  have hv_span : LinearMap.ker G₀.mulVecLin = Submodule.span ℝ {v₀} := by
    refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
    · rw [Submodule.span_singleton_le_iff_mem]; exact hSN1₀.2.2.1
    · rw [finrank_span_singleton hSN1₀.2.1, hker_dim]
  have hw_span : LinearMap.ker G₀ᵀ.mulVecLin = Submodule.span ℝ {w₀} := by
    refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
    · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker, Matrix.mulVecLin_apply,
        Matrix.mulVec_transpose]
      exact hSN1₀.2.2.2.2.1
    · rw [finrank_span_singleton hSN1₀.2.2.2.1, hkerT_dim]
  have hv0_ne : v_mat G₀ ≠ 0 := fun h0 ↦ hi₀ (congrFun h0 i₀)
  have hw0_ne : w_mat G₀ ≠ 0 := fun h0 ↦ hi₀ (congrFun h0 i₀)
  have hv0_mem : v_mat G₀ ∈ Submodule.span ℝ {v₀} := by
    rw [← hv_span]; exact hv0_ker
  obtain ⟨c₁, hc₁_eq⟩ := Submodule.mem_span_singleton.mp hv0_mem
  have hc₁ : c₁ ≠ 0 := by rintro rfl; exact hv0_ne (by simp [← hc₁_eq])
  have hw0_mem : w_mat G₀ ∈ Submodule.span ℝ {w₀} := by
    rw [← hw_span, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_transpose]
    exact hw0_ker
  obtain ⟨c₂, hc₂_eq⟩ := Submodule.mem_span_singleton.mp hw0_mem
  have hc₂ : c₂ ≠ 0 := by rintro rfl; exact hw0_ne (by simp [← hc₂_eq])
  let F₂ : ((M → ℝ) →L[ℝ] (M → ℝ)) × (M → ℝ) → ℝ := fun p ↦ w_mat (toMat p.1) ⬝ᵥ p.2
  have hF₂_cont : Continuous F₂ := by
    refine continuous_finset_sum' _ _ fun i _ ↦ ?_
    exact ((continuous_apply i).comp (hw_cont.comp (htoMat_cont.comp continuous_fst))).mul
      ((continuous_apply i).comp continuous_snd)
  have hF₂_ne : F₂ (L₁₀, b₀) ≠ 0 := by
    change w_mat G₀ ⬝ᵥ b₀ ≠ 0
    rw [← hc₂_eq, smul_dotProduct, smul_eq_mul]
    exact mul_ne_zero hc₂ hSN2₀
  let F₃ : ((M → ℝ) →L[ℝ] (M → ℝ)) × ((M → ℝ) →L[ℝ] (M → ℝ) →L[ℝ] (M → ℝ)) → ℝ :=
    fun p ↦ w_mat (toMat p.1) ⬝ᵥ (p.2 (v_mat (toMat p.1)) (v_mat (toMat p.1)))
  have hF₃_cont : Continuous F₃ := by
    have hv_clm : Continuous (fun p : ((M → ℝ) →L[ℝ] (M → ℝ)) ×
        ((M → ℝ) →L[ℝ] (M → ℝ) →L[ℝ] (M → ℝ)) ↦ v_mat (toMat p.1)) :=
      hv_cont.comp (htoMat_cont.comp continuous_fst)
    have hQ_apply : Continuous (fun p : ((M → ℝ) →L[ℝ] (M → ℝ)) ×
        ((M → ℝ) →L[ℝ] (M → ℝ) →L[ℝ] (M → ℝ)) ↦
        p.2 (v_mat (toMat p.1)) (v_mat (toMat p.1))) :=
      (continuous_snd.clm_apply hv_clm).clm_apply hv_clm
    refine continuous_finset_sum' _ _ fun i _ ↦ ?_
    exact ((continuous_apply i).comp (hw_cont.comp (htoMat_cont.comp continuous_fst))).mul
      ((continuous_apply i).comp hQ_apply)
  have hF₃_ne : F₃ (L₁₀, Q₀) ≠ 0 := by
    change w_mat G₀ ⬝ᵥ (Q₀ (v_mat G₀) (v_mat G₀)) ≠ 0
    have hv1 : Q₀ (v_mat G₀) (v_mat G₀) = (c₁ * c₁) • Q₀ v₀ v₀ := by
      simp [← hc₁_eq, smul_smul]
    rw [← hc₂_eq, hv1, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    exact mul_ne_zero hc₂ (mul_ne_zero (mul_ne_zero hc₁ hc₁) hSN3₀)
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.mem_nhds_iff.mp hev_sn1
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.mem_nhds_iff.mp (hF₂_cont.continuousAt.eventually_ne hF₂_ne)
  obtain ⟨δ₃, hδ₃, hball₃⟩ := Metric.mem_nhds_iff.mp (hF₃_cont.continuousAt.eventually_ne hF₃_ne)
  refine ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁ (lt_min hδ₂ hδ₃),
    fun h hh_eq h1 h2 h3 ↦ ?_⟩
  let L₁ : (M → ℝ) →L[ℝ] (M → ℝ) := fderiv ℝ (fun x ↦ h x lam₀) x₀
  let b₁ : M → ℝ := deriv (fun lam ↦ h x₀ lam) lam₀
  let Q₁ : (M → ℝ) →L[ℝ] (M → ℝ) →L[ℝ] (M → ℝ) :=
    fderiv ℝ (fun x ↦ fderiv ℝ (fun y ↦ h y lam₀) x) x₀
  have hL₁_ball : L₁ ∈ Metric.ball L₁₀ δ₁ := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact h1.trans_le (min_le_left _ _)
  have h2_ball : (L₁, b₁) ∈ Metric.ball (L₁₀, b₀) δ₂ := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm]
    exact ⟨h1.trans_le ((min_le_right _ _).trans (min_le_left _ _)),
      h2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  have h3_ball : (L₁, Q₁) ∈ Metric.ball (L₁₀, Q₀) δ₃ := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm]
    exact ⟨h1.trans_le ((min_le_right _ _).trans (min_le_right _ _)),
      h3.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hdetH : (spatialJacobian h x₀ lam₀).det = 0 := hh_eq.2.2
  obtain ⟨v_H, hv_H⟩ : ∃ v_H, v_H = v_mat (toMat L₁) := ⟨_, rfl⟩
  obtain ⟨w_H, hw_H⟩ : ∃ w_H, w_H = w_mat (toMat L₁) := ⟨_, rfl⟩
  have hSN1_H : IsSN1 (spatialJacobian h x₀ lam₀) κ₀ v_H w_H := by
    rw [hv_H, hw_H]
    exact hball₁ hL₁_ball hdetH
  have h2_ne : w_H ⬝ᵥ b₁ ≠ 0 := by
    have h2' : F₂ (L₁, b₁) ≠ 0 := hball₂ h2_ball
    change w_mat (toMat L₁) ⬝ᵥ b₁ ≠ 0 at h2'
    rwa [hw_H]
  have h3_ne : w_H ⬝ᵥ Q₁ v_H v_H ≠ 0 := by
    have h3' : F₃ (L₁, Q₁) ≠ 0 := hball₃ h3_ball
    change w_mat (toMat L₁) ⬝ᵥ Q₁ (v_mat (toMat L₁)) (v_mat (toMat L₁)) ≠ 0 at h3'
    rwa [hv_H, hw_H]
  have hSN2_H : IsSN2 h x₀ lam₀ w_H := isSN2_iff.mpr h2_ne
  have hSN3_H : IsSN3 h x₀ lam₀ v_H w_H := isSN3_iff.mpr h3_ne
  refine ⟨⟨hh_eq, κ₀, v_H, w_H, hSN1_H, hSN2_H, hSN3_H⟩, fun {κ v w} hSN1_g ↦ ?_⟩
  have hκ_eq : κ = κ₀ := hSN1_g.2.2.2.2.2.2.1.symm.trans hSN1₀.2.2.2.2.2.2.1
  subst hκ_eq
  exact ⟨v_H, w_H, hSN1_H, hSN2_H, hSN3_H⟩

/-- **Openness of `(SN1)–(SN3)` in uniform `C^2` neighborhoods**: if `g` satisfies
`IsSaddleNodeFamily` at `(x₀, lam₀)`, then every `C^∞` family `h` having an equilibrium with zero
eigenvalue at `(x₀, lam₀)` that is sufficiently close to `g` in `C^2`-jet norm at `(x₀, lam₀)`
(in particular, in any uniform `C^2` or `C^k`, `k ≥ 2`, neighborhood of `(x₀, lam₀)`) also
satisfies `IsSaddleNodeFamily` at `(x₀, lam₀)` with the same `κ`. -/
theorem isOpen_saddleNode_C2_uniform {x₀ : M → ℝ} {lam₀ : ℝ} {g : (M → ℝ) → ℝ → (M → ℝ)}
    (hg : IsSaddleNodeFamily x₀ lam₀ g) :
    ∃ δ > 0, ∀ (h : (M → ℝ) → ℝ → (M → ℝ)),
      HasEquilibriumZeroEig x₀ lam₀ h →
      (∀ i ≤ 2, ‖iteratedFDeriv ℝ i (fun p ↦ Function.uncurry h p - Function.uncurry g p)
        (x₀, lam₀)‖ < δ) →
      IsSaddleNodeFamily x₀ lam₀ h ∧
        ∀ {κ v w}, IsSN1 (spatialJacobian g x₀ lam₀) κ v w →
          ∃ v' w', IsSN1 (spatialJacobian h x₀ lam₀) κ v' w' ∧
            IsSN2 h x₀ lam₀ w' ∧ IsSN3 h x₀ lam₀ v' w' := by
  obtain ⟨δ, hδ, hopen⟩ := isOpen_saddleNode_C2_jet hg
  refine ⟨δ, hδ, fun h hh_eq hC2 ↦ ?_⟩
  let d : (M → ℝ) × ℝ → (M → ℝ) := fun p ↦ Function.uncurry h p - Function.uncurry g p
  have hd_cd : ContDiff ℝ ∞ d := hh_eq.1.sub hg.1.1
  let p₀ : (M → ℝ) × ℝ := (x₀, lam₀)
  let inlL : (M → ℝ) →L[ℝ] (M → ℝ) × ℝ :=
    (ContinuousLinearMap.id ℝ (M → ℝ)).prod (0 : (M → ℝ) →L[ℝ] ℝ)
  have h1 : ‖fderiv ℝ (fun x ↦ h x lam₀) x₀ - fderiv ℝ (fun x ↦ g x lam₀) x₀‖ < δ := by
    have hdiff_x : fderiv ℝ (fun x ↦ h x lam₀) x₀ - fderiv ℝ (fun x ↦ g x lam₀) x₀ =
        fderiv ℝ (fun x ↦ d (x, lam₀)) x₀ := by
      have hhx : DifferentiableAt ℝ (fun x ↦ h x lam₀) x₀ :=
        ((hh_eq.1.contDiffAt.comp x₀ (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt
          (by norm_num))
      have hgx : DifferentiableAt ℝ (fun x ↦ g x lam₀) x₀ :=
        ((hg.1.1.contDiffAt.comp x₀ (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt
          (by norm_num))
      exact (fderiv_sub hhx hgx).symm
    rw [hdiff_x]
    refine (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u ↦ ?_).trans_lt
      (hC2 1 (by norm_num))
    have hcomp := ((hd_cd.contDiffAt.differentiableAt (by norm_num)).hasFDerivAt.comp x₀
      ((hasFDerivAt_id x₀).prodMk (hasFDerivAt_const lam₀ x₀))).fderiv
    have heq_f : (d ∘ fun x ↦ (id x, lam₀)) = fun x ↦ d (x, lam₀) := rfl
    rw [← heq_f, hcomp, ContinuousLinearMap.comp_apply]
    have h1_eq : fderiv ℝ d p₀ (u, 0) = iteratedFDeriv ℝ 1 d p₀ (fun _ ↦ (u, 0)) := by
      rw [iteratedFDeriv_one_apply]
    change ‖fderiv ℝ d p₀ (u, 0)‖ ≤ _
    rw [h1_eq]
    calc ‖iteratedFDeriv ℝ 1 d p₀ (fun _ ↦ (u, 0))‖
        ≤ ‖iteratedFDeriv ℝ 1 d p₀‖ * ∏ _ : Fin 1, ‖(u, (0 : ℝ))‖ :=
          ContinuousMultilinearMap.le_opNorm _ _
      _ = ‖iteratedFDeriv ℝ 1 d p₀‖ * ‖u‖ := by simp [Prod.norm_def]
  have h2 : ‖deriv (fun lam ↦ h x₀ lam) lam₀ - deriv (fun lam ↦ g x₀ lam) lam₀‖ < δ := by
    have hdiff_lam : deriv (fun lam ↦ h x₀ lam) lam₀ - deriv (fun lam ↦ g x₀ lam) lam₀ =
        deriv (fun lam ↦ d (x₀, lam)) lam₀ := by
      have hhl : DifferentiableAt ℝ (fun lam ↦ h x₀ lam) lam₀ :=
        ((hh_eq.1.contDiffAt.comp lam₀ (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
          (by norm_num))
      have hgl : DifferentiableAt ℝ (fun lam ↦ g x₀ lam) lam₀ :=
        ((hg.1.1.contDiffAt.comp lam₀ (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
          (by norm_num))
      exact (deriv_sub hhl hgl).symm
    rw [hdiff_lam]
    have hcomp := ((hd_cd.contDiffAt.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt
      lam₀ (HasDerivAt.prodMk (hasDerivAt_const lam₀ x₀) (hasDerivAt_id lam₀))).deriv
    have h1_eq : fderiv ℝ d p₀ ((0 : M → ℝ), (1 : ℝ)) =
        iteratedFDeriv ℝ 1 d p₀ (fun _ ↦ ((0 : M → ℝ), (1 : ℝ))) := by
      rw [iteratedFDeriv_one_apply]
    have hcomp' : deriv (fun lam ↦ d (x₀, lam)) lam₀ = fderiv ℝ d p₀ ((0 : M → ℝ), (1 : ℝ)) := by
      simpa [Function.comp_def, p₀] using hcomp
    rw [hcomp', h1_eq]
    calc ‖iteratedFDeriv ℝ 1 d p₀ (fun _ ↦ ((0 : M → ℝ), (1 : ℝ)))‖
        ≤ ‖iteratedFDeriv ℝ 1 d p₀‖ * ∏ _ : Fin 1, ‖((0 : M → ℝ), (1 : ℝ))‖ :=
          ContinuousMultilinearMap.le_opNorm _ _
      _ < δ := by
          have hnorm1 : ‖((0 : M → ℝ), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
          rw [Finset.prod_const, Finset.card_fin, pow_one, hnorm1, mul_one]
          exact hC2 1 (by norm_num)
  have h3 : ‖fderiv ℝ (fun x ↦ fderiv ℝ (fun y ↦ h y lam₀) x) x₀ -
      fderiv ℝ (fun x ↦ fderiv ℝ (fun y ↦ g y lam₀) x) x₀‖ < δ := by
    have hdiff_xx : fderiv ℝ (fun x ↦ fderiv ℝ (fun y ↦ h y lam₀) x) x₀ -
        fderiv ℝ (fun x ↦ fderiv ℝ (fun y ↦ g y lam₀) x) x₀ =
        fderiv ℝ (fun x ↦ fderiv ℝ (fun y ↦ d (y, lam₀)) x) x₀ := by
      have hh2 : ContDiff ℝ ∞ (fun x ↦ h x lam₀) :=
        hh_eq.1.comp (contDiff_id.prodMk contDiff_const)
      have hg2 : ContDiff ℝ ∞ (fun x ↦ g x lam₀) :=
        hg.1.1.comp (contDiff_id.prodMk contDiff_const)
      have hh1_cd : ContDiff ℝ 1 (fderiv ℝ (fun y ↦ h y lam₀)) := hh2.fderiv_right (by norm_num)
      have hg1_cd : ContDiff ℝ 1 (fderiv ℝ (fun y ↦ g y lam₀)) := hg2.fderiv_right (by norm_num)
      have hh1 : DifferentiableAt ℝ (fun x ↦ fderiv ℝ (fun y ↦ h y lam₀) x) x₀ :=
        hh1_cd.differentiable one_ne_zero x₀
      have hg1 : DifferentiableAt ℝ (fun x ↦ fderiv ℝ (fun y ↦ g y lam₀) x) x₀ :=
        hg1_cd.differentiable one_ne_zero x₀
      have heq_sub : (fun x ↦ fderiv ℝ (fun y ↦ d (y, lam₀)) x) =
          fun x ↦ fderiv ℝ (fun y ↦ h y lam₀) x - fderiv ℝ (fun y ↦ g y lam₀) x := by
        funext x
        have hhx : DifferentiableAt ℝ (fun y ↦ h y lam₀) x :=
          (hh2.contDiffAt.differentiableAt (by norm_num))
        have hgx : DifferentiableAt ℝ (fun y ↦ g y lam₀) x :=
          (hg2.contDiffAt.differentiableAt (by norm_num))
        exact fderiv_sub hhx hgx
      rw [heq_sub]
      exact (fderiv_sub hh1 hg1).symm
    rw [hdiff_xx]
    have hcomp1 : (fun x ↦ fderiv ℝ (fun y ↦ d (y, lam₀)) x) =
        fun x ↦ (fderiv ℝ d (x, lam₀)).comp inlL := by
      funext x
      have hd1 := ((hd_cd.contDiffAt.differentiableAt (by norm_num)).hasFDerivAt.comp x
        ((hasFDerivAt_id x).prodMk (hasFDerivAt_const lam₀ x))).fderiv
      exact hd1
    rw [hcomp1]
    have hd1_cd : ContDiff ℝ 1 (fderiv ℝ d) := hd_cd.fderiv_right (by norm_num)
    have hf1 : DifferentiableAt ℝ (fderiv ℝ d) p₀ :=
      hd1_cd.differentiable one_ne_zero p₀
    let compInlL : (((M → ℝ) × ℝ) →L[ℝ] (M → ℝ)) →L[ℝ] ((M → ℝ) →L[ℝ] (M → ℝ)) :=
      (ContinuousLinearMap.compL ℝ (M → ℝ) ((M → ℝ) × ℝ) (M → ℝ)).flip inlL
    have hcomp2 : HasFDerivAt (fun x ↦ compInlL (fderiv ℝ d (x, lam₀)))
        (compInlL.comp ((fderiv ℝ (fderiv ℝ d) p₀).comp inlL)) x₀ :=
      compInlL.hasFDerivAt.comp x₀
        (hf1.hasFDerivAt.comp x₀ ((hasFDerivAt_id x₀).prodMk (hasFDerivAt_const lam₀ x₀)))
    have hcomp1' : (fun x ↦ (fderiv ℝ d (x, lam₀)).comp inlL) =
        fun x ↦ compInlL (fderiv ℝ d (x, lam₀)) := rfl
    rw [hcomp1', hcomp2.fderiv]
    refine (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u ↦ ?_).trans_lt
      (hC2 2 (by norm_num))
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    change ‖fderiv ℝ (fderiv ℝ d) p₀ (u, 0) (v, 0)‖ ≤ ‖iteratedFDeriv ℝ 2 d p₀‖ * ‖u‖ * ‖v‖
    have h2_eq : fderiv ℝ (fderiv ℝ d) p₀ (u, 0) (v, 0) =
        iteratedFDeriv ℝ 2 d p₀ ![(u, (0 : ℝ)), (v, (0 : ℝ))] := by
      rw [iteratedFDeriv_two_apply]
      rfl
    rw [h2_eq]
    calc ‖iteratedFDeriv ℝ 2 d p₀ ![(u, (0 : ℝ)), (v, (0 : ℝ))]‖
        ≤ ‖iteratedFDeriv ℝ 2 d p₀‖ * ∏ i : Fin 2, ‖![(u, (0 : ℝ)), (v, (0 : ℝ))] i‖ :=
          ContinuousMultilinearMap.le_opNorm _ _
      _ = ‖iteratedFDeriv ℝ 2 d p₀‖ * ‖u‖ * ‖v‖ := by
          rw [Fin.prod_univ_two]
          simp [Prod.norm_def, mul_assoc]
  exact hopen h hh_eq h1 h2 h3

end Openness

section DensityHelpers

private lemma iteratedFDeriv_bound_of_hasCompactSupport {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Q : E → F} (hQ_cd : ContDiff ℝ ∞ Q) (hQ_supp : HasCompactSupport Q) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ i ≤ k, ∀ p : E, ‖iteratedFDeriv ℝ i Q p‖ ≤ C := by
  have hbound : ∀ i : ℕ, ∃ Cᵢ : ℝ, 0 ≤ Cᵢ ∧ ∀ p : E, ‖iteratedFDeriv ℝ i Q p‖ ≤ Cᵢ := by
    intro i
    have hcont : Continuous (fun p : E ↦ iteratedFDeriv ℝ i Q p) :=
      hQ_cd.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top)
    have hsupp : HasCompactSupport (iteratedFDeriv ℝ i Q) :=
      hQ_supp.of_isClosed_subset isClosed_closure (tsupport_iteratedFDeriv_subset i)
    obtain ⟨Cᵢ, hCᵢ⟩ := hsupp.exists_bound_of_continuous hcont
    exact ⟨max Cᵢ 0, le_max_right _ _, fun p ↦ (hCᵢ p).trans (le_max_left _ _)⟩
  choose C hC0 hC using hbound
  refine ⟨1 + ∑ i ∈ Finset.range (k + 1), C i, by
    have : 0 ≤ ∑ i ∈ Finset.range (k + 1), C i := Finset.sum_nonneg fun i _ ↦ hC0 i
    linarith, fun i hi p ↦ ?_⟩
  have hmem : i ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hi)
  have hle := Finset.single_le_sum (fun j _ ↦ hC0 j) hmem
  linarith [hC i p]

private lemma matrix_charpoly_add_smul {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) (c : ℝ) :
    (B + c • (1 : Matrix (Fin d) (Fin d) ℝ)).charpoly =
      B.charpoly.comp (Polynomial.X - Polynomial.C c) := by
  let b := Pi.basisFun ℝ (Fin d)
  let f : Module.End ℝ (Fin d → ℝ) := Matrix.toLin b b B
  have hf_add : Matrix.toLin b b (B + c • (1 : Matrix (Fin d) (Fin d) ℝ)) = f + c • 1 :=
    (map_add _ _ _).trans (by rw [map_smul, Matrix.toLin_one]; rfl)
  rw [← LinearMap.toMatrix_toLin b b (B + c • 1), hf_add, LinearMap.charpoly_toMatrix,
    LinearMap.charpoly_add_smul, ← LinearMap.charpoly_toMatrix f b, LinearMap.toMatrix_toLin]

private lemma exists_rankOne_complement_perturbation_of_proj {M : Type*} [Fintype M] [DecidableEq M]
    {G₀ : Matrix M M ℝ} {v₀ : M → ℝ} (hv₀_ne : v₀ ≠ 0) (hv₀_ker : G₀ *ᵥ v₀ = 0)
    {φ₀ : (M → ℝ) →L[ℝ] ℝ} (hφ₀_v : φ₀ v₀ = 1)
    {P : (M → ℝ) →L[ℝ] (M → ℝ)} (hP_apply : ∀ y : M → ℝ, P y = y - φ₀ y • v₀)
    {ε_max : ℝ} (hε_max : 0 < ε_max) :
    ∃ (ε : ℝ) (κ : ℕ) (w₀ : M → ℝ),
      0 < ε ∧ ε < ε_max ∧
      IsSN1 (G₀ + ε • LinearMap.toMatrix (Pi.basisFun ℝ M) (Pi.basisFun ℝ M) P.toLinearMap)
        κ v₀ w₀ := by
  classical
  have hP_v : P v₀ = 0 := by rw [hP_apply, hφ₀_v, one_smul, sub_self]
  have hφ₀_P (y : M → ℝ) : φ₀ (P y) = 0 := by
    rw [hP_apply, map_sub, map_smul, hφ₀_v, smul_eq_mul, mul_one, sub_self]
  let W : Submodule ℝ (M → ℝ) := φ₀.ker
  let dW : ℕ := Module.finrank ℝ W
  let bW : Module.Basis (Fin dW) ℝ W := Module.finBasis ℝ W
  let b_unit : Module.Basis Unit ℝ ℝ := Module.Basis.singleton Unit ℝ
  let e_KW : (ℝ × W) ≃ₗ[ℝ] (M → ℝ) :=
    { toFun := fun p ↦ p.1 • v₀ + (p.2 : M → ℝ)
      map_add' := fun p q ↦ by simp [add_smul]; abel
      map_smul' := fun r p ↦ by simp [smul_add, smul_smul]
      invFun := fun y ↦ (φ₀ y, ⟨P y, hφ₀_P y⟩)
      left_inv := fun p ↦ Prod.ext
        (by
          have hp2 : φ₀ (p.2 : M → ℝ) = 0 := p.2.2
          simp [map_add, map_smul, hφ₀_v, hp2])
        (Subtype.ext <| by
          have hp2 : φ₀ (p.2 : M → ℝ) = 0 := p.2.2
          simp [hP_apply, map_add, map_smul, hφ₀_v, hp2])
      right_inv := fun y ↦ by
        dsimp only
        rw [hP_apply]
        abel }
  let b : Module.Basis (Unit ⊕ Fin dW) ℝ (ℝ × W) := b_unit.prod bW
  let L₀ : (M → ℝ) →ₗ[ℝ] (M → ℝ) := G₀.mulVecLin
  let R_W : W →ₗ[ℝ] W :=
    { toFun := fun w ↦ ⟨P (L₀ (w : M → ℝ)), hφ₀_P _⟩
      map_add' := fun w₁ w₂ ↦ Subtype.ext (by simp [map_add])
      map_smul' := fun r w ↦ Subtype.ext (by simp [map_smul]) }
  let B : Matrix (Fin dW) (Fin dW) ℝ := LinearMap.toMatrix bW bW R_W
  let T (ε : ℝ) : (ℝ × W) →ₗ[ℝ] (ℝ × W) :=
    e_KW.symm.toLinearMap ∘ₗ (L₀ + ε • P.toLinearMap) ∘ₗ e_KW.toLinearMap
  have hb_inl (u : Unit) : e_KW (b (Sum.inl u)) = v₀ := by
    have hb1 : b (Sum.inl u) = (1, (0 : W)) := by
      simp [b, b_unit, Module.Basis.prod_apply]
    rw [hb1]
    simp [e_KW]
  have hb_inr (j : Fin dW) : e_KW (b (Sum.inr j)) = (bW j : M → ℝ) := by
    have hb2 : b (Sum.inr j) = (0, bW j) := by
      simp [b, Module.Basis.prod_apply]
    rw [hb2]
    simp [e_KW]
  have hT_mat (ε : ℝ) : LinearMap.toMatrix b b (T ε) =
      Matrix.fromBlocks (0 : Matrix Unit Unit ℝ)
        (Matrix.of fun _ j ↦ φ₀ (L₀ (bW j : M → ℝ))) 0 (B + ε • 1) := by
    ext i j
    cases i with
    | inl u =>
      cases j with
      | inl w =>
        simp only [LinearMap.toMatrix_apply, T, LinearEquiv.coe_coe, LinearMap.comp_apply]
        have hlv : (L₀ + ε • P.toLinearMap) v₀ = 0 := by
          simp [L₀, hv₀_ker, hP_v]
        rw [hb_inl, hlv, map_zero]
        simp [b]
      | inr j =>
        simp only [LinearMap.toMatrix_apply, T, LinearEquiv.coe_coe, LinearMap.comp_apply]
        have hPw : P (bW j : M → ℝ) = (bW j : M → ℝ) := by
          rw [hP_apply, show φ₀ (bW j : M → ℝ) = 0 from (bW j).2, zero_smul, sub_zero]
        rw [hb_inr]
        change b.repr (φ₀ (L₀ (bW j : M → ℝ) + ε • P (bW j : M → ℝ)),
          ⟨P (L₀ (bW j : M → ℝ) + ε • P (bW j : M → ℝ)), hφ₀_P _⟩) (Sum.inl u) =
          φ₀ (L₀ (bW j : M → ℝ))
        rw [hPw, map_add, map_smul, show φ₀ (bW j : M → ℝ) = 0 from (bW j).2, smul_zero, add_zero]
        simp [b, b_unit, Module.Basis.prod_repr_inl, Module.Basis.singleton_repr]
    | inr i =>
      cases j with
      | inl w =>
        simp only [LinearMap.toMatrix_apply, T, LinearEquiv.coe_coe, LinearMap.comp_apply]
        have hlv : (L₀ + ε • P.toLinearMap) v₀ = 0 := by
          simp [L₀, hv₀_ker, hP_v]
        rw [hb_inl, hlv, map_zero]
        simp [b]
      | inr j =>
        simp only [LinearMap.toMatrix_apply, T, LinearEquiv.coe_coe, LinearMap.comp_apply]
        have hPw : P (bW j : M → ℝ) = (bW j : M → ℝ) := by
          rw [hP_apply, show φ₀ (bW j : M → ℝ) = 0 from (bW j).2, zero_smul, sub_zero]
        rw [hb_inr]
        have hsub : (e_KW.symm ((L₀ + ε • P.toLinearMap) (bW j : M → ℝ))).2 =
            R_W (bW j) + ε • bW j := Subtype.ext <| by
          change P (L₀ (bW j : M → ℝ) + ε • P (bW j : M → ℝ)) =
            P (L₀ (bW j : M → ℝ)) + ε • (bW j : M → ℝ)
          simp [hPw]
        simp only [b, Module.Basis.prod_repr_inr]
        dsimp only [B]
        rw [hsub, map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
          Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
          smul_eq_mul, LinearMap.toMatrix_apply]
        by_cases hij : i = j <;> simp [hij]
  have hchar (ε : ℝ) :
      (G₀ + ε • LinearMap.toMatrix (Pi.basisFun ℝ M) (Pi.basisFun ℝ M) P.toLinearMap).charpoly =
        Polynomial.X * (B + ε • 1).charpoly := by
    have hL_eq : LinearMap.toMatrix (Pi.basisFun ℝ M) (Pi.basisFun ℝ M)
        (L₀ + ε • P.toLinearMap) =
        G₀ + ε • LinearMap.toMatrix (Pi.basisFun ℝ M) (Pi.basisFun ℝ M) P.toLinearMap := by
      rw [map_add, map_smul]
      congr 1
      ext i j
      simp [L₀, Matrix.mulVec_single]
    have hconj : (L₀ + ε • P.toLinearMap).charpoly = (T ε).charpoly :=
      (LinearEquiv.charpoly_conj e_KW.symm (L₀ + ε • P.toLinearMap)).symm
    rw [← hL_eq, LinearMap.charpoly_toMatrix, hconj, ← LinearMap.charpoly_toMatrix (T ε) b,
      hT_mat ε, Matrix.charpoly_fromBlocks_zero₂₁, Matrix.charpoly, Matrix.det_unique]
    simp [Matrix.charmatrix]
  let rootsB : Multiset ℂ := (B.charpoly.map (algebraMap ℝ ℂ)).roots
  let bad : Finset ℝ :=
    (rootsB.toFinset.filter fun ζ : ℂ ↦ 0 < -ζ.re).image fun ζ : ℂ ↦ -ζ.re
  let ε : ℝ :=
    if hne : bad.Nonempty then min (ε_max / 2) ((bad.min' hne) / 2) else ε_max / 2
  have hε_pos : 0 < ε := by
    dsimp only [ε]
    split_ifs with hne
    · have hmin_mem : bad.min' hne ∈ bad := Finset.min'_mem bad hne
      obtain ⟨ζ, hζ, hζ_eq⟩ := Finset.mem_image.mp hmin_mem
      have hζ_pos : 0 < -ζ.re := (Finset.mem_filter.mp hζ).2
      exact lt_min (half_pos hε_max) (half_pos (hζ_eq ▸ hζ_pos))
    · exact half_pos hε_max
  have hε_lt : ε < ε_max := by
    dsimp only [ε]
    split_ifs with hne
    · exact (min_le_left _ _).trans_lt (half_lt_self hε_max)
    · exact half_lt_self hε_max
  have hε_not_bad : ε ∉ bad := by
    intro hmem
    dsimp only [ε] at hmem
    split_ifs at hmem with hne
    · have hle := Finset.min'_le bad _ hmem
      have hmin_mem : bad.min' hne ∈ bad := Finset.min'_mem bad hne
      obtain ⟨ζ, hζ, hζ_eq⟩ := Finset.mem_image.mp hmin_mem
      have hζ_pos : 0 < -ζ.re := (Finset.mem_filter.mp hζ).2
      have hmin_pos : 0 < bad.min' hne := hζ_eq ▸ hζ_pos
      have hlt : min (ε_max / 2) ((bad.min' hne) / 2) < bad.min' hne :=
        (min_le_right _ _).trans_lt (half_lt_self hmin_pos)
      linarith
    · exact hne ⟨_, hmem⟩
  have hB_shift_nz : ∀ z : ℂ, Polynomial.aeval z (B + ε • 1).charpoly = 0 → z.re ≠ 0 := by
    intro z hz hre0
    rw [matrix_charpoly_add_smul, Polynomial.aeval_comp, Polynomial.aeval_sub,
      Polynomial.aeval_X, Polynomial.aeval_C] at hz
    let ζ : ℂ := z - algebraMap ℝ ℂ ε
    have hζ_mem : ζ ∈ rootsB := by
      rw [Polynomial.mem_roots ((Matrix.charpoly_monic B).map _).ne_zero, Polynomial.IsRoot,
        Polynomial.eval_map]
      exact hz
    have hζ_re : -ζ.re = ε := by
      simp [ζ, hre0]
    have hbad_mem : ε ∈ bad := Finset.mem_image.mpr
      ⟨ζ, Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hζ_mem, hζ_re ▸ hε_pos⟩, hζ_re⟩
    exact hε_not_bad hbad_mem
  let G_ε : Matrix M M ℝ :=
    G₀ + ε • LinearMap.toMatrix (Pi.basisFun ℝ M) (Pi.basisFun ℝ M) P.toLinearMap
  have hGε_v : G_ε *ᵥ v₀ = 0 := by
    dsimp only [G_ε]
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, hv₀_ker, zero_add, smul_eq_zero]
    right
    have hPv_mat :
        LinearMap.toMatrix (Pi.basisFun ℝ M) (Pi.basisFun ℝ M) P.toLinearMap *ᵥ v₀ = P v₀ := by
      change Matrix.mulVecLin (LinearMap.toMatrix' P.toLinearMap) v₀ = P v₀
      rw [← Matrix.toLin'_apply', Matrix.toLin'_toMatrix']
      rfl
    rw [hPv_mat, hP_v]
  have hGε_det : G_ε.det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨v₀, hv₀_ne, hGε_v⟩
  have hGεT_det : G_εᵀ.det = 0 := by rw [Matrix.det_transpose]; exact hGε_det
  obtain ⟨w₀, hw₀_ne, hw₀_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hGεT_det
  have hw₀_left : w₀ ᵥ* G_ε = 0 := by rwa [← Matrix.mulVec_transpose]
  have hB0_ne : Polynomial.aeval (0 : ℂ) (B + ε • 1).charpoly ≠ 0 :=
    fun h0 ↦ hB_shift_nz 0 h0 (by simp)
  have hrm0 : G_ε.charpoly.rootMultiplicity 0 = 1 := by
    have hB0_real : (B + ε • 1).charpoly.eval 0 ≠ 0 := by
      intro h0
      apply hB0_ne
      rw [Polynomial.aeval_def, Polynomial.eval₂_at_zero, Polynomial.coeff_zero_eq_eval_zero,
        h0, map_zero]
    rw [show G_ε.charpoly = Polynomial.X * (B + ε • 1).charpoly from hchar ε,
      Polynomial.rootMultiplicity_mul (mul_ne_zero Polynomial.X_ne_zero
        (Matrix.charpoly_monic _).ne_zero),
      show (Polynomial.X : ℝ[X]) = Polynomial.X - Polynomial.C 0 by simp,
      Polynomial.rootMultiplicity_X_sub_C,
      Polynomial.rootMultiplicity_eq_zero hB0_real, add_zero]
    simp
  have hnz_Gε : ∀ z : ℂ, Polynomial.aeval z G_ε.charpoly = 0 → z ≠ 0 → z.re ≠ 0 := by
    intro z hz hzne
    rw [show G_ε.charpoly = Polynomial.X * (B + ε • 1).charpoly from hchar ε,
      map_mul, Polynomial.aeval_X, mul_eq_zero] at hz
    rcases hz with rfl | hzB
    · exact absurd rfl hzne
    · exact hB_shift_nz z hzB
  let P_C : ℂ[X] := G_ε.charpoly.map (algebraMap ℝ ℂ)
  let Q_C : ℂ[X] := (B + ε • 1).charpoly.map (algebraMap ℝ ℂ)
  have hPQ : P_C = Polynomial.X * Q_C := by
    dsimp only [P_C, Q_C]
    rw [hchar ε, Polynomial.map_mul, Polynomial.map_X]
  have hroots_PQ : P_C.roots = (0 : ℂ) ::ₘ Q_C.roots := by
    rw [hPQ, Polynomial.roots_mul (mul_ne_zero Polynomial.X_ne_zero
      ((Matrix.charpoly_monic _).map _).ne_zero), Polynomial.roots_X, Multiset.singleton_add]
  let κ : ℕ := P_C.roots.countP (fun z : ℂ ↦ z.re < 0)
  have hQ_nz : ∀ z ∈ Q_C.roots, z.re ≠ 0 := by
    intro z hz
    rw [Polynomial.mem_roots ((Matrix.charpoly_monic _).map _).ne_zero, Polynomial.IsRoot,
      Polynomial.eval_map] at hz
    exact hB_shift_nz z hz
  have hQ_card : Q_C.roots.card + 1 = Fintype.card M := by
    have hs : Q_C.Splits := IsAlgClosed.splits _
    rw [← hs.natDegree_eq_card_roots, (Matrix.charpoly_monic _).natDegree_map,
      Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    have hbal := φ₀.toLinearMap.finrank_range_add_finrank_ker
    have hsurj : LinearMap.range φ₀.toLinearMap = ⊤ := by
      rw [eq_top_iff]; intro c _; exact ⟨c • v₀, by simp [hφ₀_v]⟩
    rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_fintype_fun_eq_card] at hbal
    change 1 + dW = Fintype.card M at hbal
    omega
  have hQ_split_count : Q_C.roots.countP (fun z : ℂ ↦ z.re < 0) +
      Q_C.roots.countP (fun z : ℂ ↦ 0 < z.re) = Q_C.roots.card := by
    rw [Multiset.countP_eq_card_filter, Multiset.countP_eq_card_filter, ← Multiset.card_add]
    congr 1
    ext z
    simp only [Multiset.count_add, Multiset.count_filter]
    by_cases hz : z ∈ Q_C.roots
    · have hne := hQ_nz z hz
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · simp [hlt, not_lt.mpr hlt.le]
      · simp [hgt, not_lt.mpr hgt.le]
    · simp [Multiset.count_eq_zero.mpr hz]
  have hcount_pos : P_C.roots.countP (fun z : ℂ ↦ 0 < z.re) = Fintype.card M - κ - 1 := by
    have hκ_Q : κ = Q_C.roots.countP (fun z : ℂ ↦ z.re < 0) := by
      dsimp only [κ]
      rw [hroots_PQ, Multiset.countP_cons_of_neg (p := fun z : ℂ ↦ z.re < 0) Q_C.roots
        (show ¬ ((0 : ℂ).re < 0) by norm_num)]
    rw [hroots_PQ, Multiset.countP_cons_of_neg (p := fun z : ℂ ↦ 0 < z.re) Q_C.roots
      (show ¬ ((0 : ℝ) < (0 : ℂ).re) by norm_num)]
    omega
  exact ⟨ε, κ, w₀, hε_pos, hε_lt,
    ⟨hrm0, hv₀_ne, hGε_v, hw₀_ne, hw₀_left, hnz_Gε, rfl, hcount_pos⟩⟩

end DensityHelpers

section Density

variable {M : Type*} [Fintype M] [DecidableEq M]

/-- **Density of `(SN1)–(SN3)` in `C^∞` with compactly supported perturbations**: given any `C^∞`
one-parameter family `g` having an equilibrium `(x₀, lam₀)` with a zero eigenvalue, any open
neighborhood `U` of `(x₀, lam₀)`, any derivative order `k : ℕ`, and any `ε_err > 0`, there exists
a `C^∞` family `h` satisfying `IsSaddleNodeFamily x₀ lam₀ h` whose difference `h - g` has
topological support contained in `U` and `C^k` norm strictly less than `ε_err` everywhere. -/
theorem exists_saddleNode_perturbation_arbitrarily_close
    {x₀ : M → ℝ} {lam₀ : ℝ} {g : (M → ℝ) → ℝ → (M → ℝ)}
    (hg : HasEquilibriumZeroEig x₀ lam₀ g)
    {U : Set ((M → ℝ) × ℝ)} (hU : IsOpen U) (hxU : (x₀, lam₀) ∈ U)
    (k : ℕ) {ε_err : ℝ} (hε_err : 0 < ε_err) :
    ∃ h : (M → ℝ) → ℝ → (M → ℝ),
      IsSaddleNodeFamily x₀ lam₀ h ∧
      tsupport (fun p ↦ Function.uncurry h p - Function.uncurry g p) ⊆ U ∧
      ∀ i ≤ k, ∀ p : (M → ℝ) × ℝ,
        ‖iteratedFDeriv ℝ i (fun q ↦ Function.uncurry h q - Function.uncurry g q) p‖ < ε_err := by
  classical
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU (x₀, lam₀) hxU
  let χ : ContDiffBump ((x₀, lam₀) : (M → ℝ) × ℝ) :=
    ⟨r / 4, r / 2, by linarith, by linarith⟩
  have hχ_supp : tsupport (χ : (M → ℝ) × ℝ → ℝ) ⊆ U := by
    rw [χ.tsupport_eq]
    exact fun p hp ↦ hr_sub (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hp).trans_lt
      (by simp [χ]; linarith)))
  have hχ_cd : ContDiff ℝ ∞ (χ : (M → ℝ) × ℝ → ℝ) := χ.contDiff
  have hχ_comp : HasCompactSupport (χ : (M → ℝ) × ℝ → ℝ) := χ.hasCompactSupport
  let G₀ : Matrix M M ℝ := spatialJacobian g x₀ lam₀
  obtain ⟨v₀, hv₀_ne, hv₀_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hg.2.2
  let vv : ℝ := v₀ ⬝ᵥ v₀
  have hvv : vv ≠ 0 := fun h0 ↦ hv₀_ne (dotProduct_self_eq_zero.mp h0)
  let φ₀ : (M → ℝ) →L[ℝ] ℝ :=
    vv⁻¹ • ∑ m : M, v₀ m • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : M ↦ ℝ) m
  have hφ₀_apply (y : M → ℝ) : φ₀ y = (v₀ ⬝ᵥ y) / vv := by
    simp [φ₀, dotProduct, div_eq_inv_mul]
  have hφ₀_v : φ₀ v₀ = 1 := by rw [hφ₀_apply, div_self hvv]
  let P : (M → ℝ) →L[ℝ] (M → ℝ) :=
    ContinuousLinearMap.id ℝ (M → ℝ) - φ₀.smulRight v₀
  have hP_apply (y : M → ℝ) : P y = y - φ₀ y • v₀ := rfl
  let Q₁ : (M → ℝ) × ℝ → (M → ℝ) := fun p ↦ χ p • P (p.1 - x₀)
  let ψ₂ : (M → ℝ) × ℝ → ℝ := fun p ↦ χ p * (p.2 - lam₀)
  let ψ₃ : (M → ℝ) × ℝ → ℝ := fun p ↦ χ p * ((φ₀ (p.1 - x₀)) ^ 2 / 2)
  have hQ₁_cd : ContDiff ℝ ∞ Q₁ :=
    hχ_cd.smul (P.contDiff.comp (contDiff_fst.sub contDiff_const))
  have hψ₂_cd : ContDiff ℝ ∞ ψ₂ :=
    hχ_cd.mul (contDiff_snd.sub contDiff_const)
  have hψ₃_cd : ContDiff ℝ ∞ ψ₃ :=
    hχ_cd.mul (((φ₀.contDiff.comp (contDiff_fst.sub contDiff_const)).pow 2).div_const 2)
  obtain ⟨C₁, hC₁_pos, hC₁⟩ :=
    iteratedFDeriv_bound_of_hasCompactSupport hQ₁_cd hχ_comp.smul_right k
  obtain ⟨C₂, hC₂_pos, hC₂⟩ :=
    iteratedFDeriv_bound_of_hasCompactSupport hψ₂_cd hχ_comp.mul_right k
  obtain ⟨C₃, hC₃_pos, hC₃⟩ :=
    iteratedFDeriv_bound_of_hasCompactSupport hψ₃_cd hχ_comp.mul_right k
  let ε_max : ℝ := ε_err / (3 * C₁)
  have hε_max : 0 < ε_max := div_pos hε_err (by positivity)
  obtain ⟨ε, κ, w₀, hε_pos, hε_lt, hSN1_ε⟩ :=
    exists_rankOne_complement_perturbation_of_proj hv₀_ne hv₀_ker hφ₀_v hP_apply hε_max
  have hw₀_ne : w₀ ≠ 0 := hSN1_ε.2.2.2.1
  let ww : ℝ := w₀ ⬝ᵥ w₀
  have hww_nonneg : 0 ≤ ww := Finset.sum_nonneg fun m _ ↦ mul_self_nonneg (w₀ m)
  have hww_pos : 0 < ww := lt_of_le_of_ne hww_nonneg
    (fun h0 ↦ hw₀_ne (dotProduct_self_eq_zero.mp h0.symm))
  have hw₀_norm_pos : 0 < ‖w₀‖ := norm_pos_iff.mpr hw₀_ne
  let δ₂_max : ℝ := ε_err / (3 * C₂ * ‖w₀‖)
  have hδ₂_max : 0 < δ₂_max := div_pos hε_err (by positivity)
  let b₀ : M → ℝ := deriv (fun lam ↦ g x₀ lam) lam₀
  let δ₂ : ℝ := if w₀ ⬝ᵥ b₀ = 0 then δ₂_max / 2 else 0
  have hδ₂_nonneg : 0 ≤ δ₂ := by
    dsimp only [δ₂]; split_ifs <;> linarith
  have hδ₂_lt : δ₂ < δ₂_max := by
    dsimp only [δ₂]; split_ifs <;> linarith
  have hSN2_val : w₀ ⬝ᵥ (b₀ + δ₂ • w₀) ≠ 0 := by
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
    dsimp only [δ₂]
    split_ifs with h0
    · rw [h0, zero_add]
      exact mul_ne_zero (half_pos hδ₂_max).ne' hww_pos.ne'
    · simpa using h0
  let δ₃_max : ℝ := ε_err / (3 * C₃ * ‖w₀‖)
  have hδ₃_max : 0 < δ₃_max := div_pos hε_err (by positivity)
  let q₀ : M → ℝ := fderiv ℝ (fun x ↦ fderiv ℝ (fun y ↦ g y lam₀) x) x₀ v₀ v₀
  let δ₃ : ℝ := if w₀ ⬝ᵥ q₀ = 0 then δ₃_max / 2 else 0
  have hδ₃_nonneg : 0 ≤ δ₃ := by
    dsimp only [δ₃]; split_ifs <;> linarith
  have hδ₃_lt : δ₃ < δ₃_max := by
    dsimp only [δ₃]; split_ifs <;> linarith
  have hSN3_val : w₀ ⬝ᵥ (q₀ + δ₃ • w₀) ≠ 0 := by
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
    dsimp only [δ₃]
    split_ifs with h0
    · rw [h0, zero_add]
      exact mul_ne_zero (half_pos hδ₃_max).ne' hww_pos.ne'
    · simpa using h0
  let Q₂ : (M → ℝ) × ℝ → (M → ℝ) := fun p ↦ ψ₂ p • w₀
  let Q₃ : (M → ℝ) × ℝ → (M → ℝ) := fun p ↦ ψ₃ p • w₀
  let Δ : (M → ℝ) × ℝ → (M → ℝ) := fun p ↦ ε • Q₁ p + δ₂ • Q₂ p + δ₃ • Q₃ p
  let h : (M → ℝ) → ℝ → (M → ℝ) := fun x lam ↦ g x lam + Δ (x, lam)
  have h_sub_g : (fun p ↦ Function.uncurry h p - Function.uncurry g p) = Δ := by
    funext p
    change (g p.1 p.2 + Δ (p.1, p.2)) - g p.1 p.2 = Δ p
    exact add_sub_cancel_left _ _
  have hQ₂_cd : ContDiff ℝ ∞ Q₂ := hψ₂_cd.smul contDiff_const
  have hQ₃_cd : ContDiff ℝ ∞ Q₃ := hψ₃_cd.smul contDiff_const
  have hΔ_cd : ContDiff ℝ ∞ Δ :=
    (((contDiff_const (c := ε)).smul hQ₁_cd).add ((contDiff_const (c := δ₂)).smul hQ₂_cd)).add
      ((contDiff_const (c := δ₃)).smul hQ₃_cd)
  have hh_cd : ContDiff ℝ ∞ (Function.uncurry h) := by
    have heq : Function.uncurry h = fun p ↦ Function.uncurry g p + Δ p := rfl
    rw [heq]
    exact hg.1.add hΔ_cd
  have hΔ_at0 : Δ (x₀, lam₀) = 0 := by
    simp [Δ, Q₁, Q₂, Q₃, ψ₂, ψ₃]
  have hh_eq0 : h x₀ lam₀ = 0 := by
    simp [h, hg.2.1, hΔ_at0]
  have hχ_ev : (χ : (M → ℝ) × ℝ → ℝ) =ᶠ[𝓝 (x₀, lam₀)] 1 := χ.eventuallyEq_one
  have hΔ_lam_ev : (fun lam ↦ Δ (x₀, lam)) =ᶠ[𝓝 lam₀] fun lam ↦ (δ₂ * (lam - lam₀)) • w₀ := by
    have hcomp := (continuous_const.prodMk continuous_id).continuousAt.eventually hχ_ev
    filter_upwards [hcomp] with lam hlam
    have h1 : (χ (x₀, lam) : ℝ) = 1 := hlam
    simp [Δ, Q₁, Q₂, Q₃, ψ₂, ψ₃, h1, smul_smul]
  have hh_deriv_lam : deriv (fun lam ↦ h x₀ lam) lam₀ = b₀ + δ₂ • w₀ := by
    have h1 : (fun lam ↦ h x₀ lam) =ᶠ[𝓝 lam₀]
        fun lam ↦ g x₀ lam + (δ₂ * (lam - lam₀)) • w₀ := by
      filter_upwards [hΔ_lam_ev] with lam hlam
      simp [h, hlam]
    rw [h1.deriv_eq]
    have hg_d : HasDerivAt (fun lam ↦ g x₀ lam) b₀ lam₀ :=
      ((hg.1.contDiffAt.comp lam₀ (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
        (by norm_num)).hasDerivAt
    have hp_d : HasDerivAt (fun lam : ℝ ↦ (δ₂ * (lam - lam₀)) • w₀) (δ₂ • w₀) lam₀ := by
      have hlin : HasDerivAt (fun lam : ℝ ↦ δ₂ * (lam - lam₀)) δ₂ lam₀ := by
        simpa using ((hasDerivAt_id lam₀).sub_const lam₀).const_mul δ₂
      simpa using hlin.smul_const w₀
    exact (hg_d.add hp_d).deriv
  let q_x : (M → ℝ) → (M → ℝ) := fun x ↦
    ε • P (x - x₀) + ((δ₃ / 2) * (φ₀ (x - x₀)) ^ 2) • w₀
  let A_x : (M → ℝ) → (M → ℝ) →L[ℝ] (M → ℝ) := fun x ↦
    ε • P + (δ₃ * φ₀ (x - x₀)) • (φ₀.smulRight w₀)
  have hqx_fderiv (x : M → ℝ) : HasFDerivAt q_x (A_x x) x := by
    have hP_d : HasFDerivAt (fun y ↦ ε • P (y - x₀)) (ε • P) x :=
      ((ε • P).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x₀)).congr_fderiv
        (ContinuousLinearMap.comp_id _)
    have hφ_d : HasFDerivAt (fun y ↦ φ₀ (y - x₀)) φ₀ x :=
      (φ₀.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x₀)).congr_fderiv
        (ContinuousLinearMap.comp_id _)
    have hsq_d : HasFDerivAt (fun y ↦ (φ₀ (y - x₀)) ^ 2)
        ((2 * φ₀ (x - x₀)) • φ₀) x := by
      have hmul := ((hasFDerivAt_id (φ₀ (x - x₀))).pow 2).comp x hφ_d
      refine hmul.congr_fderiv ?_
      ext u
      simp
    have hsc_d : HasFDerivAt (fun y ↦ ((δ₃ / 2) * (φ₀ (y - x₀)) ^ 2) • w₀)
        ((δ₃ * φ₀ (x - x₀)) • (φ₀.smulRight w₀)) x := by
      have h1 := (hsq_d.const_mul (δ₃ / 2)).smul_const w₀
      refine h1.congr_fderiv ?_
      ext u
      simp [smul_smul]
      ring
    exact hP_d.add hsc_d
  have hΔ_x_ev : (fun x ↦ Δ (x, lam₀)) =ᶠ[𝓝 x₀] q_x := by
    have hcomp := (continuous_id.prodMk continuous_const).continuousAt.eventually hχ_ev
    filter_upwards [hcomp] with x hx
    have h1 : (χ (x, lam₀) : ℝ) = 1 := hx
    simp [Δ, Q₁, Q₂, Q₃, ψ₂, ψ₃, q_x, h1, smul_smul]
    congr 1
    ring
  have hh_x_ev : (fun x ↦ h x lam₀) =ᶠ[𝓝 x₀] fun x ↦ g x lam₀ + q_x x := by
    filter_upwards [hΔ_x_ev] with x hx
    simp [h, hx]
  have hh_fderiv_x0 : fderiv ℝ (fun x ↦ h x lam₀) x₀ =
      fderiv ℝ (fun x ↦ g x lam₀) x₀ + ε • P := by
    rw [hh_x_ev.fderiv_eq]
    have hg_d : HasFDerivAt (fun x ↦ g x lam₀) (fderiv ℝ (fun x ↦ g x lam₀) x₀) x₀ :=
      ((hg.1.contDiffAt.comp x₀ (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt
        (by norm_num)).hasFDerivAt
    have hsum : (fun x ↦ g x lam₀ + q_x x) = (fun x ↦ g x lam₀) + q_x := rfl
    rw [hsum, (hg_d.add (hqx_fderiv x₀)).fderiv]
    simp [A_x]
  have hh_jac : spatialJacobian h x₀ lam₀ =
      G₀ + ε • LinearMap.toMatrix (Pi.basisFun ℝ M) (Pi.basisFun ℝ M) P.toLinearMap := by
    rw [spatialJacobian_def, hh_fderiv_x0]
    simp [G₀, spatialJacobian_def, map_add, map_smul]
  have hh_fderiv2_x0 : fderiv ℝ (fun x ↦ fderiv ℝ (fun y ↦ h y lam₀) x) x₀ v₀ v₀ =
      q₀ + δ₃ • w₀ := by
    have h1_ev : (fun x ↦ fderiv ℝ (fun y ↦ h y lam₀) x) =ᶠ[𝓝 x₀]
        fun x ↦ fderiv ℝ (fun y ↦ g y lam₀) x + A_x x := by
      filter_upwards [hh_x_ev.eventuallyEq_nhds] with x hx
      rw [hx.fderiv_eq]
      have hg_d : HasFDerivAt (fun y ↦ g y lam₀) (fderiv ℝ (fun y ↦ g y lam₀) x) x :=
        ((hg.1.contDiffAt.comp x (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt
          (by norm_num)).hasFDerivAt
      have hsum : (fun y ↦ g y lam₀ + q_x y) = (fun y ↦ g y lam₀) + q_x := rfl
      rw [hsum]
      exact (hg_d.add (hqx_fderiv x)).fderiv
    rw [h1_ev.fderiv_eq]
    have hg2 : ContDiff ℝ ∞ (fun x ↦ g x lam₀) :=
      hg.1.comp (contDiff_id.prodMk contDiff_const)
    have hg1_cd : ContDiff ℝ 1 (fderiv ℝ (fun y ↦ g y lam₀)) := hg2.fderiv_right (by norm_num)
    have hg1_d : HasFDerivAt (fun x ↦ fderiv ℝ (fun y ↦ g y lam₀) x)
        (fderiv ℝ (fun x ↦ fderiv ℝ (fun y ↦ g y lam₀) x) x₀) x₀ :=
      (hg1_cd.differentiable one_ne_zero x₀).hasFDerivAt
    have hAx_d : HasFDerivAt A_x
        ((ContinuousLinearMap.smulRight (δ₃ • φ₀) (φ₀.smulRight w₀))) x₀ := by
      have hφ_d : HasFDerivAt (fun x ↦ δ₃ * φ₀ (x - x₀)) (δ₃ • φ₀) x₀ :=
        ((δ₃ • φ₀).hasFDerivAt.comp x₀ ((hasFDerivAt_id x₀).sub_const x₀)).congr_fderiv
          (ContinuousLinearMap.comp_id _)
      have hsc := hφ_d.smul_const (φ₀.smulRight w₀)
      have hAx_eq : A_x = (fun _ ↦ ε • P) +
          fun x ↦ (δ₃ * φ₀ (x - x₀)) • (φ₀.smulRight w₀) := rfl
      rw [hAx_eq]
      exact ((hasFDerivAt_const (ε • P) x₀).add hsc).congr_fderiv (zero_add _)
    have hsum : (fun x ↦ fderiv ℝ (fun y ↦ g y lam₀) x + A_x x) =
        (fun x ↦ fderiv ℝ (fun y ↦ g y lam₀) x) + A_x := rfl
    rw [hsum, (hg1_d.add hAx_d).fderiv]
    simp [q₀, hφ₀_v]
  have hSN1_h : IsSN1 (spatialJacobian h x₀ lam₀) κ v₀ w₀ := by
    rw [hh_jac]
    exact hSN1_ε
  have hSN2_h : IsSN2 h x₀ lam₀ w₀ := by
    rw [isSN2_iff, hh_deriv_lam]
    exact hSN2_val
  have hSN3_h : IsSN3 h x₀ lam₀ v₀ w₀ := by
    rw [isSN3_iff, hh_fderiv2_x0]
    exact hSN3_val
  have hsupp_sub : tsupport (fun p ↦ Function.uncurry h p - Function.uncurry g p) ⊆ U := by
    rw [h_sub_g]
    refine Subset.trans ?_ hχ_supp
    have h1 : tsupport (ε • Q₁) ⊆ tsupport (χ : (M → ℝ) × ℝ → ℝ) :=
      (tsupport_smul_subset_right (fun _ ↦ ε) Q₁).trans (tsupport_smul_subset_left _ _)
    have h2 : tsupport (δ₂ • Q₂) ⊆ tsupport (χ : (M → ℝ) × ℝ → ℝ) :=
      (tsupport_smul_subset_right (fun _ ↦ δ₂) Q₂).trans
        ((tsupport_smul_subset_left _ _).trans
          (tsupport_mul_subset_left (f := (χ : (M → ℝ) × ℝ → ℝ)) (g := fun p ↦ p.2 - lam₀)))
    have h3 : tsupport (δ₃ • Q₃) ⊆ tsupport (χ : (M → ℝ) × ℝ → ℝ) :=
      (tsupport_smul_subset_right (fun _ ↦ δ₃) Q₃).trans
        ((tsupport_smul_subset_left _ _).trans
          (tsupport_mul_subset_left (f := (χ : (M → ℝ) × ℝ → ℝ))
            (g := fun p ↦ (φ₀ (p.1 - x₀)) ^ 2 / 2)))
    exact (tsupport_add _ _).trans (union_subset ((tsupport_add _ _).trans (union_subset h1 h2)) h3)
  have hsmulR_norm : ‖(ContinuousLinearMap.id ℝ ℝ).smulRight w₀‖ ≤ ‖w₀‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun c ↦ by
      simp [norm_smul, mul_comm]
  have hCk_bound : ∀ i ≤ k, ∀ p : (M → ℝ) × ℝ,
      ‖iteratedFDeriv ℝ i (fun q ↦ Function.uncurry h q - Function.uncurry g q) p‖ < ε_err := by
    intro i hi p
    rw [h_sub_g]
    have hQ₁_i : ContDiffAt ℝ i Q₁ p := (hQ₁_cd.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
    have hQ₂_i : ContDiffAt ℝ i Q₂ p := (hQ₂_cd.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
    have hQ₃_i : ContDiffAt ℝ i Q₃ p := (hQ₃_cd.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
    have hψ₂_i : ContDiffAt ℝ i ψ₂ p := (hψ₂_cd.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
    have hψ₃_i : ContDiffAt ℝ i ψ₃ p := (hψ₃_cd.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
    have hadd1 : iteratedFDeriv ℝ i Δ p =
        iteratedFDeriv ℝ i (ε • Q₁) p + iteratedFDeriv ℝ i (δ₂ • Q₂) p +
          iteratedFDeriv ℝ i (δ₃ • Q₃) p := by
      have h12 : ContDiff ℝ i (ε • Q₁ + δ₂ • Q₂) :=
        ((contDiff_const.smul hQ₁_cd).add (contDiff_const.smul hQ₂_cd)).of_le
          (WithTop.coe_le_coe.mpr le_top)
      have h3 : ContDiff ℝ i (δ₃ • Q₃) :=
        (contDiff_const.smul hQ₃_cd).of_le (WithTop.coe_le_coe.mpr le_top)
      have h1 : ContDiff ℝ i (ε • Q₁) :=
        (contDiff_const.smul hQ₁_cd).of_le (WithTop.coe_le_coe.mpr le_top)
      have h2 : ContDiff ℝ i (δ₂ • Q₂) :=
        (contDiff_const.smul hQ₂_cd).of_le (WithTop.coe_le_coe.mpr le_top)
      change iteratedFDeriv ℝ i ((ε • Q₁ + δ₂ • Q₂) + δ₃ • Q₃) p = _
      rw [iteratedFDeriv_add h12 h3, iteratedFDeriv_add h1 h2]
      rfl
    rw [hadd1]
    have hb1 : ‖iteratedFDeriv ℝ i (ε • Q₁) p‖ < ε_err / 3 := by
      rw [iteratedFDeriv_const_smul_apply hQ₁_i, norm_smul, Real.norm_of_nonneg hε_pos.le]
      calc ε * ‖iteratedFDeriv ℝ i Q₁ p‖
          ≤ ε * C₁ := mul_le_mul_of_nonneg_left (hC₁ i hi p) hε_pos.le
        _ < ε_max * C₁ := mul_lt_mul_of_pos_right hε_lt hC₁_pos
        _ = ε_err / 3 := by dsimp only [ε_max]; field_simp
    have hb2 : ‖iteratedFDeriv ℝ i (δ₂ • Q₂) p‖ < ε_err / 3 := by
      rw [iteratedFDeriv_const_smul_apply hQ₂_i, norm_smul, Real.norm_of_nonneg hδ₂_nonneg]
      have hQ₂_norm : ‖iteratedFDeriv ℝ i Q₂ p‖ ≤ C₂ * ‖w₀‖ := by
        change ‖iteratedFDeriv ℝ i (fun q ↦ ψ₂ q • w₀) p‖ ≤ _
        rw [iteratedFDeriv_smul_const_apply hψ₂_i]
        calc ‖((ContinuousLinearMap.id ℝ ℝ).smulRight w₀).compContinuousMultilinearMap
              (iteratedFDeriv ℝ i ψ₂ p)‖
            ≤ ‖(ContinuousLinearMap.id ℝ ℝ).smulRight w₀‖ * ‖iteratedFDeriv ℝ i ψ₂ p‖ :=
              ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
          _ ≤ ‖w₀‖ * C₂ := by gcongr; exact hC₂ i hi p
          _ = C₂ * ‖w₀‖ := by ring
      calc δ₂ * ‖iteratedFDeriv ℝ i Q₂ p‖
          ≤ δ₂ * (C₂ * ‖w₀‖) := mul_le_mul_of_nonneg_left hQ₂_norm hδ₂_nonneg
        _ < δ₂_max * (C₂ * ‖w₀‖) := mul_lt_mul_of_pos_right hδ₂_lt (by positivity)
        _ = ε_err / 3 := by dsimp only [δ₂_max]; field_simp
    have hb3 : ‖iteratedFDeriv ℝ i (δ₃ • Q₃) p‖ < ε_err / 3 := by
      rw [iteratedFDeriv_const_smul_apply hQ₃_i, norm_smul, Real.norm_of_nonneg hδ₃_nonneg]
      have hQ₃_norm : ‖iteratedFDeriv ℝ i Q₃ p‖ ≤ C₃ * ‖w₀‖ := by
        change ‖iteratedFDeriv ℝ i (fun q ↦ ψ₃ q • w₀) p‖ ≤ _
        rw [iteratedFDeriv_smul_const_apply hψ₃_i]
        calc ‖((ContinuousLinearMap.id ℝ ℝ).smulRight w₀).compContinuousMultilinearMap
              (iteratedFDeriv ℝ i ψ₃ p)‖
            ≤ ‖(ContinuousLinearMap.id ℝ ℝ).smulRight w₀‖ * ‖iteratedFDeriv ℝ i ψ₃ p‖ :=
              ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
          _ ≤ ‖w₀‖ * C₃ := by gcongr; exact hC₃ i hi p
          _ = C₃ * ‖w₀‖ := by ring
      calc δ₃ * ‖iteratedFDeriv ℝ i Q₃ p‖
          ≤ δ₃ * (C₃ * ‖w₀‖) := mul_le_mul_of_nonneg_left hQ₃_norm hδ₃_nonneg
        _ < δ₃_max * (C₃ * ‖w₀‖) := mul_lt_mul_of_pos_right hδ₃_lt (by positivity)
        _ = ε_err / 3 := by dsimp only [δ₃_max]; field_simp
    calc ‖iteratedFDeriv ℝ i (ε • Q₁) p + iteratedFDeriv ℝ i (δ₂ • Q₂) p +
          iteratedFDeriv ℝ i (δ₃ • Q₃) p‖
        ≤ ‖iteratedFDeriv ℝ i (ε • Q₁) p + iteratedFDeriv ℝ i (δ₂ • Q₂) p‖ +
            ‖iteratedFDeriv ℝ i (δ₃ • Q₃) p‖ := norm_add_le _ _
      _ ≤ ‖iteratedFDeriv ℝ i (ε • Q₁) p‖ + ‖iteratedFDeriv ℝ i (δ₂ • Q₂) p‖ +
            ‖iteratedFDeriv ℝ i (δ₃ • Q₃) p‖ := by gcongr; exact norm_add_le _ _
      _ < ε_err / 3 + ε_err / 3 + ε_err / 3 := by linarith
      _ = ε_err := by ring
  exact ⟨h, ⟨⟨hh_cd, hh_eq0, Matrix.exists_mulVec_eq_zero_iff.mp ⟨v₀, hv₀_ne, hSN1_h.2.2.1⟩⟩,
    κ, v₀, w₀, hSN1_h, hSN2_h, hSN3_h⟩, hsupp_sub, hCk_bound⟩

end Density

end Papers.arxiv_2209_14705
