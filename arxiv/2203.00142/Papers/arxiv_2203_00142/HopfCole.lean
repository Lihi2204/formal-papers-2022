module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wuchen Li, Hansol Park, "Mean field
   Kuramoto models on graphs", arXiv:2203.00142v1, https://arxiv.org/abs/2203.00142. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_00142.Defs

import Papers.arxiv_2203_00142.FirstOrderGraph
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.ODE.Gronwall

/-!
# Discrete Hopf-Cole Transform and Gradient-Flow Reduction

Formalization of Section 3.4 (`\eqref{D-11}`, `\eqref{D-11-0}`, `\eqref{D-11-2}`,
Proposition , Lemma  / Lemma 3.4) and the complete-graph reduction
`\eqref{F-4-1-0-0-0}` of `arXiv:2203.00142v1` (*Mean field Kuramoto models on graphs* by Wuchen
Li and Hansol Park). All results are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source correspondence

- Source file: `perturbation_220301_.tex` (`arXiv:2203.00142v1`).
- Section 3.1 (`\eqref{F-4-1-0-0-0}`) and Section 3.4 (lines 787–918).

## Formalization Notes

See `README.md#formalization-notes` for verified counterexamples and repairs for the sign
typo in `\eqref{D-11-0}` (`erratum_eqD11_0_counterexample`,
`discreteHamiltonian_reduces_to_gradientAscent`) and the omitted edge weight `\omega_{kl}` in
Lemma 3.4 (`erratum_lemma3_1_counterexample`).
-/

public section

namespace Papers.arxiv_2203_00142

open Set Filter Topology ProbabilityTheory
open scoped BigOperators

section DiscreteHopfCole

/-- First generalized Hopf-Cole variable `ξ_j = (1/2) (∂_j ℱ(ρ) + S_j)` (`\eqref{D-11-2}`). -/
noncomputable def hopfColeXi {V : Type*} [DecidableEq V] (F : (V → ℝ) → ℝ)
    (ρ S : V → ℝ) (j : V) : ℝ := (1 / 2 : ℝ) * (partialDeriv F ρ j + S j)

lemma hopfColeXi_def {V : Type*} [DecidableEq V] (F : (V → ℝ) → ℝ) (ρ S : V → ℝ) (j : V) :
    hopfColeXi F ρ S j = (1 / 2 : ℝ) * (partialDeriv F ρ j + S j) := by rw [hopfColeXi]

/-- Second generalized Hopf-Cole variable `ξ*_j = (1/2) (∂_j ℱ(ρ) - S_j)` (`\eqref{D-11-2}`). -/
noncomputable def hopfColeXiStar {V : Type*} [DecidableEq V] (F : (V → ℝ) → ℝ)
    (ρ S : V → ℝ) (j : V) : ℝ := (1 / 2 : ℝ) * (partialDeriv F ρ j - S j)

lemma hopfColeXiStar_def {V : Type*} [DecidableEq V] (F : (V → ℝ) → ℝ) (ρ S : V → ℝ) (j : V) :
    hopfColeXiStar F ρ S j = (1 / 2 : ℝ) * (partialDeriv F ρ j - S j) := by rw [hopfColeXiStar]

@[simp] theorem hopfColeXi_add_hopfColeXiStar {V : Type*} [DecidableEq V] (F : (V → ℝ) → ℝ)
    (ρ S : V → ℝ) (j : V) :
    hopfColeXi F ρ S j + hopfColeXiStar F ρ S j = partialDeriv F ρ j := by
  rw [hopfColeXi_def, hopfColeXiStar_def]; ring

@[simp] theorem hopfColeXi_sub_hopfColeXiStar {V : Type*} [DecidableEq V] (F : (V → ℝ) → ℝ)
    (ρ S : V → ℝ) (j : V) :
    hopfColeXi F ρ S j - hopfColeXiStar F ρ S j = S j := by
  rw [hopfColeXi_def, hopfColeXiStar_def]; ring

/-- Algebraic bijection between `(∂ℱ, S)` and `(ξ, ξ*)` (`\eqref{D-11-2}`). -/
theorem hopfCole_bijection_iff {V : Type*} [DecidableEq V] (F : (V → ℝ) → ℝ)
    (ρ S xi xiStar : V → ℝ) :
    (∀ j, xi j = hopfColeXi F ρ S j ∧ xiStar j = hopfColeXiStar F ρ S j) ↔
      (∀ j, partialDeriv F ρ j = xi j + xiStar j ∧ S j = xi j - xiStar j) := by
  refine ⟨fun h j ↦ ?_, fun h j ↦ ?_⟩
  · rcases h j with ⟨h1, h2⟩; rw [h1, h2]
    exact ⟨(hopfColeXi_add_hopfColeXiStar F ρ S j).symm,
      (hopfColeXi_sub_hopfColeXiStar F ρ S j).symm⟩
  · rcases h j with ⟨h1, h2⟩; rw [hopfColeXi_def, hopfColeXiStar_def, h1, h2]; constructor <;> ring

/-- Discrete generalized Hopf-Cole ODE system (`\eqref{D-12}`) on a finite simple graph `G`. -/
structure SolvesDiscreteHopfCole {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ω : V → V → ℝ) (θ : ℝ → ℝ → ℝ)
    (F : (V → ℝ) → ℝ) (ρ xi xiStar : ℝ → V → ℝ) : Prop where
  deriv_xi : ∀ t ≥ 0, ∀ j : V, HasDerivAt (fun s ↦ xi s j)
    (∑ k : V, ∑ l ∈ G.neighborFinset k,
        partialDeriv2 F (ρ t) j k * ω k l * θ (ρ t k) (ρ t l) * (xi t k - xi t l) +
      ∑ l ∈ G.neighborFinset j, ω j l * (xiStar t l - xiStar t j) * (xi t l - xi t j) *
        partialTheta1 θ (ρ t j) (ρ t l)) t
  deriv_xiStar : ∀ t ≥ 0, ∀ j : V, HasDerivAt (fun s ↦ xiStar s j)
    (-∑ k : V, ∑ l ∈ G.neighborFinset k,
        partialDeriv2 F (ρ t) j k * ω k l * θ (ρ t k) (ρ t l) * (xiStar t k - xiStar t l) -
      ∑ l ∈ G.neighborFinset j, ω j l * (xiStar t l - xiStar t j) * (xi t l - xi t j) *
        partialTheta1 θ (ρ t j) (ρ t l)) t

private lemma sum_neighbor_swap {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → V → ℝ) :
    (∑ k : V, ∑ l ∈ G.neighborFinset k, f k l) = ∑ l : V, ∑ k ∈ G.neighborFinset l, f k l := by
  classical
  simp only [Finset.sum_sigma']
  exact Finset.sum_nbij' (fun x ↦ ⟨x.2, x.1⟩) (fun x ↦ ⟨x.2, x.1⟩)
    (fun _ hx ↦ by simpa [G.adj_comm] using hx) (fun _ hx ↦ by simpa [G.adj_comm] using hx)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

private lemma differentiable_partialDeriv {V : Type*} [Fintype V] [DecidableEq V]
    {F : (V → ℝ) → ℝ} (hF : ContDiff ℝ 2 F) (i : V) :
    Differentiable ℝ (fun η : V → ℝ ↦ partialDeriv F η i) := by
  have hf := (hF.fderiv_right (m := 1) (by decide)).differentiable (by decide)
  rw [show (fun η : V → ℝ ↦ partialDeriv F η i) =
      fun η ↦ ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ) : V → ℝ) (fderiv ℝ F η) from
    funext fun η ↦ by rw [partialDeriv_def]; rfl]
  exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ) : V → ℝ)).differentiable.comp hf

private lemma hasDerivAt_coord_path {V : Type*} [Finite V] [DecidableEq V]
    {G : (V → ℝ) → ℝ} {ρ₀ : V → ℝ} (hG : DifferentiableAt ℝ G ρ₀) (j : V) :
    HasDerivAt (fun s : ℝ ↦ G (fun i ↦ ρ₀ i + if i = j then s else 0))
      (partialDeriv G ρ₀ j) 0 := by
  let _ := Fintype.ofFinite V
  have hpath : ∀ i : V, HasDerivAt (fun s : ℝ ↦ ρ₀ i + if i = j then s else 0)
      (if i = j then 1 else 0) 0 := fun i ↦ by
    by_cases hij : i = j
    · subst hij; simpa using (hasDerivAt_id (0 : ℝ)).const_add (ρ₀ i)
    · simp only [hij, ite_false, add_zero]; exact hasDerivAt_const (0 : ℝ) (ρ₀ i)
  refine (hasDerivAt_comp_pi (ρ := fun s i ↦ ρ₀ i + if i = j then s else 0)
    (ρ' := fun _ i ↦ if i = j then 1 else 0) (by simpa using hG) hpath).congr_deriv ?_
  simp [mul_ite]

private lemma partialDeriv_hamiltonianPotential_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {ω : V → V → ℝ} (hω : ∀ i j, ω i j = ω j i)
    {θ : ℝ → ℝ → ℝ} (hθsym : ∀ x y, θ x y = θ y x)
    (hθdiff : Differentiable ℝ (fun p : ℝ × ℝ ↦ θ p.1 p.2))
    {F : (V → ℝ) → ℝ} (hF : ContDiff ℝ 2 F) (ρ₀ : V → ℝ) (j : V) :
    partialDeriv (fun η ↦ (1 / 2 : ℝ) * ∑ k : V, ∑ l ∈ G.neighborFinset k,
        (ω k l / 2) * (partialDeriv F η k - partialDeriv F η l) ^ 2 * θ (η k) (η l)) ρ₀ j =
      ∑ k : V, ∑ l ∈ G.neighborFinset k, partialDeriv2 F ρ₀ j k * ω k l * θ (ρ₀ k) (ρ₀ l) *
        (partialDeriv F ρ₀ k - partialDeriv F ρ₀ l) +
      (1 / 2 : ℝ) * ∑ l ∈ G.neighborFinset j, ω j l *
        (partialDeriv F ρ₀ j - partialDeriv F ρ₀ l) ^ 2 * partialTheta1 θ (ρ₀ j) (ρ₀ l) := by
  let γ : ℝ → V → ℝ := fun s i ↦ ρ₀ i + if i = j then s else 0
  have hγ0 : γ 0 = ρ₀ := funext fun i ↦ by simp [γ]
  have hγ_d : ∀ i : V, HasDerivAt (fun s ↦ γ s i) (if i = j then 1 else 0) 0 := fun i ↦ by
    by_cases hij : i = j
    · subst hij; simpa [γ] using (hasDerivAt_id (0 : ℝ)).const_add (ρ₀ i)
    · simp only [γ, hij, ite_false, add_zero]; exact hasDerivAt_const (0 : ℝ) (ρ₀ i)
  have hFpart := fun i ↦ differentiable_partialDeriv hF i
  have hθcomp : ∀ k l : V, Differentiable ℝ (fun η : V → ℝ ↦ θ (η k) (η l)) := fun k l ↦
    hθdiff.comp
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) k).differentiable).prodMk
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) l).differentiable))
  let VF : (V → ℝ) → ℝ := fun η ↦ (1 / 2 : ℝ) * ∑ k : V, ∑ l ∈ G.neighborFinset k,
    (ω k l / 2) * (partialDeriv F η k - partialDeriv F η l) ^ 2 * θ (η k) (η l)
  have hVF_diff : DifferentiableAt ℝ VF ρ₀ := (DifferentiableAt.fun_sum fun k _ ↦
    DifferentiableAt.fun_sum fun l _ ↦ (((((hFpart k ρ₀).sub (hFpart l ρ₀)).pow 2).const_mul
      _).mul (hθcomp k l ρ₀))).const_mul _
  have hF_d : ∀ k : V, HasDerivAt (fun s ↦ partialDeriv F (γ s) k)
      (partialDeriv2 F ρ₀ j k) 0 := fun k ↦ by
    simpa only [partialDeriv2_def] using hasDerivAt_coord_path (hFpart k ρ₀) j
  have hterm : ∀ k l : V, HasDerivAt
      (fun s ↦ (ω k l / 2) * (partialDeriv F (γ s) k - partialDeriv F (γ s) l) ^ 2 *
        θ (γ s k) (γ s l))
      ((ω k l * (partialDeriv F ρ₀ k - partialDeriv F ρ₀ l) *
        (partialDeriv2 F ρ₀ j k - partialDeriv2 F ρ₀ j l)) * θ (ρ₀ k) (ρ₀ l) +
        (ω k l / 2) * (partialDeriv F ρ₀ k - partialDeriv F ρ₀ l) ^ 2 *
          (partialTheta1 θ (ρ₀ k) (ρ₀ l) * (if k = j then 1 else 0) +
           partialTheta2 θ (ρ₀ k) (ρ₀ l) * (if l = j then 1 else 0))) 0 := fun k l ↦ by
    have hsq : HasDerivAt
        (fun s ↦ (ω k l / 2) * (partialDeriv F (γ s) k - partialDeriv F (γ s) l) ^ 2)
        (ω k l * (partialDeriv F ρ₀ k - partialDeriv F ρ₀ l) *
          (partialDeriv2 F ρ₀ j k - partialDeriv2 F ρ₀ j l)) 0 :=
      ((((hF_d k).sub (hF_d l)).pow 2).const_mul (ω k l / 2)).congr_deriv (by
        dsimp only [Pi.sub_apply]
        simp only [hγ0, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring)
    have hth := hasDerivAt_theta_comp (by simpa [hγ0] using hθdiff (ρ₀ k, ρ₀ l))
      (hγ_d k) (hγ_d l)
    rw [hγ0] at hth
    exact (hsq.mul hth).congr_deriv (by simp only [hγ0])
  rw [(hasDerivAt_coord_path hVF_diff j).unique
    ((HasDerivAt.fun_sum fun k _ ↦ HasDerivAt.fun_sum fun l _ ↦ hterm k l).const_mul (1 / 2))]
  let A : V → V → ℝ := fun k l ↦ partialDeriv2 F ρ₀ j k * ω k l * θ (ρ₀ k) (ρ₀ l) *
    (partialDeriv F ρ₀ k - partialDeriv F ρ₀ l)
  let B : V → V → ℝ := fun k l ↦ partialDeriv2 F ρ₀ j l * ω k l * θ (ρ₀ k) (ρ₀ l) *
    (partialDeriv F ρ₀ k - partialDeriv F ρ₀ l)
  let T1 : V → V → ℝ := fun k l ↦ if k = j then ω k l *
    (partialDeriv F ρ₀ k - partialDeriv F ρ₀ l) ^ 2 * partialTheta1 θ (ρ₀ k) (ρ₀ l) else 0
  let T2 : V → V → ℝ := fun k l ↦ if l = j then ω k l *
    (partialDeriv F ρ₀ k - partialDeriv F ρ₀ l) ^ 2 * partialTheta2 θ (ρ₀ k) (ρ₀ l) else 0
  have hB_eq : (∑ k : V, ∑ l ∈ G.neighborFinset k, B k l) =
      -∑ k : V, ∑ l ∈ G.neighborFinset k, A k l := by
    rw [sum_neighbor_swap G B, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_; rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by simp only [A, B, hω k l, hθsym (ρ₀ k) (ρ₀ l)]; ring
  have hT1_eq : (∑ k : V, ∑ l ∈ G.neighborFinset k, T1 k l) =
      ∑ l ∈ G.neighborFinset j, ω j l * (partialDeriv F ρ₀ j - partialDeriv F ρ₀ l) ^ 2 *
        partialTheta1 θ (ρ₀ j) (ρ₀ l) := by
    have hrow : ∀ k : V, (∑ l ∈ G.neighborFinset k, T1 k l) = if k = j then
        ∑ l ∈ G.neighborFinset j, ω j l * (partialDeriv F ρ₀ j - partialDeriv F ρ₀ l) ^ 2 *
          partialTheta1 θ (ρ₀ j) (ρ₀ l) else 0 := fun k ↦ by
      by_cases hkj : k = j
      · subst hkj; simp [T1]
      · simp [T1, hkj]
    simp_rw [hrow, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hT2_eq : (∑ k : V, ∑ l ∈ G.neighborFinset k, T2 k l) =
      ∑ l ∈ G.neighborFinset j, ω j l * (partialDeriv F ρ₀ j - partialDeriv F ρ₀ l) ^ 2 *
        partialTheta1 θ (ρ₀ j) (ρ₀ l) := by
    rw [sum_neighbor_swap G T2]
    have hrow : ∀ l : V, (∑ k ∈ G.neighborFinset l, T2 k l) = if l = j then
        ∑ k ∈ G.neighborFinset j, ω j k * (partialDeriv F ρ₀ j - partialDeriv F ρ₀ k) ^ 2 *
          partialTheta1 θ (ρ₀ j) (ρ₀ k) else 0 := fun l ↦ by
      by_cases hlj : l = j
      · subst hlj; simp only [T2, ite_true]
        exact Finset.sum_congr rfl fun k _ ↦ by
          rw [hω k l, partialTheta2_eq_partialTheta1_swap hθsym (ρ₀ k) (ρ₀ l)]; ring
      · simp [T2, hlj]
    simp_rw [hrow, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hpt : ∀ k l : V, (ω k l * (partialDeriv F ρ₀ k - partialDeriv F ρ₀ l) *
        (partialDeriv2 F ρ₀ j k - partialDeriv2 F ρ₀ j l)) * θ (ρ₀ k) (ρ₀ l) +
        (ω k l / 2) * (partialDeriv F ρ₀ k - partialDeriv F ρ₀ l) ^ 2 *
          (partialTheta1 θ (ρ₀ k) (ρ₀ l) * (if k = j then 1 else 0) +
           partialTheta2 θ (ρ₀ k) (ρ₀ l) * (if l = j then 1 else 0)) =
      (A k l - B k l) + ((1 / 2 : ℝ) * T1 k l + (1 / 2 : ℝ) * T2 k l) := fun k l ↦ by
    simp only [A, B, T1, T2]; split_ifs <;> ring
  simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    hB_eq, hT1_eq, hT2_eq]
  change (1 / 2 : ℝ) * (_ - -_ + (_ + _)) = _; ring

/-- Proposition  (forward direction): if `(ρ, S)` solves `\eqref{D-10}`, then the
Hopf-Cole variables `(ξ, ξ*)` of `\eqref{D-11-2}` solve `\eqref{D-12}`. -/
theorem solvesDiscreteHopfCole_of_solvesDiscreteHamiltonian
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {ω : V → V → ℝ} (hω : ∀ i j, ω i j = ω j i)
    {θ : ℝ → ℝ → ℝ} (hθsym : ∀ x y, θ x y = θ y x)
    (hθdiff : Differentiable ℝ (fun p : ℝ × ℝ ↦ θ p.1 p.2))
    {F : (V → ℝ) → ℝ} (hF : ContDiff ℝ 2 F)
    {ρ S : ℝ → V → ℝ} (hsol : SolvesDiscreteHamiltonian G ω θ F ρ S) :
    SolvesDiscreteHopfCole G ω θ F ρ
      (fun t ↦ hopfColeXi F (ρ t) (S t)) (fun t ↦ hopfColeXiStar F (ρ t) (S t)) := by
  have hFpart := fun j ↦ differentiable_partialDeriv hF j
  have hderiv_part : ∀ t ≥ 0, ∀ j : V, HasDerivAt (fun s ↦ partialDeriv F (ρ s) j)
      (∑ k : V, ∑ l ∈ G.neighborFinset k,
        partialDeriv2 F (ρ t) j k * ω k l * (S t k - S t l) * θ (ρ t k) (ρ t l)) t :=
    fun t ht j ↦ (hasDerivAt_comp_pi
      (ρ' := fun s k ↦ ∑ l ∈ G.neighborFinset k, ω k l * (S s k - S s l) * θ (ρ s k) (ρ s l))
      (hFpart j (ρ t)) (hsol.deriv_rho t ht)).congr_deriv (Finset.sum_congr rfl fun k _ ↦ by
      rw [← partialDeriv2_def, partialDeriv2_symm (hF.contDiffAt) k j, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by ring)
  constructor
  · intro t ht j
    let S1 := ∑ k : V, ∑ l ∈ G.neighborFinset k,
      partialDeriv2 F (ρ t) j k * ω k l * (S t k - S t l) * θ (ρ t k) (ρ t l)
    let S2 := ∑ k : V, ∑ l ∈ G.neighborFinset k, partialDeriv2 F (ρ t) j k * ω k l *
      θ (ρ t k) (ρ t l) * (partialDeriv F (ρ t) k - partialDeriv F (ρ t) l)
    let B1 := ∑ l ∈ G.neighborFinset j,
      ω j l * (S t j - S t l) ^ 2 * partialTheta1 θ (ρ t j) (ρ t l)
    let B2 := ∑ l ∈ G.neighborFinset j, ω j l *
      (partialDeriv F (ρ t) j - partialDeriv F (ρ t) l) ^ 2 * partialTheta1 θ (ρ t j) (ρ t l)
    change HasDerivAt (fun s ↦ (1 / 2 : ℝ) * (partialDeriv F (ρ s) j + S s j)) _ t
    refine (((hderiv_part t ht j).add (hsol.deriv_S t ht j)).const_mul (1 / 2)).congr_deriv ?_
    rw [partialDeriv_hamiltonianPotential_eq G hω hθsym hθdiff hF (ρ t) j]
    change (1 / 2 : ℝ) * (S1 + (-(1 / 2 : ℝ) * B1 + (S2 + (1 / 2 : ℝ) * B2))) = _
    rw [show (1 / 2 : ℝ) * (S1 + (-(1 / 2 : ℝ) * B1 + (S2 + (1 / 2 : ℝ) * B2))) =
        (1 / 2 : ℝ) * (S1 + S2) + (1 / 4 : ℝ) * (B2 - B1) by ring]
    congr 1
    · simp only [S1, S2, hopfColeXi_def, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    · simp only [B1, B2, hopfColeXi_def, hopfColeXiStar_def, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun l _ ↦ by ring
  · intro t ht j
    let S1 := ∑ k : V, ∑ l ∈ G.neighborFinset k,
      partialDeriv2 F (ρ t) j k * ω k l * (S t k - S t l) * θ (ρ t k) (ρ t l)
    let S2 := ∑ k : V, ∑ l ∈ G.neighborFinset k, partialDeriv2 F (ρ t) j k * ω k l *
      θ (ρ t k) (ρ t l) * (partialDeriv F (ρ t) k - partialDeriv F (ρ t) l)
    let B1 := ∑ l ∈ G.neighborFinset j,
      ω j l * (S t j - S t l) ^ 2 * partialTheta1 θ (ρ t j) (ρ t l)
    let B2 := ∑ l ∈ G.neighborFinset j, ω j l *
      (partialDeriv F (ρ t) j - partialDeriv F (ρ t) l) ^ 2 * partialTheta1 θ (ρ t j) (ρ t l)
    change HasDerivAt (fun s ↦ (1 / 2 : ℝ) * (partialDeriv F (ρ s) j - S s j)) _ t
    refine (((hderiv_part t ht j).sub (hsol.deriv_S t ht j)).const_mul (1 / 2)).congr_deriv ?_
    rw [partialDeriv_hamiltonianPotential_eq G hω hθsym hθdiff hF (ρ t) j]
    change (1 / 2 : ℝ) * (S1 - (-(1 / 2 : ℝ) * B1 + (S2 + (1 / 2 : ℝ) * B2))) = _
    rw [show (1 / 2 : ℝ) * (S1 - (-(1 / 2 : ℝ) * B1 + (S2 + (1 / 2 : ℝ) * B2))) =
        -((1 / 2 : ℝ) * (S2 - S1)) - (1 / 4 : ℝ) * (B2 - B1) by ring]
    congr 1
    · simp only [S1, S2, hopfColeXiStar_def, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    · simp only [B1, B2, hopfColeXi_def, hopfColeXiStar_def, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun l _ ↦ by ring

/-- Proposition  (equivalence): `(ρ, S)` solves `SolvesDiscreteHamiltonian` iff
the Hopf-Cole variables `(ξ, ξ*)` solve `SolvesDiscreteHopfCole` together with the `ρ` continuity
equation. -/
theorem solvesDiscreteHamiltonian_iff_solvesDiscreteHopfCole
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {ω : V → V → ℝ} (hω : ∀ i j, ω i j = ω j i)
    {θ : ℝ → ℝ → ℝ} (hθsym : ∀ x y, θ x y = θ y x)
    (hθdiff : Differentiable ℝ (fun p : ℝ × ℝ ↦ θ p.1 p.2))
    {F : (V → ℝ) → ℝ} (hF : ContDiff ℝ 2 F) {ρ S : ℝ → V → ℝ} :
    SolvesDiscreteHamiltonian G ω θ F ρ S ↔
      (SolvesDiscreteHopfCole G ω θ F ρ
          (fun t ↦ hopfColeXi F (ρ t) (S t)) (fun t ↦ hopfColeXiStar F (ρ t) (S t)) ∧
        ∀ t ≥ 0, ∀ j : V, HasDerivAt (fun s ↦ ρ s j)
          (∑ l ∈ G.neighborFinset j, ω j l * (S t j - S t l) * θ (ρ t j) (ρ t l)) t) := by
  refine ⟨fun h ↦ ⟨solvesDiscreteHopfCole_of_solvesDiscreteHamiltonian G hω hθsym hθdiff hF h,
    h.deriv_rho⟩, fun ⟨hhc, hrho⟩ ↦ ⟨hrho, fun t ht j ↦ ?_⟩⟩
  rw [show (fun s ↦ S s j) = fun s ↦ hopfColeXi F (ρ s) (S s) j - hopfColeXiStar F (ρ s) (S s) j
    from funext fun s ↦ (hopfColeXi_sub_hopfColeXiStar F (ρ s) (S s) j).symm]
  refine ((hhc.deriv_xi t ht j).sub (hhc.deriv_xiStar t ht j)).congr_deriv ?_
  rw [partialDeriv_hamiltonianPotential_eq G hω hθsym hθdiff hF (ρ t) j]
  simp only [hopfColeXi_def, hopfColeXiStar_def]
  have h1 : (∑ k : V, ∑ l ∈ G.neighborFinset k, partialDeriv2 F (ρ t) j k * ω k l *
        θ (ρ t k) (ρ t l) * ((1 / 2 : ℝ) * (partialDeriv F (ρ t) k + S t k) -
          (1 / 2 : ℝ) * (partialDeriv F (ρ t) l + S t l))) +
      ∑ k : V, ∑ l ∈ G.neighborFinset k, partialDeriv2 F (ρ t) j k * ω k l *
        θ (ρ t k) (ρ t l) * ((1 / 2 : ℝ) * (partialDeriv F (ρ t) k - S t k) -
          (1 / 2 : ℝ) * (partialDeriv F (ρ t) l - S t l)) =
      ∑ k : V, ∑ l ∈ G.neighborFinset k, partialDeriv2 F (ρ t) j k * ω k l * θ (ρ t k) (ρ t l) *
        (partialDeriv F (ρ t) k - partialDeriv F (ρ t) l) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  have h2 : 2 * ∑ l ∈ G.neighborFinset j, ω j l *
        ((1 / 2 : ℝ) * (partialDeriv F (ρ t) l - S t l) -
          (1 / 2 : ℝ) * (partialDeriv F (ρ t) j - S t j)) *
        ((1 / 2 : ℝ) * (partialDeriv F (ρ t) l + S t l) -
          (1 / 2 : ℝ) * (partialDeriv F (ρ t) j + S t j)) * partialTheta1 θ (ρ t j) (ρ t l) =
      -(1 / 2 : ℝ) * ∑ l ∈ G.neighborFinset j,
          ω j l * (S t j - S t l) ^ 2 * partialTheta1 θ (ρ t j) (ρ t l) +
        (1 / 2 : ℝ) * ∑ l ∈ G.neighborFinset j,
          ω j l * (partialDeriv F (ρ t) j - partialDeriv F (ρ t) l) ^ 2 *
            partialTheta1 θ (ρ t j) (ρ t l) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  linarith

end DiscreteHopfCole

section Lemma31AndGradientReduction

private lemma graph_linear_gronwall_zero {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {a : ℝ → V → V → V → ℝ} {b : ℝ → V → V → ℝ} {u : ℝ → V → ℝ}
    (ha : ∀ j k l, ContinuousOn (fun t ↦ a t j k l) (Ici 0))
    (hb : ∀ j l, ContinuousOn (fun t ↦ b t j l) (Ici 0))
    (hderiv : ∀ t ≥ 0, ∀ j : V, HasDerivAt (fun s ↦ u s j)
      (∑ k : V, ∑ l ∈ G.neighborFinset k, a t j k l * (u t k - u t l) +
        ∑ l ∈ G.neighborFinset j, b t j l * (u t l - u t j)) t)
    (h0 : ∀ j, u 0 j = 0) : ∀ t ≥ 0, ∀ j : V, u t j = 0 := by
  intro t ht j; let T : ℝ := max t 1
  have ha_bdd : ∀ j k l, ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Icc 0 T, |a s j k l| ≤ M := fun j k l ↦ by
    obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image ((ha j k l).abs.mono fun _ hs ↦ hs.1)
    exact ⟨max M 0, le_max_right _ _, fun s hs ↦ (hM ⟨s, hs, rfl⟩).trans (le_max_left _ _)⟩
  have hb_bdd : ∀ j l, ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Icc 0 T, |b s j l| ≤ M := fun j l ↦ by
    obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image ((hb j l).abs.mono fun _ hs ↦ hs.1)
    exact ⟨max M 0, le_max_right _ _, fun s hs ↦ (hM ⟨s, hs, rfl⟩).trans (le_max_left _ _)⟩
  choose Ma hMa0 hMa using ha_bdd; choose Mb hMb0 hMb using hb_bdd
  let term : V → ℝ := fun v ↦
    2 * ((∑ k : V, ∑ l ∈ G.neighborFinset k, Ma v k l) + ∑ l ∈ G.neighborFinset v, Mb v l)
  let K : ℝ := ∑ v : V, term v
  let u' : ℝ → V → ℝ := fun s j' ↦
    ∑ k : V, ∑ l ∈ G.neighborFinset k, a s j' k l * (u s k - u s l) +
      ∑ l ∈ G.neighborFinset j', b s j' l * (u s l - u s j')
  have hterm0 : ∀ v : V, 0 ≤ term v := fun v ↦ mul_nonneg (by norm_num)
    (add_nonneg (Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun l _ ↦ hMa0 v k l)
      (Finset.sum_nonneg fun l _ ↦ hMb0 v l))
  have hbound : ∀ s ∈ Ico 0 T, ‖u' s‖ ≤ K * ‖u s‖ := fun s hs ↦ by
    have hsIcc : s ∈ Icc 0 T := ⟨hs.1, hs.2.le⟩
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg (Finset.sum_nonneg fun v _ ↦ hterm0 v)
      (norm_nonneg _))]
    intro j'
    have hdiff : ∀ p q : V, |u s p - u s q| ≤ 2 * ‖u s‖ := fun p q ↦ by
      calc |u s p - u s q| ≤ |u s p| + |u s q| := abs_sub _ _
        _ ≤ ‖u s‖ + ‖u s‖ := by
          simpa only [Real.norm_eq_abs] using
            add_le_add (norm_le_pi_norm (u s) p) (norm_le_pi_norm (u s) q)
        _ = 2 * ‖u s‖ := (two_mul ‖u s‖).symm
    have h1 : |∑ k : V, ∑ l ∈ G.neighborFinset k, a s j' k l * (u s k - u s l)| ≤
        (2 * ∑ k : V, ∑ l ∈ G.neighborFinset k, Ma j' k l) * ‖u s‖ :=
      (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun k _ ↦
        (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun l _ ↦
          abs_mul _ _)).trans <| (Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦
        mul_le_mul (hMa j' k l s hsIcc) (hdiff k l) (abs_nonneg _) (hMa0 j' k l)).trans_eq
        (by simp_rw [← Finset.sum_mul]; ring)
    have h2 : |∑ l ∈ G.neighborFinset j', b s j' l * (u s l - u s j')| ≤
        (2 * ∑ l ∈ G.neighborFinset j', Mb j' l) * ‖u s‖ :=
      (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun l _ ↦
        abs_mul _ _) |>.trans <| (Finset.sum_le_sum fun l _ ↦
        mul_le_mul (hMb j' l s hsIcc) (hdiff l j') (abs_nonneg _) (hMb0 j' l)).trans_eq
        (by rw [← Finset.sum_mul]; ring)
    have hj' : term j' ≤ K := Finset.single_le_sum (fun v _ ↦ hterm0 v) (Finset.mem_univ j')
    calc ‖u' s j'‖ = |u' s j'| := Real.norm_eq_abs _
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add h1 h2)
      _ = term j' * ‖u s‖ := by simp only [term]; ring
      _ ≤ K * ‖u s‖ := mul_le_mul_of_nonneg_right hj' (norm_nonneg _)
  have hu_cont : ContinuousOn u (Icc 0 T) :=
    continuousOn_pi.mpr fun j' s hs ↦ (hderiv s hs.1 j').continuousAt.continuousWithinAt
  have hu_deriv : ∀ s ∈ Ico 0 T, HasDerivWithinAt u (u' s) (Ici s) s := fun s hs ↦
    (hasDerivAt_pi.mpr (hderiv s hs.1)).hasDerivWithinAt
  exact congrFun (eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    hu_cont hu_deriv (funext h0) hbound t ⟨ht, le_max_left t 1⟩) j

private lemma continuousOn_partialDeriv2_comp {V : Type*} [Fintype V] [DecidableEq V]
    {F : (V → ℝ) → ℝ} (hF : ContDiff ℝ 2 F) {ρ : ℝ → V → ℝ}
    (hρ : ∀ j, ContinuousOn (fun t ↦ ρ t j) (Ici 0)) (j k : V) :
    ContinuousOn (fun t ↦ partialDeriv2 F (ρ t) j k) (Ici 0) := by
  have hF2 := (hF.fderiv_right (m := 1) (by decide)).continuous_fderiv one_ne_zero
  have happ : (fun η : V → ℝ ↦ partialDeriv2 F η j k) =
      fun η ↦ ContinuousLinearMap.apply ℝ ℝ (Pi.single k (1 : ℝ) : V → ℝ)
        (ContinuousLinearMap.apply ℝ ((V → ℝ) →L[ℝ] ℝ) (Pi.single j (1 : ℝ) : V → ℝ)
          (fderiv ℝ (fderiv ℝ F) η)) := funext fun η ↦ by
    have h1 : HasFDerivAt (fun x : V → ℝ ↦ partialDeriv F x k)
        ((ContinuousLinearMap.apply ℝ ℝ (Pi.single k (1 : ℝ) : V → ℝ)).comp
          (fderiv ℝ (fderiv ℝ F) η)) η := by
      rw [show (fun x : V → ℝ ↦ partialDeriv F x k) =
          fun x ↦ ContinuousLinearMap.apply ℝ ℝ (Pi.single k (1 : ℝ) : V → ℝ) (fderiv ℝ F x) from
        funext fun x ↦ by rw [partialDeriv_def]; rfl]
      exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single k (1 : ℝ) : V → ℝ)).hasFDerivAt.comp η
        ((hF.fderiv_right (m := 1) (by decide)).differentiable (by decide) η).hasFDerivAt
    rw [partialDeriv2_def, partialDeriv_def, h1.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  change ContinuousOn ((fun η : V → ℝ ↦ partialDeriv2 F η j k) ∘ ρ) (Ici 0)
  rw [happ]
  exact ((ContinuousLinearMap.apply ℝ ℝ (Pi.single k (1 : ℝ) : V → ℝ)).continuous.comp
    ((ContinuousLinearMap.apply ℝ ((V → ℝ) →L[ℝ] ℝ)
      (Pi.single j (1 : ℝ) : V → ℝ)).continuous.comp hF2)).comp_continuousOn
    (continuousOn_pi.mpr hρ)

private lemma continuousOn_partialTheta1_comp {V : Type*}
    {θ : ℝ → ℝ → ℝ} (hθ : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ θ p.1 p.2))
    {ρ : ℝ → V → ℝ} (hρ : ∀ j, ContinuousOn (fun t ↦ ρ t j) (Ici 0)) (j l : V) :
    ContinuousOn (fun t ↦ partialTheta1 θ (ρ t j) (ρ t l)) (Ici 0) := by
  have happ : (fun p : ℝ × ℝ ↦ partialTheta1 θ p.1 p.2) =
      fun p ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ θ q.1 q.2) p (1, 0) := funext fun p ↦ by
    have hx : HasDerivAt (fun u ↦ θ u p.2)
        (fderiv ℝ (fun q : ℝ × ℝ ↦ θ q.1 q.2) p (1, 0)) p.1 := by
      change HasDerivAt ((fun q : ℝ × ℝ ↦ θ q.1 q.2) ∘ fun u ↦ (u, p.2)) _ p.1
      exact ((hθ.differentiable one_ne_zero) p).hasFDerivAt.comp_hasDerivAt p.1
        ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
    rw [partialTheta1_def, hx.deriv]
  rw [show (fun t ↦ partialTheta1 θ (ρ t j) (ρ t l)) =
      (fun p : ℝ × ℝ ↦ partialTheta1 θ p.1 p.2) ∘ fun t ↦ (ρ t j, ρ t l) from rfl, happ]
  exact ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp
    (hθ.continuous_fderiv one_ne_zero)).comp_continuousOn ((hρ j).prodMk (hρ l))

/-- **Repaired Lemma 3.4**: under `SolvesDiscreteHopfCole` with `C²` `F`,
`C¹` `θ`, and continuous `ρ`, `{ξ = 0}` is positively invariant and `ξ*` obeys the reduced
linear ODE (fixing the dropped `ω_{kl}` factor and `ξ_j(0)` typo of the source). -/
theorem lemma3_1_hopfCole_zero_invariant {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {ω : V → V → ℝ} {θ : ℝ → ℝ → ℝ}
    {F : (V → ℝ) → ℝ} {ρ xi xiStar : ℝ → V → ℝ}
    (hF : ContDiff ℝ 2 F) (hθ : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ θ p.1 p.2))
    (hρ : ∀ j, ContinuousOn (fun t ↦ ρ t j) (Ici 0))
    (hsol : SolvesDiscreteHopfCole G ω θ F ρ xi xiStar) (h0 : ∀ j : V, xi 0 j = 0) :
    (∀ t ≥ 0, ∀ j : V, xi t j = 0) ∧
      ∀ t ≥ 0, ∀ j : V, HasDerivAt (fun s ↦ xiStar s j)
        (-∑ k : V, ∑ l ∈ G.neighborFinset k,
          partialDeriv2 F (ρ t) j k * ω k l * θ (ρ t k) (ρ t l) *
            (xiStar t k - xiStar t l)) t := by
  have hxiStar_cont : ∀ j, ContinuousOn (fun t ↦ xiStar t j) (Ici 0) := fun j t ht ↦
    (hsol.deriv_xiStar t ht j).continuousAt.continuousWithinAt
  let a : ℝ → V → V → V → ℝ := fun t j k l ↦ partialDeriv2 F (ρ t) j k * ω k l * θ (ρ t k) (ρ t l)
  let b : ℝ → V → V → ℝ := fun t j l ↦
    ω j l * (xiStar t l - xiStar t j) * partialTheta1 θ (ρ t j) (ρ t l)
  have hzero := graph_linear_gronwall_zero (a := a) (b := b) G
    (fun j k l ↦ ((continuousOn_partialDeriv2_comp hF hρ j k).mul continuousOn_const).mul
      (hθ.continuous.comp_continuousOn ((hρ k).prodMk (hρ l))))
    (fun j l ↦ (continuousOn_const.mul ((hxiStar_cont l).sub (hxiStar_cont j))).mul
      (continuousOn_partialTheta1_comp hθ hρ j l))
    (fun t ht j ↦ (hsol.deriv_xi t ht j).congr_deriv (by
      simp only [a, b]; congr 1; exact Finset.sum_congr rfl fun l _ ↦ by ring)) h0
  refine ⟨hzero, fun t ht j ↦ (hsol.deriv_xiStar t ht j).congr_deriv ?_⟩
  have htail : ∑ l ∈ G.neighborFinset j, ω j l * (xiStar t l - xiStar t j) * (xi t l - xi t j) *
      partialTheta1 θ (ρ t j) (ρ t l) = 0 :=
    Finset.sum_eq_zero fun l _ ↦ by simp [hzero t ht l, hzero t ht j]
  rw [htail, sub_zero]

/-- Gradient-ascent dual of Lemma 3.4: if `ξ*(0) = 0`, then `ξ*(t) = 0` for all `t ≥ 0` and `ξ`
obeys the reduced linear ODE. -/
theorem hopfCole_xiStar_zero_invariant {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {ω : V → V → ℝ} {θ : ℝ → ℝ → ℝ}
    {F : (V → ℝ) → ℝ} {ρ xi xiStar : ℝ → V → ℝ}
    (hF : ContDiff ℝ 2 F) (hθ : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ θ p.1 p.2))
    (hρ : ∀ j, ContinuousOn (fun t ↦ ρ t j) (Ici 0))
    (hsol : SolvesDiscreteHopfCole G ω θ F ρ xi xiStar) (h0 : ∀ j : V, xiStar 0 j = 0) :
    (∀ t ≥ 0, ∀ j : V, xiStar t j = 0) ∧
      ∀ t ≥ 0, ∀ j : V, HasDerivAt (fun s ↦ xi s j)
        (∑ k : V, ∑ l ∈ G.neighborFinset k,
          partialDeriv2 F (ρ t) j k * ω k l * θ (ρ t k) (ρ t l) * (xi t k - xi t l)) t := by
  have hxi_cont : ∀ j, ContinuousOn (fun t ↦ xi t j) (Ici 0) := fun j t ht ↦
    (hsol.deriv_xi t ht j).continuousAt.continuousWithinAt
  let a : ℝ → V → V → V → ℝ := fun t j k l ↦
    -(partialDeriv2 F (ρ t) j k * ω k l * θ (ρ t k) (ρ t l))
  let b : ℝ → V → V → ℝ := fun t j l ↦
    -(ω j l * (xi t l - xi t j) * partialTheta1 θ (ρ t j) (ρ t l))
  have hzero := graph_linear_gronwall_zero (a := a) (b := b) G
    (fun j k l ↦ (((continuousOn_partialDeriv2_comp hF hρ j k).mul continuousOn_const).mul
      (hθ.continuous.comp_continuousOn ((hρ k).prodMk (hρ l)))).neg)
    (fun j l ↦ ((continuousOn_const.mul ((hxi_cont l).sub (hxi_cont j))).mul
      (continuousOn_partialTheta1_comp hθ hρ j l)).neg)
    (fun t ht j ↦ (hsol.deriv_xiStar t ht j).congr_deriv (by
      simp only [a, b, neg_mul, Finset.sum_neg_distrib, ← sub_eq_add_neg]
      congr 1; exact Finset.sum_congr rfl fun l _ ↦ by ring)) h0
  refine ⟨hzero, fun t ht j ↦ (hsol.deriv_xi t ht j).congr_deriv ?_⟩
  have htail : ∑ l ∈ G.neighborFinset j, ω j l * (xiStar t l - xiStar t j) * (xi t l - xi t j) *
      partialTheta1 θ (ρ t j) (ρ t l) = 0 :=
    Finset.sum_eq_zero fun l _ ↦ by simp [hzero t ht l, hzero t ht j]
  rw [htail, add_zero]

/-- Discrete Hamiltonian gradient-descent reduction (`\eqref{D-11}`): if `S 0 j = -∂_j ℱ(ρ 0)`,
then `S t j = -∂_j ℱ(ρ t)` for all `t ≥ 0`, reducing `\eqref{D-10}` to gradient descent. -/
theorem discreteHamiltonian_reduces_to_gradientDescent
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {ω : V → V → ℝ} (hω : ∀ i j, ω i j = ω j i)
    {θ : ℝ → ℝ → ℝ} (hθsym : ∀ x y, θ x y = θ y x)
    (hθ : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ θ p.1 p.2))
    {F : (V → ℝ) → ℝ} (hF : ContDiff ℝ 2 F)
    {ρ S : ℝ → V → ℝ} (hsol : SolvesDiscreteHamiltonian G ω θ F ρ S)
    (h0 : ∀ j : V, S 0 j = -partialDeriv F (ρ 0) j) :
    (∀ t ≥ 0, ∀ j : V, S t j = -partialDeriv F (ρ t) j) ∧
      ∀ t ≥ 0, ∀ j : V, HasDerivAt (fun s ↦ ρ s j)
        (-∑ l ∈ G.neighborFinset j,
          ω j l * (partialDeriv F (ρ t) j - partialDeriv F (ρ t) l) * θ (ρ t j) (ρ t l)) t := by
  have hhc := solvesDiscreteHopfCole_of_solvesDiscreteHamiltonian G hω hθsym
    (hθ.differentiable one_ne_zero) hF hsol
  have hxi_zero := (lemma3_1_hopfCole_zero_invariant G hF hθ
    (fun j t ht ↦ (hsol.deriv_rho t ht j).continuousAt.continuousWithinAt) hhc
    (fun j ↦ by rw [hopfColeXi_def, h0 j]; ring)).1
  have hS_eq : ∀ t ≥ 0, ∀ j : V, S t j = -partialDeriv F (ρ t) j := fun t ht j ↦ by
    have hsum := hopfColeXi_add_hopfColeXiStar F (ρ t) (S t) j
    have hsub := hopfColeXi_sub_hopfColeXiStar F (ρ t) (S t) j
    rw [hxi_zero t ht j, zero_add] at hsum; rw [hxi_zero t ht j, zero_sub] at hsub; linarith
  refine ⟨hS_eq, fun t ht j ↦ (hsol.deriv_rho t ht j).congr_deriv ?_⟩
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [hS_eq t ht j, hS_eq t ht l]; ring

/-- Discrete Hamiltonian gradient-ascent dual (`\eqref{D-11-0}`, correcting the TeX sign typo):
if `S 0 j = ∂_j ℱ(ρ 0)`, then `S t j = ∂_j ℱ(ρ t)` for all `t ≥ 0`. -/
theorem discreteHamiltonian_reduces_to_gradientAscent
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {ω : V → V → ℝ} (hω : ∀ i j, ω i j = ω j i)
    {θ : ℝ → ℝ → ℝ} (hθsym : ∀ x y, θ x y = θ y x)
    (hθ : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ θ p.1 p.2))
    {F : (V → ℝ) → ℝ} (hF : ContDiff ℝ 2 F)
    {ρ S : ℝ → V → ℝ} (hsol : SolvesDiscreteHamiltonian G ω θ F ρ S)
    (h0 : ∀ j : V, S 0 j = partialDeriv F (ρ 0) j) :
    (∀ t ≥ 0, ∀ j : V, S t j = partialDeriv F (ρ t) j) ∧
      ∀ t ≥ 0, ∀ j : V, HasDerivAt (fun s ↦ ρ s j)
        (∑ l ∈ G.neighborFinset j,
          ω j l * (partialDeriv F (ρ t) j - partialDeriv F (ρ t) l) * θ (ρ t j) (ρ t l)) t := by
  have hhc := solvesDiscreteHopfCole_of_solvesDiscreteHamiltonian G hω hθsym
    (hθ.differentiable one_ne_zero) hF hsol
  have hxiStar_zero := (hopfCole_xiStar_zero_invariant G hF hθ
    (fun j t ht ↦ (hsol.deriv_rho t ht j).continuousAt.continuousWithinAt) hhc
    (fun j ↦ by rw [hopfColeXiStar_def, h0 j]; ring)).1
  have hS_eq : ∀ t ≥ 0, ∀ j : V, S t j = partialDeriv F (ρ t) j := fun t ht j ↦ by
    have hsum := hopfColeXi_add_hopfColeXiStar F (ρ t) (S t) j
    have hsub := hopfColeXi_sub_hopfColeXiStar F (ρ t) (S t) j
    rw [hxiStar_zero t ht j, add_zero] at hsum
    rw [hxiStar_zero t ht j, sub_zero] at hsub
    linarith
  refine ⟨hS_eq, fun t ht j ↦ (hsol.deriv_rho t ht j).congr_deriv ?_⟩
  exact Finset.sum_congr rfl fun l _ ↦ by rw [hS_eq t ht j, hS_eq t ht l]

/-- Complete-graph specialization (`\eqref{F-4-1-0-0-0}`): under `SolvesCompleteSecondOrder`
with `S 0 j = κ ρ 0 j` and probability invariant `IsProbDist (ρ t)`, we obtain
`S t j = κ ρ t j` and `SolvesCompleteFirstOrder κ θ ρ`. -/
theorem completeSecondOrder_reduces_to_completeFirstOrder
    {V : Type*} [Fintype V] [DecidableEq V] {κ : ℝ} {θ : ℝ → ℝ → ℝ}
    (hθsym : ∀ x y, θ x y = θ y x)
    (hθ : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ θ p.1 p.2))
    {ρ S : ℝ → V → ℝ} (hprob : ∀ t ≥ 0, IsProbDist (ρ t))
    (hsol : SolvesCompleteSecondOrder κ θ ρ S) (h0 : ∀ j : V, S 0 j = κ * ρ 0 j) :
    (∀ t ≥ 0, ∀ j : V, S t j = κ * ρ t j) ∧ SolvesCompleteFirstOrder κ θ ρ := by
  classical
  have hham := solvesDiscreteHamiltonian_top_iff_completeSecondOrder.mpr hsol
  have hF : ContDiff ℝ 2 (kuramotoGraphPotential (V := V) κ 1) :=
    (contDiff_kuramotoGraphPotential (V := V) κ 1).of_le (by simp)
  obtain ⟨hS, _⟩ := discreteHamiltonian_reduces_to_gradientDescent (⊤ : SimpleGraph V)
    (fun _ _ ↦ rfl) hθsym hθ hF hham (fun j ↦ by
      rw [h0 j, partialDeriv_kuramotoGraphPotential]; ring)
  have hS' : ∀ t ≥ 0, ∀ j : V, S t j = κ * ρ t j := fun t ht j ↦ by
    rw [hS t ht j, partialDeriv_kuramotoGraphPotential]; ring
  refine ⟨hS', ⟨hprob, fun t ht j ↦ (hsol.deriv_rho t ht j).congr_deriv ?_⟩⟩
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by rw [hS' t ht j, hS' t ht l]; ring

private lemma isEdgeWeight_mul : IsEdgeWeight (fun x y : ℝ ↦ x * y) := by
  refine ⟨fun x y ↦ mul_comm x y, ⟨2, ?_⟩, fun _ _ hx hy ↦ mul_nonneg hx hy,
    fun _ _ _ _ ↦ mul_eq_zero⟩
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro p hp q hq
  simp only [Prod.dist_eq, Real.dist_eq]
  have hp2 : |p.2| ≤ 1 := by rw [abs_of_nonneg hp.2.1]; exact hp.2.2
  have hq1 : |q.1| ≤ 1 := by rw [abs_of_nonneg hq.1.1]; exact hq.1.2
  have hsplit : p.1 * p.2 - q.1 * q.2 = (p.1 - q.1) * p.2 + q.1 * (p.2 - q.2) := by ring
  calc |p.1 * p.2 - q.1 * q.2|
      ≤ |(p.1 - q.1) * p.2| + |q.1 * (p.2 - q.2)| := by rw [hsplit]; exact abs_add_le _ _
    _ = |p.1 - q.1| * |p.2| + |q.1| * |p.2 - q.2| := by rw [abs_mul, abs_mul]
    _ ≤ |p.1 - q.1| * 1 + 1 * |p.2 - q.2| :=
        add_le_add (mul_le_mul_of_nonneg_left hp2 (abs_nonneg _))
          (mul_le_mul_of_nonneg_right hq1 (abs_nonneg _))
    _ ≤ max |p.1 - q.1| |p.2 - q.2| + max |p.1 - q.1| |p.2 - q.2| := by
        simpa only [mul_one, one_mul] using
          add_le_add (le_max_left |p.1 - q.1| |p.2 - q.2|)
            (le_max_right |p.1 - q.1| |p.2 - q.2|)
    _ = ((2 : NNReal) : ℝ) * max |p.1 - q.1| |p.2 - q.2| := by norm_num; ring

/-- Erratum counterexample for literal Lemma 3.4 (, TeX line 901): on `K_2` with
edge weight `ω_{01} = 2`, smooth `IsEdgeWeight` `θ(x, y) = x * y`,
`F = kuramotoGraphPotential 1 1`, and a genuine probability-simplex trajectory `ρ` starting from
`ρ(0) = ![3/4, 1/4]`, taking `S = ρ`, `ξ ≡ 0`, and `ξ* = -ρ` solves both
`SolvesDiscreteHamiltonian` and `SolvesDiscreteHopfCole`, yet violates the unweighted `ξ*` ODE at
`t = 0` (true `dξ*_0/dt(0) = -3/16` vs unweighted RHS `-3/32`). -/
theorem erratum_lemma3_1_counterexample :
    ∃ (ω : Fin 2 → Fin 2 → ℝ) (θ : ℝ → ℝ → ℝ) (F : (Fin 2 → ℝ) → ℝ)
      (ρ S xi xiStar : ℝ → Fin 2 → ℝ),
      (∀ i j, ω i j = ω j i) ∧ IsEdgeWeight θ ∧
      ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ θ p.1 p.2) ∧ ContDiff ℝ 2 F ∧
      (∀ t ≥ 0, IsProbDist (ρ t)) ∧ ρ 0 = ![3 / 4, 1 / 4] ∧
      SolvesDiscreteHamiltonian (⊤ : SimpleGraph (Fin 2)) ω θ F ρ S ∧
      SolvesDiscreteHopfCole (⊤ : SimpleGraph (Fin 2)) ω θ F ρ xi xiStar ∧
      (∀ t j, xi t j = hopfColeXi F (ρ t) (S t) j) ∧
      (∀ t j, xiStar t j = hopfColeXiStar F (ρ t) (S t) j) ∧
      (∀ j, xi 0 j = 0) ∧
      ¬ HasDerivAt (fun s ↦ xiStar s 0)
        (-∑ k : Fin 2, ∑ l ∈ (⊤ : SimpleGraph (Fin 2)).neighborFinset k,
          partialDeriv2 F (ρ 0) 0 k * θ (ρ 0 k) (ρ 0 l) * (xiStar 0 k - xiStar 0 l)) 0 := by
  let ω : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 2
  let θ : ℝ → ℝ → ℝ := fun x y ↦ x * y
  let F : (Fin 2 → ℝ) → ℝ := kuramotoGraphPotential 1 1
  let ρ₀ : Fin 2 → ℝ := ![3 / 4, 1 / 4]
  have hρ₀ : IsProbDist ρ₀ := by
    rw [isProbDist_iff, Fin.sum_univ_two]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [ρ₀], by norm_num [ρ₀]⟩
  have hθ : IsEdgeWeight θ := isEdgeWeight_mul
  have hθc1 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ θ p.1 p.2) := contDiff_fst.mul contDiff_snd
  have hF : ContDiff ℝ 2 F := (contDiff_kuramotoGraphPotential (V := Fin 2) 1 1).of_le (by simp)
  obtain ⟨ρ, hsol, hinit0⟩ := exists_solvesCompleteFirstOrder 2 hθ hρ₀
  have hsolG : SolvesGraphFirstOrder (⊤ : SimpleGraph (Fin 2)) 2 θ ρ :=
    solvesGraphFirstOrder_top_iff.mpr hsol
  let S : ℝ → Fin 2 → ℝ := ρ
  let xi : ℝ → Fin 2 → ℝ := fun _ _ ↦ 0
  let xiStar : ℝ → Fin 2 → ℝ := fun t j ↦ -ρ t j
  have hham : SolvesDiscreteHamiltonian (⊤ : SimpleGraph (Fin 2)) ω θ F ρ S := by
    refine ⟨fun t ht j ↦ (hsolG.deriv t ht j).congr_deriv ?_, fun t ht j ↦ ?_⟩
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by dsimp [ω, S]; ring
    · rw [partialDeriv_hamiltonianPotential_eq (⊤ : SimpleGraph (Fin 2))
        (fun _ _ ↦ rfl) hθ.symm (hθc1.differentiable one_ne_zero) hF (ρ t) j]
      refine (hsolG.deriv t ht j).congr_deriv ?_
      have hterm : ∑ k : Fin 2, ∑ l ∈ (⊤ : SimpleGraph (Fin 2)).neighborFinset k,
          partialDeriv2 F (ρ t) j k * ω k l * θ (ρ t k) (ρ t l) *
            (partialDeriv F (ρ t) k - partialDeriv F (ρ t) l) =
          2 * ∑ l ∈ (⊤ : SimpleGraph (Fin 2)).neighborFinset j,
            θ (ρ t j) (ρ t l) * (ρ t j - ρ t l) := by
        rw [Finset.sum_eq_single j]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          simp only [F, partialDeriv_kuramotoGraphPotential, partialDeriv2_kuramotoGraphPotential,
            ite_true, one_pow, mul_one, ω]
          ring
        · intro k _ hkj
          refine Finset.sum_eq_zero fun l _ ↦ ?_
          simp [F, partialDeriv2_kuramotoGraphPotential, hkj.symm]
        · intro h; exact absurd (Finset.mem_univ j) h
      have hcancel : (1 / 2 : ℝ) * ∑ l ∈ (⊤ : SimpleGraph (Fin 2)).neighborFinset j,
          ω j l * (partialDeriv F (ρ t) j - partialDeriv F (ρ t) l) ^ 2 *
            partialTheta1 θ (ρ t j) (ρ t l) =
          (1 / 2 : ℝ) * ∑ l ∈ (⊤ : SimpleGraph (Fin 2)).neighborFinset j,
            ω j l * (S t j - S t l) ^ 2 * partialTheta1 θ (ρ t j) (ρ t l) := by
        congr 1
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        simp only [F, partialDeriv_kuramotoGraphPotential, one_pow, mul_one, S]
        ring
      rw [hterm, hcancel]
      ring
  have hhc0 := solvesDiscreteHopfCole_of_solvesDiscreteHamiltonian (⊤ : SimpleGraph (Fin 2))
    (fun _ _ ↦ rfl) hθ.symm (hθc1.differentiable one_ne_zero) hF hham
  have hsub_xi : ∀ t j, xi t j = hopfColeXi F (ρ t) (S t) j := fun t j ↦ by
    rw [hopfColeXi_def, partialDeriv_kuramotoGraphPotential]; simp [xi, S]
  have hsub_xiStar : ∀ t j, xiStar t j = hopfColeXiStar F (ρ t) (S t) j := fun t j ↦ by
    rw [hopfColeXiStar_def, partialDeriv_kuramotoGraphPotential]; simp [xiStar, S]; ring
  have hhc : SolvesDiscreteHopfCole (⊤ : SimpleGraph (Fin 2)) ω θ F ρ xi xiStar := by
    convert hhc0 using 1 <;> ext t j <;> [exact hsub_xi t j; exact hsub_xiStar t j]
  refine ⟨ω, θ, F, ρ, S, xi, xiStar, fun _ _ ↦ rfl, hθ, hθc1, hF, hsol.prob, hinit0, hham, hhc,
    hsub_xi, hsub_xiStar, fun _ ↦ rfl, fun hbad ↦ ?_⟩
  have hval := hbad.unique ((hsolG.deriv 0 le_rfl 0).neg)
  have hnb0 : (⊤ : SimpleGraph (Fin 2)).neighborFinset 0 = {1} := by decide
  have hnb1 : (⊤ : SimpleGraph (Fin 2)).neighborFinset 1 = {0} := by decide
  rw [Fin.sum_univ_two, hnb0, hnb1] at hval
  simp [F, partialDeriv2_kuramotoGraphPotential, θ, xiStar, hinit0, ρ₀] at hval
  norm_num at hval

/-- Erratum counterexample for literal `\eqref{D-11-0}` (TeX lines 807–811): on `K_2` with
`ω ≡ 1`, smooth `IsEdgeWeight` `θ(x, y) = x * y`, `F = kuramotoGraphPotential 1 1`, and a genuine
probability-simplex trajectory `ρ` (`∀ t ≥ 0, IsProbDist (ρ t)`) starting from `ρ(0) = ![3/4, 1/4]`,
setting `S = ρ` solves `\eqref{D-10}` and satisfies the literal initial condition
`S_j(0) = -∂_j ℱ(ρ(0))` copied from `\eqref{D-11}`, yet violates both the gradient-ascent momentum
identity `S_0(0) = ∂_0 ℱ(ρ(0))` and the `-ℱ` gradient-ascent ODE at `t = 0` (true
`dρ_0/dt(0) = 3/32` vs ascent RHS `-3/32`). -/
theorem erratum_eqD11_0_counterexample :
    let ω : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
    let θ : ℝ → ℝ → ℝ := fun x y ↦ x * y
    let F : (Fin 2 → ℝ) → ℝ := kuramotoGraphPotential 1 1
    ∃ ρ S : ℝ → Fin 2 → ℝ,
      IsEdgeWeight θ ∧
      ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ θ p.1 p.2) ∧
      (∀ t ≥ 0, IsProbDist (ρ t)) ∧
      ρ 0 = ![3 / 4, 1 / 4] ∧
      SolvesDiscreteHamiltonian (⊤ : SimpleGraph (Fin 2)) ω θ F ρ S ∧
      (∀ j : Fin 2, S 0 j = -partialDeriv F (ρ 0) j) ∧
      S 0 0 ≠ partialDeriv F (ρ 0) 0 ∧
      ¬ HasDerivAt (fun s ↦ ρ s 0)
        (∑ l ∈ (⊤ : SimpleGraph (Fin 2)).neighborFinset 0,
          ω 0 l * (partialDeriv F (ρ 0) 0 - partialDeriv F (ρ 0) l) *
            θ (ρ 0 0) (ρ 0 l)) 0 := by
  intro ω θ F
  let ρ₀ : Fin 2 → ℝ := ![3 / 4, 1 / 4]
  have hρ₀ : IsProbDist ρ₀ := by
    rw [isProbDist_iff, Fin.sum_univ_two]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [ρ₀], by norm_num [ρ₀]⟩
  have hθ : IsEdgeWeight θ := isEdgeWeight_mul
  have hθc1 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ θ p.1 p.2) := contDiff_fst.mul contDiff_snd
  obtain ⟨ρ, hsol, hinit0⟩ := exists_solvesCompleteFirstOrder 1 hθ hρ₀
  have hsolG : SolvesGraphFirstOrder (⊤ : SimpleGraph (Fin 2)) 1 θ ρ :=
    solvesGraphFirstOrder_top_iff.mpr hsol
  obtain ⟨hham, hS0⟩ :=
    discreteHamiltonian_of_graphFirstOrder (⊤ : SimpleGraph (Fin 2)) hθ.symm hθc1 hsolG
  let S : ℝ → Fin 2 → ℝ := ρ
  simp only [one_mul] at hham hS0
  have hneS : S 0 0 ≠ partialDeriv F (ρ 0) 0 := by
    simp [S, F, partialDeriv_kuramotoGraphPotential, hinit0, ρ₀]
    norm_num
  refine ⟨ρ, S, hθ, hθc1, hsol.prob, hinit0, hham, hS0, hneS, fun hbad ↦ ?_⟩
  have hval := hbad.unique (hsolG.deriv 0 le_rfl 0)
  have hnb0 : (⊤ : SimpleGraph (Fin 2)).neighborFinset 0 = {1} := by decide
  rw [hnb0] at hval
  simp [F, partialDeriv_kuramotoGraphPotential, ω, θ, hinit0, ρ₀] at hval
  norm_num at hval

end Lemma31AndGradientReduction

end Papers.arxiv_2203_00142
