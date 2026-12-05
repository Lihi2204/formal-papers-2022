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

public import PaperLib.Analysis.ODE.MassAction
public import Papers.arxiv_2209_14705.Kinetics

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Examples III and IV: Mass-Action Bifurcation and Michaelis–Menten Degeneracy

Formalizes Section 9.3 (`\label{ex3}`, lines 629–696) and Section 9.4 (`\label{ex5}`,
lines 698–726) of Nicola Vassena, *"Structural conditions for saddle-node bifurcations in chemical
reaction networks"*, `arXiv:2209.14705` (SIAM J. Appl. Dyn. Syst. 22(3), 1639–1672, 2023),
under standard Lean axioms.

## Main declarations
- **Section 9.3 (`\label{ex3}`) — Mass action**:
  - `massActionRate`, `massActionExampleNetwork`, `massActionEx`: mass-action rate law
    `\eqref{ma}`, CRN representation, and canonical `ODE.MassActionNetwork` realization.
  - `massActionEx_stoich_eq`, `massActionEx_massActionDrift_eq`,
    `massActionEx_isPosEquilibriumRate`, `massActionEx_jacobian`, `massActionEx_det`: exact drift,
    equilibrium rate manifold, Jacobian, and determinant.
  - `massActionExDrift`, `massActionExDrift_isSN1`, `massActionExDrift_isSN2`,
    `massActionExDrift_isSN3`, `massActionEx_bifurcation`: full saddle-node bifurcation at
    `xbar = ![1, 1, 1]` and `k₂* = 1` with `turnDir = -2 < 0` (`HasSaddleNodeBifurcation`).
  - `massActionEx_multistationarity_of_lt_one`, `massActionEx_no_equilibrium_of_one_lt`:
    global multistationarity for `k₂ ∈ Ioo 0 1` and global nonexistence for `1 < k₂`.
- **Section 9.4 (`\label{ex5}`) — Degenerate vs inflow-repaired Michaelis–Menten**:
  - `ex4Network`, `ex4CS1`, `ex4CS2`, `ex4PartialCS`, `ex4_isSNPair`, `ex4_saddleNode_monotone`:
    two-species SN-pair at distance `1` admitting a monotone chemical saddle-node bifurcation.
  - `ex4_MMcond_fails`, `ex4_michaelisMenten_degenerate`, `ex4_michaelisMenten_not_isSN3`,
    `ex4_michaelisMenten_no_saddleNode`: failure of `\eqref{MMcond}` and complete impossibility
    of nondegenerate `(SN3)` under Michaelis–Menten kinetics.
  - `ex4InflowNetwork`, `ex4Inflow_isSubnetwork`, `ex4Inflow_isSNPair`,
    `ex4Inflow_isPosEquilibriumRate`, `ex4Inflow_MMcond`, `ex4Inflow_saddleNode_michaelisMenten`:
    inflow-repaired network restoring `\eqref{MMcond}` and a full Michaelis–Menten saddle-node
    bifurcation.
-/

public section

namespace Papers.arxiv_2209_14705

open Filter Matrix Metric Polynomial Set Topology
open scoped ContDiff Matrix

section ExampleIIIMassAction

/-- Mass-action reaction rate $f(x) = k \prod_{m \in M} x_m^{s_m}$. -/
@[expose] noncomputable def massActionRate {M : Type*} [Fintype M]
    (k : ℝ) (s : M → ℝ) (x : M → ℝ) : ℝ :=
  k * ∏ m : M, x m ^ s m

/-- Definitional unfolding of `massActionRate`. -/
theorem massActionRate_def {M : Type*} [Fintype M] (k : ℝ) (s x : M → ℝ) :
    massActionRate k s x = k * ∏ m : M, x m ^ s m := rfl

/-- Example III mass-action chemical reaction network on species `(0: A, 1: B, 2: C)` and
reactions `(0: F_A (∅ → A), 1: F_B (∅ → B), 2: r₁ (A → ∅), 3: r₂ (A + B → C),
4: r₃ (B → ∅), 5: r₄ (C → 2A + 2B))`. -/
@[expose] def massActionExampleNetwork : ChemicalNetwork (Fin 3) (Fin 6) where
  reactantCoeff := ![
    ![0, 0, 0],
    ![0, 0, 0],
    ![1, 0, 0],
    ![1, 1, 0],
    ![0, 1, 0],
    ![0, 0, 1]]
  productCoeff := ![
    ![1, 0, 0],
    ![0, 1, 0],
    ![0, 0, 0],
    ![0, 0, 1],
    ![0, 0, 0],
    ![2, 2, 0]]
  reactantCoeff_nonneg j m := by fin_cases j <;> fin_cases m <;> norm_num
  productCoeff_nonneg j m := by fin_cases j <;> fin_cases m <;> norm_num

/-- Canonical `ODE.MassActionNetwork` realization of Example III with complexes
`(0: ∅, 1: A, 2: B, 3: A + B, 4: C, 5: 2A + 2B)` and
rate vector `k = ![F_A, F_B, k₁, k₂, k₃, k₄]`. -/
@[expose] def massActionEx {R : Type*} (k : Fin 6 → R) :
    ODE.MassActionNetwork (Fin 3) (Fin 6) (Fin 6) R where
  complexMatrix := Matrix.of ![
    ![0, 1, 0, 1, 0, 2],
    ![0, 0, 1, 1, 0, 2],
    ![0, 0, 0, 0, 1, 0]]
  sourceComplex := ![0, 0, 1, 3, 2, 4]
  targetComplex := ![1, 2, 0, 4, 0, 5]
  rate := k

/-- `massActionEx` has pairwise distinct complexes. -/
theorem massActionEx_hasDistinctComplexes {R : Type*} (k : Fin 6 → R) :
    (massActionEx k).HasDistinctComplexes := by
  rw [ODE.MassActionNetwork.hasDistinctComplexes_iff_forall]
  intro u v huv
  fin_cases u <;> fin_cases v
  all_goals first
    | rfl
    | (have h := huv 0; simp [massActionEx] at h; done)
    | (have h := huv 1; simp [massActionEx] at h; done)
    | (have h := huv 2; simp [massActionEx] at h)

/-- `massActionEx` has no self-loop reactions. -/
theorem massActionEx_isLoopless {R : Type*} (k : Fin 6 → R) : (massActionEx k).IsLoopless :=
  fun j ↦ by fin_cases j <;> simp [massActionEx]

/-- Stoichiometric matrix agreement between `massActionEx k` and `massActionExampleNetwork`. -/
theorem massActionEx_stoich_eq (k : Fin 6 → ℝ) :
    (massActionEx k).stoichiometricMatrixRing ℝ = massActionExampleNetwork.stoichMatrix := by
  ext m j
  fin_cases m <;> fin_cases j <;>
    simp [ODE.MassActionNetwork.stoichiometricMatrixRing_apply, massActionEx,
      massActionExampleNetwork, ChemicalNetwork.stoichMatrix_apply]

/-- Mass-action drift agreement between `(massActionEx k).massActionDrift` and
`massActionExampleNetwork.crnDrift` under `massActionRate`. -/
theorem massActionEx_massActionDrift_eq (k : Fin 6 → ℝ) (x : Fin 3 → ℝ) :
    (massActionEx k).massActionDrift x =
      massActionExampleNetwork.crnDrift
        (fun j y ↦ massActionRate (k j) (massActionExampleNetwork.reactantCoeff j) y) x := by
  ext m
  rw [ODE.MassActionNetwork.massActionDrift_apply, ChemicalNetwork.crnDrift_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hs : (massActionEx k).stoichiometricMatrixRing ℝ m j =
      massActionExampleNetwork.stoichMatrix m j :=
    congrFun (congrFun (massActionEx_stoich_eq k) m) j
  rw [hs, ODE.MassActionNetwork.massActionFlux_def, massActionRate_def,
    ODE.MassActionNetwork.complexMonomial_def]
  congr 2
  fin_cases j <;>
    simp [massActionEx, massActionExampleNetwork, Fin.prod_univ_three]

/-- Explicit coordinate formula for `(massActionEx k).massActionDrift x`. -/
theorem massActionEx_massActionDrift_apply (k : Fin 6 → ℝ) (x : Fin 3 → ℝ) :
    (massActionEx k).massActionDrift x =
      ![k 0 - k 2 * x 0 - k 3 * x 0 * x 1 + 2 * k 5 * x 2,
        k 1 - k 3 * x 0 * x 1 - k 4 * x 1 + 2 * k 5 * x 2,
        k 3 * x 0 * x 1 - k 5 * x 2] := by
  ext m
  fin_cases m <;>
    simp [ODE.MassActionNetwork.massActionDrift_apply, ODE.MassActionNetwork.massActionFlux_def,
      ODE.MassActionNetwork.complexMonomial_def, massActionEx, Fin.sum_univ_six,
      Fin.prod_univ_three] <;> ring

/-- For any positive fluxes `r₁, r₂, r₃` satisfying `0 < r₂ < min r₁ r₃`, the rate vector
`![r₁ - r₂, r₃ - r₂, r₁, r₂, r₃, r₂]` is a positive equilibrium rate of
`massActionExampleNetwork`. -/
theorem massActionEx_isPosEquilibriumRate {r₁ r₂ r₃ : ℝ}
    (hr₂_pos : 0 < r₂) (hr₂_lt : r₂ < min r₁ r₃) :
    massActionExampleNetwork.IsPosEquilibriumRate ![r₁ - r₂, r₃ - r₂, r₁, r₂, r₃, r₂] := by
  have hr₁ : r₂ < r₁ := lt_of_lt_of_le hr₂_lt (min_le_left _ _)
  have hr₃ : r₂ < r₃ := lt_of_lt_of_le hr₂_lt (min_le_right _ _)
  refine ⟨fun j ↦ ?_, ?_⟩
  · fin_cases j <;> dsimp <;> linarith
  · ext m
    fin_cases m <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six, massActionExampleNetwork] <;> ring

private lemma hasFDerivAt_massActionEx (k : Fin 6 → ℝ) (x : Fin 3 → ℝ) :
    HasFDerivAt (massActionEx k).massActionDrift
      (ContinuousLinearMap.pi
        ![(-k 2 - k 3 * x 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0 -
            (k 3 * x 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1 +
            (2 * k 5) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2,
          -(k 3 * x 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0 +
            (-k 4 - k 3 * x 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1 +
            (2 * k 5) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2,
          (k 3 * x 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0 +
            (k 3 * x 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1 -
            k 5 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2])
      x := by
  have hfun : (massActionEx k).massActionDrift = fun y ↦
      ![k 0 - k 2 * y 0 - k 3 * y 0 * y 1 + 2 * k 5 * y 2,
        k 1 - k 3 * y 0 * y 1 - k 4 * y 1 + 2 * k 5 * y 2,
        k 3 * y 0 * y 1 - k 5 * y 2] := funext (massActionEx_massActionDrift_apply k)
  rw [hfun, hasFDerivAt_pi]
  let p0 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0
  let p1 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1
  let p2 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2
  have hp0 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ y 0) p0 x := p0.hasFDerivAt
  have hp1 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ y 1) p1 x := p1.hasFDerivAt
  have hp2 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ y 2) p2 x := p2.hasFDerivAt
  have hprod : HasFDerivAt (fun y : Fin 3 → ℝ ↦ k 3 * y 0 * y 1)
      ((k 3 * x 0) • p1 + (k 3 * x 1) • p0) x := by
    have hmul := (hp0.const_mul (k 3)).mul hp1
    refine hmul.congr_fderiv ?_
    ext u
    simp [p0, p1]
    ring
  intro m
  fin_cases m
  · have h0 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ k 0 - k 2 * y 0 - k 3 * y 0 * y 1 + 2 * k 5 * y 2)
        ((0 - k 2 • p0 - ((k 3 * x 0) • p1 + (k 3 * x 1) • p0)) + (2 * k 5) • p2) x :=
      (((hasFDerivAt_const (k 0) x).sub (hp0.const_mul (k 2))).sub hprod).add
        (hp2.const_mul (2 * k 5))
    refine h0.congr_fderiv ?_
    ext u
    simp [p0, p1, p2]
    ring
  · have h1 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ k 1 - k 3 * y 0 * y 1 - k 4 * y 1 + 2 * k 5 * y 2)
        ((0 - ((k 3 * x 0) • p1 + (k 3 * x 1) • p0) - k 4 • p1) + (2 * k 5) • p2) x :=
      (((hasFDerivAt_const (k 1) x).sub hprod).sub (hp1.const_mul (k 4))).add
        (hp2.const_mul (2 * k 5))
    refine h1.congr_fderiv ?_
    ext u
    simp [p0, p1, p2]
    ring
  · have h2 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ k 3 * y 0 * y 1 - k 5 * y 2)
        (((k 3 * x 0) • p1 + (k 3 * x 1) • p0) - k 5 • p2) x :=
      hprod.sub (hp2.const_mul (k 5))
    refine h2.congr_fderiv ?_
    ext u
    simp [p0, p1, p2]
    ring

/-- Exact spatial Jacobian matrix $G(x, k)$ of `(massActionEx k).massActionDrift` on `ℝ³`. -/
theorem massActionEx_jacobian (k : Fin 6 → ℝ) (x : Fin 3 → ℝ) :
    LinearMap.toMatrix (Pi.basisFun ℝ (Fin 3)) (Pi.basisFun ℝ (Fin 3))
      (fderiv ℝ (massActionEx k).massActionDrift x).toLinearMap =
      Matrix.of
        ![![-k 2 - k 3 * x 1, -(k 3 * x 0), 2 * k 5],
          ![-(k 3 * x 1), -k 4 - k 3 * x 0, 2 * k 5],
          ![k 3 * x 1, k 3 * x 0, -k 5]] := by
  ext m n
  rw [LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr, ContinuousLinearMap.coe_coe,
    (hasFDerivAt_massActionEx k x).fderiv]
  fin_cases m <;> fin_cases n <;> simp

/-- Exact determinant of the Jacobian of `(massActionEx k).massActionDrift`:
$\det G(x, k) = -k_1 k_3 k_4 + k_1 k_2 k_4 x_0 + k_2 k_3 k_4 x_1$. -/
theorem massActionEx_det (k : Fin 6 → ℝ) (x : Fin 3 → ℝ) :
    (LinearMap.toMatrix (Pi.basisFun ℝ (Fin 3)) (Pi.basisFun ℝ (Fin 3))
      (fderiv ℝ (massActionEx k).massActionDrift x).toLinearMap).det =
      -(k 2 * k 4 * k 5) + k 2 * k 3 * k 5 * x 0 + k 3 * k 4 * k 5 * x 1 := by
  rw [massActionEx_jacobian, Matrix.det_fin_three]
  simp [Matrix.of_apply]
  ring

/-- One-parameter mass-action ODE family of Example III with fixed parameters
`(F_A, F_B, k₁, k₃, k₄) = (1, 1, 2, 2, 1)` and bifurcation parameter `k₂`. -/
@[expose] def massActionExDrift (x : Fin 3 → ℝ) (k₂ : ℝ) : Fin 3 → ℝ :=
  (massActionEx ![1, 1, 2, k₂, 2, 1]).massActionDrift x

/-- Explicit formula for `massActionExDrift`. -/
theorem massActionExDrift_apply (x : Fin 3 → ℝ) (k₂ : ℝ) :
    massActionExDrift x k₂ =
      ![1 - 2 * x 0 - k₂ * x 0 * x 1 + 2 * x 2,
        1 - k₂ * x 0 * x 1 - 2 * x 1 + 2 * x 2,
        k₂ * x 0 * x 1 - x 2] := by
  rw [massActionExDrift, massActionEx_massActionDrift_apply]
  simp [one_mul]

/-- `(![1, 1, 1], 1)` is an equilibrium of `massActionExDrift`. -/
theorem massActionExDrift_eq_zero : massActionExDrift ![1, 1, 1] 1 = 0 := by
  ext m
  fin_cases m <;> simp [massActionExDrift_apply]

/-- Exact spatial Jacobian at the bifurcation point `(![1, 1, 1], 1)`. -/
theorem massActionExDrift_jacobian :
    spatialJacobian massActionExDrift ![1, 1, 1] 1 =
      Matrix.of ![![-3, -1, 2], ![-1, -3, 2], ![1, 1, -1]] := by
  rw [spatialJacobian_def]
  have hslice : (fun x ↦ massActionExDrift x 1) =
      (massActionEx ![1, 1, 2, 1, 2, 1]).massActionDrift := rfl
  rw [hslice, massActionEx_jacobian]
  ext m n
  fin_cases m <;> fin_cases n <;> norm_num

/-- Exact characteristic polynomial `X * (X + C 2) * (X + C 5)` of the bifurcation Jacobian. -/
theorem massActionExDrift_charpoly :
    (spatialJacobian massActionExDrift ![1, 1, 1] 1).charpoly =
      Polynomial.X * (Polynomial.X + Polynomial.C 2) * (Polynomial.X + Polynomial.C 5) := by
  rw [massActionExDrift_jacobian, Matrix.charpoly, Matrix.det_fin_three]
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, charmatrix_apply_eq, of_apply,
    cons_val', cons_val_zero, cons_val_fin_one, map_neg, sub_neg_eq_add, cons_val_one, cons_val,
    map_one, ne_eq, Fin.reduceEq, not_false_eq_true, charmatrix_apply_ne, mul_neg, mul_one,
    neg_neg, zero_ne_one, one_ne_zero, one_mul, neg_mul]
  have h2 : (Polynomial.C (2 : ℝ) : ℝ[X]) = 2 := map_ofNat _ 2
  have h3 : (Polynomial.C (3 : ℝ) : ℝ[X]) = 3 := map_ofNat _ 3
  have h5 : (Polynomial.C (5 : ℝ) : ℝ[X]) = 5 := map_ofNat _ 5
  rw [h2, h3, h5]
  ring

/-- Spectral saddle-node condition `(SN1)` at `(![1, 1, 1], 1)` with `κ = 2`,
right eigenvector `v = ![1, 1, 2]`, and left eigenvector `w = ![1, 1, 4]`. -/
theorem massActionExDrift_isSN1 :
    IsSN1 (spatialJacobian massActionExDrift ![1, 1, 1] 1) 2 ![1, 1, 2] ![1, 1, 4] := by
  rw [isSN1_iff]
  have hchar := massActionExDrift_charpoly
  let Q : ℝ[X] := (Polynomial.X + Polynomial.C 2) * (Polynomial.X + Polynomial.C 5)
  have hq_ne : Q ≠ 0 := by
    intro h0
    have he := congrArg (Polynomial.eval 0) h0
    norm_num [Q] at he
  have hq_rm0 : Q.rootMultiplicity 0 = 0 :=
    Polynomial.rootMultiplicity_eq_zero (by norm_num [Q, Polynomial.IsRoot])
  have hrm0 :
      (spatialJacobian massActionExDrift ![1, 1, 1] 1).charpoly.rootMultiplicity 0 = 1 := by
    have hmul_ne : Polynomial.X * Q ≠ 0 := mul_ne_zero Polynomial.X_ne_zero hq_ne
    rw [hchar, mul_assoc, Polynomial.rootMultiplicity_mul hmul_ne,
      show (Polynomial.X : ℝ[X]) = Polynomial.X - Polynomial.C 0 by simp,
      Polynomial.rootMultiplicity_X_sub_C,
      show (if (0 : ℝ) = 0 then (1 : ℕ) else 0) = 1 from by simp, hq_rm0, add_zero]
  let P : ℂ[X] := (spatialJacobian massActionExDrift ![1, 1, 1] 1).charpoly.map (algebraMap ℝ ℂ)
  have hP_eq : P = (Polynomial.X - Polynomial.C (0 : ℂ)) *
      ((Polynomial.X - Polynomial.C (-2 : ℂ)) * (Polynomial.X - Polynomial.C (-5 : ℂ))) := by
    dsimp [P]
    rw [hchar, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_X,
      Polynomial.map_add, Polynomial.map_add, Polynomial.map_X,
      Polynomial.map_C, Polynomial.map_C]
    simp only [Complex.coe_algebraMap, map_neg, Complex.ofReal_ofNat, map_zero, sub_neg_eq_add]
    ring
  have hP_roots : P.roots = {(0 : ℂ), (-2 : ℂ), (-5 : ℂ)} := by
    have h25_ne : (Polynomial.X - Polynomial.C (-2 : ℂ)) *
        (Polynomial.X - Polynomial.C (-5 : ℂ)) ≠ 0 :=
      mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)
    have h025_ne : (Polynomial.X - Polynomial.C (0 : ℂ)) *
        ((Polynomial.X - Polynomial.C (-2 : ℂ)) * (Polynomial.X - Polynomial.C (-5 : ℂ))) ≠ 0 :=
      mul_ne_zero (Polynomial.X_sub_C_ne_zero _) h25_ne
    rw [hP_eq, Polynomial.roots_mul h025_ne, Polynomial.roots_mul h25_ne,
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
    rfl
  have hP_roots' : P.roots = (0 : ℂ) ::ₘ (-2 : ℂ) ::ₘ (-5 : ℂ) ::ₘ 0 := hP_roots
  refine ⟨hrm0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hv0
    have h := congrFun hv0 0
    norm_num at h
  · rw [massActionExDrift_jacobian]
    ext m
    fin_cases m <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num
  · intro hw0
    have h := congrFun hw0 0
    norm_num at h
  · rw [massActionExDrift_jacobian]
    ext m
    fin_cases m <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three] <;> norm_num
  · intro z hz hzne
    have hza : Polynomial.eval z P = 0 := by
      simpa [P, Polynomial.eval_map, Polynomial.aeval_def] using hz
    rw [hP_eq, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_sub, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_C, Polynomial.eval_C] at hza
    rcases mul_eq_zero.mp hza with hz0 | h25
    · exact absurd (sub_eq_zero.mp hz0) hzne
    · rcases mul_eq_zero.mp h25 with hz2 | hz5
      · rw [sub_eq_zero.mp hz2]; norm_num
      · rw [sub_eq_zero.mp hz5]; norm_num
  · change P.roots.countP (fun z : ℂ ↦ z.re < 0) = 2
    rw [hP_roots', Multiset.countP_cons, Multiset.countP_cons, Multiset.countP_cons,
      Multiset.countP_zero]
    simp
  · change P.roots.countP (fun z : ℂ ↦ 0 < z.re) = Fintype.card (Fin 3) - 2 - 1
    rw [hP_roots', Multiset.countP_cons, Multiset.countP_cons, Multiset.countP_cons,
      Multiset.countP_zero]
    simp

/-- Parameter derivative `∂_{k₂} g(xbar, 1) = ![-1, -1, 1]` and transversality `(SN2)`. -/
theorem massActionExDrift_isSN2 :
    deriv (fun k₂ ↦ massActionExDrift ![1, 1, 1] k₂) 1 = ![-1, -1, 1] ∧
    ![1, 1, 4] ⬝ᵥ deriv (fun k₂ ↦ massActionExDrift ![1, 1, 1] k₂) 1 = 2 ∧
    IsSN2 massActionExDrift ![1, 1, 1] 1 ![1, 1, 4] := by
  have hd : HasDerivAt (fun k₂ ↦ massActionExDrift ![1, 1, 1] k₂) ![-1, -1, 1] 1 := by
    have hfun : (fun k₂ ↦ massActionExDrift ![1, 1, 1] k₂) =
        fun k₂ ↦ ![1 - k₂, 1 - k₂, k₂ - 1] := by
      ext k₂ m
      fin_cases m
      · simp [massActionExDrift_apply]; ring
      · simp [massActionExDrift_apply]
      · simp [massActionExDrift_apply]
    rw [hfun, hasDerivAt_pi]
    intro m
    fin_cases m
    · exact ((hasDerivAt_const (1 : ℝ) (1 : ℝ)).sub (hasDerivAt_id (1 : ℝ))).congr_deriv
        (by norm_num)
    · exact ((hasDerivAt_const (1 : ℝ) (1 : ℝ)).sub (hasDerivAt_id (1 : ℝ))).congr_deriv
        (by norm_num)
    · simpa using ((hasDerivAt_id (1 : ℝ)).sub_const (1 : ℝ))
  have hdot : ![1, 1, 4] ⬝ᵥ deriv (fun k₂ ↦ massActionExDrift ![1, 1, 1] k₂) 1 = 2 := by
    rw [hd.deriv]
    simp [dotProduct, Fin.sum_univ_three]
    norm_num
  refine ⟨hd.deriv, hdot, ?_⟩
  rw [isSN2_iff, hdot]
  norm_num

/-- Second directional derivative `D²_x g(xbar, 1)[v, v] = ![-2, -2, 2]` and quadratic
nondegeneracy `(SN3)`. -/
theorem massActionExDrift_isSN3 :
    fderiv ℝ (fun x ↦ fderiv ℝ (fun y ↦ massActionExDrift y 1) x) ![1, 1, 1]
      ![1, 1, 2] ![1, 1, 2] = ![-2, -2, 2] ∧
    ![1, 1, 4] ⬝ᵥ fderiv ℝ (fun x ↦ fderiv ℝ (fun y ↦ massActionExDrift y 1) x) ![1, 1, 1]
      ![1, 1, 2] ![1, 1, 2] = 4 ∧
    IsSN3 massActionExDrift ![1, 1, 1] 1 ![1, 1, 2] ![1, 1, 4] := by
  let p0 : (Fin 3 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0
  let p1 : (Fin 3 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1
  let p2 : (Fin 3 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2
  let L₀ : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
    ContinuousLinearMap.pi ![(-2 : ℝ) • p0 + (2 : ℝ) • p2, (-2 : ℝ) • p1 + (2 : ℝ) • p2, -p2]
  let c : Fin 3 → ℝ := ![-1, -1, 1]
  let A : (Fin 3 → ℝ) →L[ℝ] ((Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) :=
    p1.smulRight (p0.smulRight c) + p0.smulRight (p1.smulRight c)
  have hfderiv_all : ∀ x : Fin 3 → ℝ, fderiv ℝ (fun y ↦ massActionExDrift y 1) x = L₀ + A x := by
    intro x
    have h0 := hasFDerivAt_massActionEx ![1, 1, 2, 1, 2, 1] x
    change HasFDerivAt (fun y ↦ massActionExDrift y 1) _ x at h0
    rw [h0.fderiv]
    ext u m
    fin_cases m <;>
      (simp [L₀, A, p0, p1, p2, c]; ring)
  have hd2 : HasFDerivAt (fun x ↦ fderiv ℝ (fun y ↦ massActionExDrift y 1) x) A ![1, 1, 1] := by
    rw [show (fun x ↦ fderiv ℝ (fun y ↦ massActionExDrift y 1) x) = fun x ↦ L₀ + A x from
      funext hfderiv_all]
    exact ((hasFDerivAt_const L₀ ![1, 1, 1]).add A.hasFDerivAt).congr_fderiv (by simp)
  have hd2_val : fderiv ℝ (fun x ↦ fderiv ℝ (fun y ↦ massActionExDrift y 1) x) ![1, 1, 1]
      ![1, 1, 2] ![1, 1, 2] = ![-2, -2, 2] := by
    rw [hd2.fderiv]
    ext m
    fin_cases m <;> (simp [A, p0, p1, c]; norm_num)
  have hdot : ![1, 1, 4] ⬝ᵥ fderiv ℝ (fun x ↦ fderiv ℝ (fun y ↦ massActionExDrift y 1) x)
      ![1, 1, 1] ![1, 1, 2] ![1, 1, 2] = 4 := by
    rw [hd2_val]
    simp [dotProduct, Fin.sum_univ_three]
    norm_num
  refine ⟨hd2_val, hdot, ?_⟩
  rw [isSN3_iff, hdot]
  norm_num

/-- **Example III bifurcation theorem (`\label{ex3}`):** at `(xbar, k₂*) = (![1, 1, 1], 1)`,
`massActionExDrift` undergoes a full saddle-node bifurcation on `posOrthant (Fin 3) ×ˢ Ioi 0` with
spectral index `κ = 2` and negative turning direction `turnDir = -2 < 0` (yielding two distinct
local equilibria for `k₂ < 1` and none locally for `k₂ > 1`). -/
theorem massActionEx_bifurcation :
    HasSaddleNodeBifurcation massActionExDrift (posOrthant (Fin 3) ×ˢ Ioi (0 : ℝ))
      ![1, 1, 1] 1 2 ![1, 1, 2] ![1, 1, 4] ∧
    -(![1, 1, 4] ⬝ᵥ fderiv ℝ (fun x ↦ fderiv ℝ (fun y ↦ massActionExDrift y 1) x)
        ![1, 1, 1] ![1, 1, 2] ![1, 1, 2]) /
      (![1, 1, 4] ⬝ᵥ deriv (fun k₂ ↦ massActionExDrift ![1, 1, 1] k₂) 1) = -2 := by
  have hg_cd : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : (Fin 3 → ℝ) × ℝ ↦ massActionExDrift p.1 p.2)
      (posOrthant (Fin 3) ×ˢ Ioi (0 : ℝ)) := by
    have hfun : (fun p : (Fin 3 → ℝ) × ℝ ↦ massActionExDrift p.1 p.2) =
        fun p ↦ ![1 - 2 * p.1 0 - p.2 * p.1 0 * p.1 1 + 2 * p.1 2,
          1 - p.2 * p.1 0 * p.1 1 - 2 * p.1 1 + 2 * p.1 2,
          p.2 * p.1 0 * p.1 1 - p.1 2] := by
      ext p m; exact congrFun (massActionExDrift_apply p.1 p.2) m
    rw [hfun]
    refine (contDiff_pi.mpr fun m ↦ ?_).contDiffOn
    have hp0 : ContDiff ℝ (⊤ : ℕ∞) (fun p : (Fin 3 → ℝ) × ℝ ↦ p.1 0) :=
      (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 0).comp contDiff_fst
    have hp1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : (Fin 3 → ℝ) × ℝ ↦ p.1 1) :=
      (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 1).comp contDiff_fst
    have hp2 : ContDiff ℝ (⊤ : ℕ∞) (fun p : (Fin 3 → ℝ) × ℝ ↦ p.1 2) :=
      (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 2).comp contDiff_fst
    have hlam : ContDiff ℝ (⊤ : ℕ∞) (fun p : (Fin 3 → ℝ) × ℝ ↦ p.2) := contDiff_snd
    fin_cases m
    · dsimp
      exact (((contDiff_const.sub (contDiff_const.mul hp0)).sub
        ((hlam.mul hp0).mul hp1)).add (contDiff_const.mul hp2))
    · dsimp
      exact (((contDiff_const.sub ((hlam.mul hp0).mul hp1)).sub
        (contDiff_const.mul hp1)).add (contDiff_const.mul hp2))
    · dsimp
      exact ((hlam.mul hp0).mul hp1).sub hp2
  have hxbar : (![1, 1, 1] : Fin 3 → ℝ) ∈ posOrthant (Fin 3) := fun m ↦ by
    fin_cases m <;> norm_num
  have hsn := hasSaddleNodeBifurcation_of_SN ((isOpen_posOrthant (Fin 3)).prod isOpen_Ioi)
    ⟨hxbar, one_pos⟩ hg_cd massActionExDrift_eq_zero massActionExDrift_isSN1
    massActionExDrift_isSN2.2.2 massActionExDrift_isSN3.2.2
  refine ⟨hsn, ?_⟩
  rw [massActionExDrift_isSN3.2.1, massActionExDrift_isSN2.2.1]
  norm_num

private lemma quad_root_zero {k₂ s : ℝ} (hk₂ : k₂ ≠ 0) (hs : s ^ 2 = 1 - k₂) :
    k₂ * ((1 + s) / k₂) ^ 2 - 2 * ((1 + s) / k₂) + 1 = 0 := by
  field_simp [hk₂]
  linear_combination hs

/-- **Global multistationarity for `k₂ ∈ Ioo 0 1`:** for every `k₂ ∈ (0, 1)`, `massActionExDrift`
admits two distinct positive equilibria `x₋, x₊ ∈ posOrthant (Fin 3)` given explicitly by
`t± = (1 ± √(1 - k₂)) / k₂` and `x± = ![t±, t±, k₂ * t± ^ 2]`. -/
theorem massActionEx_multistationarity_of_lt_one {k₂ : ℝ} (hk₂ : k₂ ∈ Ioo (0 : ℝ) 1) :
    ∃ x₁ x₂ : Fin 3 → ℝ,
      x₁ ∈ posOrthant (Fin 3) ∧ x₂ ∈ posOrthant (Fin 3) ∧ x₁ ≠ x₂ ∧
      massActionExDrift x₁ k₂ = 0 ∧ massActionExDrift x₂ k₂ = 0 := by
  rcases hk₂ with ⟨hk₂_pos, hk₂_lt⟩
  let r : ℝ := Real.sqrt (1 - k₂)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (sub_pos.mpr hk₂_lt)
  have hr_sq : r ^ 2 = 1 - k₂ := Real.sq_sqrt (sub_pos.mpr hk₂_lt).le
  have hr_lt : r < 1 := (Real.sqrt_lt' one_pos).mpr (by linarith)
  let t₁ : ℝ := (1 - r) / k₂
  let t₂ : ℝ := (1 + r) / k₂
  have ht₁_pos : 0 < t₁ := div_pos (sub_pos.mpr hr_lt) hk₂_pos
  have ht₂_pos : 0 < t₂ := div_pos (by linarith) hk₂_pos
  let x₁ : Fin 3 → ℝ := ![t₁, t₁, k₂ * t₁ ^ 2]
  let x₂ : Fin 3 → ℝ := ![t₂, t₂, k₂ * t₂ ^ 2]
  have hx₁_pos : x₁ ∈ posOrthant (Fin 3) := fun m ↦ by
    fin_cases m <;> dsimp [x₁] <;> positivity
  have hx₂_pos : x₂ ∈ posOrthant (Fin 3) := fun m ↦ by
    fin_cases m <;> dsimp [x₂] <;> positivity
  have hne : x₁ ≠ x₂ := by
    intro h
    have h0 : t₁ = t₂ := congrFun h 0
    have : 1 - r = 1 + r := (div_left_inj₀ hk₂_pos.ne').mp h0
    linarith
  have hq₁ : k₂ * t₁ ^ 2 - 2 * t₁ + 1 = 0 := by
    simpa [t₁, sub_eq_add_neg] using quad_root_zero hk₂_pos.ne' (s := -r) (by linarith [hr_sq])
  have hq₂ : k₂ * t₂ ^ 2 - 2 * t₂ + 1 = 0 :=
    quad_root_zero hk₂_pos.ne' (s := r) hr_sq
  have heq_of_quad : ∀ t : ℝ, k₂ * t ^ 2 - 2 * t + 1 = 0 →
      massActionExDrift ![t, t, k₂ * t ^ 2] k₂ = 0 := fun t ht ↦ by
    ext m
    fin_cases m <;> simp [massActionExDrift_apply]
    · linear_combination ht
    · linear_combination ht
    · ring
  exact ⟨x₁, x₂, hx₁_pos, hx₂_pos, hne, heq_of_quad t₁ hq₁, heq_of_quad t₂ hq₂⟩

/-- **Global nonexistence for `1 < k₂`:** when `k₂ > 1`, `massActionExDrift x k₂ = 0` has no
solutions in `ℝ³`. -/
theorem massActionEx_no_equilibrium_of_one_lt {k₂ : ℝ} (hk₂ : 1 < k₂) (x : Fin 3 → ℝ) :
    massActionExDrift x k₂ ≠ 0 := by
  intro heq
  have h0 : 1 - 2 * x 0 - k₂ * x 0 * x 1 + 2 * x 2 = 0 := by
    simpa [massActionExDrift_apply] using congrFun heq 0
  have h1 : 1 - k₂ * x 0 * x 1 - 2 * x 1 + 2 * x 2 = 0 := by
    simpa [massActionExDrift_apply] using congrFun heq 1
  have h2 : k₂ * x 0 * x 1 - x 2 = 0 := by
    simpa [massActionExDrift_apply] using congrFun heq 2
  have hx01 : x 0 = x 1 := by linarith
  have hx2 : x 2 = k₂ * x 0 ^ 2 := by rw [← hx01] at h2; linear_combination -h2
  have hquad : k₂ * x 0 ^ 2 - 2 * x 0 + 1 = 0 := by
    rw [← hx01] at h0; linear_combination h0 - 2 * hx2
  have hsq : (k₂ * x 0 - 1) ^ 2 + (k₂ - 1) = 0 := by
    calc (k₂ * x 0 - 1) ^ 2 + (k₂ - 1)
      _ = k₂ * (k₂ * x 0 ^ 2 - 2 * x 0 + 1) := by ring
      _ = 0 := by rw [hquad, mul_zero]
  nlinarith [sq_nonneg (k₂ * x 0 - 1)]

end ExampleIIIMassAction

section ExampleIVMichaelisMentenDegeneracy

/-- Example IV chemical reaction network on species `(0: A, 1: B)` and reactions
`(0: A → ∅, 1: A → B, 2: B → 2A)`. -/
@[expose] def ex4Network : ChemicalNetwork (Fin 2) (Fin 3) where
  reactantCoeff := ![![1, 0], ![1, 0], ![0, 1]]
  productCoeff := ![![0, 0], ![0, 1], ![2, 0]]
  reactantCoeff_nonneg j m := by fin_cases j <;> fin_cases m <;> norm_num
  productCoeff_nonneg j m := by fin_cases j <;> fin_cases m <;> norm_num

/-- First Child Selection $\mathbf{J}_1 = (0, 2)$ of `ex4Network`. -/
@[expose] def ex4CS1 : ChildSelection ex4Network where
  toFun := ![0, 2]
  injective' a b hab := by fin_cases a <;> fin_cases b <;> simp at hab ⊢
  reactant' m := by fin_cases m <;> simp [ex4Network]

/-- Second Child Selection $\mathbf{J}_2 = (1, 2)$ of `ex4Network`. -/
@[expose] def ex4CS2 : ChildSelection ex4Network where
  toFun := ![1, 2]
  injective' a b hab := by fin_cases a <;> fin_cases b <;> simp at hab ⊢
  reactant' m := by fin_cases m <;> simp [ex4Network]

/-- Unique Partial Child Selection $\mathbf{J}^{\vee A}(B) = 2$ of `ex4Network` at species `0`. -/
@[expose] def ex4PartialCS : PartialChildSelection ex4Network 0 where
  toFun := fun _ ↦ 2
  injective' := fun ⟨a, ha⟩ ⟨b, hb⟩ _ ↦ by revert ha hb; fin_cases a <;> fin_cases b <;> simp
  reactant' := fun ⟨n, hn⟩ ↦ by revert hn; fin_cases n <;> simp [ex4Network]

/-- Exact behavior coefficients `α_{J₁} = 1`, `α_{J₂} = -1`, distance `csDist J₁ J₂ = 1`, and
partial behavior coefficient `β_{Jp} = -1` for `ex4Network`. -/
theorem ex4_cs_coeffs :
    behaviorCoeff ex4CS1 = 1 ∧ behaviorCoeff ex4CS2 = -1 ∧
    csDist ex4CS1 ex4CS2 = 1 ∧ partialBehaviorCoeff ex4PartialCS = -1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [behaviorCoeff_def, Matrix.det_fin_two]
    change ((0 : ℝ) - 1) * (0 - 1) - (2 - 0) * (0 - 0) = 1
    norm_num
  · rw [behaviorCoeff_def, Matrix.det_fin_two]
    change ((0 : ℝ) - 1) * (0 - 1) - (2 - 0) * (1 - 0) = -1
    norm_num
  · have hf : (Finset.univ.filter fun m : Fin 2 ↦ ex4CS1 m ≠ ex4CS2 m) = {0} := by decide
    rw [csDist_def, hf, Finset.card_singleton]
  · have : Subsingleton {n : Fin 2 // n ≠ 0} :=
      ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ by revert ha hb; fin_cases a <;> fin_cases b <;> simp⟩
    rw [partialBehaviorCoeff_def, Matrix.det_eq_elem_of_subsingleton _ ⟨1, by decide⟩]
    change (0 : ℝ) - 1 = -1
    norm_num

/-- `(ex4CS1, ex4CS2)` forms an SN-pair of `ex4Network`. -/
theorem ex4_isSNPair : IsSNPair ex4CS1 ex4CS2 := by
  obtain ⟨hc1, hc2, hd, hbeta⟩ := ex4_cs_coeffs
  have h1 : IsNonzeroCS ex4CS1 := by change behaviorCoeff ex4CS1 ≠ 0; rw [hc1]; norm_num
  have h2 : IsNonzeroCS ex4CS2 := by change behaviorCoeff ex4CS2 ≠ 0; rw [hc2]; norm_num
  refine ⟨isMinimalDistance_of_dist_eq_one h1 h2 hd, by rw [hc1, hc2]; norm_num, ?_⟩
  refine ⟨0, ex4PartialCS, by decide, by rw [hbeta]; norm_num, fun ⟨n, hn⟩ ↦ ?_⟩
  revert hn
  fin_cases n
  · simp
  · intro _; left; rfl

/-- Characterization of positive equilibrium rate vectors of `ex4Network`:
`rbar` is a positive equilibrium rate iff `0 < rbar 0` and `rbar 1 = rbar 2 = rbar 0`. -/
theorem ex4_isPosEquilibriumRate_iff {rbar : Fin 3 → ℝ} :
    ex4Network.IsPosEquilibriumRate rbar ↔
      0 < rbar 0 ∧ rbar 1 = rbar 0 ∧ rbar 2 = rbar 0 := by
  rw [ChemicalNetwork.isPosEquilibriumRate_iff]
  constructor
  · rintro ⟨hpos, hzero⟩
    have h0 : -rbar 0 - rbar 1 + 2 * rbar 2 = 0 := by
      have hz := congrFun hzero 0
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, ex4Network] at hz
      linarith
    have h1 : rbar 1 - rbar 2 = 0 := by
      have hz := congrFun hzero 1
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, ex4Network] at hz
      linarith
    exact ⟨hpos 0, by linarith, by linarith⟩
  · rintro ⟨h0, h1, h2⟩
    refine ⟨fun j ↦ by fin_cases j <;> dsimp <;> linarith, ?_⟩
    ext m
    fin_cases m <;>
      (simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, ex4Network]; linarith)

/-- Constant rate vector `![1, 1, 1]` is a positive equilibrium rate of `ex4Network`. -/
theorem ex4_isPosEquilibriumRate_ones : ex4Network.IsPosEquilibriumRate ![1, 1, 1] :=
  ex4_isPosEquilibriumRate_iff.mpr ⟨one_pos, rfl, rfl⟩

/-- `ex4Network` admits a monotone chemical saddle-node bifurcation parameterized by reaction `0`
(or reaction `1`). -/
theorem ex4_saddleNode_monotone :
    ∃ (f : Fin 3 → (Fin 2 → ℝ) → ℝ → ℝ) (xbar : Fin 2 → ℝ) (lamStar : ℝ) (κ : ℕ)
      (v w : Fin 2 → ℝ),
      xbar ∈ posOrthant (Fin 2) ∧ 0 < lamStar ∧
      (∀ lam ∈ Ioi (0 : ℝ), ∀ j : Fin 3, ex4Network.IsMonotoneChemical j (fun x ↦ f j x lam)) ∧
      (∀ j : Fin 3, j ≠ 0 → ∀ x lam₁ lam₂, f j x lam₁ = f j x lam₂) ∧
      HasSaddleNodeBifurcation (fun x lam ↦ ex4Network.crnDrift (fun j y ↦ f j y lam) x)
        (posOrthant (Fin 2) ×ˢ Ioi (0 : ℝ)) xbar lamStar κ v w :=
  crn_saddleNode_of_isSNPair ex4_isSNPair ⟨![1, 1, 1], ex4_isPosEquilibriumRate_ones⟩
    (mStar := 0) (η := 0) rfl (by decide)

/-- Every positive equilibrium rate vector of `ex4Network` violates the Michaelis–Menten
nondegeneracy inequality `\eqref{MMcond}` (the two sides are always equal). -/
theorem ex4_MMcond_fails {rbar : Fin 3 → ℝ} (hrbar : ex4Network.IsPosEquilibriumRate rbar) :
    behaviorCoeff ex4CS2 / rbar 0 * (1 + 1 / ex4Network.reactantCoeff 0 0) =
      -(behaviorCoeff ex4CS1 / rbar 1 * (1 + 1 / ex4Network.reactantCoeff 1 0)) := by
  obtain ⟨_, h1, _⟩ := ex4_isPosEquilibriumRate_iff.mp hrbar
  obtain ⟨hc1, hc2, _, _⟩ := ex4_cs_coeffs
  rw [hc1, hc2, h1]
  simp [ex4Network]
  ring

/-- **Complete Michaelis–Menten impossibility theorem for Example IV:** for *any* positive state
`xbar ∈ posOrthant (Fin 2)` and *any* Michaelis–Menten parameters `a > 0`, `b ≥ 0`, if `xbar` is
an equilibrium of `ex4Network` with singular Jacobian `det G = 0` and left kernel vector
`w ᵥ* G = 0`, then the quadratic tangency term `w ⬝ᵥ D²g(xbar)[v, v]` vanishes identically for
every vector `v : Fin 2 → ℝ`. -/
theorem ex4_michaelisMenten_degenerate
    {xbar : Fin 2 → ℝ} (hxbar : xbar ∈ posOrthant (Fin 2))
    {a : Fin 3 → ℝ} (ha : ∀ j, 0 < a j)
    {b : Fin 3 → Fin 2 → ℝ} (hb : ∀ j m, 0 ≤ b j m)
    (heq : ex4Network.crnDrift
      (fun j y ↦ michaelisMentenRate (a j) (b j) (ex4Network.reactantCoeff j) y) xbar = 0)
    {w : Fin 2 → ℝ}
    (hdet : (LinearMap.toMatrix (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 2))
      (fderiv ℝ (ex4Network.crnDrift
        (fun j y ↦ michaelisMentenRate (a j) (b j) (ex4Network.reactantCoeff j) y))
        xbar).toLinearMap).det = 0)
    (hw_ker : w ᵥ* LinearMap.toMatrix (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 2))
      (fderiv ℝ (ex4Network.crnDrift
        (fun j y ↦ michaelisMentenRate (a j) (b j) (ex4Network.reactantCoeff j) y))
        xbar).toLinearMap = 0)
    (v : Fin 2 → ℝ) :
    w ⬝ᵥ fderiv ℝ (fderiv ℝ (ex4Network.crnDrift
      (fun j y ↦ michaelisMentenRate (a j) (b j) (ex4Network.reactantCoeff j) y)))
      xbar v v = 0 := by
  let f : Fin 3 → (Fin 2 → ℝ) → ℝ := fun j y ↦
    michaelisMentenRate (a j) (b j) (ex4Network.reactantCoeff j) y
  change ex4Network.crnDrift f xbar = 0 at heq
  have hf_chem : ∀ j, ex4Network.IsChemicalOn j (posOrthant (Fin 2)) (f j) := fun j ↦
    hillRate_isChemicalOn ex4Network (ha j) (hb j)
  have hf_mono : ∀ j, ex4Network.IsMonotoneChemicalOn j (posOrthant (Fin 2)) (f j) := fun j ↦
    hillRate_isMonotoneChemicalOn ex4Network (ha j) (hb j) (fun _ ↦ one_pos)
  have heq0 : -f 0 xbar - f 1 xbar + 2 * f 2 xbar = 0 := by
    have h := congrFun heq 0
    simp [ChemicalNetwork.crnDrift_apply, Fin.sum_univ_three, ex4Network] at h
    linarith
  have heq1 : f 1 xbar - f 2 xbar = 0 := by
    have h := congrFun heq 1
    simp [ChemicalNetwork.crnDrift_apply, Fin.sum_univ_three, ex4Network] at h
    linarith
  have hr01 : f 0 xbar = f 1 xbar := by linarith
  let r' : Fin 3 → Fin 2 → ℝ := fun j n ↦ fderiv ℝ (f j) xbar (Pi.single n 1)
  have hG_eq : LinearMap.toMatrix (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 2))
      (fderiv ℝ (ex4Network.crnDrift f) xbar).toLinearMap = ex4Network.symbolicJacobian r' :=
    ex4Network.toMatrix_fderiv_crnDrift_eq_symbolicJacobian
      (isOpen_posOrthant (Fin 2)) hf_chem hxbar
  have hact00 : ex4Network.activeDeriv r' 0 0 = r' 0 0 :=
    ex4Network.activeDeriv_of_isReactant r' (by simp [ex4Network])
  have hact01 : ex4Network.activeDeriv r' 0 1 = 0 :=
    ex4Network.activeDeriv_of_not_isReactant r' (by simp [ex4Network])
  have hact10 : ex4Network.activeDeriv r' 1 0 = r' 1 0 :=
    ex4Network.activeDeriv_of_isReactant r' (by simp [ex4Network])
  have hact11 : ex4Network.activeDeriv r' 1 1 = 0 :=
    ex4Network.activeDeriv_of_not_isReactant r' (by simp [ex4Network])
  have hact20 : ex4Network.activeDeriv r' 2 0 = 0 :=
    ex4Network.activeDeriv_of_not_isReactant r' (by simp [ex4Network])
  have hact21 : ex4Network.activeDeriv r' 2 1 = r' 2 1 :=
    ex4Network.activeDeriv_of_isReactant r' (by simp [ex4Network])
  have hr21_pos : 0 < r' 2 1 :=
    (hf_mono 2).2 xbar hxbar 1 (by simp [ex4Network])
  have hG_det : (ex4Network.symbolicJacobian r').det = r' 2 1 * (r' 0 0 - r' 1 0) := by
    rw [Matrix.det_fin_two]
    simp only [ChemicalNetwork.symbolicJacobian_apply, Fin.sum_univ_three,
      hact00, hact01, hact10, hact11, hact20, hact21]
    simp [ex4Network]
    ring
  have hr'01 : r' 0 0 = r' 1 0 := by
    rw [hG_eq, hG_det] at hdet
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdet).resolve_left hr21_pos.ne')
  have hw_col1 : (w ᵥ* ex4Network.symbolicJacobian r') 1 = 0 := by
    rw [← hG_eq]; exact congrFun hw_ker 1
  have hw1 : w 1 = 2 * w 0 := by
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three,
      ChemicalNetwork.symbolicJacobian_apply, hact01, hact11, hact21] at hw_col1
    have hmul : (2 * w 0 - w 1) * r' 2 1 = 0 := by
      simp [ex4Network] at hw_col1
      linarith
    have hsub := (mul_eq_zero.mp hmul).resolve_right hr21_pos.ne'
    linarith
  let r'' : Fin 3 → Fin 2 → Fin 2 → ℝ := fun j n₁ n₂ ↦
    fderiv ℝ (fderiv ℝ (f j)) xbar (Pi.single n₁ 1) (Pi.single n₂ 1)
  have hd2_0 : r'' 0 0 0 =
      -(2 : ℝ) * r' 0 0 / xbar 0 + (r' 0 0) ^ 2 / f 0 xbar * 2 := by
    have hsd := secondDeriv_hillRate_diag (ha 0) (hb 0) hxbar (c := fun _ ↦ 1)
      (s := ex4Network.reactantCoeff 0) (m := 0) (by simp [ex4Network])
    dsimp only [r'', r', f]
    rw [hsd]
    simp [ex4Network]
    ring
  have hd2_1 : r'' 1 0 0 =
      -(2 : ℝ) * r' 1 0 / xbar 0 + (r' 1 0) ^ 2 / f 1 xbar * 2 := by
    have hsd := secondDeriv_hillRate_diag (ha 1) (hb 1) hxbar (c := fun _ ↦ 1)
      (s := ex4Network.reactantCoeff 1) (m := 0) (by simp [ex4Network])
    dsimp only [r'', r', f]
    rw [hsd]
    simp [ex4Network]
    ring
  have hd2_eq : r'' 0 0 0 = r'' 1 0 0 := by
    rw [hd2_0, hd2_1, hr'01, hr01]
  rw [ex4Network.fderiv_fderiv_crnDrift_eq_symbolicSecondDerivQuadForm (isOpen_posOrthant (Fin 2))
      hf_chem hxbar v, ex4Network.dotProduct_symbolicSecondDerivQuadForm]
  have hwS0 : w ⬝ᵥ ex4Network.stoichCol 0 = -w 0 := by
    simp [dotProduct, Fin.sum_univ_two, ex4Network]
  have hwS1 : w ⬝ᵥ ex4Network.stoichCol 1 = w 0 := by
    simp [dotProduct, Fin.sum_univ_two, ex4Network, hw1]; ring
  have hwS2 : w ⬝ᵥ ex4Network.stoichCol 2 = 0 := by
    simp [dotProduct, Fin.sum_univ_two, ex4Network, hw1]; ring
  have hq0 :
      (∑ n₁ : Fin 2, ∑ n₂ : Fin 2, ex4Network.activeSecondDeriv r'' 0 n₁ n₂ * v n₁ * v n₂) =
      r'' 0 0 0 * v 0 * v 0 := by
    have ha00 : ex4Network.activeSecondDeriv r'' 0 0 0 = r'' 0 0 0 :=
      ex4Network.activeSecondDeriv_of_isReactant r'' (by simp [ex4Network]) (by simp [ex4Network])
    have ha01 : ex4Network.activeSecondDeriv r'' 0 0 1 = 0 :=
      ex4Network.activeSecondDeriv_of_not r'' (by simp [ex4Network])
    have ha10 : ex4Network.activeSecondDeriv r'' 0 1 0 = 0 :=
      ex4Network.activeSecondDeriv_of_not r'' (by simp [ex4Network])
    have ha11 : ex4Network.activeSecondDeriv r'' 0 1 1 = 0 :=
      ex4Network.activeSecondDeriv_of_not r'' (by simp [ex4Network])
    simp [Fin.sum_univ_two, ha00, ha01, ha10, ha11]
  have hq1 :
      (∑ n₁ : Fin 2, ∑ n₂ : Fin 2, ex4Network.activeSecondDeriv r'' 1 n₁ n₂ * v n₁ * v n₂) =
      r'' 1 0 0 * v 0 * v 0 := by
    have ha00 : ex4Network.activeSecondDeriv r'' 1 0 0 = r'' 1 0 0 :=
      ex4Network.activeSecondDeriv_of_isReactant r'' (by simp [ex4Network]) (by simp [ex4Network])
    have ha01 : ex4Network.activeSecondDeriv r'' 1 0 1 = 0 :=
      ex4Network.activeSecondDeriv_of_not r'' (by simp [ex4Network])
    have ha10 : ex4Network.activeSecondDeriv r'' 1 1 0 = 0 :=
      ex4Network.activeSecondDeriv_of_not r'' (by simp [ex4Network])
    have ha11 : ex4Network.activeSecondDeriv r'' 1 1 1 = 0 :=
      ex4Network.activeSecondDeriv_of_not r'' (by simp [ex4Network])
    simp [Fin.sum_univ_two, ha00, ha01, ha10, ha11]
  rw [Fin.sum_univ_three, hwS0, hwS1, hwS2, zero_mul, add_zero, hq0, hq1, hd2_eq]
  ring

/-- Consequently, no parameterized Michaelis–Menten realization `michaelisMentenDrift` of
`ex4Network` can satisfy `(SN1)` and `(SN3)` simultaneously at any positive equilibrium. -/
theorem ex4_michaelisMenten_not_isSN3
    {xbar : Fin 2 → ℝ} (hxbar : xbar ∈ posOrthant (Fin 2))
    {a : Fin 3 → ℝ} (ha : ∀ j, 0 < a j)
    {b : Fin 3 → Fin 2 → ℝ} (hb : ∀ j m, 0 ≤ b j m)
    {η : Fin 3} {mStar : Fin 2} {lamStar : ℝ} (hlam : 0 ≤ lamStar)
    (heq : michaelisMentenDrift ex4Network a b η mStar xbar lamStar = 0)
    {κ : ℕ} {v w : Fin 2 → ℝ}
    (hSN1 : IsSN1 (spatialJacobian (michaelisMentenDrift ex4Network a b η mStar) xbar lamStar)
      κ v w) :
    ¬ IsSN3 (michaelisMentenDrift ex4Network a b η mStar) xbar lamStar v w := by
  let b' : Fin 3 → Fin 2 → ℝ := updateEntry b η mStar lamStar
  have hb' : ∀ j m, 0 ≤ b' j m := fun j m ↦ by
    dsimp only [b']
    rw [updateEntry_apply]
    split_ifs
    · exact hlam
    · exact hb j m
  have hslice : (fun y ↦ michaelisMentenDrift ex4Network a b η mStar y lamStar) =
      ex4Network.crnDrift
        (fun j y ↦ michaelisMentenRate (a j) (b' j) (ex4Network.reactantCoeff j) y) := by
    ext y m
    change hillDrift ex4Network a b (fun _ _ ↦ 1) η mStar y lamStar m =
      ex4Network.crnDrift
        (fun j y ↦ michaelisMentenRate (a j) (b' j) (ex4Network.reactantCoeff j) y) y m
    rw [hillDrift_def]
    simp only [hillParamRate_def, b']
  have hdet : (LinearMap.toMatrix (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 2))
      (fderiv ℝ (ex4Network.crnDrift
        (fun j y ↦ michaelisMentenRate (a j) (b' j) (ex4Network.reactantCoeff j) y))
        xbar).toLinearMap).det = 0 := by
    have hdet' := (rootMultiplicity_charpoly_zero_eq_one_iff _).mp hSN1.1 |>.1
    rwa [spatialJacobian_def, hslice] at hdet'
  have hw_ker : w ᵥ* LinearMap.toMatrix (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 2))
      (fderiv ℝ (ex4Network.crnDrift
        (fun j y ↦ michaelisMentenRate (a j) (b' j) (ex4Network.reactantCoeff j) y))
        xbar).toLinearMap = 0 := by
    have hw' := hSN1.2.2.2.2.1
    rwa [spatialJacobian_def, hslice] at hw'
  rw [isSN3_iff, hslice]
  exact not_not.mpr
    (ex4_michaelisMenten_degenerate hxbar ha hb' (hslice ▸ heq) hdet hw_ker v)

/-- In particular, `ex4Network` never admits a `HasSaddleNodeBifurcation` under parameterized
Michaelis–Menten kinetics. -/
theorem ex4_michaelisMenten_no_saddleNode
    {xbar : Fin 2 → ℝ} (hxbar : xbar ∈ posOrthant (Fin 2))
    {a : Fin 3 → ℝ} (ha : ∀ j, 0 < a j)
    {b : Fin 3 → Fin 2 → ℝ} (hb : ∀ j m, 0 ≤ b j m)
    {η : Fin 3} {mStar : Fin 2} {lamStar : ℝ} (hlam : 0 ≤ lamStar)
    {κ : ℕ} {v w : Fin 2 → ℝ} :
    ¬ HasSaddleNodeBifurcation (michaelisMentenDrift ex4Network a b η mStar)
      (posOrthant (Fin 2) ×ˢ Ioi (0 : ℝ)) xbar lamStar κ v w := fun h ↦
  ex4_michaelisMenten_not_isSN3 hxbar ha hb hlam h.1 h.2.1 h.2.2.2.1

/-- Inflow-repaired Example IV network on species `(0: A, 1: B)` adding reaction `3: ∅ → A` to
`ex4Network`. -/
@[expose] def ex4InflowNetwork : ChemicalNetwork (Fin 2) (Fin 4) where
  reactantCoeff := ![![1, 0], ![1, 0], ![0, 1], ![0, 0]]
  productCoeff := ![![0, 0], ![0, 1], ![2, 0], ![1, 0]]
  reactantCoeff_nonneg j m := by fin_cases j <;> fin_cases m <;> norm_num
  productCoeff_nonneg j m := by fin_cases j <;> fin_cases m <;> norm_num

/-- `ex4Network` embeds as a subnetwork of `ex4InflowNetwork` via `Fin.castSucc`. -/
theorem ex4Inflow_isSubnetwork :
    IsSubnetwork ex4Network ex4InflowNetwork (Function.Embedding.refl (Fin 2))
      ⟨Fin.castSucc, Fin.castSucc_injective 3⟩ where
  reactant_eq j m := by fin_cases j <;> fin_cases m <;> rfl
  product_eq j m := by fin_cases j <;> fin_cases m <;> rfl
  stoich_outside_eq_zero _ m' hm' := absurd ⟨m', rfl⟩ hm'

/-- First Child Selection $\mathbf{J}_1' = (0, 2)$ of `ex4InflowNetwork`. -/
@[expose] def ex4InflowCS1 : ChildSelection ex4InflowNetwork where
  toFun := ![0, 2]
  injective' a b hab := by fin_cases a <;> fin_cases b <;> simp at hab ⊢
  reactant' m := by fin_cases m <;> simp [ex4InflowNetwork]

/-- Second Child Selection $\mathbf{J}_2' = (1, 2)$ of `ex4InflowNetwork`. -/
@[expose] def ex4InflowCS2 : ChildSelection ex4InflowNetwork where
  toFun := ![1, 2]
  injective' a b hab := by fin_cases a <;> fin_cases b <;> simp at hab ⊢
  reactant' m := by fin_cases m <;> simp [ex4InflowNetwork]

/-- Behavior coefficients and Hamming distance `1` for `(ex4InflowCS1, ex4InflowCS2)`. -/
theorem ex4Inflow_cs_coeffs :
    behaviorCoeff ex4InflowCS1 = 1 ∧ behaviorCoeff ex4InflowCS2 = -1 ∧
    csDist ex4InflowCS1 ex4InflowCS2 = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [behaviorCoeff_def, Matrix.det_fin_two]
    change ((0 : ℝ) - 1) * (0 - 1) - (2 - 0) * (0 - 0) = 1
    norm_num
  · rw [behaviorCoeff_def, Matrix.det_fin_two]
    change ((0 : ℝ) - 1) * (0 - 1) - (2 - 0) * (1 - 0) = -1
    norm_num
  · have hf : (Finset.univ.filter fun m : Fin 2 ↦ ex4InflowCS1 m ≠ ex4InflowCS2 m) = {0} := by
      decide
    rw [csDist_def, hf, Finset.card_singleton]

/-- `(ex4InflowCS1, ex4InflowCS2)` forms an SN-pair of `ex4InflowNetwork` inherited from
`ex4Network`. -/
theorem ex4Inflow_isSNPair : IsSNPair ex4InflowCS1 ex4InflowCS2 := by
  obtain ⟨hc1, hc2, _⟩ := ex4Inflow_cs_coeffs
  have h1 : IsNonzeroCS ex4InflowCS1 := by
    change behaviorCoeff ex4InflowCS1 ≠ 0; rw [hc1]; norm_num
  have h2 : IsNonzeroCS ex4InflowCS2 := by
    change behaviorCoeff ex4InflowCS2 ≠ 0; rw [hc2]; norm_num
  exact ex4_isSNPair.of_isSubnetwork_dist_one ex4Inflow_isSubnetwork ex4_cs_coeffs.2.2.1
    h1 h2 (fun m ↦ by fin_cases m <;> rfl) (fun m ↦ by fin_cases m <;> rfl)
    fun m' hm' ↦ absurd ⟨m', rfl⟩ hm'

/-- For any `0 < fA < r₀`, `![r₀, r₀ - fA, r₀ - fA, fA]` is a positive equilibrium rate vector of
`ex4InflowNetwork`. -/
theorem ex4Inflow_isPosEquilibriumRate {fA r₀ : ℝ} (hfA : 0 < fA) (hr₀ : fA < r₀) :
    ex4InflowNetwork.IsPosEquilibriumRate ![r₀, r₀ - fA, r₀ - fA, fA] := by
  refine ⟨fun j ↦ by fin_cases j <;> dsimp <;> linarith, ?_⟩
  ext m
  fin_cases m
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, ex4InflowNetwork]; ring
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, ex4InflowNetwork]

/-- For any `0 < fA < r₀`, the equilibrium rate vector `![r₀, r₀ - fA, r₀ - fA, fA]` satisfies
`\eqref{MMcond}` on `ex4InflowNetwork`. -/
theorem ex4Inflow_MMcond {fA r₀ : ℝ} (hfA : 0 < fA) (hr₀ : fA < r₀) :
    behaviorCoeff ex4InflowCS2 / (![r₀, r₀ - fA, r₀ - fA, fA] : Fin 4 → ℝ) 0 *
        (1 + 1 / ex4InflowNetwork.reactantCoeff 0 0) ≠
      -(behaviorCoeff ex4InflowCS1 / (![r₀, r₀ - fA, r₀ - fA, fA] : Fin 4 → ℝ) 1 *
        (1 + 1 / ex4InflowNetwork.reactantCoeff 1 0)) := by
  obtain ⟨hc1, hc2, _⟩ := ex4Inflow_cs_coeffs
  rw [hc1, hc2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ex4InflowNetwork]
  intro h
  have hr₀_ne : r₀ ≠ 0 := (hfA.trans hr₀).ne'
  have hdiff_ne : r₀ - fA ≠ 0 := (sub_pos.mpr hr₀).ne'
  norm_num at h
  have hdiv : (-2 : ℝ) / r₀ = -2 / (r₀ - fA) := by linear_combination h
  have hmul : -2 * (r₀ - fA) = -2 * r₀ := (div_eq_div_iff hr₀_ne hdiff_ne).mp hdiv
  linarith

/-- **Example IV inflow repair (`\label{ex5}`):** adding the inflow reaction `3: ∅ → A` allows
`rbar₀ ≠ rbar₁`, restoring a nondegenerate Michaelis–Menten `HasSaddleNodeBifurcation` on
`posOrthant (Fin 2) ×ˢ Ioi 0` parameterized by `b 0 0`. -/
theorem ex4Inflow_saddleNode_michaelisMenten :
    ∃ (xbar : Fin 2 → ℝ) (a : Fin 4 → ℝ) (b : Fin 4 → Fin 2 → ℝ) (κ : ℕ) (v w : Fin 2 → ℝ),
      xbar ∈ posOrthant (Fin 2) ∧ (∀ j, 0 < a j) ∧ (∀ j m, 0 < b j m) ∧
      HasSaddleNodeBifurcation (michaelisMentenDrift ex4InflowNetwork a b 0 0)
        (posOrthant (Fin 2) ×ˢ Ioi (0 : ℝ)) xbar (b 0 0) κ v w :=
  michaelisMenten_saddleNode_of_dist_one ex4Inflow_isSNPair ex4Inflow_cs_coeffs.2.2
    rfl rfl (by decide) (ex4Inflow_isPosEquilibriumRate (fA := 1) (r₀ := 2) one_pos one_lt_two)
    (ex4Inflow_MMcond (fA := 1) (r₀ := 2) one_pos one_lt_two)

end ExampleIVMichaelisMentenDegeneracy

end Papers.arxiv_2209_14705
