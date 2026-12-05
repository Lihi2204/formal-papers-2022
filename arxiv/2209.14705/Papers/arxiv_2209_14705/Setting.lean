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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Basic.Real.Sign
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Chemical Reaction Networks, Child Selections, and Structural Determinantal Expansions

Formalizes Sections 2, 3, and the structural part of Section 4 (Corollary 4.4 and the $d = 1$
minimality remark) plus the one-species autocatalysis remark from Section 9 of Nicola Vassena,
*"Structural conditions for saddle-node bifurcations in chemical reaction networks"*,
`arXiv:2209.14705` (SIAM J. Appl. Dyn. Syst. 22(3), 1639–1672, 2023).

## Main declarations
- `posOrthant`: open positive concentration orthant
  $\{x \in \mathbb{R}^M \mid \forall m,\, x_m > 0\}$.
- `ChemicalNetwork`: stoichiometric network $\Gamma = (M, E)$ with nonnegative reactant and product
  coefficients $(s^j_m, \tilde{s}^j_m)$, `stoichMatrix`, `IsReactant`, `IsProduct`, `IsInflow`,
  `IsOutflow`, and `IsPosEquilibriumRate`.
- `IsChemicalOn`, `IsMonotoneChemicalOn`, `crnDrift`: chemical and monotone reaction rate
  functions and the ODE vector field $g(x) = S f(x)$.
- `symbolicJacobian`, `toMatrix_fderiv_crnDrift_eq_symbolicJacobian`: symbolic Jacobian
  $G(\mathbf{r}')$ and bridge to the Fréchet Jacobian of $S f(x)$.
- `ChildSelection`, `behaviorCoeff`, `behaviorPoly`, `det_symbolicJacobian_eq_sum`: Child
  Selections, behavior coefficients $\alpha_{\mathbf{J}}$, and the Child Selection determinant
  expansion.
- `csDist`, `IsMinimalDistance`, `isMinimalDistance_of_dist_eq_one`: Hamming distance and minimal
  distance between nonzero Child Selections.
- `PartialChildSelection`, `partialBehaviorCoeff`, `adjugate_diag_symbolicJacobian_eq_sum`,
  `adjTracePoly_eq_sum`: Partial Child Selections and the adjugate trace expansion.
- `IsSNPair`, `IsSubnetwork`, `IsSNPair.of_isSubnetwork`, `IsOneSpeciesAutocatalytic`: SN-pairs,
  subnetwork inheritance, and one-species autocatalytic bad Child Selections.

## Source correspondence (`VassenSN_revised.tex`, `arXiv:2209.14705`)
- `\label{chemfeas}` (L137–149, L224–228): `IsChemicalOn`, `IsMonotoneChemicalOn`.
- `\label{eqconst}` (L153–155): `IsPosEquilibriumRate`.
- `\label{setting}`, `\label{smatrix}`, `\eqref{maineq}` (L186–228): `ChemicalNetwork`,
  `stoichMatrix`, `crnDrift`.
- `\label{CSDEF}`, `\eqref{vita}`, `\eqref{vita2}` (L238–256): `ChildSelection`, `behaviorCoeff`,
  `behaviorPoly`, `det_symbolicJacobian_eq_sum`.
- Distance & `\label{mindisteq}` (L262–281): `csDist`, `IsMinimalDistance`,
  `isMinimalDistance_of_dist_eq_one`.
- Partial Child Selections (L284–294) & Proposition `\label{AdG}`, `\eqref{23}` (L394–405):
  `PartialChildSelection`, `partialBehaviorCoeff`, `adjugate_diag_symbolicJacobian_eq_sum`,
  `adjTracePoly_eq_sum`.
- `\label{snpairs}` (L313–320): `IsSNPair`.
- Corollary `\label{mindist1}` (L333–346, structural part): `IsSubnetwork`,
  `IsSNPair.of_isSubnetwork`, `IsSNPair.of_isSubnetwork_dist_one`.
- Section `\label{discussion}` (L776–778): `ChemicalNetwork.IsPositivelyAutocatalytic`,
  `isBadCS_oneSpecies_iff_positivelyAutocatalytic`.
-/

@[expose] public section

open Filter Set Topology
open scoped ContDiff Matrix

namespace Papers.arxiv_2209_14705

section PositiveOrthant

/-- The open positive orthant `{x : M → ℝ | ∀ m, 0 < x m}` of positive concentrations. -/
def posOrthant (M : Type*) : Set (M → ℝ) := {x | ∀ m, 0 < x m}

theorem posOrthant_def (M : Type*) : posOrthant M = {x | ∀ m, 0 < x m} := rfl

@[simp, grind =] theorem mem_posOrthant_iff {M : Type*} {x : M → ℝ} :
    x ∈ posOrthant M ↔ ∀ m, 0 < x m := Iff.rfl

theorem isOpen_posOrthant (M : Type*) [Finite M] : IsOpen (posOrthant M) := by
  have : posOrthant M = ⋂ m : M, (fun x : M → ℝ ↦ x m) ⁻¹' Ioi 0 := by ext; simp
  rw [this]
  exact isOpen_iInter_of_finite fun m ↦ isOpen_Ioi.preimage (continuous_apply m)

theorem convex_posOrthant (M : Type*) : Convex ℝ (posOrthant M) := by
  intro x hx y hy a b ha hb hab m
  have h1 := hx m
  have h2 := hy m
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rcases eq_or_lt_of_le ha with rfl | ha'
  · rw [zero_add] at hab; subst hab; simpa using h2
  · have hb2 : 0 ≤ b * y m := mul_nonneg hb h2.le
    nlinarith

end PositiveOrthant

section NetworkDefinitions

/-- A chemical reaction network $\Gamma = (M, E)$ specified by nonnegative reactant stoichiometric
coefficients `reactantCoeff j m` ($s^j_m \ge 0$) and product stoichiometric coefficients
`productCoeff j m` ($\tilde{s}^j_m \ge 0$). -/
@[ext]
structure ChemicalNetwork (M E : Type*) where
  /-- Reactant stoichiometric coefficient $s^j_m \ge 0$ of species $m$ in reaction $j$. -/
  reactantCoeff : E → M → ℝ
  /-- Product stoichiometric coefficient $\tilde{s}^j_m \ge 0$ of species $m$ in reaction $j$. -/
  productCoeff : E → M → ℝ
  /-- Nonnegativity of all reactant stoichiometric coefficients. -/
  reactantCoeff_nonneg : ∀ j m, 0 ≤ reactantCoeff j m
  /-- Nonnegativity of all product stoichiometric coefficients. -/
  productCoeff_nonneg : ∀ j m, 0 ≤ productCoeff j m

variable {M E : Type*} (Γ : ChemicalNetwork M E)

/-- Species $m$ is a reactant of reaction $j$ if $s^j_m \neq 0$ (equivalently $s^j_m > 0$). -/
def ChemicalNetwork.IsReactant (j : E) (m : M) : Prop := Γ.reactantCoeff j m ≠ 0

theorem ChemicalNetwork.isReactant_def (j : E) (m : M) :
    Γ.IsReactant j m = (Γ.reactantCoeff j m ≠ 0) := rfl

@[simp, grind =] theorem ChemicalNetwork.isReactant_iff {j : E} {m : M} :
    Γ.IsReactant j m ↔ Γ.reactantCoeff j m ≠ 0 := Iff.rfl

theorem ChemicalNetwork.isReactant_iff_pos {j : E} {m : M} :
    Γ.IsReactant j m ↔ 0 < Γ.reactantCoeff j m :=
  ⟨fun h ↦ lt_of_le_of_ne (Γ.reactantCoeff_nonneg j m) h.symm, fun h ↦ h.ne'⟩

/-- Species $m$ is a product of reaction $j$ if $\tilde{s}^j_m \neq 0$ (equivalently $> 0$). -/
def ChemicalNetwork.IsProduct (j : E) (m : M) : Prop := Γ.productCoeff j m ≠ 0

theorem ChemicalNetwork.isProduct_def (j : E) (m : M) :
    Γ.IsProduct j m = (Γ.productCoeff j m ≠ 0) := rfl

@[simp, grind =] theorem ChemicalNetwork.isProduct_iff {j : E} {m : M} :
    Γ.IsProduct j m ↔ Γ.productCoeff j m ≠ 0 := Iff.rfl

theorem ChemicalNetwork.isProduct_iff_pos {j : E} {m : M} :
    Γ.IsProduct j m ↔ 0 < Γ.productCoeff j m :=
  ⟨fun h ↦ lt_of_le_of_ne (Γ.productCoeff_nonneg j m) h.symm, fun h ↦ h.ne'⟩

/-- Reaction $j$ is an inflow reaction if it has no reactants ($s^j_m = 0$ for all $m$). -/
def ChemicalNetwork.IsInflow (j : E) : Prop := ∀ m, Γ.reactantCoeff j m = 0

theorem ChemicalNetwork.isInflow_def (j : E) :
    Γ.IsInflow j = (∀ m, Γ.reactantCoeff j m = 0) := rfl

@[simp, grind =] theorem ChemicalNetwork.isInflow_iff {j : E} :
    Γ.IsInflow j ↔ ∀ m, Γ.reactantCoeff j m = 0 := Iff.rfl

/-- Reaction $j$ is an outflow reaction if it has no products ($\tilde{s}^j_m = 0$ for all $m$). -/
def ChemicalNetwork.IsOutflow (j : E) : Prop := ∀ m, Γ.productCoeff j m = 0

theorem ChemicalNetwork.isOutflow_def (j : E) :
    Γ.IsOutflow j = (∀ m, Γ.productCoeff j m = 0) := rfl

@[simp, grind =] theorem ChemicalNetwork.isOutflow_iff {j : E} :
    Γ.IsOutflow j ↔ ∀ m, Γ.productCoeff j m = 0 := Iff.rfl

/-- The stoichiometric matrix $S_{mj} = \tilde{s}^j_m - s^j_m$. -/
def ChemicalNetwork.stoichMatrix : Matrix M E ℝ :=
  Matrix.of fun m j ↦ Γ.productCoeff j m - Γ.reactantCoeff j m

theorem ChemicalNetwork.stoichMatrix_def :
    Γ.stoichMatrix = Matrix.of fun m j ↦ Γ.productCoeff j m - Γ.reactantCoeff j m := rfl

@[simp, grind =] theorem ChemicalNetwork.stoichMatrix_apply (m : M) (j : E) :
    Γ.stoichMatrix m j = Γ.productCoeff j m - Γ.reactantCoeff j m := rfl

/-- The $j$-th column $S^j$ of the stoichiometric matrix. -/
def ChemicalNetwork.stoichCol (j : E) (m : M) : ℝ := Γ.stoichMatrix m j

theorem ChemicalNetwork.stoichCol_def (j : E) :
    Γ.stoichCol j = fun m ↦ Γ.stoichMatrix m j := rfl

@[simp, grind =] theorem ChemicalNetwork.stoichCol_apply (j : E) (m : M) :
    Γ.stoichCol j m = Γ.productCoeff j m - Γ.reactantCoeff j m := rfl

/-- A positive equilibrium rate vector $\mathbf{r} \in \mathbb{R}^E_{>0}$ satisfies
$S\mathbf{r} = 0$ and $r_j > 0$ for every reaction $j$. -/
def ChemicalNetwork.IsPosEquilibriumRate [Fintype E] (r : E → ℝ) : Prop :=
  (∀ j, 0 < r j) ∧ Γ.stoichMatrix *ᵥ r = 0

theorem ChemicalNetwork.isPosEquilibriumRate_def [Fintype E] (r : E → ℝ) :
    Γ.IsPosEquilibriumRate r = ((∀ j, 0 < r j) ∧ Γ.stoichMatrix *ᵥ r = 0) := rfl

@[simp, grind =] theorem ChemicalNetwork.isPosEquilibriumRate_iff [Fintype E] {r : E → ℝ} :
    Γ.IsPosEquilibriumRate r ↔ (∀ j, 0 < r j) ∧ Γ.stoichMatrix *ᵥ r = 0 := Iff.rfl

/-- Reaction $j$ is positively autocatalytic for a one-species network if $S_{mj} > 0$ and
$s^j_m > 0$ (product exceeds reactant). -/
def ChemicalNetwork.IsPositivelyAutocatalytic (j : E) (m : M) : Prop :=
  Γ.IsReactant j m ∧ Γ.reactantCoeff j m < Γ.productCoeff j m

theorem ChemicalNetwork.isPositivelyAutocatalytic_def (j : E) (m : M) :
    Γ.IsPositivelyAutocatalytic j m =
      (Γ.IsReactant j m ∧ Γ.reactantCoeff j m < Γ.productCoeff j m) := rfl

@[simp, grind =] theorem ChemicalNetwork.isPositivelyAutocatalytic_iff {j : E} {m : M} :
    Γ.IsPositivelyAutocatalytic j m ↔
      Γ.IsReactant j m ∧ Γ.reactantCoeff j m < Γ.productCoeff j m := Iff.rfl

end NetworkDefinitions

section ChemicalFunctionsAndDrift

variable {M E : Type*} (Γ : ChemicalNetwork M E)

/-- A reaction function $f_j : \mathbb{R}^M \to \mathbb{R}$ is *chemical* on an open domain
$\Omega \subseteq \mathbb{R}^M_{>0}$ if it is smooth ($C^\infty$) on $\Omega$, positive on $\Omega$,
and depends only on the concentrations of reactants of $j$ (in particular, constant on $\Omega$
when $j$ is an inflow reaction). -/
def ChemicalNetwork.IsChemicalOn [Fintype M] (j : E) (Ω : Set (M → ℝ))
    (f : (M → ℝ) → ℝ) : Prop :=
  Ω ⊆ posOrthant M ∧ ContDiffOn ℝ ∞ f Ω ∧
  (∀ x ∈ Ω, 0 < f x) ∧
  (∀ x ∈ Ω, ∀ y ∈ Ω, (∀ m, Γ.IsReactant j m → x m = y m) → f x = f y)

theorem ChemicalNetwork.isChemicalOn_def [Fintype M] (j : E) (Ω : Set (M → ℝ))
    (f : (M → ℝ) → ℝ) :
    Γ.IsChemicalOn j Ω f = (Ω ⊆ posOrthant M ∧ ContDiffOn ℝ ∞ f Ω ∧
      (∀ x ∈ Ω, 0 < f x) ∧
      (∀ x ∈ Ω, ∀ y ∈ Ω, (∀ m, Γ.IsReactant j m → x m = y m) → f x = f y)) := rfl

/-- A reaction function $f_j$ is *monotone chemical* on $\Omega$ if it is chemical on $\Omega$ and
$\partial f_j / \partial x_m (x) > 0$ for every reactant $m$ of $j$ and every $x \in \Omega$. -/
def ChemicalNetwork.IsMonotoneChemicalOn [Fintype M] [DecidableEq M] (j : E) (Ω : Set (M → ℝ))
    (f : (M → ℝ) → ℝ) : Prop :=
  Γ.IsChemicalOn j Ω f ∧
  ∀ x ∈ Ω, ∀ m, Γ.IsReactant j m → 0 < fderiv ℝ f x (Pi.single m 1)

theorem ChemicalNetwork.isMonotoneChemicalOn_def [Fintype M] [DecidableEq M] (j : E)
    (Ω : Set (M → ℝ)) (f : (M → ℝ) → ℝ) :
    Γ.IsMonotoneChemicalOn j Ω f = (Γ.IsChemicalOn j Ω f ∧
      ∀ x ∈ Ω, ∀ m, Γ.IsReactant j m → 0 < fderiv ℝ f x (Pi.single m 1)) := rfl

/-- Chemical on the full positive orthant `posOrthant M`. -/
abbrev ChemicalNetwork.IsChemical [Fintype M] (j : E) (f : (M → ℝ) → ℝ) : Prop :=
  Γ.IsChemicalOn j (posOrthant M) f

/-- Monotone chemical on the full positive orthant `posOrthant M`. -/
abbrev ChemicalNetwork.IsMonotoneChemical [Fintype M] [DecidableEq M]
    (j : E) (f : (M → ℝ) → ℝ) : Prop :=
  Γ.IsMonotoneChemicalOn j (posOrthant M) f

/-- If $f_j$ is chemical on an open set $\Omega$ and $m$ is not a reactant of $j$, then
$\partial f_j / \partial x_m(x) = 0$ at every $x \in \Omega$. -/
theorem ChemicalNetwork.fderiv_eq_zero_of_not_isReactant [Fintype M] [DecidableEq M]
    {j : E} {Ω : Set (M → ℝ)} {f : (M → ℝ) → ℝ} (hΩ : IsOpen Ω) (hf : Γ.IsChemicalOn j Ω f)
    {x : M → ℝ} (hx : x ∈ Ω) {m : M} (hm : ¬ Γ.IsReactant j m) :
    fderiv ℝ f x (Pi.single m 1) = 0 := by
  have hdiff : DifferentiableAt ℝ f x :=
    (hf.2.1.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)
  have hev : (fun t : ℝ ↦ f (x + t • Pi.single m 1)) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ f x := by
    have hcont : Continuous (fun t : ℝ ↦ x + t • Pi.single m 1) :=
      continuous_const.add (continuous_id.smul continuous_const)
    filter_upwards [(hΩ.preimage hcont).mem_nhds (by simpa using hx)] with t ht
    apply hf.2.2.2 _ ht _ hx
    intro n hn
    have hne : n ≠ m := fun hne ↦ hm (hne ▸ hn)
    simp [hne]
  have h1 : fderiv ℝ (fun t : ℝ ↦ f (x + t • Pi.single m 1)) 0 = 0 :=
    ((hasFDerivAt_const (f x) (0 : ℝ)).congr_of_eventuallyEq hev).fderiv
  have hline : HasFDerivAt (fun t : ℝ ↦ x + t • Pi.single m 1)
      ((LinearMap.toSpanSingleton ℝ (M → ℝ) (Pi.single m 1)).toContinuousLinearMap) 0 := by
    have hsm := (LinearMap.toContinuousLinearMap
      (LinearMap.toSpanSingleton ℝ (M → ℝ) (Pi.single m 1))).hasFDerivAt (x := (0 : ℝ))
    simpa [LinearMap.toSpanSingleton_apply] using (hasFDerivAt_const x (0 : ℝ)).add hsm
  have hf' : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • Pi.single m 1) := by
    simpa using hdiff.hasFDerivAt
  have h2 : HasFDerivAt (fun t : ℝ ↦ f (x + t • Pi.single m 1))
      ((fderiv ℝ f x).comp
        (LinearMap.toSpanSingleton ℝ (M → ℝ) (Pi.single m 1)).toContinuousLinearMap) 0 :=
    hf'.comp (0 : ℝ) hline
  have h3 := congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) (h2.fderiv.symm.trans h1)
  simpa [LinearMap.toSpanSingleton_apply] using h3

/-- An inflow chemical function is constant on any chemical domain $\Omega$. -/
theorem ChemicalNetwork.isInflow_chemical_const {j : E} {Ω : Set (M → ℝ)} [Fintype M]
    {f : (M → ℝ) → ℝ} (hj : Γ.IsInflow j) (hf : Γ.IsChemicalOn j Ω f)
    {x y : M → ℝ} (hx : x ∈ Ω) (hy : y ∈ Ω) : f x = f y :=
  hf.2.2.2 x hx y hy fun m hm ↦ absurd (hj m) hm

/-- The CRN ODE vector field $g(x) = S f(x)$. -/
def ChemicalNetwork.crnDrift [Fintype E] (f : E → (M → ℝ) → ℝ) (x : M → ℝ) : M → ℝ :=
  Γ.stoichMatrix *ᵥ fun j ↦ f j x

theorem ChemicalNetwork.crnDrift_def [Fintype E] (f : E → (M → ℝ) → ℝ) (x : M → ℝ) :
    Γ.crnDrift f x = Γ.stoichMatrix *ᵥ fun j ↦ f j x := rfl

@[simp, grind =] theorem ChemicalNetwork.crnDrift_apply [Fintype E]
    (f : E → (M → ℝ) → ℝ) (x : M → ℝ) (m : M) :
    Γ.crnDrift f x m = ∑ j : E, Γ.stoichMatrix m j * f j x := rfl

/-- Totalization-safe active derivative matrix: zeros out `(j, m)` when $m$ is not a reactant
of reaction $j$. -/
noncomputable def ChemicalNetwork.activeDeriv (r' : E → M → ℝ) (j : E) (m : M) : ℝ :=
  by classical exact if Γ.IsReactant j m then r' j m else 0

theorem ChemicalNetwork.activeDeriv_of_isReactant (r' : E → M → ℝ) {j : E} {m : M}
    (hm : Γ.IsReactant j m) : Γ.activeDeriv r' j m = r' j m := by
  dsimp [ChemicalNetwork.activeDeriv]
  split_ifs
  rfl

theorem ChemicalNetwork.activeDeriv_of_not_isReactant (r' : E → M → ℝ) {j : E} {m : M}
    (hm : ¬ Γ.IsReactant j m) : Γ.activeDeriv r' j m = 0 := by
  dsimp [ChemicalNetwork.activeDeriv]
  split_ifs
  rfl

/-- The symbolic Jacobian matrix $G(\mathbf{r}')$ with entries
$G(\mathbf{r}')_{mn} = \sum_{j \in E} S_{mj}\, r'_{jn}$ (supported only on reactant pairs). -/
noncomputable def ChemicalNetwork.symbolicJacobian [Fintype E] (r' : E → M → ℝ) : Matrix M M ℝ :=
  Matrix.of fun m n ↦ ∑ j : E, Γ.stoichMatrix m j * Γ.activeDeriv r' j n

theorem ChemicalNetwork.symbolicJacobian_def [Fintype E] (r' : E → M → ℝ) :
    Γ.symbolicJacobian r' =
      Matrix.of fun m n ↦ ∑ j : E, Γ.stoichMatrix m j * Γ.activeDeriv r' j n := rfl

@[simp, grind =] theorem ChemicalNetwork.symbolicJacobian_apply [Fintype E]
    (r' : E → M → ℝ) (m n : M) :
    Γ.symbolicJacobian r' m n = ∑ j : E, Γ.stoichMatrix m j * Γ.activeDeriv r' j n := rfl

/-- The Fréchet Jacobian matrix of `Γ.crnDrift f` at `x ∈ Ω` equals `Γ.symbolicJacobian`
evaluated at the partial derivatives `r'_{jm} = ∂f_j/∂x_m(x)`. -/
theorem ChemicalNetwork.toMatrix_fderiv_crnDrift_eq_symbolicJacobian
    [Fintype M] [DecidableEq M] [Fintype E]
    {Ω : Set (M → ℝ)} (hΩ : IsOpen Ω) {f : E → (M → ℝ) → ℝ}
    (hf : ∀ j, Γ.IsChemicalOn j Ω (f j)) {x : M → ℝ} (hx : x ∈ Ω) :
    LinearMap.toMatrix (Pi.basisFun ℝ M) (Pi.basisFun ℝ M)
      (fderiv ℝ (Γ.crnDrift f) x).toLinearMap =
      Γ.symbolicJacobian (fun j n ↦ fderiv ℝ (f j) x (Pi.single n 1)) := by
  have hdiff : ∀ j : E, DifferentiableAt ℝ (f j) x := fun j ↦
    ((hf j).2.1.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)
  have hcrn : HasFDerivAt (Γ.crnDrift f)
      (∑ j : E, (LinearMap.toContinuousLinearMap
        (LinearMap.toSpanSingleton ℝ (M → ℝ) (Γ.stoichCol j))).comp (fderiv ℝ (f j) x)) x := by
    have hfun : Γ.crnDrift f =
        ∑ j : E, fun y : M → ℝ ↦ f j y • Γ.stoichCol j := by
      ext y m
      simp [ChemicalNetwork.crnDrift_apply, ChemicalNetwork.stoichCol_def, Finset.sum_apply,
        mul_comm]
    rw [hfun]
    refine HasFDerivAt.sum fun j _ ↦ ?_
    exact (LinearMap.toContinuousLinearMap
      (LinearMap.toSpanSingleton ℝ (M → ℝ) (Γ.stoichCol j))).hasFDerivAt.comp x
      (hdiff j).hasFDerivAt
  ext m n
  rw [LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr,
    ContinuousLinearMap.coe_coe, hcrn.fderiv, sum_apply, Finset.sum_apply,
    ChemicalNetwork.symbolicJacobian_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
    LinearMap.toSpanSingleton_apply, Pi.smul_apply, smul_eq_mul, ChemicalNetwork.stoichCol_def]
  by_cases hr : Γ.IsReactant j n
  · rw [Γ.activeDeriv_of_isReactant _ hr, mul_comm]
  · rw [Γ.activeDeriv_of_not_isReactant _ hr,
      Γ.fderiv_eq_zero_of_not_isReactant hΩ (hf j) hx hr, zero_mul, mul_zero]

end ChemicalFunctionsAndDrift

section ChildSelections

variable {M E : Type*} (Γ : ChemicalNetwork M E)

/-- A **Child Selection** is an injective map $\mathbf{J} : M \to E$ associating to each species
$m \in M$ a reaction $j = \mathbf{J}(m)$ in which $m$ is a reactant. -/
@[ext]
structure ChildSelection where
  /-- Underlying species-to-reaction map $\mathbf{J}$. -/
  toFun : M → E
  /-- Injectivity of $\mathbf{J}$. -/
  injective' : Function.Injective toFun
  /-- Every species $m$ is a reactant of $\mathbf{J}(m)$. -/
  reactant' : ∀ m, Γ.IsReactant (toFun m) m

instance instFunLikeChildSelection : FunLike (ChildSelection Γ) M E where
  coe J := J.toFun
  coe_injective J₁ J₂ h := by cases J₁; cases J₂; simp only [ChildSelection.mk.injEq]; exact h

theorem ChildSelection.injective {Γ : ChemicalNetwork M E} (J : ChildSelection Γ) :
    Function.Injective J := J.injective'

theorem ChildSelection.isReactant {Γ : ChemicalNetwork M E} (J : ChildSelection Γ) (m : M) :
    Γ.IsReactant (J m) m :=
  J.reactant' m

instance instFiniteChildSelection [Finite M] [Finite E] : Finite (ChildSelection Γ) :=
  Finite.of_injective (fun J : ChildSelection Γ ↦ (J : M → E)) DFunLike.coe_injective

noncomputable instance instFintypeChildSelection [Fintype M] [Fintype E] :
    Fintype (ChildSelection Γ) := by
  classical
  exact Fintype.ofEquiv
    {J : M → E // Function.Injective J ∧ ∀ m, Γ.IsReactant (J m) m}
    { toFun := fun ⟨f, hinj, hreact⟩ ↦ ⟨f, hinj, hreact⟩
      invFun := fun J ↦ ⟨J.toFun, J.injective', J.reactant'⟩
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }

/-- The $M \times M$ submatrix $S^{\mathbf{J}}$ whose $m$-th column is $S^{\mathbf{J}(m)}$. -/
def stoichSubmatrix {Γ : ChemicalNetwork M E} (J : ChildSelection Γ) : Matrix M M ℝ :=
  Matrix.of fun r c ↦ Γ.stoichMatrix r (J c)

theorem stoichSubmatrix_def {Γ : ChemicalNetwork M E} (J : ChildSelection Γ) :
    stoichSubmatrix J = Matrix.of fun r c ↦ Γ.stoichMatrix r (J c) := rfl

@[simp, grind =] theorem stoichSubmatrix_apply {Γ : ChemicalNetwork M E}
    (J : ChildSelection Γ) (r c : M) : stoichSubmatrix J r c = Γ.stoichMatrix r (J c) := rfl

/-- The behavior coefficient $\alpha_{\mathbf{J}} := \det S^{\mathbf{J}}$. -/
def behaviorCoeff [Fintype M] [DecidableEq M] {Γ : ChemicalNetwork M E}
    (J : ChildSelection Γ) : ℝ :=
  (stoichSubmatrix J).det

theorem behaviorCoeff_def [Fintype M] [DecidableEq M] {Γ : ChemicalNetwork M E}
    (J : ChildSelection Γ) : behaviorCoeff J = (stoichSubmatrix J).det := rfl

/-- A Child Selection is *zero* if $\alpha_{\mathbf{J}} = 0$. -/
def IsZeroCS [Fintype M] [DecidableEq M] {Γ : ChemicalNetwork M E}
    (J : ChildSelection Γ) : Prop :=
  behaviorCoeff J = 0

/-- A Child Selection is *nonzero* if $\alpha_{\mathbf{J}} \neq 0$. -/
def IsNonzeroCS [Fintype M] [DecidableEq M] {Γ : ChemicalNetwork M E}
    (J : ChildSelection Γ) : Prop :=
  behaviorCoeff J ≠ 0

/-- A Child Selection is *good* if $\mathrm{sign}(\alpha_{\mathbf{J}}) = (-1)^{|M|}$. -/
def IsGoodCS [Fintype M] [DecidableEq M] {Γ : ChemicalNetwork M E}
    (J : ChildSelection Γ) : Prop :=
  Real.sign (behaviorCoeff J) = (-1 : ℝ) ^ Fintype.card M

/-- A nonzero Child Selection is *bad* if it is not good, i.e., $\alpha_{\mathbf{J}} \neq 0$ and
$\mathrm{sign}(\alpha_{\mathbf{J}}) \neq (-1)^{|M|}$. -/
def IsBadCS [Fintype M] [DecidableEq M] {Γ : ChemicalNetwork M E}
    (J : ChildSelection Γ) : Prop :=
  IsNonzeroCS J ∧ ¬ IsGoodCS J

/-- The multilinear monomial $\mathbf{r}'[\mathbf{J}] = \prod_{m \in M} r'_{\mathbf{J}(m), m}$. -/
def behaviorMonomial [Fintype M] {Γ : ChemicalNetwork M E}
    (J : ChildSelection Γ) (r' : E → M → ℝ) : ℝ :=
  ∏ m : M, r' (J m) m

theorem behaviorMonomial_def [Fintype M] {Γ : ChemicalNetwork M E}
    (J : ChildSelection Γ) (r' : E → M → ℝ) :
    behaviorMonomial J r' = ∏ m : M, r' (J m) m := rfl

theorem behaviorMonomial_pos [Fintype M] {Γ : ChemicalNetwork M E}
    (J : ChildSelection Γ) {r' : E → M → ℝ} (hr : ∀ j m, Γ.IsReactant j m → 0 < r' j m) :
    0 < behaviorMonomial J r' :=
  Finset.prod_pos fun m _ ↦ hr (J m) m (J.isReactant m)

/-- The symbolic determinant polynomial $P(\mathbf{r}') := \det G(\mathbf{r}')$. -/
noncomputable def ChemicalNetwork.behaviorPoly [Fintype M] [DecidableEq M] [Fintype E]
    (r' : E → M → ℝ) : ℝ :=
  (Γ.symbolicJacobian r').det

theorem ChemicalNetwork.behaviorPoly_def [Fintype M] [DecidableEq M] [Fintype E]
    (r' : E → M → ℝ) :
    Γ.behaviorPoly r' = (Γ.symbolicJacobian r').det := rfl

private lemma det_col_sum_expand {M E : Type*} [Fintype M] [DecidableEq M] [Fintype E]
    (S : Matrix M E ℝ) (a : E → M → ℝ) :
    (Matrix.of fun m n ↦ ∑ j : E, S m j * a j n).det =
      ∑ J : M → E, (∏ m : M, a (J m) m) * (Matrix.of fun r c ↦ S r (J c)).det := by
  rw [← Matrix.det_transpose]
  have hrow : (Matrix.of fun m n ↦ ∑ j : E, S m j * a j n)ᵀ =
      fun m ↦ ∑ j : E, a j m • fun r : M ↦ S r j := by
    ext m r
    simp [Finset.sum_apply, mul_comm]
  rw [hrow]
  change (Matrix.detRowAlternating (n := M) (R := ℝ)).toMultilinearMap
    (fun m ↦ ∑ j : E, a j m • fun r : M ↦ S r j) = _
  rw [MultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  rw [MultilinearMap.map_smul_univ]
  congr 1
  change (Matrix.of fun r c ↦ S r (J c))ᵀ.det = (Matrix.of fun r c ↦ S r (J c)).det
  exact Matrix.det_transpose _

/-- **Child Selection determinant expansion** (`\eqref{vita}` / `\eqref{vita2}`):
$\det G(\mathbf{r}') = \sum_{\mathbf{J}} \alpha_{\mathbf{J}}\,\mathbf{r}'[\mathbf{J}]$. -/
theorem ChemicalNetwork.det_symbolicJacobian_eq_sum
    [Fintype M] [DecidableEq M] [Fintype E] (r' : E → M → ℝ) :
    (Γ.symbolicJacobian r').det =
      ∑ J : ChildSelection Γ, behaviorCoeff J * behaviorMonomial J r' := by
  classical
  rw [ChemicalNetwork.symbolicJacobian_def, det_col_sum_expand]
  let P : (M → E) → Prop := fun J ↦ Function.Injective J ∧ ∀ m, Γ.IsReactant (J m) m
  have hzero : ∀ J : M → E, ¬ P J →
      (∏ m : M, Γ.activeDeriv r' (J m) m) * (Matrix.of fun r c ↦ Γ.stoichMatrix r (J c)).det =
      0 := by
    intro J hPJ
    by_cases hinj : Function.Injective J
    · have hnr : ∃ m, ¬ Γ.IsReactant (J m) m := by
        by_contra hall
        push Not at hall
        exact hPJ ⟨hinj, hall⟩
      obtain ⟨m, hm⟩ := hnr
      have hprod : (∏ k : M, Γ.activeDeriv r' (J k) k) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ m) (Γ.activeDeriv_of_not_isReactant r' hm)
      rw [hprod, zero_mul]
    · obtain ⟨m₁, m₂, heq, hne⟩ := Function.not_injective_iff.mp hinj
      have hdet : (Matrix.of fun r c ↦ Γ.stoichMatrix r (J c)).det = 0 := by
        rw [← Matrix.det_transpose]
        exact Matrix.det_zero_of_row_eq hne (by ext r; simp [heq])
      rw [hdet, mul_zero]
  rw [← Finset.sum_filter_of_ne (p := P) fun J _ hne ↦ by
    by_contra hP
    exact hne (hzero J hP)]
  refine Finset.sum_bij'
    (fun J hJ ↦ ⟨J, (Finset.mem_filter.mp hJ).2.1, (Finset.mem_filter.mp hJ).2.2⟩)
    (fun J _ ↦ (J : M → E)) ?_ ?_ ?_ ?_ ?_
  · intro J _; simp
  · intro J _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨J.injective, J.isReactant⟩
  · intro J _; rfl
  · intro J _; ext; rfl
  · intro J hJ
    have hJr : ∀ m, Γ.IsReactant (J m) m := (Finset.mem_filter.mp hJ).2.2
    rw [mul_comm, behaviorCoeff_def, behaviorMonomial_def]
    congr 1
    refine Finset.prod_congr rfl fun m _ ↦ Γ.activeDeriv_of_isReactant r' (hJr m)

theorem ChemicalNetwork.behaviorPoly_eq_sum
    [Fintype M] [DecidableEq M] [Fintype E] (r' : E → M → ℝ) :
    Γ.behaviorPoly r' =
      ∑ J : ChildSelection Γ, behaviorCoeff J * behaviorMonomial J r' :=
  Γ.det_symbolicJacobian_eq_sum r'

/-- For a one-species network (`M ≃ Unit` or `Subsingleton M`), a nonzero
Child Selection $\mathbf{J}$ is bad if and only if $\mathbf{J}(m)$ is positively autocatalytic. -/
theorem isBadCS_oneSpecies_iff_positivelyAutocatalytic
    [Fintype M] [DecidableEq M] [Subsingleton M]
    {Γ : ChemicalNetwork M E} (J : ChildSelection Γ) (hJ : IsNonzeroCS J) (m : M) :
    IsBadCS J ↔ Γ.IsPositivelyAutocatalytic (J m) m := by
  have : Unique M := uniqueOfSubsingleton m
  have hcard : Fintype.card M = 1 := Fintype.card_unique
  have hα : behaviorCoeff J = Γ.productCoeff (J m) m - Γ.reactantCoeff (J m) m := by
    rw [behaviorCoeff_def, Matrix.det_eq_elem_of_subsingleton _ m]
    simp
  rw [IsBadCS, IsGoodCS, hcard, pow_one, and_iff_right hJ, IsNonzeroCS] at *
  constructor
  · intro hbad
    have hsign : Real.sign (behaviorCoeff J) ≠ -1 := hbad
    have hne : behaviorCoeff J ≠ 0 := hJ
    have hpos : 0 < behaviorCoeff J := by
      by_contra hle
      push Not at hle
      have hlt : behaviorCoeff J < 0 := lt_of_le_of_ne hle hne
      exact hsign (Real.sign_of_neg hlt)
    rw [hα, sub_pos] at hpos
    exact ⟨J.isReactant m, hpos⟩
  · intro haut heq
    have hpos : 0 < behaviorCoeff J := by rw [hα, sub_pos]; exact haut.2
    rw [Real.sign_of_pos hpos] at heq
    norm_num at heq

end ChildSelections

section MinimalDistance

variable {M E : Type*} {Γ : ChemicalNetwork M E}

/-- Hamming distance $d(\mathbf{J}_1, \mathbf{J}_2) = |\{m \in M \mid \mathbf{J}_1(m) \neq
\mathbf{J}_2(m)\}|$. -/
def csDist [Fintype M] [DecidableEq E] (J₁ J₂ : ChildSelection Γ) : ℕ :=
  (Finset.univ.filter fun m : M ↦ J₁ m ≠ J₂ m).card

theorem csDist_def [Fintype M] [DecidableEq E] (J₁ J₂ : ChildSelection Γ) :
    csDist J₁ J₂ = (Finset.univ.filter fun m : M ↦ J₁ m ≠ J₂ m).card := rfl

@[simp] theorem csDist_self [Fintype M] [DecidableEq E] (J : ChildSelection Γ) :
    csDist J J = 0 := by
  simp [csDist_def]

theorem csDist_comm [Fintype M] [DecidableEq E] (J₁ J₂ : ChildSelection Γ) :
    csDist J₁ J₂ = csDist J₂ J₁ := by
  simp only [csDist_def]
  congr 1
  ext m
  simp [ne_comm]

theorem csDist_eq_zero_iff [Fintype M] [DecidableEq E] {J₁ J₂ : ChildSelection Γ} :
    csDist J₁ J₂ = 0 ↔ J₁ = J₂ := by
  rw [csDist_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp only [Finset.mem_univ, not_not, forall_true_left]
  exact ⟨fun h ↦ DFunLike.ext _ _ h, fun h m ↦ by simp [h]⟩

theorem csDist_pos_iff [Fintype M] [DecidableEq E] {J₁ J₂ : ChildSelection Γ} :
    0 < csDist J₁ J₂ ↔ J₁ ≠ J₂ := by
  rw [Nat.pos_iff_ne_zero, ne_eq, csDist_eq_zero_iff]

/-- Minimal distance (`\label{mindisteq}`): $\mathbf{J}_1 \neq \mathbf{J}_2$ are nonzero Child
Selections at distance $\delta = d(\mathbf{J}_1, \mathbf{J}_2)$ such that any Child Selection
$\mathbf{J}_3$ strictly closer to both ($\max(d(\mathbf{J}_1,\mathbf{J}_3),
d(\mathbf{J}_2,\mathbf{J}_3)) < \delta$) is zero ($\alpha_{\mathbf{J}_3} = 0$). -/
def IsMinimalDistance [Fintype M] [DecidableEq M] [DecidableEq E]
    (J₁ J₂ : ChildSelection Γ) : Prop :=
  J₁ ≠ J₂ ∧ IsNonzeroCS J₁ ∧ IsNonzeroCS J₂ ∧
  ∀ J₃ : ChildSelection Γ,
    csDist J₁ J₃ < csDist J₁ J₂ → csDist J₂ J₃ < csDist J₁ J₂ → IsZeroCS J₃

theorem isMinimalDistance_def [Fintype M] [DecidableEq M] [DecidableEq E]
    (J₁ J₂ : ChildSelection Γ) :
    IsMinimalDistance J₁ J₂ = (J₁ ≠ J₂ ∧ IsNonzeroCS J₁ ∧ IsNonzeroCS J₂ ∧
      ∀ J₃ : ChildSelection Γ,
        csDist J₁ J₃ < csDist J₁ J₂ → csDist J₂ J₃ < csDist J₁ J₂ → IsZeroCS J₃) := rfl

theorem IsMinimalDistance.symm [Fintype M] [DecidableEq M] [DecidableEq E]
    {J₁ J₂ : ChildSelection Γ} (h : IsMinimalDistance J₁ J₂) : IsMinimalDistance J₂ J₁ := by
  refine ⟨h.1.symm, h.2.2.1, h.2.1, fun J₃ h23 h13 ↦ ?_⟩
  rw [csDist_comm J₂ J₁] at h23 h13
  exact h.2.2.2 J₃ h13 h23

/-- Remark (`VassenSN_revised.tex` L279–281): any two nonzero Child Selections at distance `1` are
automatically at minimal distance (since no Child Selection can be strictly closer to both). -/
theorem isMinimalDistance_of_dist_eq_one [Fintype M] [DecidableEq M] [DecidableEq E]
    {J₁ J₂ : ChildSelection Γ} (h1 : IsNonzeroCS J₁) (h2 : IsNonzeroCS J₂)
    (hd : csDist J₁ J₂ = 1) : IsMinimalDistance J₁ J₂ := by
  have hne : J₁ ≠ J₂ := csDist_pos_iff.mp (by omega)
  refine ⟨hne, h1, h2, fun J₃ h13 h23 ↦ ?_⟩
  rw [hd, Nat.lt_one_iff, csDist_eq_zero_iff] at h13 h23
  exact absurd (h13.trans h23.symm) hne

end MinimalDistance

section PartialChildSelections

variable {M E : Type*} (Γ : ChemicalNetwork M E)

/-- A **Partial Child Selection** $\mathbf{J}^{\vee m}$ is an injective map
$M \setminus \{m\} \to E$ associating to each species $n \neq m$ a reaction in which $n$ is a
reactant. -/
@[ext]
structure PartialChildSelection (m : M) where
  /-- Underlying map on `{n : M // n ≠ m}`. -/
  toFun : {n : M // n ≠ m} → E
  /-- Injectivity of $\mathbf{J}^{\vee m}$. -/
  injective' : Function.Injective toFun
  /-- Every $n \neq m$ is a reactant of $\mathbf{J}^{\vee m}(n)$. -/
  reactant' : ∀ n : {n : M // n ≠ m}, Γ.IsReactant (toFun n) n.1

instance instFunLikePartialChildSelection (m : M) :
    FunLike (PartialChildSelection Γ m) {n : M // n ≠ m} E where
  coe J := J.toFun
  coe_injective J₁ J₂ h := by
    cases J₁; cases J₂; simp only [PartialChildSelection.mk.injEq]; exact h

theorem PartialChildSelection.injective {Γ : ChemicalNetwork M E} {m : M}
    (J : PartialChildSelection Γ m) : Function.Injective J := J.injective'

theorem PartialChildSelection.isReactant {Γ : ChemicalNetwork M E} {m : M}
    (J : PartialChildSelection Γ m) (n : {n : M // n ≠ m}) :
    Γ.IsReactant (J n) n.1 := J.reactant' n

instance instFinitePartialChildSelection [Finite M] [Finite E] (m : M) :
    Finite (PartialChildSelection Γ m) :=
  Finite.of_injective (fun J : PartialChildSelection Γ m ↦ (J : {n : M // n ≠ m} → E))
    DFunLike.coe_injective

noncomputable instance instFintypePartialChildSelection [Fintype M] [DecidableEq M] [Fintype E]
    (m : M) : Fintype (PartialChildSelection Γ m) := by
  classical
  exact Fintype.ofEquiv
    {J : {n : M // n ≠ m} → E // Function.Injective J ∧ ∀ n, Γ.IsReactant (J n) n.1}
    { toFun := fun ⟨f, hinj, hreact⟩ ↦ ⟨f, hinj, hreact⟩
      invFun := fun J ↦ ⟨J.toFun, J.injective', J.reactant'⟩
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }

/-- The $(M - 1) \times (M - 1)$ submatrix $S^{\mathbf{J}^{\vee m}}_{\vee m}$ obtained by
removing species row $m$. -/
def partialStoichSubmatrix {Γ : ChemicalNetwork M E} {m : M}
    (J : PartialChildSelection Γ m) : Matrix {n : M // n ≠ m} {n : M // n ≠ m} ℝ :=
  Matrix.of fun r c ↦ Γ.stoichMatrix r.1 (J c)

theorem partialStoichSubmatrix_def {Γ : ChemicalNetwork M E} {m : M}
    (J : PartialChildSelection Γ m) :
    partialStoichSubmatrix J = Matrix.of fun r c ↦ Γ.stoichMatrix r.1 (J c) := rfl

@[simp, grind =] theorem partialStoichSubmatrix_apply {Γ : ChemicalNetwork M E} {m : M}
    (J : PartialChildSelection Γ m) (r c : {n : M // n ≠ m}) :
    partialStoichSubmatrix J r c = Γ.stoichMatrix r.1 (J c) := rfl

/-- The Partial Child Selection behavior coefficient $\beta_{\mathbf{J}^{\vee m}} =
\det S^{\mathbf{J}^{\vee m}}_{\vee m}$. -/
def partialBehaviorCoeff [Fintype M] [DecidableEq M] {Γ : ChemicalNetwork M E} {m : M}
    (J : PartialChildSelection Γ m) : ℝ :=
  (partialStoichSubmatrix J).det

theorem partialBehaviorCoeff_def [Fintype M] [DecidableEq M] {Γ : ChemicalNetwork M E} {m : M}
    (J : PartialChildSelection Γ m) :
    partialBehaviorCoeff J = (partialStoichSubmatrix J).det := rfl

/-- The Partial Child Selection multilinear monomial $\mathbf{r}'[\mathbf{J}^{\vee m}]$. -/
def partialBehaviorMonomial [Fintype M] [DecidableEq M] {Γ : ChemicalNetwork M E} {m : M}
    (J : PartialChildSelection Γ m) (r' : E → M → ℝ) : ℝ :=
  ∏ n : {n : M // n ≠ m}, r' (J n) n.1

theorem partialBehaviorMonomial_def [Fintype M] [DecidableEq M] {Γ : ChemicalNetwork M E} {m : M}
    (J : PartialChildSelection Γ m) (r' : E → M → ℝ) :
    partialBehaviorMonomial J r' = ∏ n : {n : M // n ≠ m}, r' (J n) n.1 := rfl

theorem partialBehaviorMonomial_pos [Fintype M] [DecidableEq M] {Γ : ChemicalNetwork M E} {m : M}
    (J : PartialChildSelection Γ m) {r' : E → M → ℝ}
    (hr : ∀ j n, Γ.IsReactant j n → 0 < r' j n) :
    0 < partialBehaviorMonomial J r' :=
  Finset.prod_pos fun n _ ↦ hr (J n) n.1 (J.isReactant n)

/-- The symbolic adjugate-trace polynomial $A(\mathbf{r}') := \mathrm{tr}\mathrm{Adj}
G(\mathbf{r}')$. -/
noncomputable def ChemicalNetwork.adjTracePoly [Fintype M] [DecidableEq M] [Fintype E]
    (r' : E → M → ℝ) : ℝ :=
  (Γ.symbolicJacobian r').adjugate.trace

theorem ChemicalNetwork.adjTracePoly_def [Fintype M] [DecidableEq M] [Fintype E]
    (r' : E → M → ℝ) :
    Γ.adjTracePoly r' = (Γ.symbolicJacobian r').adjugate.trace := rfl

private lemma adjugate_diag_eq_submatrix_det [Fintype M] [DecidableEq M]
    (A : Matrix M M ℝ) (m : M) :
    A.adjugate m m = (A.submatrix (Subtype.val : {n : M // n ≠ m} → M) Subtype.val).det := by
  have h1 : A.adjugate m m = (A.updateCol m (Pi.single m 1)).det := by
    have ht := congrFun (congrFun (Matrix.adjugate_transpose A) m) m
    rw [Matrix.transpose_apply] at ht
    rw [ht, Matrix.adjugate_apply, ← Matrix.det_transpose]
    congr 1
    ext r c
    by_cases hc : c = m <;> simp [hc]
  rw [h1]
  let e : {n : M // n = m} ⊕ {n : M // n ≠ m} ≃ M := Equiv.sumCompl (fun n : M ↦ n = m)
  rw [← Matrix.det_submatrix_equiv_self e]
  let B := (A.updateCol m (Pi.single m 1)).submatrix e e
  have hblock : B = Matrix.fromBlocks
      (Matrix.of fun (_ _ : {n : M // n = m}) ↦ (1 : ℝ))
      (Matrix.of fun (r : {n : M // n = m}) (c : {n : M // n ≠ m}) ↦ A r.1 c.1)
      0
      (A.submatrix (Subtype.val : {n : M // n ≠ m} → M) Subtype.val) := by
    ext r c
    rcases r with ⟨r, rfl⟩ | ⟨r, hr⟩ <;> rcases c with ⟨c, rfl⟩ | ⟨c, hc⟩
    · simp [B, e, Matrix.updateCol_self]
    · simp [B, e, Matrix.updateCol_ne hc]
    · simp [B, e, Matrix.updateCol_self, hr]
    · simp [B, e, Matrix.updateCol_ne hc]
  rw [show ((A.updateCol m (Pi.single m 1)).submatrix e e) = B from rfl, hblock,
    Matrix.det_fromBlocks_zero₂₁]
  have h11 : (Matrix.of fun (_ _ : {n : M // n = m}) ↦ (1 : ℝ)).det = 1 := by
    have : Unique {n : M // n = m} := ⟨⟨⟨m, rfl⟩⟩, fun ⟨_, hn⟩ ↦ Subtype.ext hn⟩
    rw [Matrix.det_eq_elem_of_subsingleton _ ⟨m, rfl⟩]
    simp
  rw [h11, one_mul]

/-- **Proposition (`\label{AdG}`, `\eqref{23}`):** the $m$-th diagonal entry of $\mathrm{Adj}
G(\mathbf{r}')$ expands over Partial Child Selections $\mathbf{J}^{\vee m}$ as
$\sum_{\mathbf{J}^{\vee m}} \beta_{\mathbf{J}^{\vee m}} \mathbf{r}'[\mathbf{J}^{\vee m}]$. -/
theorem ChemicalNetwork.adjugate_diag_symbolicJacobian_eq_sum
    [Fintype M] [DecidableEq M] [Fintype E] (r' : E → M → ℝ) (m : M) :
    (Γ.symbolicJacobian r').adjugate m m =
      ∑ J : PartialChildSelection Γ m, partialBehaviorCoeff J * partialBehaviorMonomial J r' := by
  classical
  rw [adjugate_diag_eq_submatrix_det]
  let Ssub : Matrix {n : M // n ≠ m} E ℝ := Γ.stoichMatrix.submatrix Subtype.val id
  let aSub : E → {n : M // n ≠ m} → ℝ := fun j n ↦ Γ.activeDeriv r' j n.1
  have hsub : (Γ.symbolicJacobian r').submatrix (Subtype.val : {n : M // n ≠ m} → M) Subtype.val =
      Matrix.of fun r c ↦ ∑ j : E, Ssub r j * aSub j c := by
    ext r c; simp [Ssub, aSub]
  rw [hsub, det_col_sum_expand]
  let P : ({n : M // n ≠ m} → E) → Prop :=
    fun J ↦ Function.Injective J ∧ ∀ n : {n : M // n ≠ m}, Γ.IsReactant (J n) n.1
  have hzero : ∀ J : {n : M // n ≠ m} → E, ¬ P J →
      (∏ n : {n : M // n ≠ m}, aSub (J n) n) * (Matrix.of fun r c ↦ Ssub r (J c)).det = 0 := by
    intro J hPJ
    by_cases hinj : Function.Injective J
    · have hnr : ∃ n : {n : M // n ≠ m}, ¬ Γ.IsReactant (J n) n.1 := by
        by_contra hall
        push Not at hall
        exact hPJ ⟨hinj, hall⟩
      obtain ⟨n, hn⟩ := hnr
      have hprod : (∏ k : {n : M // n ≠ m}, aSub (J k) k) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ n) (Γ.activeDeriv_of_not_isReactant r' hn)
      rw [hprod, zero_mul]
    · obtain ⟨n₁, n₂, heq, hne⟩ := Function.not_injective_iff.mp hinj
      have hdet : (Matrix.of fun r c ↦ Ssub r (J c)).det = 0 := by
        rw [← Matrix.det_transpose]
        exact Matrix.det_zero_of_row_eq hne (by ext r; simp [heq])
      rw [hdet, mul_zero]
  rw [← Finset.sum_filter_of_ne (p := P) fun J _ hne ↦ by
    by_contra hP
    exact hne (hzero J hP)]
  refine Finset.sum_bij'
    (fun J hJ ↦ ⟨J, (Finset.mem_filter.mp hJ).2.1, (Finset.mem_filter.mp hJ).2.2⟩)
    (fun J _ ↦ (J : {n : M // n ≠ m} → E)) ?_ ?_ ?_ ?_ ?_
  · intro J _; simp
  · intro J _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨J.injective, J.isReactant⟩
  · intro J _; rfl
  · intro J _; ext; rfl
  · intro J hJ
    have hJr : ∀ n : {n : M // n ≠ m}, Γ.IsReactant (J n) n.1 := (Finset.mem_filter.mp hJ).2.2
    rw [mul_comm, partialBehaviorCoeff_def, partialBehaviorMonomial_def]
    congr 1
    refine Finset.prod_congr rfl fun n _ ↦ Γ.activeDeriv_of_isReactant r' (hJr n)

/-- Full adjugate trace expansion along Partial Child Selections. -/
theorem ChemicalNetwork.adjTracePoly_eq_sum
    [Fintype M] [DecidableEq M] [Fintype E] (r' : E → M → ℝ) :
    Γ.adjTracePoly r' =
      ∑ m : M, ∑ J : PartialChildSelection Γ m,
        partialBehaviorCoeff J * partialBehaviorMonomial J r' := by
  rw [ChemicalNetwork.adjTracePoly_def, Matrix.trace]
  exact Finset.sum_congr rfl fun m _ ↦ Γ.adjugate_diag_symbolicJacobian_eq_sum r' m

end PartialChildSelections

section SNPairAndSubnetworks

variable {M E M' E' : Type*}

/-- **Saddle-node pair (`\label{snpairs}`):** two nonzero Child Selections $\mathbf{J}_1,
\mathbf{J}_2$ at minimal distance with opposite behavior ($\alpha_{\mathbf{J}_1}
\alpha_{\mathbf{J}_2} < 0$) admitting a species $\tilde{m}$ with
$\mathbf{J}_1(\tilde{m}) \neq \mathbf{J}_2(\tilde{m})$ and a nonzero Partial Child Selection
$\mathbf{J}^{\vee \tilde{m}}$ choosing from $\{\mathbf{J}_1(n), \mathbf{J}_2(n)\}$ for each
$n \neq \tilde{m}$. -/
def IsSNPair [Fintype M] [DecidableEq M] [DecidableEq E]
    {Γ : ChemicalNetwork M E} (J₁ J₂ : ChildSelection Γ) : Prop :=
  IsMinimalDistance J₁ J₂ ∧
  behaviorCoeff J₁ * behaviorCoeff J₂ < 0 ∧
  ∃ (mTilde : M) (Jp : PartialChildSelection Γ mTilde),
    J₁ mTilde ≠ J₂ mTilde ∧
    partialBehaviorCoeff Jp ≠ 0 ∧
    ∀ n : {n : M // n ≠ mTilde}, Jp n = J₁ n.1 ∨ Jp n = J₂ n.1

theorem isSNPair_def [Fintype M] [DecidableEq M] [DecidableEq E]
    {Γ : ChemicalNetwork M E} (J₁ J₂ : ChildSelection Γ) :
    IsSNPair J₁ J₂ = (IsMinimalDistance J₁ J₂ ∧
      behaviorCoeff J₁ * behaviorCoeff J₂ < 0 ∧
      ∃ (mTilde : M) (Jp : PartialChildSelection Γ mTilde),
        J₁ mTilde ≠ J₂ mTilde ∧
        partialBehaviorCoeff Jp ≠ 0 ∧
        ∀ n : {n : M // n ≠ mTilde}, Jp n = J₁ n.1 ∨ Jp n = J₂ n.1) := rfl

theorem IsSNPair.symm [Fintype M] [DecidableEq M] [DecidableEq E]
    {Γ : ChemicalNetwork M E} {J₁ J₂ : ChildSelection Γ} (h : IsSNPair J₁ J₂) :
    IsSNPair J₂ J₁ := by
  refine ⟨h.1.symm, by linarith [h.2.1], ?_⟩
  obtain ⟨mT, Jp, hne, hbeta, hchoice⟩ := h.2.2
  exact ⟨mT, Jp, hne.symm, hbeta, fun n ↦ (hchoice n).symm⟩

/-- Subnetwork embedding $\Gamma \subseteq \tilde{\Gamma}$ via injections
$\iota_M : M \hookrightarrow \tilde{M}$ and $\iota_E : E \hookrightarrow \tilde{E}$ preserving
stoichiometric coefficients on $\Gamma$-species and having zero stoichiometry on
$\tilde{M} \setminus \iota_M(M)$ for all reactions in $\iota_E(E)$. -/
structure IsSubnetwork (Γ : ChemicalNetwork M E) (Γ' : ChemicalNetwork M' E')
    (ιM : M ↪ M') (ιE : E ↪ E') : Prop where
  /-- Reactant coefficients of embedded $\Gamma$-reactions agree on $\Gamma$-species. -/
  reactant_eq : ∀ j m, Γ'.reactantCoeff (ιE j) (ιM m) = Γ.reactantCoeff j m
  /-- Product coefficients of embedded $\Gamma$-reactions agree on $\Gamma$-species. -/
  product_eq : ∀ j m, Γ'.productCoeff (ιE j) (ιM m) = Γ.productCoeff j m
  /-- Stoichiometric entries of embedded $\Gamma$-reactions vanish outside $\iota_M(M)$. -/
  stoich_outside_eq_zero : ∀ j m', m' ∉ Set.range ιM → Γ'.stoichMatrix m' (ιE j) = 0

/-- Structural core of **Corollary (`\label{mindist1}`)**: if $\Gamma \subseteq \tilde{\Gamma}$
possesses an SN-pair `(J₁, J₂)` and `(J₁', J₂')` is a pair of nonzero Child Selections of
$\tilde{\Gamma}$ at minimal distance extending `(J₁, J₂)` on $M$ and agreeing outside $M$, then
`(J₁', J₂')` is an SN-pair of $\tilde{\Gamma}$. -/
theorem IsSNPair.of_isSubnetwork [Fintype M] [DecidableEq M] [DecidableEq E]
    [Fintype M'] [DecidableEq M'] [DecidableEq E']
    {Γ : ChemicalNetwork M E} {Γ' : ChemicalNetwork M' E'} {ιM : M ↪ M'} {ιE : E ↪ E'}
    (hsub : IsSubnetwork Γ Γ' ιM ιE)
    {J₁ J₂ : ChildSelection Γ} (hSN : IsSNPair J₁ J₂)
    {J₁' J₂' : ChildSelection Γ'}
    (hmin : IsMinimalDistance J₁' J₂')
    (hext₁ : ∀ m : M, J₁' (ιM m) = ιE (J₁ m))
    (hext₂ : ∀ m : M, J₂' (ιM m) = ιE (J₂ m))
    (houtside : ∀ m' : M', m' ∉ Set.range ιM → J₁' m' = J₂' m') :
    IsSNPair J₁' J₂' := by
  classical
  let e : M ⊕ {m' : M' // m' ∉ Set.range ιM} ≃ M' :=
    { toFun := Sum.elim ιM Subtype.val
      invFun := fun m' ↦
        if hm' : m' ∈ Set.range ιM then Sum.inl (Classical.choose hm')
        else Sum.inr ⟨m', hm'⟩
      left_inv := by
        rintro (m | ⟨m', hm'⟩)
        · dsimp
          split_ifs with h
          · congr 1
            exact ιM.injective (Classical.choose_spec h)
          · exact absurd ⟨m, rfl⟩ h
        · simp [hm']
      right_inv := fun m' ↦ by
        dsimp; split_ifs with hm'
        · exact Classical.choose_spec hm'
        · rfl }
  have hel (m : M) : e (Sum.inl m) = ιM m := rfl
  have her (m' : {m' : M' // m' ∉ Set.range ιM}) : e (Sum.inr m') = m'.1 := rfl
  let D : Matrix {m' : M' // m' ∉ Set.range ιM} {m' : M' // m' ∉ Set.range ιM} ℝ :=
    (stoichSubmatrix J₁').submatrix Subtype.val Subtype.val
  have hdet_eq : ∀ (J : ChildSelection Γ) (J' : ChildSelection Γ'),
      (∀ m, J' (ιM m) = ιE (J m)) →
      (∀ m' : {m' : M' // m' ∉ Set.range ιM}, J' m'.1 = J₁' m'.1) →
      behaviorCoeff J' = behaviorCoeff J * D.det := by
    intro J J' hext hout
    rw [behaviorCoeff_def, ← Matrix.det_submatrix_equiv_self e]
    have hblk : (stoichSubmatrix J').submatrix e e =
        Matrix.fromBlocks (stoichSubmatrix J)
          (Matrix.of fun (r : M) (c : {m' : M' // m' ∉ Set.range ιM}) ↦
            Γ'.stoichMatrix (ιM r) (J' c.1))
          0 D := by
      ext r c
      rcases r with r | ⟨r', hr'⟩ <;> rcases c with c | ⟨c', hc'⟩
      · rw [Matrix.submatrix_apply, stoichSubmatrix_apply, hel, hel, hext c,
          Matrix.fromBlocks_apply₁₁, stoichSubmatrix_apply, ChemicalNetwork.stoichMatrix_apply,
          ChemicalNetwork.stoichMatrix_apply, hsub.product_eq, hsub.reactant_eq]
      · simp [hel, her]
      · rw [Matrix.submatrix_apply, stoichSubmatrix_apply, her, hel, hext c,
          Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
        exact hsub.stoich_outside_eq_zero (J c) r' hr'
      · rw [Matrix.submatrix_apply, stoichSubmatrix_apply, her, her, hout ⟨c', hc'⟩,
          Matrix.fromBlocks_apply₂₂]
        rfl
    rw [hblk, Matrix.det_fromBlocks_zero₂₁, behaviorCoeff_def]
  have hdet₁ : behaviorCoeff J₁' = behaviorCoeff J₁ * D.det :=
    hdet_eq J₁ J₁' hext₁ (fun _ ↦ rfl)
  have hdet₂ : behaviorCoeff J₂' = behaviorCoeff J₂ * D.det :=
    hdet_eq J₂ J₂' hext₂ (fun m' ↦ (houtside m'.1 m'.2).symm)
  have hD_ne : D.det ≠ 0 := by
    intro h0
    exact hmin.2.1 (by rw [hdet₁, h0, mul_zero])
  have hopp : behaviorCoeff J₁' * behaviorCoeff J₂' < 0 := by
    rw [hdet₁, hdet₂]
    have hsq : 0 < D.det * D.det := mul_self_pos.mpr hD_ne
    nlinarith [hSN.2.1]
  obtain ⟨mTilde, Jp, hmT_ne, hbeta, hchoice⟩ := hSN.2.2
  have hmT_ne' : J₁' (ιM mTilde) ≠ J₂' (ιM mTilde) := by
    rw [hext₁, hext₂]
    exact fun h ↦ hmT_ne (ιE.injective h)
  let extFun : {n' : M' // n' ≠ ιM mTilde} → E' := fun n' ↦
    if hn' : n'.1 ∈ Set.range ιM then
      let n := Classical.choose hn'
      have hspec : ιM n = n'.1 := Classical.choose_spec hn'
      have hn_ne : n ≠ mTilde := fun h ↦ n'.2 (by rw [← hspec, h])
      ιE (Jp ⟨n, hn_ne⟩)
    else J₁' n'.1
  have hext_react : ∀ n' : {n' : M' // n' ≠ ιM mTilde}, Γ'.IsReactant (extFun n') n'.1 := by
    intro n'
    dsimp only [extFun]
    split_ifs with hn'
    · set n := Classical.choose hn'
      have hspec : ιM n = n'.1 := Classical.choose_spec hn'
      have hn_ne : n ≠ mTilde := fun h ↦ n'.2 (by rw [← hspec, h])
      have hr : Γ.IsReactant (Jp ⟨n, hn_ne⟩) n := Jp.isReactant ⟨n, hn_ne⟩
      have h2 : Γ'.reactantCoeff (ιE (Jp ⟨n, hn_ne⟩)) n'.1 ≠ 0 := by
        nth_rw 1 [← hspec]
        rw [hsub.reactant_eq]
        exact hr
      exact h2
    · exact J₁'.isReactant n'.1
  have hext_choice : ∀ n' : {n' : M' // n' ≠ ιM mTilde},
      extFun n' = J₁' n'.1 ∨ extFun n' = J₂' n'.1 := by
    intro n'
    dsimp only [extFun]
    split_ifs with hn'
    · set n := Classical.choose hn'
      have hspec : ιM n = n'.1 := Classical.choose_spec hn'
      have hn_ne : n ≠ mTilde := fun h ↦ n'.2 (by rw [← hspec, h])
      rcases hchoice ⟨n, hn_ne⟩ with h1 | h2
      · left; rw [h1]; dsimp only; rw [← hspec, hext₁]
      · right; rw [h2]; dsimp only; rw [← hspec, hext₂]
    · left; rfl
  have hext_inj : Function.Injective extFun := by
    intro a b hab
    by_cases ha : a.1 ∈ Set.range ιM <;> by_cases hb : b.1 ∈ Set.range ιM
    · dsimp only [extFun] at hab
      split_ifs at hab
      have hsa : ιM (Classical.choose ha) = a.1 := Classical.choose_spec ha
      have hsb : ιM (Classical.choose hb) = b.1 := Classical.choose_spec hb
      have hna : Classical.choose ha = Classical.choose hb :=
        congrArg Subtype.val (Jp.injective (ιE.injective hab))
      exact Subtype.ext (by rw [← hsa, ← hsb, hna])
    · exfalso
      dsimp only [extFun] at hab
      split_ifs at hab
      set na := Classical.choose ha
      have hspec : ιM na = a.1 := Classical.choose_spec ha
      rcases hchoice ⟨na, fun h ↦ a.2 (by rw [← hspec, h])⟩ with h1 | h2
      · rw [h1, ← hext₁] at hab
        have hmem : b.1 ∈ Set.range ιM := by
          rw [← J₁'.injective hab]; exact ⟨na, rfl⟩
        exact hb hmem
      · rw [h2, ← hext₂, houtside b.1 hb] at hab
        have hmem : b.1 ∈ Set.range ιM := by
          rw [← J₂'.injective hab]; exact ⟨na, rfl⟩
        exact hb hmem
    · exfalso
      dsimp only [extFun] at hab
      split_ifs at hab
      set nb := Classical.choose hb
      have hspec : ιM nb = b.1 := Classical.choose_spec hb
      rcases hchoice ⟨nb, fun h ↦ b.2 (by rw [← hspec, h])⟩ with h1 | h2
      · rw [h1, ← hext₁] at hab
        have hmem : a.1 ∈ Set.range ιM := by
          rw [J₁'.injective hab]; exact ⟨nb, rfl⟩
        exact ha hmem
      · rw [h2, ← hext₂, houtside a.1 ha] at hab
        have hmem : a.1 ∈ Set.range ιM := by
          rw [J₂'.injective hab]; exact ⟨nb, rfl⟩
        exact ha hmem
    · dsimp only [extFun] at hab
      split_ifs at hab
      exact Subtype.ext (J₁'.injective hab)
  let Jp' : PartialChildSelection Γ' (ιM mTilde) := ⟨extFun, hext_inj, hext_react⟩
  let ep : {n : M // n ≠ mTilde} ⊕ {m' : M' // m' ∉ Set.range ιM} ≃
      {n' : M' // n' ≠ ιM mTilde} :=
    { toFun := Sum.elim (fun n ↦ ⟨ιM n.1, fun h ↦ n.2 (ιM.injective h)⟩)
        (fun m' ↦ ⟨m'.1, fun h ↦ m'.2 ⟨mTilde, h.symm⟩⟩)
      invFun := fun n' ↦
        if hn' : n'.1 ∈ Set.range ιM then
          Sum.inl ⟨Classical.choose hn',
            fun h ↦ n'.2 (by rw [← Classical.choose_spec hn', h])⟩
        else Sum.inr ⟨n'.1, hn'⟩
      left_inv := by
        rintro (⟨n, hn⟩ | ⟨m', hm'⟩)
        · dsimp
          split_ifs with h
          · congr 1; apply Subtype.ext
            exact ιM.injective (Classical.choose_spec h)
          · exact absurd ⟨n, rfl⟩ h
        · simp [hm']
      right_inv := fun ⟨n', hn'⟩ ↦ by
        dsimp
        split_ifs with h
        · exact Subtype.ext (Classical.choose_spec h)
        · rfl }
  have hepl (n : {n : M // n ≠ mTilde}) :
      (ep (Sum.inl n)).1 = ιM n.1 := rfl
  have hepr (m' : {m' : M' // m' ∉ Set.range ιM}) :
      (ep (Sum.inr m')).1 = m'.1 := rfl
  have hext_inl (n : {n : M // n ≠ mTilde}) :
      Jp' (ep (Sum.inl n)) = ιE (Jp n) := by
    change extFun (ep (Sum.inl n)) = ιE (Jp n)
    dsimp only [extFun, ep, Sum.elim_inl]
    have hmem : ιM n.1 ∈ Set.range ιM := ⟨n.1, rfl⟩
    split_ifs with h
    · congr 1; apply congrArg Jp; apply Subtype.ext
      exact ιM.injective (Classical.choose_spec h)
    · exact absurd hmem h
  have hext_inr (m' : {m' : M' // m' ∉ Set.range ιM}) :
      Jp' (ep (Sum.inr m')) = J₁' m'.1 := by
    change extFun (ep (Sum.inr m')) = J₁' m'.1
    dsimp only [extFun, ep, Sum.elim_inr]
    split_ifs with h
    · exact absurd h m'.2
    · rfl
  have hbeta' : partialBehaviorCoeff Jp' ≠ 0 := by
    rw [partialBehaviorCoeff_def, ← Matrix.det_submatrix_equiv_self ep]
    have hblk : (partialStoichSubmatrix Jp').submatrix ep ep =
        Matrix.fromBlocks (partialStoichSubmatrix Jp)
          (Matrix.of fun (r : {n : M // n ≠ mTilde}) (c : {m' : M' // m' ∉ Set.range ιM}) ↦
            Γ'.stoichMatrix (ιM r.1) (J₁' c.1))
          0 D := by
      ext r c
      rcases r with r | ⟨r', hr'⟩ <;> rcases c with c | ⟨c', hc'⟩
      · rw [Matrix.submatrix_apply, partialStoichSubmatrix_apply, hepl r, hext_inl c,
          Matrix.fromBlocks_apply₁₁, partialStoichSubmatrix_apply,
          ChemicalNetwork.stoichMatrix_apply, ChemicalNetwork.stoichMatrix_apply,
          hsub.product_eq, hsub.reactant_eq]
      · rw [Matrix.submatrix_apply, partialStoichSubmatrix_apply, hepl r, hext_inr ⟨c', hc'⟩,
          Matrix.fromBlocks_apply₁₂]
        rfl
      · rw [Matrix.submatrix_apply, partialStoichSubmatrix_apply, hepr ⟨r', hr'⟩, hext_inl c,
          Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
        exact hsub.stoich_outside_eq_zero (Jp c) r' hr'
      · rw [Matrix.submatrix_apply, partialStoichSubmatrix_apply, hepr ⟨r', hr'⟩,
          hext_inr ⟨c', hc'⟩, Matrix.fromBlocks_apply₂₂]
        rfl
    rw [hblk, Matrix.det_fromBlocks_zero₂₁]
    exact mul_ne_zero hbeta hD_ne
  exact ⟨hmin, hopp, ιM mTilde, Jp', hmT_ne', hbeta', hext_choice⟩

/-- Remark (`VassenSN_revised.tex` L344–346): when `csDist J₁ J₂ = 1`, any nonzero extension
`(J₁', J₂')` matching outside `M` automatically has `csDist J₁' J₂' = 1`, hence is at minimal
distance in $\tilde{\Gamma}$ and forms an SN-pair of $\tilde{\Gamma}$. -/
theorem IsSNPair.of_isSubnetwork_dist_one [Fintype M] [DecidableEq M] [DecidableEq E]
    [Fintype M'] [DecidableEq M'] [DecidableEq E']
    {Γ : ChemicalNetwork M E} {Γ' : ChemicalNetwork M' E'} {ιM : M ↪ M'} {ιE : E ↪ E'}
    (hsub : IsSubnetwork Γ Γ' ιM ιE)
    {J₁ J₂ : ChildSelection Γ} (hSN : IsSNPair J₁ J₂) (hd : csDist J₁ J₂ = 1)
    {J₁' J₂' : ChildSelection Γ'} (h1' : IsNonzeroCS J₁') (h2' : IsNonzeroCS J₂')
    (hext₁ : ∀ m : M, J₁' (ιM m) = ιE (J₁ m))
    (hext₂ : ∀ m : M, J₂' (ιM m) = ιE (J₂ m))
    (houtside : ∀ m' : M', m' ∉ Set.range ιM → J₁' m' = J₂' m') :
    IsSNPair J₁' J₂' := by
  classical
  have hd' : csDist J₁' J₂' = 1 := by
    rw [csDist_def] at hd ⊢
    rw [← hd]
    refine Finset.card_nbij'
      (fun m' ↦ if hm' : m' ∈ Set.range ιM then Classical.choose hm' else
        Classical.choose (Finset.card_pos.mp (hd ▸ Nat.zero_lt_one) : ∃ m, m ∈ _))
      (fun m ↦ ιM m) ?_ ?_ ?_ ?_
    · intro m' hm'
      have hne : J₁' m' ≠ J₂' m' := (Finset.mem_filter.mp hm').2
      have hmem : m' ∈ Set.range ιM := by
        by_contra hc
        exact hne (houtside m' hc)
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs
      have hspec := Classical.choose_spec hmem
      intro heq
      apply hne
      rw [← hspec, hext₁, hext₂, heq]
    · intro m hm
      have hne : J₁ m ≠ J₂ m := (Finset.mem_filter.mp hm).2
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hext₁, hext₂]
      exact fun h ↦ hne (ιE.injective h)
    · intro m' hm'
      have hne : J₁' m' ≠ J₂' m' := (Finset.mem_filter.mp hm').2
      have hmem : m' ∈ Set.range ιM := by
        by_contra hc
        exact hne (houtside m' hc)
      dsimp
      split_ifs
      exact Classical.choose_spec hmem
    · intro m _
      have hmem : ιM m ∈ Set.range ιM := ⟨m, rfl⟩
      dsimp
      split_ifs
      exact ιM.injective (Classical.choose_spec hmem)
  exact hSN.of_isSubnetwork hsub (isMinimalDistance_of_dist_eq_one h1' h2' hd')
    hext₁ hext₂ houtside

end SNPairAndSubnetworks

end Papers.arxiv_2209_14705
