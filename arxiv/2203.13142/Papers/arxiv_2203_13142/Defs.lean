module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guido Carlet, Francisco Hernández Iglesias,
   "Infinite-dimensional Dubrovin-Frobenius manifolds and the Stokes phenomenon",
   arXiv:2203.13142 (v1), https://arxiv.org/abs/2203.13142. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.Dual.Defs
public import TauCeti.Analysis.Contour.Winding.Number.Circle.Basic
public import Papers.arxiv_2203_13142.HolomorphicGerms

/-!
# The 2D Toda Dubrovin-Frobenius Manifold: Core Geometric Data and Operators

This module formalizes the core geometric objects, coordinate representations, metric, cotangent
bundle, tangent multiplication, Euler vector field, operators `𝒰` and `𝒱`, and special-point
locus of the infinite-dimensional 2D Toda Dubrovin-Frobenius manifold under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2203_13142.TodaPairSpace`, `Papers.arxiv_2203_13142.TodaManifold`,
  `Papers.arxiv_2203_13142.TodaTangent`, `Papers.arxiv_2203_13142.todaTangentTopology`:
  the affine manifold `M ⊆ z ℋ(D_∞) ⊕ z⁻¹ ℋ(D₀)` and its Silva locally convex tangent space
  `T_{λ̂} M = ℋ(D_∞) ⊕ z⁻¹ ℋ(D₀)`.
* `Papers.arxiv_2203_13142.CondT1`–`Papers.arxiv_2203_13142.CondT5`,
  `Papers.arxiv_2203_13142.IsInM0`, `Papers.arxiv_2203_13142.TodaM0`,
  `Papers.arxiv_2203_13142.WCoordPoint`, `Papers.arxiv_2203_13142.WCoordM0`,
  `Papers.arxiv_2203_13142.TodaWTangent`, `Papers.arxiv_2203_13142.pairToWTangentEquiv`:
  regularity conditions `(T1)`–`(T5)` defining `M₀`, `(w, v, u)`-coordinates and mutual inversion,
  and the `w`-coordinate tangent isomorphism `ℋ(D_∞) ⊕ z⁻¹ ℋ(D₀) ≃ₗ[ℂ] ℋ(S¹) ⊕ ℂ²`.
* `Papers.arxiv_2203_13142.todaMetric`, `Papers.arxiv_2203_13142.TodaCotangent`,
  `Papers.arxiv_2203_13142.metricToCotangent`,
  `Papers.arxiv_2203_13142.representableCotangent`:
  symmetric non-degenerate metric `η`, algebraic cotangent space, representable cotangent
  subspace, and non-representability of `dλ(p)`, `dλ̄(p)`, and `du_p` on `S¹`.
* `Papers.arxiv_2203_13142.todaMul`, `Papers.arxiv_2203_13142.todaUnit`,
  `Papers.arxiv_2203_13142.eulerField`, `Papers.arxiv_2203_13142.opU`,
  `Papers.arxiv_2203_13142.opV`, `Papers.arxiv_2203_13142.specialPoint`:
  tangent-space product, unit `e`, Euler field `E`, operators `𝒰` and `𝒱`, and special locus
  `λ̂₀ = (z, v, u)` (`‖e^u‖ ≠ 1`).

## Source correspondence

* `Stokes2DToda-20220324f.tex` (`arXiv:2203.13142v1`), §2.1–2.4 (lines 140–232,
  `item:T1`–`item:T6`, `eqn:pairstows`, `eqn:metricdefn`, Remark 2.3).
* `Stokes2DToda-20220324f.tex` (`arXiv:2203.13142v1`), §2.5–2.7 (lines 234–313, `eq:protan`,
  `eqn:defnU`, `eqn:defnV`, `eqn:Uatsimplepoint`, `eqn:Vatsimplepoint`, excluding Theorem 2.5).
* `Stokes2DToda-20220324f.tex` (`arXiv:2203.13142v1`), §3.1 & §3.4 (lines 327, 375, 567–568,
  `eqn:diffcanonical`): `λ_σ`, `dλ_σ(p)`, and `du_p`.

## Formalization notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2203_13142

open Complex Filter Metric Set Topology TopologicalSpace
open scoped Real ENNReal

/-! ### §2.1 The affine manifold `M`, tangent space `T_{λ̂} M`, and Silva topology -/

/-- Ambient pair space `z ℋ(D_∞) ⊕ z⁻¹ ℋ(D₀)` containing the Toda manifold `M`. -/
abbrev TodaPairSpace : Type := simplePoleDInftySubmodule × poleD0Submodule

/-- Canonical basepoint `(z, 0)` of the affine manifold `M`. -/
def todaBasePoint : TodaPairSpace :=
  (⟨coordZ, mem_simplePoleDInftySubmodule_iff.mpr fun k hk ↦ by simp [show k ≠ 1 by omega]⟩, 0)
@[simp] theorem todaBasePoint_fst : (todaBasePoint.1 : HolomorphicCircle) = coordZ := (rfl)
@[simp] theorem todaBasePoint_snd : todaBasePoint.2 = 0 := (rfl)

/-- Linear functional extracting the `z¹`-coefficient of the first superpotential component. -/
def leadingLambdaLinear : TodaPairSpace →ₗ[ℂ] ℂ :=
  (laurentCoeff 1).comp ((Submodule.subtype simplePoleDInftySubmodule).comp
    (LinearMap.fst ℂ simplePoleDInftySubmodule poleD0Submodule))
@[simp] theorem leadingLambdaLinear_apply (p : TodaPairSpace) :
    leadingLambdaLinear p = laurentCoeff 1 p.1.1 := (rfl)

/-- The infinite-dimensional affine manifold `M = {(λ, λ̄) | (λ)_1 = 1}` in `TodaPairSpace`. -/
def TodaManifold : AffineSubspace ℂ TodaPairSpace :=
  AffineSubspace.mk' todaBasePoint (LinearMap.ker leadingLambdaLinear)
theorem todaManifold_def :
    TodaManifold = AffineSubspace.mk' todaBasePoint (LinearMap.ker leadingLambdaLinear) := (rfl)

@[simp] theorem mem_todaManifold_iff {p : TodaPairSpace} :
    p ∈ TodaManifold ↔ laurentCoeff 1 p.1.1 = 1 := by
  rw [TodaManifold, AffineSubspace.mem_mk', vsub_eq_sub, LinearMap.mem_ker,
    leadingLambdaLinear_apply, Prod.fst_sub, Submodule.coe_sub, map_sub, todaBasePoint_fst]
  simp [sub_eq_zero]

/-- The model tangent vector space `T_{λ̂} M = ℋ(D_∞) ⊕ z⁻¹ ℋ(D₀)`. -/
abbrev TodaTangent : Type := holomorphicDInftySubmodule × poleD0Submodule

private def todaDirectionLinearMap : TodaTangent →ₗ[ℂ] TodaManifold.direction where
  toFun X := ⟨(⟨X.1.1, holomorphicDInftySubmodule_le_simplePoleDInftySubmodule X.1.2⟩, X.2), by
    rw [TodaManifold, AffineSubspace.direction_mk', LinearMap.mem_ker, leadingLambdaLinear_apply]
    exact (mem_holomorphicDInftySubmodule_iff.mp X.1.2) 1 zero_lt_one⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Linear isomorphism identifying `TodaTangent` with the direction of `TodaManifold`. -/
def todaDirectionEquiv : TodaTangent ≃ₗ[ℂ] TodaManifold.direction :=
  LinearEquiv.ofBijective todaDirectionLinearMap
    ⟨fun _ _ h ↦ by
      have hp := congrArg Subtype.val h
      exact Prod.ext (Subtype.ext (congrArg (fun q : TodaPairSpace ↦ q.1.1) hp))
        (congrArg (fun q : TodaPairSpace ↦ q.2) hp),
     fun ⟨p, hp⟩ ↦ by
      rw [TodaManifold, AffineSubspace.direction_mk', LinearMap.mem_ker,
        leadingLambdaLinear_apply] at hp
      refine ⟨(⟨p.1.1, mem_holomorphicDInftySubmodule_iff.mpr fun k hk ↦ ?_⟩, p.2), rfl⟩
      rcases eq_or_lt_of_le (Int.add_one_le_iff.mpr hk) with rfl | hgt
      · exact hp
      · exact (mem_simplePoleDInftySubmodule_iff.mp p.1.2) k hgt⟩
@[simp] theorem todaDirectionEquiv_apply_val (X : TodaTangent) :
    ((todaDirectionEquiv X : TodaPairSpace).1 : HolomorphicCircle) = X.1.1 ∧
      (todaDirectionEquiv X : TodaPairSpace).2 = X.2 := ⟨rfl, rfl⟩

/-- Open neighborhoods of `closedUnitDisc` indexing the Banach stages of `TodaTangent`. -/
abbrev DiscOpenNhd : Type := {U : Opens ℂ // closedUnitDisc ⊆ U}

private def mulCoordZInvD0Map : holomorphicD0Subalgebra →ₗ[ℂ] poleD0Submodule where
  toFun g := ⟨coordZInv * g.1, mem_poleD0Submodule_iff.mpr fun k hk ↦ by
    rw [laurentCoeff_coordZInv_mul]; exact (mem_holomorphicD0Subalgebra_iff.mp g.2) (k + 1)
      (by omega)⟩
  map_add' _ _ := Subtype.ext (mul_add _ _ _)
  map_smul' _ _ := Subtype.ext (mul_smul_comm _ _ _)

/-- Banach stage map from `H^∞(U₁) × H^∞(U₂)` into `TodaTangent` via `(f₁(z⁻¹), z⁻¹ f₂(z))`. -/
def todaTangentStageMap (U : DiscOpenNhd × DiscOpenNhd) :
    (TauCeti.boundedHolomorphicFunctions ℂ U.1.1 ×
      TauCeti.boundedHolomorphicFunctions ℂ U.2.1) →ₗ[ℂ] TodaTangent :=
  LinearMap.prod
    (holomorphicDInftyAlgEquiv.symm.toLinearMap ∘ₗ
      boundedToHolomorphicGerms closedUnitDisc U.1 ∘ₗ LinearMap.fst ℂ _ _)
    (mulCoordZInvD0Map ∘ₗ holomorphicD0AlgEquiv.toLinearMap ∘ₗ
      boundedToHolomorphicGerms closedUnitDisc U.2 ∘ₗ LinearMap.snd ℂ _ _)

/-- Silva locally convex inductive-limit topology on `TodaTangent`. -/
@[instance_reducible]
def todaTangentTopology : TopologicalSpace TodaTangent :=
  TauCeti.finalLocallyConvexTopology fun U : DiscOpenNhd × DiscOpenNhd ↦
    (todaTangentStageMap U).restrictScalars ℝ
theorem todaTangentTopology_def :
    todaTangentTopology = TauCeti.finalLocallyConvexTopology fun U : DiscOpenNhd × DiscOpenNhd ↦
      (todaTangentStageMap U).restrictScalars ℝ := (rfl)

/-- Every tangent vector in `TodaTangent` arises from a Banach stage `H^∞(U₁) × H^∞(U₂)`. -/
theorem exists_stage_todaTangent (X : TodaTangent) :
    ∃ (U : DiscOpenNhd × DiscOpenNhd)
      (f : TauCeti.boundedHolomorphicFunctions ℂ U.1.1 ×
        TauCeti.boundedHolomorphicFunctions ℂ U.2.1),
      todaTangentStageMap U f = X := by
  obtain ⟨U₁, f₁, hf₁⟩ := exists_boundedStage_holomorphicGerms (holomorphicDInftyAlgEquiv X.1)
  obtain ⟨U₂, f₂, hf₂⟩ := exists_boundedStage_holomorphicGerms
    (holomorphicD0AlgEquiv.symm ⟨coordZ * X.2.1, mem_poleD0Submodule_iff_coordZ_mul.mp X.2.2⟩)
  refine ⟨(U₁, U₂), (f₁, f₂), Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
  · change (holomorphicDInftyAlgEquiv.symm (boundedToHolomorphicGerms closedUnitDisc U₁ f₁)).1 =
      X.1.1
    rw [hf₁, AlgEquiv.symm_apply_apply]
  · change coordZInv *
        (holomorphicD0AlgEquiv (boundedToHolomorphicGerms closedUnitDisc U₂ f₂)).1 = X.2.1
    rw [hf₂, AlgEquiv.apply_symm_apply]
    change coordZInv * (coordZ * X.2.1) = X.2.1
    rw [← mul_assoc, coordZInv_mul_coordZ, one_mul]

/-! ### §2.2 The submanifold `M₀` and conditions `(T1)`–`(T5)` -/

/-- First superpotential `λ(z)` of a point `pt ∈ M` viewed in `HolomorphicCircle`. -/
def todaLambda (pt : TodaManifold) : HolomorphicCircle := pt.1.1.1
theorem todaLambda_def (pt : TodaManifold) : todaLambda pt = pt.1.1.1 := (rfl)

/-- Second superpotential `λ̄(z)` of a point `pt ∈ M` viewed in `HolomorphicCircle`. -/
def todaBarLambda (pt : TodaManifold) : HolomorphicCircle := pt.1.2.1
theorem todaBarLambda_def (pt : TodaManifold) : todaBarLambda pt = pt.1.2.1 := (rfl)

/-- Combined curve `w(z) := λ(z) + λ̄(z)` in `HolomorphicCircle`. -/
def todaW (pt : TodaManifold) : HolomorphicCircle := todaLambda pt + todaBarLambda pt
theorem todaW_def (pt : TodaManifold) : todaW pt = todaLambda pt + todaBarLambda pt := (rfl)

/-- Ratio `σ(z) := λ'(z) / (λ'(z) + λ̄'(z))` in `HolomorphicCircle`. -/
def todaSigma (pt : TodaManifold) : HolomorphicCircle :=
  divCircle (derivCircle (todaLambda pt)) (derivCircle (todaW pt))
theorem todaSigma_def (pt : TodaManifold) :
    todaSigma pt = divCircle (derivCircle (todaLambda pt)) (derivCircle (todaW pt)) := (rfl)

@[simp] theorem laurentCoeff_one_todaLambda (pt : TodaManifold) :
    laurentCoeff 1 (todaLambda pt) = 1 := mem_todaManifold_iff.mp pt.2

theorem todaLambda_sub_coordZ_mem_holomorphicDInfty (pt : TodaManifold) :
    todaLambda pt - coordZ ∈ holomorphicDInftySubmodule := by
  rw [mem_holomorphicDInftySubmodule_iff]; intro k hk; rw [map_sub]
  rcases eq_or_lt_of_le (Int.add_one_le_iff.mpr hk) with rfl | hgt
  · simp [laurentCoeff_one_todaLambda]
  · rw [todaLambda_def, (mem_simplePoleDInftySubmodule_iff.mp pt.1.1.2) k hgt]
    simp [show k ≠ 1 by omega]

/-- Non-vanishing of the leading residue coefficient `ū_{-1}` of `λ̄(z)`. -/
def CondT1 (pt : TodaManifold) : Prop := laurentCoeff (-1) (todaBarLambda pt) ≠ 0

/-- Non-vanishing of `w'(z)` along `unitCircle`. -/
def CondT2 (pt : TodaManifold) : Prop :=
  ∀ z ∈ unitCircle, evalCircle (derivCircle (todaW pt)) z ≠ 0

/-- Injectivity of `w(z)` on `unitCircle`, avoidance of `0`, and unit winding number around `0`. -/
def CondT3 (pt : TodaManifold) : Prop :=
  Set.InjOn (evalCircle (todaW pt)) unitCircle ∧
    (∀ z ∈ unitCircle, evalCircle (todaW pt) z ≠ 0) ∧
    TauCeti.Contour.windingNumber (evalCircle (todaW pt) ∘ circleMap 0 1) 0 (2 * Real.pi) 0 = 1

/-- Non-vanishing of `σ'(z)` along `unitCircle`. -/
def CondT4 (pt : TodaManifold) : Prop :=
  ∀ z ∈ unitCircle, evalCircle (derivCircle (todaSigma pt)) z ≠ 0

/-- Simultaneous non-vanishing of `λ'(z)` and `λ̄'(z)` along `unitCircle`. -/
def CondT5 (pt : TodaManifold) : Prop :=
  ∀ z ∈ unitCircle, evalCircle (derivCircle (todaLambda pt)) z ≠ 0 ∧
    evalCircle (derivCircle (todaBarLambda pt)) z ≠ 0

@[simp] theorem condT1_iff {pt : TodaManifold} :
    CondT1 pt ↔ laurentCoeff (-1) (todaBarLambda pt) ≠ 0 := Iff.rfl
@[simp] theorem condT2_iff {pt : TodaManifold} :
    CondT2 pt ↔ ∀ z ∈ unitCircle, evalCircle (derivCircle (todaW pt)) z ≠ 0 := Iff.rfl
@[simp] theorem condT3_iff {pt : TodaManifold} :
    CondT3 pt ↔ Set.InjOn (evalCircle (todaW pt)) unitCircle ∧
      (∀ z ∈ unitCircle, evalCircle (todaW pt) z ≠ 0) ∧
      TauCeti.Contour.windingNumber
        (evalCircle (todaW pt) ∘ circleMap 0 1) 0 (2 * Real.pi) 0 = 1 :=
  Iff.rfl
@[simp] theorem condT4_iff {pt : TodaManifold} :
    CondT4 pt ↔ ∀ z ∈ unitCircle, evalCircle (derivCircle (todaSigma pt)) z ≠ 0 := Iff.rfl
@[simp] theorem condT5_iff {pt : TodaManifold} :
    CondT5 pt ↔ ∀ z ∈ unitCircle, evalCircle (derivCircle (todaLambda pt)) z ≠ 0 ∧
      evalCircle (derivCircle (todaBarLambda pt)) z ≠ 0 := Iff.rfl

/-- When `w'(z)` is nonvanishing on `unitCircle`, non-vanishing of `λ'(z)` and `λ̄'(z)` on
`unitCircle` is equivalent to `σ(z)` avoiding `0` and `1` on `unitCircle`. -/
theorem condT5_iff_sigma (pt : TodaManifold) (h2 : CondT2 pt) :
    CondT5 pt ↔ ∀ z ∈ unitCircle, evalCircle (todaSigma pt) z ≠ 0 ∧
      evalCircle (todaSigma pt) z ≠ 1 := by
  have h2' : IsNonvanishingOnCircle (derivCircle (todaW pt)) := isNonvanishingOnCircle_iff.mpr h2
  refine forall₂_congr fun z hz ↦ ?_
  have hw : evalCircle (derivCircle (todaW pt)) z ≠ 0 := h2 z hz
  have hsum : evalCircle (derivCircle (todaW pt)) z =
      evalCircle (derivCircle (todaLambda pt)) z +
        evalCircle (derivCircle (todaBarLambda pt)) z := by
    rw [todaW, map_add, evalCircle_add]
  rw [todaSigma, evalCircle_divCircle _ h2' hz, div_ne_zero_iff, and_iff_left hw]
  refine and_congr_right fun _ ↦ ⟨fun h heq ↦ h ?_, fun h heq ↦ h ?_⟩
  · have h1 := (div_eq_one_iff_eq hw).mp heq
    rw [hsum] at h1; linear_combination -h1
  · rw [div_eq_one_iff_eq hw, hsum, heq, add_zero]

/-- Explicit Wronskian formula for `σ'(z)` when `w'(z)` is nonvanishing on `unitCircle`. -/
theorem derivCircle_todaSigma (pt : TodaManifold) (h2 : CondT2 pt) :
    derivCircle (todaSigma pt) =
      divCircle (derivCircle (derivCircle (todaLambda pt)) * derivCircle (todaBarLambda pt) -
        derivCircle (todaLambda pt) * derivCircle (derivCircle (todaBarLambda pt)))
        (derivCircle (todaW pt) ^ 2) := by
  rw [todaSigma, derivCircle_divCircle _ (isNonvanishingOnCircle_iff.mpr h2)]
  congr 1; rw [todaW, map_add, map_add]; ring

/-- Regularity predicate defining the open submanifold `M₀ ⊆ M`. -/
def IsInM0 (pt : TodaManifold) : Prop :=
  CondT1 pt ∧ CondT2 pt ∧ CondT3 pt ∧ CondT4 pt ∧ CondT5 pt
@[simp] theorem isInM0_iff {pt : TodaManifold} :
    IsInM0 pt ↔ CondT1 pt ∧ CondT2 pt ∧ CondT3 pt ∧ CondT4 pt ∧ CondT5 pt := Iff.rfl

/-- The regular submanifold `M₀` of `TodaManifold`. -/
abbrev TodaM0 : Type := {pt : TodaManifold // IsInM0 pt}

/-! ### §2.3 The `w`-coordinates `(w, v, u)` and tangent equivalence -/

/-- Coordinate triple `(w, v, u) ∈ ℋ(S¹) × ℂ × ℂ` parametrizing `(λ, λ̄)` with `ū_{-1} = e^u`. -/
@[ext]
structure WCoordPoint where
  /-- Combined superpotential `w(z) = λ(z) + λ̄(z)`. -/
  w : HolomorphicCircle
  /-- Constant coefficient `v = (λ̄)_0`. -/
  v : ℂ
  /-- Logarithmic residue coordinate `u` with `e^u = (λ̄)_{-1}`. -/
  u : ℂ

/-- Reconstructed first superpotential `λ(z) = w_{≤ 0}(z) + z - v - e^u z⁻¹`. -/
def wCoordLambda (p : WCoordPoint) : HolomorphicCircle :=
  projLe 0 p.w + coordZ - algebraMap ℂ HolomorphicCircle p.v - Complex.exp p.u • coordZInv
theorem wCoordLambda_def (p : WCoordPoint) :
    wCoordLambda p = projLe 0 p.w + coordZ - algebraMap ℂ HolomorphicCircle p.v -
      Complex.exp p.u • coordZInv := (rfl)

/-- Reconstructed second superpotential `λ̄(z) = w_{≥ 1}(z) - z + v + e^u z⁻¹`. -/
def wCoordBarLambda (p : WCoordPoint) : HolomorphicCircle :=
  projGe 1 p.w - coordZ + algebraMap ℂ HolomorphicCircle p.v + Complex.exp p.u • coordZInv
theorem wCoordBarLambda_def (p : WCoordPoint) :
    wCoordBarLambda p = projGe 1 p.w - coordZ + algebraMap ℂ HolomorphicCircle p.v +
      Complex.exp p.u • coordZInv := (rfl)

theorem wCoordLambda_mem_simplePoleDInfty (p : WCoordPoint) :
    wCoordLambda p ∈ simplePoleDInftySubmodule :=
  mem_simplePoleDInftySubmodule_iff.mpr fun k hk ↦ by
    simp [wCoordLambda, show ¬ k ≤ 0 by omega, hk.ne', show k ≠ 0 by omega, show k ≠ -1 by omega]

theorem wCoordBarLambda_mem_poleD0 (p : WCoordPoint) :
    wCoordBarLambda p ∈ poleD0Submodule :=
  mem_poleD0Submodule_iff.mpr fun k hk ↦ by
    simp [wCoordBarLambda, show ¬ 1 ≤ k by omega, show k ≠ 1 by omega, show k ≠ 0 by omega,
      show k ≠ -1 by omega]

/-- Inversion map from `(w, v, u)`-coordinates to `TodaManifold`. -/
def wCoordToManifold (p : WCoordPoint) : TodaManifold :=
  ⟨(⟨wCoordLambda p, wCoordLambda_mem_simplePoleDInfty p⟩,
    ⟨wCoordBarLambda p, wCoordBarLambda_mem_poleD0 p⟩),
   by rw [mem_todaManifold_iff]; simp [wCoordLambda]⟩

@[simp] theorem todaLambda_wCoordToManifold (p : WCoordPoint) :
    todaLambda (wCoordToManifold p) = wCoordLambda p := (rfl)
@[simp] theorem todaBarLambda_wCoordToManifold (p : WCoordPoint) :
    todaBarLambda (wCoordToManifold p) = wCoordBarLambda p := (rfl)

@[simp] theorem todaW_wCoordToManifold (p : WCoordPoint) :
    todaW (wCoordToManifold p) = p.w := by
  rw [todaW, todaLambda_wCoordToManifold, todaBarLambda_wCoordToManifold, wCoordLambda,
    wCoordBarLambda]
  have h := projGe_add_projLe_sub_one 1 p.w; simp only [sub_self] at h
  linear_combination h

@[simp] theorem laurentCoeff_zero_wCoordBarLambda (p : WCoordPoint) :
    laurentCoeff 0 (wCoordBarLambda p) = p.v := by simp [wCoordBarLambda]
@[simp] theorem laurentCoeff_neg_one_wCoordBarLambda (p : WCoordPoint) :
    laurentCoeff (-1) (wCoordBarLambda p) = Complex.exp p.u := by simp [wCoordBarLambda]

/-- Mutual inversion matching `(λ, λ̄)` and `(w, v, u)` whenever `e^u = (λ̄)_{-1}`. -/
theorem wCoordToManifold_of_exp_eq (pt : TodaManifold) {u : ℂ}
    (hu : Complex.exp u = laurentCoeff (-1) (todaBarLambda pt)) :
    wCoordToManifold ⟨todaW pt, laurentCoeff 0 (todaBarLambda pt), u⟩ = pt := by
  have hlam : wCoordLambda ⟨todaW pt, laurentCoeff 0 (todaBarLambda pt), u⟩ = todaLambda pt := by
    refine laurentCoeff_ext fun k ↦ ?_
    simp only [wCoordLambda, todaW, map_sub, map_add, map_smul, laurentCoeff_projLe,
      laurentCoeff_coordZ, laurentCoeff_algebraMap, laurentCoeff_coordZInv, smul_eq_mul, hu]
    by_cases hk0 : k ≤ 0
    · rcases lt_or_eq_of_le hk0 with hneg | rfl
      · rcases lt_or_eq_of_le (Int.le_sub_one_iff.mpr hneg) with hlt | rfl
        · rw [todaBarLambda_def, (mem_poleD0Submodule_iff.mp pt.1.2.2) k (by omega)]
          simp [hk0, show k ≠ 1 by omega, show k ≠ 0 by omega, show k ≠ -1 by omega]
        · simp
      · simp
    · rcases eq_or_lt_of_le (show 1 ≤ k by omega) with rfl | hgt
      · simp [laurentCoeff_one_todaLambda]
      · rw [todaLambda_def, (mem_simplePoleDInftySubmodule_iff.mp pt.1.1.2) k hgt]
        simp [hk0, show k ≠ 1 by omega, show k ≠ 0 by omega, show k ≠ -1 by omega]
  apply Subtype.ext; refine Prod.ext (Subtype.ext hlam) (Subtype.ext ?_)
  have hsum := todaW_wCoordToManifold ⟨todaW pt, laurentCoeff 0 (todaBarLambda pt), u⟩
  rw [todaW, todaLambda_wCoordToManifold, todaBarLambda_wCoordToManifold, hlam, todaW] at hsum
  exact add_left_cancel hsum

/-- Point of `M₀` represented in `(w, v, u)`-coordinates. -/
@[ext]
structure WCoordM0 extends WCoordPoint where
  /-- Proof that the reconstructed pair `(λ, λ̄)` belongs to `M₀`. -/
  isInM0 : IsInM0 (wCoordToManifold toWCoordPoint)

/-- Projection from `WCoordM0` to `TodaM0`. -/
def wCoordM0ToManifoldM0 (pt : WCoordM0) : TodaM0 :=
  ⟨wCoordToManifold pt.toWCoordPoint, pt.isInM0⟩

/-- Canonical section from `TodaM0` to `WCoordM0` using `Complex.log` of `ū_{-1} ≠ 0`. -/
def manifoldM0ToWCoord (pt : TodaM0) : WCoordM0 where
  w := todaW pt.1
  v := laurentCoeff 0 (todaBarLambda pt.1)
  u := Complex.log (laurentCoeff (-1) (todaBarLambda pt.1))
  isInM0 := by rw [wCoordToManifold_of_exp_eq pt.1 (Complex.exp_log pt.2.1)]; exact pt.2

@[simp] theorem wCoordM0ToManifoldM0_manifoldM0ToWCoord (pt : TodaM0) :
    wCoordM0ToManifoldM0 (manifoldM0ToWCoord pt) = pt :=
  Subtype.ext (wCoordToManifold_of_exp_eq pt.1 (Complex.exp_log pt.2.1))

theorem derivW_nonvanishing (pt : WCoordM0) : IsNonvanishingOnCircle (derivCircle pt.w) := by
  rw [isNonvanishingOnCircle_iff]; simpa [CondT2, todaW_wCoordToManifold] using pt.isInM0.2.1

theorem coordZ_mul_derivW_nonvanishing (pt : WCoordM0) :
    IsNonvanishingOnCircle (coordZ * derivCircle pt.w) := by
  rw [isNonvanishingOnCircle_iff]; intro z hz; rw [evalCircle_mul, evalCircle_coordZ hz]
  exact mul_ne_zero (ne_zero_of_mem_unitCircle hz)
    (isNonvanishingOnCircle_iff.mp (derivW_nonvanishing pt) z hz)

theorem coordZ_sq_mul_derivW_nonvanishing (pt : WCoordM0) :
    IsNonvanishingOnCircle (coordZ ^ 2 * derivCircle pt.w) := by
  rw [isNonvanishingOnCircle_iff]; intro z hz
  rw [evalCircle_mul, evalCircle_pow _ _ hz, evalCircle_coordZ hz]
  exact mul_ne_zero (pow_ne_zero 2 (ne_zero_of_mem_unitCircle hz))
    (isNonvanishingOnCircle_iff.mp (derivW_nonvanishing pt) z hz)

/-- The curve `σ(z)` associated with `pt : WCoordM0`. -/
def wCoordSigma (pt : WCoordM0) : HolomorphicCircle :=
  todaSigma (wCoordToManifold pt.toWCoordPoint)
theorem wCoordSigma_def (pt : WCoordM0) :
    wCoordSigma pt = todaSigma (wCoordToManifold pt.toWCoordPoint) := (rfl)

/-- Tangent vector space `ℋ(S¹) ⊕ ℂ²` in `(w, v, u)`-coordinates. -/
abbrev TodaWTangent : Type := HolomorphicCircle × ℂ × ℂ

/-- Linear isomorphism `T_{λ̂} M = ℋ(D_∞) ⊕ z⁻¹ ℋ(D₀) ≃ₗ[ℂ] ℋ(S¹) ⊕ ℂ²` in `w`-coordinates. -/
def pairToWTangentEquiv (u : ℂ) : TodaTangent ≃ₗ[ℂ] TodaWTangent where
  toFun X := (X.1.1 + X.2.1, laurentCoeff 0 X.2.1, Complex.exp (-u) * laurentCoeff (-1) X.2.1)
  invFun W :=
    (⟨projLe 0 W.1 - algebraMap ℂ HolomorphicCircle W.2.1 - (Complex.exp u * W.2.2) • coordZInv,
      mem_holomorphicDInftySubmodule_iff.mpr fun k hk ↦ by
        simp [show ¬ k ≤ 0 by omega, hk.ne', show k ≠ -1 by omega]⟩,
     ⟨projGe 1 W.1 + algebraMap ℂ HolomorphicCircle W.2.1 + (Complex.exp u * W.2.2) • coordZInv,
      mem_poleD0Submodule_iff.mpr fun k hk ↦ by
        simp [show ¬ 1 ≤ k by omega, show k ≠ 0 by omega, show k ≠ -1 by omega]⟩)
  left_inv X := by
    have hexp : Complex.exp u * (Complex.exp (-u) * laurentCoeff (-1) X.2.1) =
        laurentCoeff (-1) X.2.1 := by
      rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
    refine Prod.ext (Subtype.ext (laurentCoeff_ext fun k ↦ ?_))
      (Subtype.ext (laurentCoeff_ext fun k ↦ ?_))
    · simp only [map_sub, map_add, map_smul, laurentCoeff_projLe, laurentCoeff_algebraMap,
        laurentCoeff_coordZInv, smul_eq_mul, hexp]
      by_cases hk : k ≤ 0
      · rcases lt_or_eq_of_le hk with hneg | rfl
        · rcases lt_or_eq_of_le (Int.le_sub_one_iff.mpr hneg) with hlt | rfl
          · simp [hk, show k ≠ 0 by omega, show k ≠ -1 by omega,
              (mem_poleD0Submodule_iff.mp X.2.2) k (by omega)]
          · simp
        · simp
      · simp [hk, show k ≠ 0 by omega, show k ≠ -1 by omega,
          (mem_holomorphicDInftySubmodule_iff.mp X.1.2) k (by omega)]
    · simp only [map_add, map_smul, laurentCoeff_projGe, laurentCoeff_algebraMap,
        laurentCoeff_coordZInv, smul_eq_mul, hexp]
      by_cases hk : 1 ≤ k
      · simp [hk, show k ≠ 0 by omega, show k ≠ -1 by omega,
          (mem_holomorphicDInftySubmodule_iff.mp X.1.2) k (by omega)]
      · rcases lt_or_eq_of_le (show k ≤ 0 by omega) with hneg | rfl
        · rcases lt_or_eq_of_le (Int.le_sub_one_iff.mpr hneg) with hlt | rfl
          · simp [hk, show k ≠ 0 by omega, show k ≠ -1 by omega,
              (mem_poleD0Submodule_iff.mp X.2.2) k (by omega)]
          · simp
        · simp
  right_inv W := by
    refine Prod.ext ?_ (Prod.ext (by simp) ?_)
    · dsimp
      have h := projGe_add_projLe_sub_one 1 W.1; simp only [sub_self] at h
      linear_combination h
    · dsimp
      simp only [map_add, map_smul, laurentCoeff_projGe, show ¬ (1 : ℤ) ≤ -1 by omega, ↓reduceIte,
        laurentCoeff_algebraMap, show (-1 : ℤ) ≠ 0 by omega, laurentCoeff_coordZInv, smul_eq_mul,
        mul_one, zero_add]
      rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
  map_add' _ _ := Prod.ext (by simp [add_add_add_comm]) (Prod.ext (by simp) (by simp [mul_add]))
  map_smul' _ _ := Prod.ext (by simp [smul_add]) (Prod.ext (by simp) (by simp [mul_left_comm]))

@[simp] theorem pairToWTangentEquiv_apply (u : ℂ) (X : TodaTangent) :
    pairToWTangentEquiv u X =
      (X.1.1 + X.2.1, laurentCoeff 0 X.2.1, Complex.exp (-u) * laurentCoeff (-1) X.2.1) := (rfl)
@[simp] theorem pairToWTangentEquiv_symm_fst (u : ℂ) (W : TodaWTangent) :
    ((pairToWTangentEquiv u).symm W).1.1 = projLe 0 W.1 - algebraMap ℂ HolomorphicCircle W.2.1 -
      (Complex.exp u * W.2.2) • coordZInv := (rfl)
@[simp] theorem pairToWTangentEquiv_symm_snd (u : ℂ) (W : TodaWTangent) :
    ((pairToWTangentEquiv u).symm W).2.1 = projGe 1 W.1 + algebraMap ℂ HolomorphicCircle W.2.1 +
      (Complex.exp u * W.2.2) • coordZInv := (rfl)

/-! ### §2.4 The metric `η`, cotangent space, representable subspace, and non-representability -/

/-- Symmetric non-degenerate metric `η` on `TodaWTangent`. -/
def todaMetric (pt : WCoordM0) : TodaWTangent →ₗ[ℂ] TodaWTangent →ₗ[ℂ] ℂ where
  toFun X :=
    { toFun := fun Y ↦ circleInt (divCircle (X.1 * Y.1) (coordZ ^ 2 * derivCircle pt.w)) +
        X.2.1 * Y.2.2 + X.2.2 * Y.2.1
      map_add' := fun _ _ ↦ by
        rw [Prod.fst_add, mul_add, add_divCircle, map_add, Prod.snd_add, Prod.fst_add,
          Prod.snd_add]; ring
      map_smul' := fun _ _ ↦ by
        rw [RingHom.id_apply, Prod.smul_fst, mul_smul_comm, smul_divCircle, map_smul,
          Prod.smul_snd, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_eq_mul, smul_eq_mul,
          smul_eq_mul]; ring }
  map_add' _ _ := LinearMap.ext fun _ ↦ by dsimp; rw [add_mul, add_divCircle, map_add]; ring
  map_smul' _ _ := LinearMap.ext fun _ ↦ by
    dsimp [smul_eq_mul]; rw [smul_mul_assoc, smul_divCircle, map_smul, smul_eq_mul]; ring

@[simp] theorem todaMetric_apply (pt : WCoordM0) (X Y : TodaWTangent) :
    todaMetric pt X Y = circleInt (divCircle (X.1 * Y.1) (coordZ ^ 2 * derivCircle pt.w)) +
      X.2.1 * Y.2.2 + X.2.2 * Y.2.1 := (rfl)

/-- Symmetry of the metric `η`. -/
theorem todaMetric_symm (pt : WCoordM0) (X Y : TodaWTangent) :
    todaMetric pt X Y = todaMetric pt Y X := by
  simp only [todaMetric_apply, mul_comm X.1 Y.1]; ring

/-- Non-degeneracy of the metric `η` on `TodaWTangent`. -/
theorem todaMetric_nondegenerate (pt : WCoordM0) {X : TodaWTangent}
    (h : ∀ Y, todaMetric pt X Y = 0) : X = 0 := by
  have hxu : X.2.2 = 0 := by simpa [todaMetric_apply] using h (0, 1, 0)
  have hxv : X.2.1 = 0 := by simpa [todaMetric_apply] using h (0, 0, 1)
  have hx1 : X.1 = 0 := laurentCoeff_ext fun k ↦ by
    have hk := h (coordZPow (-k + 1) * derivCircle pt.w, 0, 0)
    simp only [todaMetric_apply, mul_zero, add_zero] at hk
    have hdiv : divCircle (X.1 * (coordZPow (-k + 1) * derivCircle pt.w))
        (coordZ ^ 2 * derivCircle pt.w) = coordZPow (-k - 1) * X.1 :=
      evalCircle_ext fun z hz ↦ by
        have hz0 : z ≠ 0 := ne_zero_of_mem_unitCircle hz
        have hw0 := isNonvanishingOnCircle_iff.mp (derivW_nonvanishing pt) z hz
        rw [evalCircle_divCircle _ (coordZ_sq_mul_derivW_nonvanishing pt) hz]
        simp only [evalCircle_mul, evalCircle_coordZPow _ hz, evalCircle_pow _ _ hz,
          evalCircle_coordZ hz]
        calc
          evalCircle X.1 z * (z ^ (-k + 1) * evalCircle (derivCircle pt.w) z) /
              (z ^ 2 * evalCircle (derivCircle pt.w) z)
            = (evalCircle X.1 z * z ^ (-k + 1) / z ^ 2) *
                (evalCircle (derivCircle pt.w) z / evalCircle (derivCircle pt.w) z) := by ring
          _ = z ^ (-k + 1) * z ^ (-2 : ℤ) * evalCircle X.1 z := by
            rw [div_self hw0, mul_one, zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl,
              zpow_natCast, div_eq_mul_inv]; ring
          _ = z ^ (-k - 1) * evalCircle X.1 z := by rw [← zpow_add₀ hz0]; congr 2; omega
    rw [hdiv, circleInt_eq_laurentCoeff_neg_one, laurentCoeff_coordZPow_mul,
      show -1 - (-k - 1) = k by omega] at hk
    rw [map_zero]; exact hk
  exact Prod.ext hx1 (Prod.ext hxv hxu)

/-- Algebraic cotangent space `T*_{λ̂} M = (TodaWTangent)^*`. -/
abbrev TodaCotangent : Type := Module.Dual ℂ TodaWTangent

/-- Metric-induced embedding `η_* : TodaWTangent →ₗ[ℂ] TodaCotangent`. -/
def metricToCotangent (pt : WCoordM0) : TodaWTangent →ₗ[ℂ] TodaCotangent := todaMetric pt
theorem metricToCotangent_def (pt : WCoordM0) : metricToCotangent pt = todaMetric pt := (rfl)
@[simp] theorem metricToCotangent_apply (pt : WCoordM0) (X Y : TodaWTangent) :
    metricToCotangent pt X Y = circleInt (divCircle (X.1 * Y.1) (coordZ ^ 2 * derivCircle pt.w)) +
      X.2.1 * Y.2.2 + X.2.2 * Y.2.1 := (rfl)

/-- Injectivity of `η_* : TodaWTangent →ₗ[ℂ] TodaCotangent`. -/
theorem metricToCotangent_injective (pt : WCoordM0) :
    Function.Injective (metricToCotangent pt) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  exact fun _ hX ↦ todaMetric_nondegenerate pt fun Y ↦ LinearMap.congr_fun hX Y

/-- The subspace `T*_{λ̂} M^{\mathrm{rep}}` of representable cotangent vectors. -/
def representableCotangent (pt : WCoordM0) : Submodule ℂ TodaCotangent :=
  LinearMap.range (metricToCotangent pt)
theorem representableCotangent_def (pt : WCoordM0) :
    representableCotangent pt = LinearMap.range (metricToCotangent pt) := (rfl)
@[simp] theorem mem_representableCotangent_iff {pt : WCoordM0} {ξ : TodaCotangent} :
    ξ ∈ representableCotangent pt ↔ ∃ X : TodaWTangent, metricToCotangent pt X = ξ := Iff.rfl

/-- Combined superpotential `λ_σ(z) = σ λ̄(z) + (σ - 1) λ(z)` in `HolomorphicCircle`. -/
def lambdaSigma (pt : WCoordM0) (σ : ℂ) : HolomorphicCircle :=
  σ • wCoordBarLambda pt.toWCoordPoint + (σ - 1) • wCoordLambda pt.toWCoordPoint
theorem lambdaSigma_def (pt : WCoordM0) (σ : ℂ) :
    lambdaSigma pt σ =
      σ • wCoordBarLambda pt.toWCoordPoint + (σ - 1) • wCoordLambda pt.toWCoordPoint := (rfl)

theorem lambdaSigma_eq (pt : WCoordM0) (σ : ℂ) :
    lambdaSigma pt σ = (σ - 1) • pt.w + projGe 1 pt.w - coordZ +
      algebraMap ℂ HolomorphicCircle pt.v + Complex.exp pt.u • coordZInv := by
  have h : projLe 0 pt.w = pt.w - projGe 1 pt.w := by
    have hp := projGe_add_projLe_sub_one 1 pt.w; simp only [sub_self] at hp
    exact eq_sub_of_add_eq' hp
  refine evalCircle_ext fun z hz ↦ ?_
  simp only [lambdaSigma, wCoordBarLambda, wCoordLambda, h, evalCircle_add, evalCircle_sub,
    evalCircle_smul, evalCircle_algebraMap _ hz]
  ring

/-- Evaluation differential `dλ(z)` on `TodaWTangent` for `1 ≤ ‖z‖`. -/
def dLambda (u : ℂ) (z : ℂ) (hz : 1 ≤ ‖z‖) : TodaCotangent :=
  (evalHolomorphicDInfty z hz).comp
    ((LinearMap.fst ℂ holomorphicDInftySubmodule poleD0Submodule).comp
      (pairToWTangentEquiv u).symm.toLinearMap)
@[simp] theorem dLambda_apply (u : ℂ) (z : ℂ) (hz : 1 ≤ ‖z‖) (X : TodaWTangent) :
    dLambda u z hz X = evalHolomorphicDInfty z hz ((pairToWTangentEquiv u).symm X).1 := (rfl)

/-- Evaluation differential `dλ̄(z)` on `TodaWTangent` for `z ≠ 0 ∧ ‖z‖ ≤ 1`. -/
def dBarLambda (u : ℂ) (z : ℂ) (hz : z ≠ 0 ∧ ‖z‖ ≤ 1) : TodaCotangent :=
  (evalPoleD0 z hz).comp
    ((LinearMap.snd ℂ holomorphicDInftySubmodule poleD0Submodule).comp
      (pairToWTangentEquiv u).symm.toLinearMap)
@[simp] theorem dBarLambda_apply (u : ℂ) (z : ℂ) (hz : z ≠ 0 ∧ ‖z‖ ≤ 1) (X : TodaWTangent) :
    dBarLambda u z hz X = evalPoleD0 z hz ((pairToWTangentEquiv u).symm X).2 := (rfl)

/-- Combined evaluation differential `dλ_σ(p) = (σ - 1) dλ(p) + σ dλ̄(p)` for `p ∈ unitCircle`. -/
def dLambdaSigma (u : ℂ) (σ : ℂ) (p : ℂ) (hp : p ∈ unitCircle) : TodaCotangent :=
  (σ - 1) • dLambda u p (mem_unitCircle_iff.mp hp).ge +
    σ • dBarLambda u p ⟨ne_zero_of_mem_unitCircle hp, (mem_unitCircle_iff.mp hp).le⟩
theorem dLambdaSigma_def (u : ℂ) (σ : ℂ) (p : ℂ) (hp : p ∈ unitCircle) :
    dLambdaSigma u σ p hp = (σ - 1) • dLambda u p (mem_unitCircle_iff.mp hp).ge +
      σ • dBarLambda u p ⟨ne_zero_of_mem_unitCircle hp, (mem_unitCircle_iff.mp hp).le⟩ := (rfl)

@[simp] theorem dLambdaSigma_apply (u : ℂ) (σ : ℂ) (p : ℂ) (hp : p ∈ unitCircle)
    (X : TodaWTangent) :
    dLambdaSigma u σ p hp X = (σ - 1) * evalCircle X.1 p + evalCircle (projGe 1 X.1) p +
      X.2.1 + (Complex.exp u / p) * X.2.2 := by
  rw [dLambdaSigma_def, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    dLambda_apply, dBarLambda_apply, evalHolomorphicDInfty_apply, evalPoleD0_apply,
    evalSimplePoleDInftyFun_eq_evalCircle _ hp, evalPoleD0Fun_eq_evalCircle _ hp,
    pairToWTangentEquiv_symm_fst, pairToWTangentEquiv_symm_snd]
  have hproj : evalCircle (projLe 0 X.1) p = evalCircle X.1 p - evalCircle (projGe 1 X.1) p := by
    have h := congrArg (fun f ↦ evalCircle f p) (projGe_add_projLe_sub_one 1 X.1)
    simp only [sub_self, evalCircle_add] at h
    linear_combination h
  simp only [smul_eq_mul, evalCircle_sub, evalCircle_add, evalCircle_algebraMap _ hp,
    evalCircle_smul, evalCircle_coordZInv hp, hproj, div_eq_mul_inv]
  ring

theorem dLambda_unitCircle_eq (u : ℂ) {p : ℂ} {hz1 : 1 ≤ ‖p‖} (hp : p ∈ unitCircle) :
    dLambda u p hz1 = -dLambdaSigma u 0 p hp :=
  LinearMap.ext fun X ↦ by
    rw [dLambdaSigma_def, zero_sub, neg_one_smul, zero_smul, add_zero, LinearMap.neg_apply,
      LinearMap.neg_apply, neg_neg]

theorem dBarLambda_unitCircle_eq (u : ℂ) {p : ℂ} {hz1 : p ≠ 0 ∧ ‖p‖ ≤ 1} (hp : p ∈ unitCircle) :
    dBarLambda u p hz1 = dLambdaSigma u 1 p hp :=
  LinearMap.ext fun X ↦ by rw [dLambdaSigma_def, sub_self, zero_smul, one_smul, zero_add]

/-- Canonical-coordinate differential `du_p := dλ_{σ(p)}(p)` for `p ∈ unitCircle`. -/
def dCanonicalCoord (pt : WCoordM0) (p : ℂ) (hp : p ∈ unitCircle) : TodaCotangent :=
  dLambdaSigma pt.u (evalCircle (wCoordSigma pt) p) p hp
theorem dCanonicalCoord_def (pt : WCoordM0) (p : ℂ) (hp : p ∈ unitCircle) :
    dCanonicalCoord pt p hp = dLambdaSigma pt.u (evalCircle (wCoordSigma pt) p) p hp := (rfl)

@[simp] theorem dCanonicalCoord_apply (pt : WCoordM0) (p : ℂ) (hp : p ∈ unitCircle)
    (X : TodaWTangent) :
    dCanonicalCoord pt p hp X =
      (evalCircle (wCoordSigma pt) p - 1) * evalCircle X.1 p + evalCircle (projGe 1 X.1) p +
        X.2.1 + (Complex.exp pt.u / p) * X.2.2 :=
  dLambdaSigma_apply _ _ _ hp X

/-- Coordinate differential `dv` on `TodaWTangent`. -/
def dCoordV : TodaCotangent :=
  (LinearMap.fst ℂ ℂ ℂ).comp (LinearMap.snd ℂ HolomorphicCircle (ℂ × ℂ))
/-- Coordinate differential `du` on `TodaWTangent`. -/
def dCoordU : TodaCotangent :=
  (LinearMap.snd ℂ ℂ ℂ).comp (LinearMap.snd ℂ HolomorphicCircle (ℂ × ℂ))
@[simp] theorem dCoordV_apply (X : TodaWTangent) : dCoordV X = X.2.1 := (rfl)
@[simp] theorem dCoordU_apply (X : TodaWTangent) : dCoordU X = X.2.2 := (rfl)

/-- For every `σ ∈ ℂ` and `p ∈ unitCircle`, `dLambdaSigma pt.u σ p hp` is not representable via
`η_*`. -/
theorem dLambdaSigma_notMem_representableCotangent (pt : WCoordM0) (σ : ℂ) {p : ℂ}
    (hp : p ∈ unitCircle) : dLambdaSigma pt.u σ p hp ∉ representableCotangent pt := by
  rintro ⟨A, hA⟩
  let B : HolomorphicCircle := divCircle A.1 (coordZ * derivCircle pt.w)
  have hcoeff : ∀ k : ℤ, laurentCoeff (-k) B =
      (σ - 1) * p ^ k + evalCircle (projGe 1 (coordZPow k)) p := fun k ↦ by
    have hk := LinearMap.congr_fun hA (coordZPow k, 0, 0)
    simp only [metricToCotangent_apply, dLambdaSigma_apply, evalCircle_coordZPow _ hp, mul_zero,
      add_zero] at hk
    have hdiv : divCircle (A.1 * coordZPow k) (coordZ ^ 2 * derivCircle pt.w) =
        coordZPow (k - 1) * B :=
      evalCircle_ext fun z hz ↦ by
        have hz0 : z ≠ 0 := ne_zero_of_mem_unitCircle hz
        simp only [B, evalCircle_divCircle _ (coordZ_sq_mul_derivW_nonvanishing pt) hz,
          evalCircle_divCircle _ (coordZ_mul_derivW_nonvanishing pt) hz, evalCircle_mul,
          evalCircle_coordZPow _ hz, evalCircle_pow _ _ hz, evalCircle_coordZ hz]
        have hpow : z ^ k = z * z ^ (k - 1) := by
          conv_lhs => rw [show k = 1 + (k - 1) by omega, zpow_add₀ hz0, zpow_one]
        rw [hpow]
        calc
          evalCircle A.1 z * (z * z ^ (k - 1)) / (z ^ 2 * evalCircle (derivCircle pt.w) z)
            = z ^ (k - 1) * (z * z⁻¹) * (evalCircle A.1 z * z⁻¹ /
                evalCircle (derivCircle pt.w) z) := by
              rw [sq, div_eq_mul_inv, mul_inv, mul_inv]; ring
          _ = z ^ (k - 1) * (evalCircle A.1 z / (z * evalCircle (derivCircle pt.w) z)) := by
            rw [mul_inv_cancel₀ hz0, mul_one, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
    rwa [hdiv, circleInt_eq_laurentCoeff_neg_one, laurentCoeff_coordZPow_mul,
      show -1 - (k - 1) = -k by omega] at hk
  obtain ⟨_, R, _, _, _, hr1, hR1, _, hser⟩ := exists_annulus_hasLaurentSeries B
  have hR1' : ENNReal.ofReal 1 < ENNReal.ofReal R :=
    (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hR1)).mpr hR1
  have hp_norm : ‖p‖ = 1 := mem_unitCircle_iff.mp hp
  have hσ1 : σ = 1 := by
    have hsum := hser.summable_norm_mul_pow hr1 hR1'
    have hconst : (fun n : ℕ ↦ ‖laurentCoeff (n : ℤ) B‖ * (1 : ℝ) ^ n) = fun _ ↦ ‖σ - 1‖ := by
      funext n
      have hc := hcoeff (-(n : ℤ))
      have hp0 : projGe 1 (coordZPow (-(n : ℤ))) = 0 := laurentCoeff_ext fun m ↦ by
        simp only [laurentCoeff_projGe, laurentCoeff_coordZPow, map_zero]
        split_ifs <;> first | omega | rfl
      rw [neg_neg, hp0, evalCircle_zero, add_zero] at hc
      rw [hc, one_pow, mul_one, norm_mul, norm_zpow, hp_norm, one_zpow, mul_one]
    rw [hconst] at hsum
    exact sub_eq_zero.mp (norm_eq_zero.mp
      (tendsto_nhds_unique tendsto_const_nhds hsum.tendsto_atTop_zero))
  have hσ0 : σ = 0 := by
    have hsum := hser.summable_norm_mul_zpow_neg_add_one hr1 hR1'
    have hconst : (fun n : ℕ ↦
        ‖laurentCoeff (-((n : ℤ) + 1)) B‖ * (1 : ℝ) ^ (-((n : ℤ) + 1))) = fun _ ↦ ‖σ‖ := by
      funext n
      have hc := hcoeff ((n : ℤ) + 1)
      have hp1 : projGe 1 (coordZPow ((n : ℤ) + 1)) = coordZPow ((n : ℤ) + 1) :=
        laurentCoeff_ext fun m ↦ by
          simp only [laurentCoeff_projGe, laurentCoeff_coordZPow]
          split_ifs <;> first | omega | rfl
      rw [hp1, evalCircle_coordZPow _ hp,
        show (σ - 1) * p ^ ((n : ℤ) + 1) + p ^ ((n : ℤ) + 1) = σ * p ^ ((n : ℤ) + 1) by ring]
        at hc
      rw [hc, one_zpow, mul_one, norm_mul, norm_zpow, hp_norm, one_zpow, mul_one]
    rw [hconst] at hsum
    exact norm_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hsum.tendsto_atTop_zero)
  exact one_ne_zero (hσ1.symm.trans hσ0)

/-- Non-representability of `dλ(p)` for `p ∈ unitCircle`. -/
theorem dLambda_notMem_representableCotangent (pt : WCoordM0) {p : ℂ} {hz1 : 1 ≤ ‖p‖}
    (hp : p ∈ unitCircle) : dLambda pt.u p hz1 ∉ representableCotangent pt := by
  rw [dLambda_unitCircle_eq pt.u hp, Submodule.neg_mem_iff]
  exact dLambdaSigma_notMem_representableCotangent pt 0 hp

/-- Non-representability of `dλ̄(p)` for `p ∈ unitCircle`. -/
theorem dBarLambda_notMem_representableCotangent (pt : WCoordM0) {p : ℂ}
    {hz1 : p ≠ 0 ∧ ‖p‖ ≤ 1} (hp : p ∈ unitCircle) :
    dBarLambda pt.u p hz1 ∉ representableCotangent pt := by
  rw [dBarLambda_unitCircle_eq pt.u hp]
  exact dLambdaSigma_notMem_representableCotangent pt 1 hp

/-- Non-representability of `du_p` for `p ∈ unitCircle`. -/
theorem dCanonicalCoord_notMem_representableCotangent (pt : WCoordM0) {p : ℂ}
    (hp : p ∈ unitCircle) : dCanonicalCoord pt p hp ∉ representableCotangent pt :=
  dLambdaSigma_notMem_representableCotangent pt _ hp

/-! ### §2.5–2.7 Tangent multiplication, unit `e`, Euler field `E`, `𝒰`, `𝒱`, and special point -/

private def todaMulFst (pt : WCoordM0) (X Y : TodaWTangent) : HolomorphicCircle :=
  let zw' := coordZ * derivCircle pt.w
  let qY := divCircle Y.1 zw'
  X.1 * (projGe 1 Y.1 - projGe 1 zw' * qY + divCircle Y.1 (derivCircle pt.w) +
      (Complex.exp pt.u • coordZInv) * (qY + algebraMap ℂ HolomorphicCircle Y.2.2) +
      algebraMap ℂ HolomorphicCircle Y.2.1) +
    zw' * (projLe (-1) (projGe 1 X.1 * qY) - projGe 0 (projLe 0 X.1 * qY) +
      ((Complex.exp pt.u * X.2.2) • coordZInv) * (qY + algebraMap ℂ HolomorphicCircle Y.2.2) +
      X.2.1 • qY)

private def todaMulV (pt : WCoordM0) (X Y : TodaWTangent) : ℂ :=
  let zw' := coordZ * derivCircle pt.w
  let qY := divCircle Y.1 zw'
  laurentCoeff 1 (Complex.exp pt.u • ((X.1 + X.2.2 • zw') *
      (qY + algebraMap ℂ HolomorphicCircle Y.2.2))) -
    Complex.exp pt.u * X.2.2 * Y.2.2 + X.2.1 * Y.2.1

private def todaMulU (pt : WCoordM0) (X Y : TodaWTangent) : ℂ :=
  laurentCoeff 0 (X.1 * divCircle Y.1 (coordZ * derivCircle pt.w)) + X.2.2 * Y.2.1 + X.2.1 * Y.2.2

private def todaMulRight (pt : WCoordM0) (X : TodaWTangent) :
    TodaWTangent →ₗ[ℂ] TodaWTangent where
  toFun Y := (todaMulFst pt X Y, todaMulV pt X Y, todaMulU pt X Y)
  map_add' _ _ := Prod.ext
    (by simp only [todaMulFst, Prod.fst_add, Prod.snd_add, map_add, add_divCircle, mul_add,
          smul_add]; ring)
    (Prod.ext
      (by simp only [todaMulV, Prod.fst_add, Prod.snd_add, map_add, add_divCircle, mul_add,
            smul_add]; ring)
      (by simp only [todaMulU, Prod.fst_add, Prod.snd_add, add_divCircle, mul_add, map_add]
          ring))
  map_smul' c Y := Prod.ext
    (evalCircle_ext fun z hz ↦ by
      simp only [todaMulFst, RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        smul_divCircle, mul_smul_comm, map_smul, evalCircle_add, evalCircle_sub, evalCircle_mul,
        evalCircle_smul, evalCircle_algebraMap _ hz]; ring)
    (Prod.ext
      (by
        dsimp only [todaMulV, RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        have h1 : Complex.exp pt.u • ((X.1 + X.2.2 • (coordZ * derivCircle pt.w)) *
            (divCircle (c • Y.1) (coordZ * derivCircle pt.w) +
              algebraMap ℂ HolomorphicCircle (c * Y.2.2))) =
          c • (Complex.exp pt.u • ((X.1 + X.2.2 • (coordZ * derivCircle pt.w)) *
            (divCircle Y.1 (coordZ * derivCircle pt.w) +
              algebraMap ℂ HolomorphicCircle Y.2.2))) :=
          evalCircle_ext fun z hz ↦ by
            simp only [smul_divCircle, evalCircle_smul, evalCircle_mul, evalCircle_add,
              evalCircle_algebraMap _ hz]; ring
        rw [h1, map_smul, smul_eq_mul]; ring)
      (by simp only [todaMulU, RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, smul_divCircle,
            mul_smul_comm, map_smul, smul_eq_mul]; ring))

@[simp] private lemma todaMulRight_apply (pt : WCoordM0) (X Y : TodaWTangent) :
    todaMulRight pt X Y = (todaMulFst pt X Y, todaMulV pt X Y, todaMulU pt X Y) := (rfl)

/-- Tangent-space multiplication `X · Y` on `TodaWTangent`. -/
def todaMul (pt : WCoordM0) : TodaWTangent →ₗ[ℂ] TodaWTangent →ₗ[ℂ] TodaWTangent where
  toFun := todaMulRight pt
  map_add' _ _ := LinearMap.ext fun _ ↦ Prod.ext
    (evalCircle_ext fun z hz ↦ by
      simp only [LinearMap.add_apply, todaMulRight_apply, Prod.fst_add, Prod.snd_add, todaMulFst,
        map_add, add_mul, evalCircle_add, evalCircle_sub, evalCircle_mul, evalCircle_smul,
        evalCircle_algebraMap _ hz]; ring)
    (Prod.ext
      (by simp only [LinearMap.add_apply, todaMulRight_apply, Prod.snd_add, Prod.fst_add,
            todaMulV, add_smul, add_mul, smul_add, map_add]; ring)
      (by simp only [LinearMap.add_apply, todaMulRight_apply, Prod.snd_add, Prod.fst_add,
            todaMulU, add_mul, map_add]; ring))
  map_smul' c X := LinearMap.ext fun Y ↦ Prod.ext
    (evalCircle_ext fun z hz ↦ by
      simp only [LinearMap.smul_apply, todaMulRight_apply, RingHom.id_apply, Prod.smul_fst,
        Prod.smul_snd, smul_eq_mul, todaMulFst, smul_mul_assoc, map_smul, evalCircle_add,
        evalCircle_sub, evalCircle_mul, evalCircle_smul, evalCircle_algebraMap _ hz]; ring)
    (Prod.ext
      (by
        have h1 : Complex.exp pt.u • ((c • X.1 + (c * X.2.2) • (coordZ * derivCircle pt.w)) *
            (divCircle Y.1 (coordZ * derivCircle pt.w) +
              algebraMap ℂ HolomorphicCircle Y.2.2)) =
          c • (Complex.exp pt.u • ((X.1 + X.2.2 • (coordZ * derivCircle pt.w)) *
            (divCircle Y.1 (coordZ * derivCircle pt.w) +
              algebraMap ℂ HolomorphicCircle Y.2.2))) :=
          evalCircle_ext fun z hz ↦ by
            simp only [evalCircle_smul, evalCircle_mul, evalCircle_add,
              evalCircle_algebraMap _ hz]; ring
        simp only [LinearMap.smul_apply, todaMulRight_apply, RingHom.id_apply, Prod.smul_fst,
          Prod.smul_snd, smul_eq_mul, todaMulV, h1, map_smul]
        ring)
      (by simp only [LinearMap.smul_apply, todaMulRight_apply, RingHom.id_apply, Prod.smul_fst,
            Prod.smul_snd, todaMulU, smul_mul_assoc, map_smul, smul_eq_mul]; ring))

theorem todaMul_apply (pt : WCoordM0) (X Y : TodaWTangent) :
    todaMul pt X Y =
      let zw' := coordZ * derivCircle pt.w
      let qY := divCircle Y.1 zw'
      (X.1 * (projGe 1 Y.1 - projGe 1 zw' * qY + divCircle Y.1 (derivCircle pt.w) +
          (Complex.exp pt.u • coordZInv) * (qY + algebraMap ℂ HolomorphicCircle Y.2.2) +
          algebraMap ℂ HolomorphicCircle Y.2.1) +
        zw' * (projLe (-1) (projGe 1 X.1 * qY) - projGe 0 (projLe 0 X.1 * qY) +
          ((Complex.exp pt.u * X.2.2) • coordZInv) *
            (qY + algebraMap ℂ HolomorphicCircle Y.2.2) + X.2.1 • qY),
       laurentCoeff 1 (Complex.exp pt.u • ((X.1 + X.2.2 • zw') *
          (qY + algebraMap ℂ HolomorphicCircle Y.2.2))) -
        Complex.exp pt.u * X.2.2 * Y.2.2 + X.2.1 * Y.2.1,
       laurentCoeff 0 (X.1 * qY) + X.2.2 * Y.2.1 + X.2.1 * Y.2.2) := (rfl)

/-- Unit vector field `e = (0, 1, 0)` on `TodaWTangent`. -/
def todaUnit : TodaWTangent := (0, 1, 0)
theorem todaUnit_def : todaUnit = (0, 1, 0) := (rfl)

/-- Under `pairToWTangentEquiv u`, the pair `(-1, 1)` maps to `todaUnit = (0, 1, 0)`. -/
theorem pairToWTangentEquiv_neg_one_one (u : ℂ) :
    pairToWTangentEquiv u (-1, 1) = todaUnit := by simp [todaUnit]

@[simp] theorem todaUnit_todaMul (pt : WCoordM0) (Y : TodaWTangent) :
    todaMul pt todaUnit Y = Y := by
  rw [todaMul_apply, todaUnit_def]; dsimp
  simp only [zero_mul, mul_zero, smul_zero, map_zero, sub_zero, zero_smul, add_zero, zero_add,
    one_smul, one_mul]
  rw [mul_divCircle_cancel Y.1 (coordZ_mul_derivW_nonvanishing pt)]

@[simp] theorem todaMul_todaUnit (pt : WCoordM0) (X : TodaWTangent) :
    todaMul pt X todaUnit = X := by rw [todaMul_apply, todaUnit_def]; dsimp; simp

theorem metricToCotangent_todaUnit (pt : WCoordM0) :
    metricToCotangent pt todaUnit = dCoordU := LinearMap.ext fun _ ↦ by simp [todaUnit]

/-- Euler vector field `E = (w(z) - z w'(z), v, 2)` in `w`-coordinates. -/
def eulerField (pt : WCoordM0) : TodaWTangent := (pt.w - coordZ * derivCircle pt.w, pt.v, 2)
theorem eulerField_def (pt : WCoordM0) :
    eulerField pt = (pt.w - coordZ * derivCircle pt.w, pt.v, 2) := (rfl)

/-- Euler vector field `(λ(z) - z λ'(z), λ̄(z) - z λ̄'(z))` in `TodaTangent`. -/
def eulerFieldPair (pt : WCoordM0) : TodaTangent :=
  (⟨wCoordLambda pt.toWCoordPoint - coordZ * derivCircle (wCoordLambda pt.toWCoordPoint),
    mem_holomorphicDInftySubmodule_iff.mpr fun k hk ↦ by
      rw [map_sub, laurentCoeff_coordZ_mul_derivCircle]
      rcases eq_or_lt_of_le (Int.add_one_le_iff.mpr hk) with rfl | hgt
      · have h1 := laurentCoeff_one_todaLambda (wCoordToManifold pt.toWCoordPoint)
        rw [todaLambda_wCoordToManifold] at h1; simp [h1]
      · rw [(mem_simplePoleDInftySubmodule_iff.mp
          (wCoordLambda_mem_simplePoleDInfty pt.toWCoordPoint)) k hgt, mul_zero, sub_zero]⟩,
   ⟨wCoordBarLambda pt.toWCoordPoint - coordZ * derivCircle (wCoordBarLambda pt.toWCoordPoint),
    mem_poleD0Submodule_iff.mpr fun k hk ↦ by
      rw [map_sub, laurentCoeff_coordZ_mul_derivCircle,
        (mem_poleD0Submodule_iff.mp (wCoordBarLambda_mem_poleD0 pt.toWCoordPoint)) k hk, mul_zero,
        sub_zero]⟩)

/-- Equivalence between the pair and `w`-coordinate forms of the Euler vector field. -/
theorem pairToWTangentEquiv_eulerFieldPair (pt : WCoordM0) :
    pairToWTangentEquiv pt.u (eulerFieldPair pt) = eulerField pt := by
  rw [pairToWTangentEquiv_apply, eulerField_def, eulerFieldPair]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · dsimp
    have hw : wCoordLambda pt.toWCoordPoint + wCoordBarLambda pt.toWCoordPoint = pt.w :=
      todaW_wCoordToManifold pt.toWCoordPoint
    calc
      (wCoordLambda pt.toWCoordPoint - coordZ * derivCircle (wCoordLambda pt.toWCoordPoint)) +
          (wCoordBarLambda pt.toWCoordPoint -
            coordZ * derivCircle (wCoordBarLambda pt.toWCoordPoint))
        = (wCoordLambda pt.toWCoordPoint + wCoordBarLambda pt.toWCoordPoint) -
            coordZ * (derivCircle (wCoordLambda pt.toWCoordPoint) +
              derivCircle (wCoordBarLambda pt.toWCoordPoint)) := by ring
      _ = pt.w - coordZ * derivCircle pt.w := by rw [← map_add, hw]
  · dsimp; rw [map_sub, laurentCoeff_coordZ_mul_derivCircle]; simp
  · dsimp; rw [map_sub, laurentCoeff_coordZ_mul_derivCircle, laurentCoeff_neg_one_wCoordBarLambda]
    push_cast
    calc
      Complex.exp (-pt.u) * (Complex.exp pt.u - -1 * Complex.exp pt.u)
        = 2 * (Complex.exp (-pt.u) * Complex.exp pt.u) := by ring
      _ = 2 := by rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]

/-- Multiplication operator `𝒰(X) := E · X` on `TodaWTangent`. -/
def opU (pt : WCoordM0) : TodaWTangent →ₗ[ℂ] TodaWTangent := todaMul pt (eulerField pt)
theorem opU_def (pt : WCoordM0) : opU pt = todaMul pt (eulerField pt) := (rfl)

/-- Explicit formula for `𝒰(X)` in `(w, v, u)`-coordinates. -/
theorem opU_eq_explicit (pt : WCoordM0) (X : TodaWTangent) :
    opU pt X =
      let zw' := coordZ * derivCircle pt.w
      let qX := divCircle X.1 zw'
      ((pt.w - zw') * (projGe 1 X.1 - projGe 1 zw' * qX + divCircle X.1 (derivCircle pt.w) +
          (Complex.exp pt.u • coordZInv) * (qX + algebraMap ℂ HolomorphicCircle X.2.2) +
          algebraMap ℂ HolomorphicCircle X.2.1) +
        zw' * (projLe (-1) (projGe 1 (pt.w - zw') * qX) -
          projGe 0 (projLe 0 (pt.w - zw') * qX) +
          ((2 * Complex.exp pt.u) • coordZInv) *
            (qX + algebraMap ℂ HolomorphicCircle X.2.2) + pt.v • qX),
       laurentCoeff 1 (Complex.exp pt.u • ((pt.w + zw') *
          (qX + algebraMap ℂ HolomorphicCircle X.2.2))) -
        2 * Complex.exp pt.u * X.2.2 + pt.v * X.2.1,
       laurentCoeff 0 ((pt.w - zw') * qX) + 2 * X.2.1 + pt.v * X.2.2) := by
  rw [opU, todaMul_apply, eulerField_def]
  refine Prod.ext (by dsimp; congr 3; rw [mul_comm (Complex.exp pt.u) 2]) (Prod.ext ?_ (by dsimp))
  dsimp
  have hsum : pt.w - coordZ * derivCircle pt.w + (2 : ℂ) • (coordZ * derivCircle pt.w) =
      pt.w + coordZ * derivCircle pt.w :=
    evalCircle_ext fun _ _ ↦ by simp only [evalCircle_add, evalCircle_sub, evalCircle_smul]; ring
  rw [hsum]; ring

/-- Grading operator `𝒱` on `TodaWTangent`. -/
def opV (pt : WCoordM0) : TodaWTangent →ₗ[ℂ] TodaWTangent where
  toFun X :=
    (-(2⁻¹ : ℂ) • X.1 + coordZ * derivCircle (X.1 * divCircle pt.w (coordZ * derivCircle pt.w)),
     -(X.2.1 / 2), X.2.2 / 2)
  map_add' _ _ := Prod.ext
    (by simp only [Prod.fst_add, smul_add, add_mul, map_add, mul_add]; abel)
    (Prod.ext (by dsimp; ring) (by dsimp; ring))
  map_smul' c X := Prod.ext
    (by simp only [RingHom.id_apply, Prod.smul_fst, smul_comm (-(2⁻¹ : ℂ)) c, smul_mul_assoc,
          derivCircle.map_smul, mul_smul_comm, smul_add])
    (Prod.ext (by dsimp [smul_eq_mul]; ring) (by dsimp [smul_eq_mul]; ring))

@[simp] theorem opV_apply (pt : WCoordM0) (X : TodaWTangent) :
    opV pt X =
      (-(2⁻¹ : ℂ) • X.1 + coordZ * derivCircle (X.1 * divCircle pt.w (coordZ * derivCircle pt.w)),
       -(X.2.1 / 2), X.2.2 / 2) := (rfl)

/-- Special coordinate triple `λ̂₀ = (z, v, u)`. -/
def specialPointWCoord (v u : ℂ) : WCoordPoint := ⟨coordZ, v, u⟩
/-- Special point `(λ₀, λ̄₀) ∈ TodaManifold` associated with `(z, v, u)`. -/
def specialPointPair (v u : ℂ) : TodaManifold := wCoordToManifold (specialPointWCoord v u)

@[simp] theorem todaLambda_specialPointPair (v u : ℂ) :
    todaLambda (specialPointPair v u) =
      coordZ - algebraMap ℂ HolomorphicCircle v - Complex.exp u • coordZInv := by
  have hp0 : projLe 0 coordZ = 0 := laurentCoeff_ext fun k ↦ by
    simp only [laurentCoeff_projLe, laurentCoeff_coordZ, map_zero]
    split_ifs <;> first | omega | rfl
  simp [specialPointPair, specialPointWCoord, wCoordLambda, hp0]

@[simp] theorem todaBarLambda_specialPointPair (v u : ℂ) :
    todaBarLambda (specialPointPair v u) =
      algebraMap ℂ HolomorphicCircle v + Complex.exp u • coordZInv := by
  have hp1 : projGe 1 coordZ = coordZ := laurentCoeff_ext fun k ↦ by
    simp only [laurentCoeff_projGe, laurentCoeff_coordZ]; split_ifs <;> first | omega | rfl
  simp [specialPointPair, specialPointWCoord, wCoordBarLambda, hp1]

/-- Characterization of when the special point `λ̂₀ = (z, v, u)` belongs to `M₀`: membership
holds if and only if `‖Complex.exp u‖ ≠ 1`. -/
theorem isInM0_specialPoint_iff (v u : ℂ) :
    IsInM0 (specialPointPair v u) ↔ ‖Complex.exp u‖ ≠ 1 := by
  have hw : todaW (specialPointPair v u) = coordZ :=
    todaW_wCoordToManifold (specialPointWCoord v u)
  have h1 : CondT1 (specialPointPair v u) := by
    rw [CondT1, specialPointPair, todaBarLambda_wCoordToManifold,
      laurentCoeff_neg_one_wCoordBarLambda]
    exact Complex.exp_ne_zero u
  have h2 : CondT2 (specialPointPair v u) := fun z hz ↦ by
    rw [hw, derivCircle_coordZ, evalCircle_one hz]; exact one_ne_zero
  have h3 : CondT3 (specialPointPair v u) :=
    ⟨fun _ hz₁ _ hz₂ heq ↦ by simpa [hw, hz₁, hz₂] using heq,
     fun z hz ↦ by simpa [hw, hz] using ne_zero_of_mem_unitCircle hz,
     by
       rw [show evalCircle (todaW (specialPointPair v u)) ∘ circleMap 0 1 = circleMap 0 1 from
         funext fun _ ↦ by simp [hw]]
       exact TauCeti.Contour.windingNumber_circleMap_center_eq_one one_ne_zero⟩
  have hdlam : derivCircle (todaLambda (specialPointPair v u)) =
      1 + Complex.exp u • coordZInv ^ 2 := by
    rw [todaLambda_specialPointPair, map_sub, map_sub, derivCircle_coordZ, derivCircle_algebraMap,
      sub_zero, derivCircle.map_smul, derivCircle_coordZInv, smul_neg, sub_neg_eq_add]
  have hdbar : derivCircle (todaBarLambda (specialPointPair v u)) =
      -(Complex.exp u • coordZInv ^ 2) := by
    rw [todaBarLambda_specialPointPair, map_add, derivCircle_algebraMap, zero_add,
      derivCircle.map_smul, derivCircle_coordZInv, smul_neg]
  have hsig : todaSigma (specialPointPair v u) = 1 + Complex.exp u • coordZInv ^ 2 := by
    rw [todaSigma, hw, derivCircle_coordZ, divCircle_one, hdlam]
  have h4 : CondT4 (specialPointPair v u) := fun z hz ↦ by
    have hpow2 : coordZInv ^ 2 = coordZPow (-2) := evalCircle_ext fun w hw ↦ by
      rw [evalCircle_pow _ _ hw, evalCircle_coordZInv hw, evalCircle_coordZPow _ hw,
        show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast, inv_pow]
    have hds : derivCircle (todaSigma (specialPointPair v u)) =
        (-(2 * Complex.exp u)) • coordZPow (-3) := by
      rw [hsig, hpow2, map_add, derivCircle.map_one_eq_zero, zero_add, derivCircle.map_smul,
        derivCircle_coordZPow, smul_smul]; congr 1; push_cast; ring
    rw [hds, evalCircle_smul, evalCircle_coordZPow _ hz]
    exact mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero two_ne_zero (Complex.exp_ne_zero u)))
      (zpow_ne_zero (-3) (ne_zero_of_mem_unitCircle hz))
  rw [IsInM0, and_iff_right h1, and_iff_right h2, and_iff_right h3, and_iff_right h4, CondT5]
  refine ⟨fun h5 hnorm ↦ ?_, fun hnorm z hz ↦ ?_⟩
  · let w : ℂ := -Complex.exp u
    have hw_norm : ‖w‖ = 1 := by simp [w, hnorm]
    let z : ℂ := Complex.exp (((Complex.arg w / 2 : ℝ) : ℂ) * Complex.I)
    have hz_mem : z ∈ unitCircle := by rw [mem_unitCircle_iff, Complex.norm_exp_ofReal_mul_I]
    have hz_sq : z ^ 2 = -Complex.exp u := by
      calc
        z ^ 2 = z * z := sq z
        _ = Complex.exp (Complex.arg w * Complex.I) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        _ = w := by simpa [hw_norm] using Complex.norm_mul_exp_arg_mul_I w
    have hne := (h5 z hz_mem).1
    rw [hdlam, evalCircle_add, evalCircle_one hz_mem, evalCircle_smul, evalCircle_pow _ _ hz_mem,
      evalCircle_coordZInv hz_mem, inv_pow, hz_sq] at hne
    exact hne (by rw [inv_neg, mul_neg, mul_inv_cancel₀ (Complex.exp_ne_zero u), add_neg_cancel])
  · have hz0 : z ≠ 0 := ne_zero_of_mem_unitCircle hz
    refine ⟨?_, ?_⟩
    · rw [hdlam, evalCircle_add, evalCircle_one hz, evalCircle_smul, evalCircle_pow _ _ hz,
        evalCircle_coordZInv hz, inv_pow]
      intro heq
      have h := congrArg (· * z ^ 2) heq
      rw [add_mul, one_mul, mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hz0), mul_one,
        zero_mul] at h
      exact hnorm (by rw [eq_neg_of_add_eq_zero_right h, norm_neg, norm_pow,
        mem_unitCircle_iff.mp hz, one_pow])
    · rw [hdbar, evalCircle_neg, evalCircle_smul, evalCircle_pow _ _ hz, evalCircle_coordZInv hz]
      exact neg_ne_zero.mpr (mul_ne_zero (Complex.exp_ne_zero u)
        (pow_ne_zero 2 (inv_ne_zero hz0)))

/-- Special point `λ̂₀ = (z, v, u) ∈ WCoordM0` for `‖Complex.exp u‖ ≠ 1`. -/
def specialPoint (v u : ℂ) (hu : ‖Complex.exp u‖ ≠ 1) : WCoordM0 :=
  ⟨specialPointWCoord v u, (isInM0_specialPoint_iff v u).mpr hu⟩

@[simp] theorem specialPoint_w (v u : ℂ) (hu : ‖Complex.exp u‖ ≠ 1) :
    (specialPoint v u hu).w = coordZ := (rfl)
@[simp] theorem specialPoint_v (v u : ℂ) (hu : ‖Complex.exp u‖ ≠ 1) :
    (specialPoint v u hu).v = v := (rfl)
@[simp] theorem specialPoint_u (v u : ℂ) (hu : ‖Complex.exp u‖ ≠ 1) :
    (specialPoint v u hu).u = u := (rfl)

/-- Concrete non-vacuity witness showing `WCoordM0` is inhabited. -/
theorem nonempty_wCoordM0 : Nonempty WCoordM0 :=
  ⟨specialPoint 0 1 (by
    rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) by rfl, Complex.norm_exp_ofReal]
    exact (Real.one_lt_exp_iff.mpr zero_lt_one).ne')⟩

/-- Concrete non-vacuity witness showing `TodaM0` is inhabited. -/
theorem nonempty_todaM0 : Nonempty TodaM0 := nonempty_wCoordM0.map wCoordM0ToManifoldM0

/-- Formula for `𝒰` at the special point `λ̂₀ = (z, v, u)`. -/
theorem opU_specialPoint (v u : ℂ) (hu : ‖Complex.exp u‖ ≠ 1) (X : TodaWTangent) :
    opU (specialPoint v u hu) X =
      ((algebraMap ℂ HolomorphicCircle v + (2 * Complex.exp u) • coordZInv) * X.1 +
        algebraMap ℂ HolomorphicCircle (2 * Complex.exp u * X.2.2),
       2 * Complex.exp u * laurentCoeff 1 X.1 + v * X.2.1,
       2 * X.2.1 + v * X.2.2) := by
  rw [opU_eq_explicit]
  have hzw : coordZ * derivCircle (specialPoint v u hu).w = coordZ := by
    rw [specialPoint_w, derivCircle_coordZ, mul_one]
  have hdiff : (specialPoint v u hu).w - coordZ * derivCircle (specialPoint v u hu).w = 0 := by
    rw [hzw, specialPoint_w, sub_self]
  have hq : divCircle X.1 coordZ = coordZInv * X.1 := by
    rw [divCircle_def, invCircle_coordZ, mul_comm]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · dsimp only; rw [hdiff, hzw, specialPoint_u, specialPoint_v, hq]
    simp only [zero_mul, zero_add, map_zero, sub_zero]
    refine evalCircle_ext fun z hz ↦ ?_
    simp only [evalCircle_add, evalCircle_mul, evalCircle_smul, evalCircle_algebraMap _ hz,
      evalCircle_coordZ hz, evalCircle_coordZInv hz]
    calc
      z * (2 * Complex.exp u * z⁻¹ * (z⁻¹ * evalCircle X.1 z + X.2.2) +
          v * (z⁻¹ * evalCircle X.1 z))
        = (2 * Complex.exp u * z⁻¹ + v) * (z * z⁻¹) * evalCircle X.1 z +
            (z * z⁻¹) * (2 * Complex.exp u * X.2.2) := by ring
      _ = (v + 2 * Complex.exp u * z⁻¹) * evalCircle X.1 z + 2 * Complex.exp u * X.2.2 := by
        rw [mul_inv_cancel₀ (ne_zero_of_mem_unitCircle hz)]; ring
  · dsimp only; rw [hzw, specialPoint_w, specialPoint_u, specialPoint_v, hq]
    have hmul : (coordZ + coordZ) * (coordZInv * X.1 + algebraMap ℂ HolomorphicCircle X.2.2) =
        (2 : ℂ) • X.1 + (2 * X.2.2) • coordZ :=
      evalCircle_ext fun z hz ↦ by
        simp only [evalCircle_mul, evalCircle_add, evalCircle_smul, evalCircle_algebraMap _ hz,
          evalCircle_coordZ hz, evalCircle_coordZInv hz]
        calc
          (z + z) * (z⁻¹ * evalCircle X.1 z + X.2.2)
            = 2 * (z * z⁻¹) * evalCircle X.1 z + 2 * X.2.2 * z := by ring
          _ = 2 * evalCircle X.1 z + 2 * X.2.2 * z := by
            rw [mul_inv_cancel₀ (ne_zero_of_mem_unitCircle hz), mul_one]
    rw [hmul, smul_add, smul_smul, smul_smul, map_add, map_smul, map_smul, laurentCoeff_coordZ]
    simp only [↓reduceIte, smul_eq_mul, mul_one]; ring
  · dsimp only; rw [hdiff, specialPoint_v, zero_mul, map_zero, zero_add]

/-- Formula for `𝒱` at the special point `λ̂₀ = (z, v, u)`. -/
theorem opV_specialPoint (v u : ℂ) (hu : ‖Complex.exp u‖ ≠ 1) (X : TodaWTangent) :
    opV (specialPoint v u hu) X =
      (-(2⁻¹ : ℂ) • X.1 + coordZ * derivCircle X.1, -(X.2.1 / 2), X.2.2 / 2) := by
  rw [opV_apply, specialPoint_w, derivCircle_coordZ, mul_one, divCircle_def, invCircle_coordZ,
    coordZ_mul_coordZInv, mul_one]

end Papers.arxiv_2203_13142
