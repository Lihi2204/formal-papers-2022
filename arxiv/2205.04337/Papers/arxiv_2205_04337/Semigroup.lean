module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamza Zougheib, Toufic El Arwadi, Mohammad
   El-Hindi, "Energy decay analysis for Porous elastic system with microtemperature : A second
   spectrum approach", arXiv:2205.04337, https://arxiv.org/abs/2205.04337. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2205_04337.DAE
public import TauCeti.Analysis.Semigroups.Generation.LumerPhillips
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.ProdL2
import TauCeti.Analysis.Semigroups.CauchyProblem.Basic
import TauCeti.Analysis.Semigroups.Dissipative.Hilbert

/-!
# Unbounded Evolution Generator, Lumer–Phillips Semigroup, and Classical Strong Orbits

This module constructs the unbounded evolution generator `porousGenerator P` on `EnergySpace P`
for `(1.1)–(1.5)` in `arXiv:2205.04337v1` (Section 2) under standard Lean axioms, proves its
maximal dissipativity via the resonant resolvent decoupling parameter `√(b / J) > 0`, generates
the strongly continuous contraction semigroup `porousSemigroup P` via the Lumer–Phillips theorem,
and upgrades domain orbits to classical `IsStrongVariationalSolution` trajectories.

## Main declarations
- `InGeneratorDomain`, `porousGeneratorDomain`, `domainVelH20`, `domainAccelH10`,
  `domainTempH20`, `domainTempRate`, `porousGenerator`: unbounded evolution operator `A`.
- `inner_porousGenerator_eq`, `isDissipative_porousGenerator`, `porousDecouplingLambda`,
  `surjective_porousDecouplingLambda_sub`, `dense_porousGeneratorDomain`,
  `isMDissipative_porousGenerator`: dissipativity, domain density, and resolvent surjectivity.
- `porousSemigroup`, `porousOrbit`, `exists_strongVariationalSolution_of_mem_domain`:
  contraction semigroup and classical strong variational solutions on `D(A)`.
-/

public section
noncomputable section
namespace Papers.arxiv_2205_04337

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Topology

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

private def innerCompL {E F H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (S : E →L[ℝ] H) (T : F →L[ℝ] H) : E →L[ℝ] F →L[ℝ] ℝ :=
  ((((innerSL ℝ).comp S).flip).comp T).flip

@[simp] private theorem innerCompL_apply {E F H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (S : E →L[ℝ] H) (T : F →L[ℝ] H) (e : E) (f : F) :
    innerCompL S T e f = ⟪S e, T f⟫_ℝ := by simp [innerCompL]

private theorem phaseEnergyInner_dissipation_eq (P : PorousCoefficients)
    {u v φ w z' φ_t : BeamH10 P.l} {z z_t w_t : BeamL2 P.l} (hz' : h10ValL P.l z' = z)
    (e1 : P.ρ * ⟪z, h10ValL P.l v⟫_ℝ + P.μ * ⟪h10GradL P.l u, h10GradL P.l v⟫_ℝ +
      P.b * ⟪h10ValL P.l φ, h10GradL P.l v⟫_ℝ = 0)
    (e2 : P.J * ⟪z, h10GradL P.l φ_t⟫_ℝ + P.δ * ⟪h10GradL P.l φ, h10GradL P.l φ_t⟫_ℝ +
      P.b * ⟪h10GradL P.l u, h10ValL P.l φ_t⟫_ℝ + P.ξ * ⟪h10ValL P.l φ, h10ValL P.l φ_t⟫_ℝ +
      P.d * ⟪h10GradL P.l w, h10ValL P.l φ_t⟫_ℝ = 0)
    (e3 : P.α * ⟪w_t, h10ValL P.l w⟫_ℝ + P.κ * ⟪h10GradL P.l w, h10GradL P.l w⟫_ℝ +
      P.d * ⟪h10GradL P.l φ_t, h10ValL P.l w⟫_ℝ + P.k * ⟪h10ValL P.l w, h10ValL P.l w⟫_ℝ = 0)
    (hJz : P.J * ⟪z, h10GradL P.l φ_t⟫_ℝ =
      (P.J * P.ρ / P.b) * ⟪z_t, z⟫_ℝ +
        (P.J * P.μ / P.b) * ⟪h10GradL P.l z', h10GradL P.l v⟫_ℝ) :
    phaseEnergyInner P (v, z', z_t, φ_t, w_t) (u, v, z, φ, h10ValL P.l w) =
      -P.κ * ‖h10GradL P.l w‖ ^ 2 - P.k * ‖h10ValL P.l w‖ ^ 2 := by
  rw [phaseEnergyInner_def]; dsimp only
  have hibp : ⟪h10GradL P.l w, h10ValL P.l φ_t⟫_ℝ = -⟪h10GradL P.l φ_t, h10ValL P.l w⟫_ℝ := by
    rw [real_inner_comm, inner_h10Val_h10Grad_eq_neg P.l_pos φ_t w, real_inner_comm]
  rw [← hz', real_inner_comm (h10GradL P.l v) (h10GradL P.l u),
    real_inner_comm (h10GradL P.l v) (h10ValL P.l φ)] at e1
  rw [hJz, hibp, real_inner_comm (h10GradL P.l φ_t) (h10GradL P.l φ),
    real_inner_comm (h10ValL P.l φ_t) (h10ValL P.l φ)] at e2
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at e3
  linear_combination e1 + e2 + e3

/-! ### Unbounded generator `porousGenerator P` and domain lifts -/

/-- Domain membership predicate for `porousGenerator P` on `EnergySpace P`. -/
@[expose] def InGeneratorDomain (P : PorousCoefficients) (X : EnergySpace P) : Prop :=
  (∃ V : BeamH20 P.l, h20ToH10L P.l V = X.v) ∧
  (∃ Z : BeamH10 P.l, h10ValL P.l Z = daeAccelL P (X.u, X.w)) ∧
  (∃ W : BeamH20 P.l, h20ValL P.l W = X.w)

theorem inGeneratorDomain_iff (P : PorousCoefficients) (X : EnergySpace P) :
    InGeneratorDomain P X ↔ (∃ V : BeamH20 P.l, h20ToH10L P.l V = X.v) ∧
      (∃ Z : BeamH10 P.l, h10ValL P.l Z = daeAccelL P (X.u, X.w)) ∧
      (∃ W : BeamH20 P.l, h20ValL P.l W = X.w) := Iff.rfl

/-- Domain submodule `D(A) ⊆ EnergySpace P` of `porousGenerator P`. -/
@[expose] def porousGeneratorDomain (P : PorousCoefficients) : Submodule ℝ (EnergySpace P) where
  carrier := {X | InGeneratorDomain P X}
  zero_mem' := ⟨⟨0, map_zero _⟩, ⟨0, by rw [map_zero]; exact (map_zero (daeAccelL P)).symm⟩,
    ⟨0, map_zero _⟩⟩
  add_mem' := by
    rintro X Y ⟨⟨VX, hVX⟩, ⟨ZX, hZX⟩, ⟨WX, hWX⟩⟩ ⟨⟨VY, hVY⟩, ⟨ZY, hZY⟩, ⟨WY, hWY⟩⟩
    exact ⟨⟨VX + VY, by rw [map_add, hVX, hVY]; rfl⟩,
      ⟨ZX + ZY, by
        rw [map_add, hZX, hZY]
        exact (map_add (daeAccelL P) (X.u, X.w) (Y.u, Y.w)).symm⟩,
      ⟨WX + WY, by rw [map_add, hWX, hWY]; rfl⟩⟩
  smul_mem' := by
    rintro c X ⟨⟨VX, hVX⟩, ⟨ZX, hZX⟩, ⟨WX, hWX⟩⟩
    exact ⟨⟨c • VX, by rw [map_smul, hVX]; rfl⟩,
      ⟨c • ZX, by rw [map_smul, hZX]; exact (map_smul (daeAccelL P) c (X.u, X.w)).symm⟩,
      ⟨c • WX, by rw [map_smul, hWX]; rfl⟩⟩

theorem mem_porousGeneratorDomain_iff (P : PorousCoefficients) (X : EnergySpace P) :
    X ∈ porousGeneratorDomain P ↔ InGeneratorDomain P X := Iff.rfl

/-- Linear velocity lift `D(A) →ₗ[ℝ] H²(0, l) ∩ H₀¹(0, l)`. -/
@[expose] def domainVelH20 (P : PorousCoefficients) :
    porousGeneratorDomain P →ₗ[ℝ] BeamH20 P.l where
  toFun X := X.2.1.choose
  map_add' X Y := h20ToH10L_injective P.l (by
    rw [map_add, (X + Y).2.1.choose_spec, X.2.1.choose_spec, Y.2.1.choose_spec]; rfl)
  map_smul' c X := h20ToH10L_injective P.l (by
    rw [RingHom.id_apply, map_smul, (c • X).2.1.choose_spec, X.2.1.choose_spec]; rfl)

theorem h20ToH10L_domainVelH20 (P : PorousCoefficients) (X : porousGeneratorDomain P) :
    h20ToH10L P.l (domainVelH20 P X) = (X : EnergySpace P).v := X.2.1.choose_spec

/-- Linear acceleration lift `D(A) →ₗ[ℝ] H₀¹(0, l)`. -/
@[expose] def domainAccelH10 (P : PorousCoefficients) :
    porousGeneratorDomain P →ₗ[ℝ] BeamH10 P.l where
  toFun X := X.2.2.1.choose
  map_add' X Y := h10ValL_injective P.l (by
    rw [map_add, (X + Y).2.2.1.choose_spec, X.2.2.1.choose_spec, Y.2.2.1.choose_spec]
    have hp : ((X + Y : EnergySpace P).u, (X + Y : EnergySpace P).w) =
        ((X : EnergySpace P).u, (X : EnergySpace P).w) +
          ((Y : EnergySpace P).u, (Y : EnergySpace P).w) := rfl
    change daeAccelL P ((X + Y : EnergySpace P).u, (X + Y : EnergySpace P).w) = _
    rw [hp, map_add])
  map_smul' c X := h10ValL_injective P.l (by
    rw [RingHom.id_apply, map_smul, (c • X).2.2.1.choose_spec, X.2.2.1.choose_spec]
    have hp : ((c • X : EnergySpace P).u, (c • X : EnergySpace P).w) =
        c • ((X : EnergySpace P).u, (X : EnergySpace P).w) := rfl
    change daeAccelL P ((c • X : EnergySpace P).u, (c • X : EnergySpace P).w) = _
    rw [hp, map_smul])

theorem h10ValL_domainAccelH10 (P : PorousCoefficients) (X : porousGeneratorDomain P) :
    h10ValL P.l (domainAccelH10 P X) =
      daeAccelL P ((X : EnergySpace P).u, (X : EnergySpace P).w) :=
  X.2.2.1.choose_spec

/-- Linear microtemperature lift `D(A) →ₗ[ℝ] H²(0, l) ∩ H₀¹(0, l)`. -/
@[expose] def domainTempH20 (P : PorousCoefficients) :
    porousGeneratorDomain P →ₗ[ℝ] BeamH20 P.l where
  toFun X := X.2.2.2.choose
  map_add' X Y := h20ValL_injective P.l (by
    rw [map_add, (X + Y).2.2.2.choose_spec, X.2.2.2.choose_spec, Y.2.2.2.choose_spec]; rfl)
  map_smul' c X := h20ValL_injective P.l (by
    rw [RingHom.id_apply, map_smul, (c • X).2.2.2.choose_spec, X.2.2.2.choose_spec]; rfl)

theorem h20ValL_domainTempH20 (P : PorousCoefficients) (X : porousGeneratorDomain P) :
    h20ValL P.l (domainTempH20 P X) = (X : EnergySpace P).w := X.2.2.2.choose_spec

/-- Linear microtemperature rate `w_t : D(A) →ₗ[ℝ] L²(0, l)`. -/
@[expose] def domainTempRate (P : PorousCoefficients) :
    porousGeneratorDomain P →ₗ[ℝ] BeamL2 P.l :=
  (thermalInertiaEquiv P).symm.toLinearMap.comp
    (P.κ • (h20LaplacianL P.l).toLinearMap.comp (domainTempH20 P) -
      P.k • (energySpaceWL P).toLinearMap.comp (porousGeneratorDomain P).subtype -
      P.d • ((h10GradL P.l).comp (daePhiDispL P)).toLinearMap.comp (domainVelH20 P))

theorem thermalInertiaL_domainTempRate (P : PorousCoefficients) (X : porousGeneratorDomain P) :
    thermalInertiaL P (domainTempRate P X) = P.κ • h20LaplacianL P.l (domainTempH20 P X) -
      P.k • (X : EnergySpace P).w - P.d • h10GradL P.l (daePhiDispL P (domainVelH20 P X)) := by
  unfold domainTempRate
  rw [LinearMap.comp_apply, ← energySpaceWL_apply P X.1]
  exact thermalInertiaL_symm_apply P _

/-- Unbounded evolution generator `A : D(A) ⊆ EnergySpace P → EnergySpace P`. -/
@[expose] def porousGenerator (P : PorousCoefficients) : EnergySpace P →ₗ.[ℝ] EnergySpace P where
  domain := porousGeneratorDomain P
  toFun :=
    { toFun := fun X ↦ ⟨domainVelH20 P X, domainAccelH10 P X, domainTempRate P X⟩
      map_add' := fun X Y ↦ EnergySpace.ext (map_add _ X Y) (map_add _ X Y) (map_add _ X Y)
      map_smul' := fun c X ↦ EnergySpace.ext (map_smul _ c X) (map_smul _ c X) (map_smul _ c X) }

@[simp] theorem porousGenerator_domain (P : PorousCoefficients) :
    (porousGenerator P).domain = porousGeneratorDomain P := rfl

theorem porousGenerator_apply (P : PorousCoefficients) (X : (porousGenerator P).domain) :
    porousGenerator P X = ⟨domainVelH20 P X, domainAccelH10 P X, domainTempRate P X⟩ := rfl

/-- Characterization of domain membership and generator action from lifted components. -/
theorem mem_domain_and_porousGenerator_eq (P : PorousCoefficients)
    {X : EnergySpace P} {V W : BeamH20 P.l} {Z : BeamH10 P.l} {w_t : BeamL2 P.l}
    (hV : h20ToH10L P.l V = X.v) (hZ : h10ValL P.l Z = daeAccelL P (X.u, X.w))
    (hW : h20ValL P.l W = X.w)
    (hM : thermalInertiaL P w_t = P.κ • h20LaplacianL P.l W - P.k • X.w -
      P.d • h10GradL P.l (daePhiDispL P V)) :
    ∃ hX : X ∈ (porousGenerator P).domain, porousGenerator P ⟨X, hX⟩ = ⟨V, Z, w_t⟩ := by
  have hX : X ∈ porousGeneratorDomain P := ⟨⟨V, hV⟩, ⟨Z, hZ⟩, ⟨W, hW⟩⟩
  let Xd : porousGeneratorDomain P := ⟨X, hX⟩
  have hVel : domainVelH20 P Xd = V :=
    h20ToH10L_injective P.l ((h20ToH10L_domainVelH20 P Xd).trans hV.symm)
  have hAcc : domainAccelH10 P Xd = Z :=
    h10ValL_injective P.l ((h10ValL_domainAccelH10 P Xd).trans hZ.symm)
  have hTmp : domainTempH20 P Xd = W :=
    h20ValL_injective P.l ((h20ValL_domainTempH20 P Xd).trans hW.symm)
  refine ⟨hX, ?_⟩
  change (⟨domainVelH20 P Xd, domainAccelH10 P Xd, domainTempRate P Xd⟩ : EnergySpace P) =
    ⟨V, Z, w_t⟩
  refine EnergySpace.ext hVel hAcc ?_
  rw [← thermalInertiaEquiv_symm_thermalInertiaL P w_t,
    ← thermalInertiaEquiv_symm_thermalInertiaL P (domainTempRate P Xd),
    thermalInertiaL_domainTempRate, hTmp, hVel, hM]

theorem weakEq1_of_domain (P : PorousCoefficients) (X : porousGeneratorDomain P) :
    WeakEq1 P (h20ToH10L P.l (X : EnergySpace P).u) (h10ValL P.l (domainAccelH10 P X))
      (daePhiL P ((X : EnergySpace P).u, (X : EnergySpace P).w)) := by
  rw [h10ValL_domainAccelH10]
  exact ((weakEq1_and_weakEq2Dist_iff_dae P X.1.u _ _ X.1.w).mpr ⟨rfl, rfl⟩).1

theorem weakEq2_of_domain (P : PorousCoefficients) (X : porousGeneratorDomain P) :
    WeakEq2 P (h20ToH10L P.l (X : EnergySpace P).u) (h10ValL P.l (domainAccelH10 P X))
      (daePhiL P ((X : EnergySpace P).u, (X : EnergySpace P).w))
      (h20ToH10L P.l (domainTempH20 P X)) := by
  rw [weakEq2_iff_weakEq2Dist, ← h20ValL_apply, h20ValL_domainTempH20, h10ValL_domainAccelH10]
  exact ((weakEq1_and_weakEq2Dist_iff_dae P X.1.u _ _ X.1.w).mpr ⟨rfl, rfl⟩).2

theorem weakEq3_of_domain (P : PorousCoefficients) (X : porousGeneratorDomain P) :
    WeakEq3 P (domainTempRate P X) (h20ToH10L P.l (domainTempH20 P X))
      (daePhiL P (domainVelH20 P X, domainTempRate P X)) := fun w_bar ↦ by
  have hM := thermalInertiaL_domainTempRate P X; rw [thermalInertiaL_apply] at hM
  have hstrong : P.α • domainTempRate P X +
      P.d • h10GradL P.l (daePhiL P (domainVelH20 P X, domainTempRate P X)) +
      P.k • h10ValL P.l (h20ToH10L P.l (domainTempH20 P X)) =
      P.κ • h20LaplacianL P.l (domainTempH20 P X) := by
    rw [daePhiL_eq_add, map_add, smul_add, ← h20ValL_apply, h20ValL_domainTempH20]
    have h1 := congrArg (· + (P.k • (X : EnergySpace P).w +
      P.d • h10GradL P.l (daePhiDispL P (domainVelH20 P X)))) hM
    exact (by abel : _ = (P.α • domainTempRate P X +
      P.d • h10GradL P.l (daePhiTempL P (domainTempRate P X))) + _).trans (h1.trans (by abel))
  have hin := congrArg (⟪·, h10ValL P.l w_bar⟫_ℝ) hstrong
  have hlap := inner_h20Laplacian_h10Val_eq_neg P.l_pos (domainTempH20 P X) w_bar
  rw [h20GradL_apply] at hlap
  simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real] at hin
  linear_combination hin + P.κ * hlap

theorem eq1_dt_of_domain (P : PorousCoefficients) (X : porousGeneratorDomain P) :
    P.ρ • daeAccelL P (domainVelH20 P X, domainTempRate P X) =
      P.μ • h20LaplacianL P.l (domainVelH20 P X) +
        P.b • h10GradL P.l (daePhiL P (domainVelH20 P X, domainTempRate P X)) := by
  rw [daeAccelL_apply, smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ P.ρ_pos.ne',
    mul_div_cancel₀ _ P.ρ_pos.ne']

/-! ### Dissipativity, resonant decoupling resolvent, and Lumer–Phillips semigroup -/

/-- Exact Hilbert-space dissipation identity on `(porousGenerator P).domain`. -/
theorem inner_porousGenerator_eq (P : PorousCoefficients) (X : (porousGenerator P).domain) :
    ⟪porousGenerator P X, (X : EnergySpace P)⟫_ℝ =
      -P.κ * ‖h20GradL P.l (domainTempH20 P X)‖ ^ 2 - P.k * ‖(X : EnergySpace P).w‖ ^ 2 := by
  let Xd : porousGeneratorDomain P := X
  let V := domainVelH20 P Xd; let Z := domainAccelH10 P Xd; let W := domainTempH20 P Xd
  let w_t := domainTempRate P Xd; let φ_t := daePhiL P (V, w_t); let z_t := daeAccelL P (V, w_t)
  have hJz : P.J * ⟪h10ValL P.l Z, h10GradL P.l φ_t⟫_ℝ =
      (P.J * P.ρ / P.b) * ⟪z_t, h10ValL P.l Z⟫_ℝ +
        (P.J * P.μ / P.b) * ⟪h10GradL P.l Z, h10GradL P.l (h20ToH10L P.l V)⟫_ℝ := by
    have hsub : P.b • h10GradL P.l φ_t = P.ρ • z_t - P.μ • h20LaplacianL P.l V := by
      rw [eq1_dt_of_domain P Xd]; abel
    have hin := congrArg (⟪h10ValL P.l Z, ·⟫_ℝ) hsub
    have hlap : ⟪h10ValL P.l Z, h20LaplacianL P.l V⟫_ℝ =
        -⟪h10GradL P.l (h20ToH10L P.l V), h10GradL P.l Z⟫_ℝ := by
      rw [real_inner_comm, inner_h20Laplacian_h10Val_eq_neg P.l_pos V Z, h20GradL_apply]
    simp only [inner_sub_right, inner_smul_right] at hin; rw [hlap] at hin
    have hmul := congrArg ((P.J / P.b) * ·) hin
    rw [real_inner_comm z_t (h10ValL P.l Z),
      real_inner_comm (h10GradL P.l Z) (h10GradL P.l (h20ToH10L P.l V))] at hmul
    calc P.J * ⟪h10ValL P.l Z, h10GradL P.l φ_t⟫_ℝ
        = (P.J / P.b) * (P.b * ⟪h10ValL P.l Z, h10GradL P.l φ_t⟫_ℝ) := by field_simp [P.b_pos.ne']
      _ = _ := by linear_combination hmul
  have hZ_eq : h10ValL P.l Z = daeAccelL P (Xd.1.u, Xd.1.w) := h10ValL_domainAccelH10 P Xd
  have hW_eq : h10ValL P.l (h20ToH10L P.l W) = Xd.1.w := by
    rw [← h20ValL_apply]; exact h20ValL_domainTempH20 P Xd
  have h1' := weakEq1_of_domain P Xd (h20ToH10L P.l V)
  have h2' := weakEq2_of_domain P Xd φ_t
  have h3' := weakEq3_of_domain P Xd (h20ToH10L P.l W)
  change P.ρ * ⟪h10ValL P.l Z, h10ValL P.l (h20ToH10L P.l V)⟫_ℝ +
      P.μ * ⟪h10GradL P.l (h20ToH10L P.l Xd.1.u), h10GradL P.l (h20ToH10L P.l V)⟫_ℝ +
      P.b * ⟪h10ValL P.l (daePhiL P (Xd.1.u, Xd.1.w)), h10GradL P.l (h20ToH10L P.l V)⟫_ℝ = 0
    at h1'
  change P.J * ⟪h10ValL P.l Z, h10GradL P.l φ_t⟫_ℝ +
      P.δ * ⟪h10GradL P.l (daePhiL P (Xd.1.u, Xd.1.w)), h10GradL P.l φ_t⟫_ℝ +
      P.b * ⟪h10GradL P.l (h20ToH10L P.l Xd.1.u), h10ValL P.l φ_t⟫_ℝ +
      P.ξ * ⟪h10ValL P.l (daePhiL P (Xd.1.u, Xd.1.w)), h10ValL P.l φ_t⟫_ℝ +
      P.d * ⟪h10GradL P.l (h20ToH10L P.l W), h10ValL P.l φ_t⟫_ℝ = 0 at h2'
  change P.α * ⟪w_t, h10ValL P.l (h20ToH10L P.l W)⟫_ℝ +
      P.κ * ⟪h10GradL P.l (h20ToH10L P.l W), h10GradL P.l (h20ToH10L P.l W)⟫_ℝ +
      P.d * ⟪h10GradL P.l φ_t, h10ValL P.l (h20ToH10L P.l W)⟫_ℝ +
      P.k * ⟪h10ValL P.l (h20ToH10L P.l W), h10ValL P.l (h20ToH10L P.l W)⟫_ℝ = 0 at h3'
  have hdisp := phaseEnergyInner_dissipation_eq P rfl h1' h2' h3' hJz
  rw [hZ_eq, hW_eq, ← h20GradL_apply] at hdisp
  rw [inner_energySpace_eq, porousGenerator_apply, energySpaceToPhase_apply,
    energySpaceToPhase_apply]
  dsimp only
  rw [← h20ToH10L_domainVelH20 P Xd]
  exact hdisp

/-- Dissipativity of `porousGenerator P` on `EnergySpace P`. -/
theorem isDissipative_porousGenerator (P : PorousCoefficients) :
    TauCeti.Semigroups.IsDissipative (porousGenerator P) := by
  rw [TauCeti.Semigroups.isDissipative_iff_real_inner_nonpos]
  intro X; rw [inner_porousGenerator_eq]
  nlinarith [P.κ_pos, P.k_pos, sq_nonneg ‖h20GradL P.l (domainTempH20 P X)‖,
    sq_nonneg ‖(X : EnergySpace P).w‖]

/-- Resonant resolvent decoupling parameter `√(b / J) > 0`. -/
@[expose] def porousDecouplingLambda (P : PorousCoefficients) : ℝ := Real.sqrt (P.b / P.J)

theorem porousDecouplingLambda_def (P : PorousCoefficients) :
    porousDecouplingLambda P = Real.sqrt (P.b / P.J) := rfl

theorem porousDecouplingLambda_pos (P : PorousCoefficients) : 0 < porousDecouplingLambda P :=
  Real.sqrt_pos.mpr (div_pos P.b_pos P.J_pos)

theorem mul_porousDecouplingLambda_sq (P : PorousCoefficients) :
    P.J * porousDecouplingLambda P ^ 2 = P.b := by
  rw [porousDecouplingLambda_def, Real.sq_sqrt (div_pos P.b_pos P.J_pos).le]
  exact mul_div_cancel₀ P.b P.J_pos.ne'

private abbrev ResolventPairH10 (P : PorousCoefficients) : Type :=
  WithLp 2 (BeamH10 P.l × BeamH10 P.l)

private def resolventPairBilin (P : PorousCoefficients) :
    ResolventPairH10 P →L[ℝ] ResolventPairH10 P →L[ℝ] ℝ :=
  let lam0 := porousDecouplingLambda P
  let p1 := WithLp.fstL 2 ℝ (BeamH10 P.l) (BeamH10 P.l)
  let p2 := WithLp.sndL 2 ℝ (BeamH10 P.l) (BeamH10 P.l)
  (lam0 * P.δ) • innerCompL ((h10GradL P.l).comp p1) ((h10GradL P.l).comp p1) +
  (lam0 * P.ξ) • innerCompL ((h10ValL P.l).comp p1) ((h10ValL P.l).comp p1) +
  (lam0 * P.d) • innerCompL ((h10GradL P.l).comp p2) ((h10ValL P.l).comp p1) +
  P.κ • innerCompL ((h10GradL P.l).comp p2) ((h10GradL P.l).comp p2) +
  (P.k + P.α * lam0) • innerCompL ((h10ValL P.l).comp p2) ((h10ValL P.l).comp p2) +
  (lam0 * P.d) • innerCompL ((h10GradL P.l).comp p1) ((h10ValL P.l).comp p2)

private theorem isCoercive_resolventPairBilin (P : PorousCoefficients) :
    IsCoercive (resolventPairBilin P) := by
  let lam0 := porousDecouplingLambda P; have hlam : 0 < lam0 := porousDecouplingLambda_pos P
  let a := min (lam0 * P.δ) (lam0 * P.ξ); let b := min P.κ (P.k + P.α * lam0); let c0 := min a b
  refine ⟨c0, lt_min (lt_min (mul_pos hlam P.δ_pos) (mul_pos hlam P.ξ_pos))
    (lt_min P.κ_pos (add_pos P.k_pos (mul_pos P.α_pos hlam))), fun p ↦ ?_⟩
  have hibp : ⟪h10GradL P.l p.snd, h10ValL P.l p.fst⟫_ℝ =
      -⟪h10GradL P.l p.fst, h10ValL P.l p.snd⟫_ℝ := by
    rw [real_inner_comm, inner_h10Val_h10Grad_eq_neg P.l_pos p.fst p.snd, real_inner_comm]
  have hnorm : c0 * ‖p‖ * ‖p‖ = c0 * ‖h10GradL P.l p.fst‖ ^ 2 + c0 * ‖h10ValL P.l p.fst‖ ^ 2 +
      c0 * ‖h10GradL P.l p.snd‖ ^ 2 + c0 * ‖h10ValL P.l p.snd‖ ^ 2 := by
    rw [mul_assoc, ← sq, WithLp.prod_norm_sq_eq_of_L2, norm_h10_sq_eq, norm_h10_sq_eq]; ring
  have h1 : c0 ≤ lam0 * P.δ := (min_le_left a b).trans (min_le_left _ _)
  have h2 : c0 ≤ lam0 * P.ξ := (min_le_left a b).trans (min_le_right _ _)
  have h3 : c0 ≤ P.κ := (min_le_right a b).trans (min_le_left _ _)
  have h4 : c0 ≤ P.k + P.α * lam0 := (min_le_right a b).trans (min_le_right _ _)
  simp only [resolventPairBilin, add_apply, smul_apply, innerCompL_apply,
    ContinuousLinearMap.comp_apply, WithLp.fstL_apply, WithLp.sndL_apply, smul_eq_mul, hibp,
    real_inner_self_eq_norm_sq]
  linarith [hnorm, mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖h10GradL P.l p.fst‖),
    mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖h10ValL P.l p.fst‖),
    mul_le_mul_of_nonneg_right h3 (sq_nonneg ‖h10GradL P.l p.snd‖),
    mul_le_mul_of_nonneg_right h4 (sq_nonneg ‖h10ValL P.l p.snd‖)]

private def resolventDispBilin (P : PorousCoefficients) :
    BeamH10 P.l →L[ℝ] BeamH10 P.l →L[ℝ] ℝ :=
  P.μ • innerCompL (h10GradL P.l) (h10GradL P.l) +
    (P.ρ * porousDecouplingLambda P ^ 2) • innerCompL (h10ValL P.l) (h10ValL P.l)

private theorem isCoercive_resolventDispBilin (P : PorousCoefficients) :
    IsCoercive (resolventDispBilin P) := by
  let c1 := min P.μ (P.ρ * porousDecouplingLambda P ^ 2)
  refine ⟨c1, lt_min P.μ_pos (mul_pos P.ρ_pos (sq_pos_of_pos (porousDecouplingLambda_pos P))),
    fun u ↦ ?_⟩
  simp only [resolventDispBilin, add_apply, smul_apply, innerCompL_apply, smul_eq_mul,
    real_inner_self_eq_norm_sq]
  calc c1 * ‖u‖ * ‖u‖ = c1 * ‖h10GradL P.l u‖ ^ 2 + c1 * ‖h10ValL P.l u‖ ^ 2 := by
        rw [mul_assoc, ← sq, norm_h10_sq_eq]; ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))

private theorem resolvent_thermalInertia_eq (P : PorousCoefficients) {u : BeamH20 P.l}
    {W : BeamH20 P.l} {φ : BeamH10 P.l} {g_w : BeamL2 P.l} (Y : EnergySpace P)
    (hφ_eq : φ = daePhiL P (u, h20ValL P.l W)) (hW_lap : h20LaplacianL P.l W = g_w)
    (hκg : P.κ • g_w = (P.k + P.α * porousDecouplingLambda P) • h20ValL P.l W +
      (porousDecouplingLambda P * P.d) • h10GradL P.l φ -
      (P.α • Y.w + P.d • h10GradL P.l (daePhiL P (Y.u, Y.w)))) :
    thermalInertiaL P (porousDecouplingLambda P • h20ValL P.l W - Y.w) =
      P.κ • h20LaplacianL P.l W - P.k • h20ValL P.l W -
        P.d • h10GradL P.l (daePhiDispL P (porousDecouplingLambda P • u - Y.u)) := by
  let lam0 := porousDecouplingLambda P; let w := h20ValL P.l W
  have hκw : P.κ • h20LaplacianL P.l W = P.κ • g_w := by rw [hW_lap]
  rw [hκw, hκg, thermalInertiaL_apply]
  have hlin : P.d • h10GradL P.l (daePhiDispL P (lam0 • u - Y.u)) +
      P.d • h10GradL P.l (daePhiTempL P (lam0 • w - Y.w)) =
      (lam0 * P.d) • h10GradL P.l φ - P.d • h10GradL P.l (daePhiL P (Y.u, Y.w)) := by
    rw [← smul_add, ← map_add, ← daePhiL_eq_add, hφ_eq,
      show (lam0 • u - Y.u, lam0 • w - Y.w) = lam0 • (u, w) - (Y.u, Y.w) from rfl,
      map_sub, map_smul, map_sub, map_smul, smul_sub, smul_smul, mul_comm P.d lam0]
  have hsub := eq_sub_of_add_eq' hlin
  change P.α • (lam0 • w - Y.w) + P.d • h10GradL P.l (daePhiTempL P (lam0 • w - Y.w)) =
    ((P.k + P.α * lam0) • w + (lam0 * P.d) • h10GradL P.l φ -
      (P.α • Y.w + P.d • h10GradL P.l (daePhiL P (Y.u, Y.w)))) -
    P.k • w - P.d • h10GradL P.l (daePhiDispL P (lam0 • u - Y.u))
  rw [hsub]
  simp only [add_smul, smul_sub, smul_smul, mul_comm P.α lam0]
  abel

/-- Surjectivity of `porousDecouplingLambda P • I - porousGenerator P` onto `EnergySpace P`. -/
theorem surjective_porousDecouplingLambda_sub (P : PorousCoefficients) :
    Function.Surjective fun X : (porousGenerator P).domain ↦
      porousDecouplingLambda P • (X : EnergySpace P) - porousGenerator P X := by
  intro Y; let lam0 := porousDecouplingLambda P
  let g1 : BeamH10 P.l := lam0 • h20ToH10L P.l Y.u + Y.v
  let q_rhs : BeamL2 P.l := P.α • Y.w + P.d • h10GradL P.l (daePhiL P (Y.u, Y.w))
  let F2 : StrongDual ℝ (ResolventPairH10 P) :=
    ((lam0 * P.J) • (innerSL ℝ (h10ValL P.l g1)).comp (h10GradL P.l)).comp
      (WithLp.fstL 2 ℝ (BeamH10 P.l) (BeamH10 P.l)) +
    ((innerSL ℝ q_rhs).comp (h10ValL P.l)).comp (WithLp.sndL 2 ℝ (BeamH10 P.l) (BeamH10 P.l))
  obtain ⟨pw, hpw⟩ := (isCoercive_resolventPairBilin P).exists_forall_eq F2
  let φ := pw.fst; let w1 := pw.snd; let w := h10ValL P.l w1
  have heqB : ∀ φ_bar : BeamH10 P.l, P.δ * ⟪h10GradL P.l φ, h10GradL P.l φ_bar⟫_ℝ +
      P.ξ * ⟪h10ValL P.l φ, h10ValL P.l φ_bar⟫_ℝ + P.d * ⟪h10GradL P.l w1, h10ValL P.l φ_bar⟫_ℝ =
      P.J * ⟪h10ValL P.l g1, h10GradL P.l φ_bar⟫_ℝ := fun φ_bar ↦ by
    have h := hpw (WithLp.toLp 2 (φ_bar, (0 : BeamH10 P.l)))
    simp only [resolventPairBilin, F2, add_apply, smul_apply, innerCompL_apply,
      ContinuousLinearMap.comp_apply, WithLp.fstL_apply, WithLp.sndL_apply, WithLp.toLp_fst,
      WithLp.toLp_snd, innerSL_apply_apply, map_zero, inner_zero_right, smul_eq_mul, mul_zero,
      add_zero] at h
    exact mul_left_cancel₀ (porousDecouplingLambda_pos P).ne' (by linear_combination h)
  have heqC : ∀ w_bar : BeamH10 P.l, P.κ * ⟪h10GradL P.l w1, h10GradL P.l w_bar⟫_ℝ +
      (P.k + P.α * lam0) * ⟪w, h10ValL P.l w_bar⟫_ℝ +
      (lam0 * P.d) * ⟪h10GradL P.l φ, h10ValL P.l w_bar⟫_ℝ =
      ⟪q_rhs, h10ValL P.l w_bar⟫_ℝ := fun w_bar ↦ by
    simpa only [resolventPairBilin, F2, add_apply, smul_apply, innerCompL_apply,
      ContinuousLinearMap.comp_apply, WithLp.fstL_apply, WithLp.sndL_apply, WithLp.toLp_fst,
      WithLp.toLp_snd, innerSL_apply_apply, map_zero, inner_zero_right, smul_eq_mul, mul_zero,
      zero_add, add_zero] using hpw (WithLp.toLp 2 ((0 : BeamH10 P.l), w_bar))
  obtain ⟨u0, hu0⟩ := (isCoercive_resolventDispBilin P).exists_forall_eq
    (P.ρ • (innerSL ℝ (h10ValL P.l g1)).comp (h10ValL P.l) -
      P.b • (innerSL ℝ (h10ValL P.l φ)).comp (h10GradL P.l))
  let Z : BeamH10 P.l := (lam0 ^ 2) • u0 - g1
  have hw1 : WeakEq1 P u0 (h10ValL P.l Z) φ := fun u_bar ↦ by
    have h := hu0 u_bar
    simp only [resolventDispBilin, add_apply, sub_apply, smul_apply,
      ContinuousLinearMap.comp_apply, innerCompL_apply, innerSL_apply_apply, smul_eq_mul] at h
    simp only [Z, map_sub, map_smul, inner_sub_left, inner_smul_left, RCLike.conj_to_real]
    linear_combination h
  have hw2 : WeakEq2 P u0 (h10ValL P.l Z) φ w1 := fun φ_bar ↦ by
    have hJlam := mul_porousDecouplingLambda_sq P; have heB := heqB φ_bar
    have hibp := inner_h10Val_h10Grad_eq_neg P.l_pos u0 φ_bar
    simp only [Z, map_sub, map_smul, inner_sub_left, inner_smul_left, RCLike.conj_to_real]
    linear_combination heB + P.b * hibp + ⟪h10ValL P.l u0, h10GradL P.l φ_bar⟫_ℝ * hJlam
  obtain ⟨u, ⟨hu_to, hZ_eq, hφ_eq⟩, -⟩ := existsUnique_h20_of_weakEq1_and_weakEq2Dist P hw1
    ((weakEq2_iff_weakEq2Dist P u0 (h10ValL P.l Z) φ w1).mp hw2)
  let g_w : BeamL2 P.l := (1 / P.κ) • ((P.k + P.α * lam0) • w +
    (lam0 * P.d) • h10GradL P.l φ - q_rhs)
  have hw_lap : ∀ w_bar : BeamH10 P.l,
      ⟪h10GradL P.l w1, h10GradL P.l w_bar⟫_ℝ = -⟪g_w, h10ValL P.l w_bar⟫_ℝ := fun w_bar ↦ by
    have hC := heqC w_bar
    simp only [g_w, inner_smul_left, inner_sub_left, inner_add_left, RCLike.conj_to_real]
    have hinv : P.κ⁻¹ * (P.κ * ⟪h10GradL P.l w1, h10GradL P.l w_bar⟫_ℝ) =
        ⟪h10GradL P.l w1, h10GradL P.l w_bar⟫_ℝ := by field_simp [P.κ_pos.ne']
    rw [← hinv]; linear_combination P.κ⁻¹ * hC
  obtain ⟨W, ⟨hW_to, hW_lap⟩, -⟩ := exists_h20_of_weakLaplacian w1 g_w hw_lap
  have hWw : h20ValL P.l W = w := by rw [h20ValL_apply, hW_to]
  have hκg : P.κ • g_w = (P.k + P.α * lam0) • h20ValL P.l W + (lam0 * P.d) • h10GradL P.l φ -
      q_rhs := by simp only [g_w, hWw, smul_smul, mul_one_div_cancel P.κ_pos.ne', one_smul]
  let V : BeamH20 P.l := lam0 • u - Y.u
  have hφ_W : φ = daePhiL P (u, h20ValL P.l W) := hφ_eq.trans (by rw [hWw])
  have hM := resolvent_thermalInertia_eq P Y hφ_W hW_lap hκg
  rw [hWw] at hM
  obtain ⟨hX, hgen⟩ := mem_domain_and_porousGenerator_eq (X := ⟨u, h20ToH10L P.l V, w⟩) P rfl
    hZ_eq hWw hM
  refine ⟨⟨⟨u, h20ToH10L P.l V, w⟩, hX⟩, ?_⟩
  change lam0 • (⟨u, h20ToH10L P.l V, w⟩ : EnergySpace P) -
    porousGenerator P ⟨⟨u, h20ToH10L P.l V, w⟩, hX⟩ = Y
  rw [hgen]
  refine EnergySpace.ext (by change lam0 • u - (lam0 • u - Y.u) = Y.u; abel) ?_
    (by change lam0 • w - (lam0 • w - Y.w) = Y.w; abel)
  change lam0 • h20ToH10L P.l (lam0 • u - Y.u) -
      ((lam0 ^ 2) • u0 - (lam0 • h20ToH10L P.l Y.u + Y.v)) = Y.v
  rw [map_sub, map_smul, hu_to, smul_sub, smul_smul, ← sq]; abel

/-- Density of `porousGeneratorDomain P` in `EnergySpace P`. -/
theorem dense_porousGeneratorDomain (P : PorousCoefficients) :
    Dense (porousGeneratorDomain P : Set (EnergySpace P)) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro y hy; obtain ⟨x, hx⟩ := surjective_porousDecouplingLambda_sub P y
  have horth : ⟪(x : EnergySpace P), y⟫_ℝ = 0 := hy (x : EnergySpace P) x.2
  rw [← hx, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    real_inner_comm (porousGenerator P x) (x : EnergySpace P)] at horth
  have hdiss := (TauCeti.Semigroups.isDissipative_iff_real_inner_nonpos _).mp
    (isDissipative_porousGenerator P) x
  have hx0 : (x : EnergySpace P) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (nonpos_of_mul_nonpos_right (by linarith) (porousDecouplingLambda_pos P))
      (sq_nonneg _)))
  have hx_dom : x = 0 := Subtype.ext hx0
  rw [← hx, hx_dom]; simp

/-- Maximal dissipativity of `porousGenerator P` on `EnergySpace P`. -/
theorem isMDissipative_porousGenerator (P : PorousCoefficients) :
    TauCeti.Semigroups.IsMDissipative (porousGenerator P) :=
  (isDissipative_porousGenerator P).isMDissipative (porousDecouplingLambda_pos P)
    (surjective_porousDecouplingLambda_sub P)

/-- Strongly continuous contraction semigroup on `EnergySpace P`. -/
def porousSemigroup (P : PorousCoefficients) :
    TauCeti.Semigroups.ContractionSemigroup (EnergySpace P) :=
  (isMDissipative_porousGenerator P).yosidaLimitSemigroup (dense_porousGeneratorDomain P)

@[simp] theorem porousSemigroup_generator (P : PorousCoefficients) :
    (porousSemigroup P).toStronglyContinuousSemigroup.generator = porousGenerator P :=
  (isMDissipative_porousGenerator P).yosidaLimitSemigroup_generator (dense_porousGeneratorDomain P)

/-- Semigroup orbit `t ↦ S(t) X₀` in `EnergySpace P`. -/
@[expose] def porousOrbit (P : PorousCoefficients) (X₀ : EnergySpace P) (t : ℝ) : EnergySpace P :=
  (porousSemigroup P).toStronglyContinuousSemigroup.realOperator t X₀

theorem porousOrbit_def (P : PorousCoefficients) (X₀ : EnergySpace P) (t : ℝ) :
    porousOrbit P X₀ t = (porousSemigroup P).toStronglyContinuousSemigroup.realOperator t X₀ := rfl

@[simp] theorem porousOrbit_zero (P : PorousCoefficients) (X₀ : EnergySpace P) :
    porousOrbit P X₀ 0 = X₀ :=
  (porousSemigroup P).toStronglyContinuousSemigroup.realOperator_zero_apply X₀

theorem porousOrbit_add (P : PorousCoefficients) (X₀ : EnergySpace P) {s t : ℝ} (hs : 0 ≤ s)
    (ht : 0 ≤ t) : porousOrbit P X₀ (s + t) = porousOrbit P (porousOrbit P X₀ t) s :=
  (porousSemigroup P).toStronglyContinuousSemigroup.realOperator_add_apply s t hs ht X₀

theorem porousOrbit_continuousOn (P : PorousCoefficients) (X₀ : EnergySpace P) :
    ContinuousOn (porousOrbit P X₀) (Ici 0) :=
  (porousSemigroup P).toStronglyContinuousSemigroup.realOperator_continuousOn_Ici X₀

theorem norm_porousOrbit_le (P : PorousCoefficients) (X₀ : EnergySpace P) (t : ℝ) :
    ‖porousOrbit P X₀ t‖ ≤ ‖X₀‖ :=
  ((porousSemigroup P).toStronglyContinuousSemigroup.realOperator t).le_opNorm X₀ |>.trans
    ((mul_le_mul_of_nonneg_right ((porousSemigroup P).contracting_real t)
      (norm_nonneg X₀)).trans_eq (one_mul _))

theorem energy_porousOrbit_le (P : PorousCoefficients) (X₀ : EnergySpace P) (t : ℝ) :
    energy P (energySpaceToPhase P (porousOrbit P X₀ t)) ≤ energy P (energySpaceToPhase P X₀) := by
  rw [energy_energySpaceToPhase_eq_half_norm_sq, energy_energySpaceToPhase_eq_half_norm_sq]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (norm_porousOrbit_le P X₀ t) 2) (by norm_num)

private theorem norm_domainTempH10_sq_le (P : PorousCoefficients) (X : porousGeneratorDomain P) :
    min P.κ P.k * ‖h20ToH10L P.l (domainTempH20 P X)‖ ^ 2 ≤
      ‖porousGenerator P ⟨X.1, X.2⟩‖ * ‖(X : EnergySpace P)‖ := by
  have h1 := inner_porousGenerator_eq P ⟨X.1, X.2⟩
  have hval : ‖(X : EnergySpace P).w‖ = ‖h10ValL P.l (h20ToH10L P.l (domainTempH20 P X))‖ := by
    rw [← h20ValL_apply, h20ValL_domainTempH20]
  have hgrad : ‖h20GradL P.l (domainTempH20 P X)‖ =
      ‖h10GradL P.l (h20ToH10L P.l (domainTempH20 P X))‖ := congrArg norm (h20GradL_apply _)
  have hle : P.k * ‖(X : EnergySpace P).w‖ ^ 2 + P.κ * ‖h20GradL P.l (domainTempH20 P X)‖ ^ 2 ≤
      ‖porousGenerator P ⟨X.1, X.2⟩‖ * ‖(X : EnergySpace P)‖ := by
    have hneg : -⟪porousGenerator P ⟨X.1, X.2⟩, (X : EnergySpace P)⟫_ℝ ≤
        ‖porousGenerator P ⟨X.1, X.2⟩‖ * ‖(X : EnergySpace P)‖ :=
      (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
    change _ = -P.κ * ‖h20GradL P.l (domainTempH20 P X)‖ ^ 2 - P.k * ‖(X : EnergySpace P).w‖ ^ 2
      at h1
    linarith
  calc min P.κ P.k * ‖h20ToH10L P.l (domainTempH20 P X)‖ ^ 2
      = min P.κ P.k * ‖h10ValL P.l (h20ToH10L P.l (domainTempH20 P X))‖ ^ 2 +
          min P.κ P.k * ‖h10GradL P.l (h20ToH10L P.l (domainTempH20 P X))‖ ^ 2 := by
        rw [norm_h10_sq_eq]; ring
    _ ≤ P.k * ‖(X : EnergySpace P).w‖ ^ 2 + P.κ * ‖h20GradL P.l (domainTempH20 P X)‖ ^ 2 := by
        rw [hval, hgrad]
        exact add_le_add (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
          (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
    _ ≤ _ := hle

/-- Classical strong variational trajectory for any `X₀ ∈ porousGeneratorDomain P`. -/
theorem exists_strongVariationalSolution_of_mem_domain (P : PorousCoefficients)
    {X₀ : EnergySpace P} (hX₀ : X₀ ∈ porousGeneratorDomain P) :
    ∃ (u v : ℝ → BeamH20 P.l) (z φ w : ℝ → BeamH10 P.l)
      (z_t : ℝ → BeamL2 P.l) (φ_t : ℝ → BeamH10 P.l) (w_t : ℝ → BeamL2 P.l),
      IsStrongVariationalSolution P u v z φ w z_t φ_t w_t ∧ ContinuousOn w (Ici 0) ∧
      ∀ t ≥ 0, strongPhaseTrajectory P u v z φ w t =
        energySpaceToPhase P (porousOrbit P X₀ t) := by
  let S := (porousSemigroup P).toStronglyContinuousSemigroup
  have hdom_eq : S.domain = porousGeneratorDomain P := by
    rw [← S.generator_domain, porousSemigroup_generator, porousGenerator_domain]
  have hcl := S.isClassicalSolution_realOperator ⟨X₀, hdom_eq.symm ▸ hX₀⟩
  rw [TauCeti.Semigroups.isClassicalSolution_iff, porousSemigroup_generator] at hcl
  obtain ⟨-, X', hX'_cont, hX'_spec⟩ := hcl
  have hmem : ∀ {t : ℝ}, 0 ≤ t → porousOrbit P X₀ t ∈ porousGeneratorDomain P :=
    fun ht ↦ (hX'_spec _ ht).choose
  have hderivX : ∀ {t : ℝ}, 0 ≤ t → HasDerivWithinAt (porousOrbit P X₀) (X' t) (Ici 0) t :=
    fun ht ↦ (hX'_spec _ ht).choose_spec.1
  have hX'_eq : ∀ {t : ℝ} (ht : 0 ≤ t),
      X' t = porousGenerator P ⟨porousOrbit P X₀ t, hmem ht⟩ :=
    fun ht ↦ (hX'_spec _ ht).choose_spec.2
  let domT : ℝ → porousGeneratorDomain P := fun t ↦
    if ht : 0 ≤ t then ⟨porousOrbit P X₀ t, hmem ht⟩ else 0
  have hdomT : ∀ {t : ℝ} (ht : 0 ≤ t), domT t = ⟨porousOrbit P X₀ t, hmem ht⟩ :=
    fun ht ↦ dite_eq_left_of_eq_true (eq_true ht)
  let u := fun t ↦ (porousOrbit P X₀ t).u; let v := fun t ↦ domainVelH20 P (domT t)
  let z := fun t ↦ domainAccelH10 P (domT t)
  let φ := fun t ↦ daePhiL P ((porousOrbit P X₀ t).u, (porousOrbit P X₀ t).w)
  let w := fun t ↦ h20ToH10L P.l (domainTempH20 P (domT t))
  let uwL : EnergySpace P →L[ℝ] BeamH20 P.l × BeamL2 P.l :=
    (energySpaceUL P).prod (energySpaceWL P)
  have huw_orb : ∀ s,
      uwL (porousOrbit P X₀ s) = ((porousOrbit P X₀ s).u, (porousOrbit P X₀ s).w) := fun s ↦ by
    rw [ContinuousLinearMap.prod_apply, energySpaceUL_apply, energySpaceWL_apply]
  have huw_X' : ∀ {t : ℝ} (ht : 0 ≤ t),
      uwL (X' t) = (domainVelH20 P (domT t), domainTempRate P (domT t)) := fun ht ↦ by
    rw [hX'_eq ht, porousGenerator_apply, ContinuousLinearMap.prod_apply, energySpaceUL_apply,
      energySpaceWL_apply]
    congr 1 <;> [exact congrArg (domainVelH20 P) (hdomT ht).symm;
      exact congrArg (domainTempRate P) (hdomT ht).symm]
  have htraj : ∀ t ≥ 0, strongPhaseTrajectory P u v z φ w t =
      energySpaceToPhase P (porousOrbit P X₀ t) := fun t ht ↦ by
    rw [strongPhaseTrajectory_apply, energySpaceToPhase_apply]; dsimp only [u, v, z, φ, w]
    rw [h20ToH10L_domainVelH20, h10ValL_domainAccelH10, ← h20ValL_apply, h20ValL_domainTempH20,
      hdomT ht]
  have hw_cont : ContinuousOn w (Ici 0) := by
    intro t (ht : 0 ≤ t); rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
    have hmin : 0 < min P.κ P.k := lt_min P.κ_pos P.k_pos
    have hprod : Tendsto (fun s ↦ Real.sqrt ((1 / min P.κ P.k) *
        (‖X' s - X' t‖ * ‖porousOrbit P X₀ s - porousOrbit P X₀ t‖))) (𝓝[Ici 0] t) (𝓝 0) := by
      have h0 : (fun s ↦ Real.sqrt ((1 / min P.κ P.k) *
          (‖X' s - X' t‖ * ‖porousOrbit P X₀ s - porousOrbit P X₀ t‖))) =
          (Real.sqrt ∘ fun s ↦ (1 / min P.κ P.k) *
            (‖X' s - X' t‖ * ‖porousOrbit P X₀ s - porousOrbit P X₀ t‖)) := rfl
      rw [h0]; simpa using (Real.continuous_sqrt.continuousAt.tendsto).comp
        (tendsto_const_nhds.mul ((tendsto_iff_norm_sub_tendsto_zero.mp (hX'_cont t ht)).mul
          (tendsto_iff_norm_sub_tendsto_zero.mp (porousOrbit_continuousOn P X₀ t ht))))
    refine squeeze_zero' (eventually_nhdsWithin_of_forall fun _ _ ↦ norm_nonneg _)
      (eventually_nhdsWithin_of_forall fun s (hs : 0 ≤ s) ↦ ?_) hprod
    have hsq := norm_domainTempH10_sq_le P (domT s - domT t)
    have hgen : porousGenerator P ⟨(domT s - domT t).1, (domT s - domT t).2⟩ = X' s - X' t := by
      have hsub : (⟨(domT s - domT t).1, (domT s - domT t).2⟩ : (porousGenerator P).domain) =
          ⟨(domT s).1, (domT s).2⟩ - ⟨(domT t).1, (domT t).2⟩ := rfl
      rw [hsub, LinearPMap.map_sub, hX'_eq hs, hX'_eq ht, hdomT hs, hdomT ht]
    have hcoe : ((domT s - domT t : porousGeneratorDomain P) : EnergySpace P) =
        porousOrbit P X₀ s - porousOrbit P X₀ t := by rw [Submodule.coe_sub, hdomT hs, hdomT ht]
    have hw_sub : h20ToH10L P.l (domainTempH20 P (domT s - domT t)) = w s - w t := by
      rw [map_sub, map_sub]
    rw [hw_sub, hgen, hcoe] at hsq
    have hdiv : ‖w s - w t‖ ^ 2 ≤ (1 / min P.κ P.k) *
        (‖X' s - X' t‖ * ‖porousOrbit P X₀ s - porousOrbit P X₀ t‖) := by
      rw [one_div_mul_eq_div, le_div_iff₀ hmin]; linarith
    simpa [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hdiv
  refine ⟨u, v, z, φ, w, fun t ↦ daeAccelL P (domainVelH20 P (domT t), domainTempRate P (domT t)),
    fun t ↦ daePhiL P (domainVelH20 P (domT t), domainTempRate P (domT t)),
    fun t ↦ domainTempRate P (domT t), ?_, hw_cont, htraj⟩
  have hdu : ∀ t ≥ 0, HasDerivWithinAt (fun s ↦ h20ToH10L P.l (u s))
      (h20ToH10L P.l (v t)) (Ici 0) t := fun t ht ↦
    (((h20ToH10L P.l).comp (energySpaceUL P)).hasFDerivAt.comp_hasDerivWithinAt t
      (hderivX ht)).congr_of_eventuallyEq
      (eventually_nhdsWithin_of_forall fun s _ ↦ by
        rw [Function.comp_apply, ContinuousLinearMap.comp_apply, energySpaceUL_apply])
      (by rw [Function.comp_apply, ContinuousLinearMap.comp_apply, energySpaceUL_apply])
      |>.congr_deriv (by
        rw [ContinuousLinearMap.comp_apply, energySpaceUL_apply, hX'_eq ht, porousGenerator_apply]
        exact congrArg (h20ToH10L P.l ∘ domainVelH20 P) (hdomT ht).symm)
  have hdv : ∀ t ≥ 0, HasDerivWithinAt (fun s ↦ h20ToH10L P.l (v s)) (z t) (Ici 0) t :=
    fun t ht ↦
      ((energySpaceVL P).hasFDerivAt.comp_hasDerivWithinAt t (hderivX ht)).congr_of_eventuallyEq
      (eventually_nhdsWithin_of_forall fun s (hs : 0 ≤ s) ↦ by
        dsimp only [v]; rw [Function.comp_apply, energySpaceVL_apply, hdomT hs,
          h20ToH10L_domainVelH20])
      (by dsimp only [v]; rw [Function.comp_apply, energySpaceVL_apply, hdomT ht,
            h20ToH10L_domainVelH20])
      |>.congr_deriv (by
        rw [energySpaceVL_apply, hX'_eq ht, porousGenerator_apply]
        exact congrArg (domainAccelH10 P) (hdomT ht).symm)
  have hdz : ∀ t ≥ 0, HasDerivWithinAt (fun s ↦ h10ValL P.l (z s))
      (daeAccelL P (domainVelH20 P (domT t), domainTempRate P (domT t))) (Ici 0) t := fun t ht ↦
    (((daeAccelL P).comp uwL).hasFDerivAt.comp_hasDerivWithinAt t
      (hderivX ht)).congr_of_eventuallyEq
      (eventually_nhdsWithin_of_forall fun s (hs : 0 ≤ s) ↦ by
        dsimp only [z]
        rw [Function.comp_apply, ContinuousLinearMap.comp_apply, huw_orb, hdomT hs,
          h10ValL_domainAccelH10])
      (by dsimp only [z]; rw [Function.comp_apply, ContinuousLinearMap.comp_apply, huw_orb,
            hdomT ht, h10ValL_domainAccelH10])
      |>.congr_deriv (by rw [ContinuousLinearMap.comp_apply, huw_X' ht])
  have hdφ : ∀ t ≥ 0, HasDerivWithinAt φ
      (daePhiL P (domainVelH20 P (domT t), domainTempRate P (domT t))) (Ici 0) t := fun t ht ↦
    (((daePhiL P).comp uwL).hasFDerivAt.comp_hasDerivWithinAt t (hderivX ht)).congr_of_eventuallyEq
      (eventually_nhdsWithin_of_forall fun s _ ↦ by
        dsimp only [φ]; rw [Function.comp_apply, ContinuousLinearMap.comp_apply, huw_orb])
      (by dsimp only [φ]; rw [Function.comp_apply, ContinuousLinearMap.comp_apply, huw_orb])
      |>.congr_deriv (by rw [ContinuousLinearMap.comp_apply, huw_X' ht])
  have hdw : ∀ t ≥ 0, HasDerivWithinAt (fun s ↦ h10ValL P.l (w s))
      (domainTempRate P (domT t)) (Ici 0) t := fun t ht ↦
    ((energySpaceWL P).hasFDerivAt.comp_hasDerivWithinAt t (hderivX ht)).congr_of_eventuallyEq
      (eventually_nhdsWithin_of_forall fun s (hs : 0 ≤ s) ↦ by
        dsimp only [w]
        rw [Function.comp_apply, energySpaceWL_apply, ← h20ValL_apply, hdomT hs,
          h20ValL_domainTempH20])
      (by dsimp only [w]; rw [Function.comp_apply, energySpaceWL_apply, ← h20ValL_apply, hdomT ht,
            h20ValL_domainTempH20])
      |>.congr_deriv (by
        rw [energySpaceWL_apply, hX'_eq ht, porousGenerator_apply]
        exact congrArg (domainTempRate P) (hdomT ht).symm)
  exact ⟨hdu, hdv, hdz, hdφ, hdw,
    fun t ht ↦ by dsimp only [u, z, φ]; rw [hdomT ht]; exact weakEq1_of_domain P _,
    fun t _ ↦ eq1_dt_of_domain P (domT t),
    fun t ht ↦ by dsimp only [u, z, φ, w]; rw [hdomT ht]; exact weakEq2_of_domain P _,
    fun t _ ↦ weakEq3_of_domain P (domT t)⟩

end Papers.arxiv_2205_04337
