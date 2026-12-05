module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gordon W. Semenoff, "Boundary
   ferromagnetism in zigzag edged graphene", arXiv:2211.09282, https://arxiv.org/abs/2211.09282,
   DOI: https://doi.org/10.1063/5.0135165. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import Papers.arxiv_2211_09282.Defs
public import TauCeti.Algebra.Lie.Sl2.Casimir
public import TauCeti.RepresentationTheory.SU2.Adjoint

/-!
# Spin $\mathfrak{su}(2)$ Symmetry, $\mathfrak{sl}_2$ Action, and $\mathrm{SU}(2)$ Rotation

This file develops the spin-rotational symmetry of interacting spin-$1/2$ electrons on a finite
site set `X`, connecting the fermionic Fock operators of `Defs.lean` to `TauCeti`:

1. **Spin $\mathfrak{su}(2)$ generators** (`spinPlus`, `spinMinus`,
   `spinJ`, `leviCivita3`): self-adjoint spin generators
   $J^1, J^2, J^3$, exact commutation relations $[J^a, J^b] = i \epsilon^{abc} J^c$, and
   commutation with `spinHopping`, `siteElectronNumber`, `siteChargeDensity`, and `totalCharge`.
2. **Canonical $\mathfrak{sl}_2(\mathbb{C})$ Lie module and Casimir** (`spinSl2Hom`,
   `spinCasimir`): `LieModule ℂ (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)
   (SpinFermionFock X)` structure, equivariance of hoppings and charge density, and the identity
   $\vec{J}^2 = \frac{1}{2} \Omega_{\mathfrak{sl}_2}$ via `TauCeti.sl2Casimir`.
3. **Unitary $\mathrm{SU}(2)$ action and $\mathrm{SO}(3)$ polarization rotation**
   (`spinSU2Action`, `spinExpectationVec`): unitary lift via
   `fockUnitaryLift`, commutation with spin-summed hoppings and charge densities, the
   $\mathrm{SO}(3)$ rotation law via `TauCeti.SU2.toSO3`, and transitive rotation across $S^2$.

## Main declarations

* `spinPlus`, `spinMinus`, `spinJ`,
  `leviCivita3`: spin ladder and Cartesian $\mathfrak{su}(2)$ generators.
* `lie_spinJ`, `lie_spinJ_spinHopping`,
  `lie_spinJ_siteChargeDensity`, `lie_spinJ_totalCharge`:
  $\mathfrak{su}(2)$ Lie brackets and spin-invariance of hoppings, density, and charge.
* `spinSl2Hom`, `spinCasimir`,
  `spinCasimir_eq_half_sl2Casimir`: canonical `sl (Fin 2) ℂ` representation and
  Casimir bridge.
* `spinSingleParticleAction`, `spinSU2Action`: single-particle and
  second-quantized unitary $\mathrm{SU}(2)$ actions.
* `spinExpectationVec`, `spinExpectationVec_spinSU2Action`,
  `exists_su2_toSO3_northPole_eq`,
  `exists_spinSU2Action_spinExpectationVec_eq_smul`: $\mathrm{SO}(3)$ rotation of
  spin expectation vectors and sphere transitivity.

## Source correspondence

* Lines 162–168 ($J^1, J^2, J^3$, $[J^a, J^b] = i\epsilon^{abc} J^c$, $[J^a, H_0] = 0$,
  $[J^a, H_{\mathrm{int}}] = 0$): `spinJ`, `lie_spinJ`,
  `lie_spinJ_spinHopping`, `lie_spinJ_siteChargeDensity`,
  `lie_spinJ_totalCharge`.
* Lines 667–673 ($\mathrm{SU}(2)$ rotation of polarized states and $\langle \vec{J} \rangle =
  \hat{e}\frac{N}{2}$): `spinSU2Action`, `spinExpectationVec`,
  `spinExpectationVec_spinSU2Action`,
  `exists_su2_toSO3_northPole_eq`,
  `exists_spinSU2Action_spinExpectationVec_eq_smul`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_09282

open scoped InnerProductSpace ComplexConjugate Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Internal Second-Quantized Spin-Bilinear Calculus -/

section SpinBilinear

private lemma sum_lie_eq {ι L M : Type*} [LieRing L] [AddCommGroup M] [LieRingModule L M]
    (s : Finset ι) (f : ι → L) (m : M) : ⁅∑ i ∈ s, f i, m⁆ = ∑ i ∈ s, ⁅f i, m⁆ := by
  classical
  refine Finset.induction_on s (by simp) fun a t ha ih ↦ ?_
  rw [Finset.sum_insert ha, add_lie, ih, Finset.sum_insert ha]

private lemma lie_sum_eq {ι L M : Type*} [LieRing L] [AddCommGroup M] [LieRingModule L M]
    (x : L) (s : Finset ι) (f : ι → M) : ⁅x, ∑ i ∈ s, f i⁆ = ∑ i ∈ s, ⁅x, f i⁆ := by
  classical
  refine Finset.induction_on s (by simp) fun a t ha ih ↦ ?_
  rw [Finset.sum_insert ha, lie_add, ih, Finset.sum_insert ha]

private noncomputable def spinBilinear (X : Type*) [Fintype X] :
    Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Module.End ℂ (SpinFermionFock X) where
  toFun A := ∑ x : X, ∑ σ : Fin 2, ∑ τ : Fin 2, A σ τ • (fermionCreate σ x ∘ₗ fermionAnnih τ x)
  map_add' A B := by simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c A := by
    simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, Finset.smul_sum]

private theorem spinBilinear_apply {X : Type*} [Fintype X] (A : Matrix (Fin 2) (Fin 2) ℂ) :
    spinBilinear X A =
      ∑ x : X, ∑ σ : Fin 2, ∑ τ : Fin 2, A σ τ • (fermionCreate σ x ∘ₗ fermionAnnih τ x) := rfl

private theorem adjoint_spinBilinear {X : Type*} [Fintype X] (A : Matrix (Fin 2) (Fin 2) ℂ) :
    LinearMap.adjoint (spinBilinear X A) = spinBilinear X (star A) := by
  rw [spinBilinear_apply, spinBilinear_apply, map_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [map_sum, map_smulₛₗ, LinearMap.adjoint_comp, adjoint_fermionAnnih,
    adjoint_fermionCreate]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ rfl

private theorem lie_spinBilinear {X : Type*} [Fintype X] (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    ⁅spinBilinear X A, spinBilinear X B⁆ = spinBilinear X (A * B - B * A) := by
  classical
  let fA (σ τ : Fin 2) : ℂ := A σ τ
  let fB (ρ μ : Fin 2) : ℂ := B ρ μ
  let fAB (σ μ : Fin 2) : ℂ := (A * B) σ μ
  let fBA (ρ τ : Fin 2) : ℂ := (B * A) ρ τ
  let E (σ τ : Fin 2) (x : X) : Module.End ℂ (SpinFermionFock X) :=
    fermionCreate σ x ∘ₗ fermionAnnih τ x
  rw [map_sub, spinBilinear_apply, spinBilinear_apply, spinBilinear_apply, spinBilinear_apply]
  change ⁅∑ x : X, ∑ σ : Fin 2, ∑ τ : Fin 2, fA σ τ • E σ τ x,
      ∑ y : X, ∑ ρ : Fin 2, ∑ μ : Fin 2, fB ρ μ • E ρ μ y⁆ =
    (∑ x : X, ∑ σ : Fin 2, ∑ μ : Fin 2, fAB σ μ • E σ μ x) -
      ∑ x : X, ∑ ρ : Fin 2, ∑ τ : Fin 2, fBA ρ τ • E ρ τ x
  rw [← Finset.sum_sub_distrib, sum_lie_eq]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [lie_sum_eq, Finset.sum_eq_single x]
  · rw [sum_lie_eq]
    simp_rw [sum_lie_eq, smul_lie, lie_sum_eq, lie_smul]
    have hc (σ τ ρ μ : Fin 2) : ⁅E σ τ x, E ρ μ x⁆ =
        (if τ = ρ then E σ μ x else 0) - (if σ = μ then E ρ τ x else 0) := by
      simpa [E] using lie_fermionCreate_comp_fermionAnnih σ τ ρ μ x x x x
    simp only [hc, smul_sub, Finset.smul_sum, Finset.sum_sub_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun σ _ ↦ ?_
      have hcoll (τ : Fin 2) :
          (∑ ρ : Fin 2, ∑ μ : Fin 2, fA σ τ • (fB ρ μ • if τ = ρ then E σ μ x else 0)) =
            ∑ μ : Fin 2, (fA σ τ * fB τ μ) • E σ μ x := by
        rw [Finset.sum_eq_single τ]
        · exact Finset.sum_congr rfl fun μ _ ↦ by simp [smul_smul]
        · intro ρ _ hρτ; exact Finset.sum_eq_zero fun μ _ ↦ by simp [hρτ.symm]
        · intro hτ; exact absurd (Finset.mem_univ τ) hτ
      simp_rw [hcoll]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun μ _ ↦ ?_
      rw [← Finset.sum_smul]; dsimp only [fAB, fA, fB]; rw [Matrix.mul_apply]
    · have hcoll (σ τ ρ : Fin 2) :
          (∑ μ : Fin 2, fA σ τ • (fB ρ μ • if σ = μ then E ρ τ x else 0)) =
            (fB ρ σ * fA σ τ) • E ρ τ x := by
        rw [Finset.sum_eq_single σ]
        · simp [smul_smul, mul_comm]
        · intro μ _ hμσ; simp [hμσ.symm]
        · intro hσ; exact absurd (Finset.mem_univ σ) hσ
      simp_rw [hcoll]; rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ρ _ ↦ ?_
      rw [← Finset.sum_smul]; dsimp only [fBA, fA, fB]; rw [Matrix.mul_apply]
  · intro y _ hyx
    have hc (σ τ ρ μ : Fin 2) : ⁅E σ τ x, E ρ μ y⁆ = 0 := by
      simpa [E, hyx.symm] using lie_fermionCreate_comp_fermionAnnih σ τ ρ μ x x y y
    simp only [sum_lie_eq, lie_sum_eq, smul_lie, lie_smul, hc, smul_zero, Finset.sum_const_zero]
  · intro hx; exact absurd (Finset.mem_univ x) hx

private theorem lie_spinBilinear_spinHopping {X : Type*} [Fintype X]
    (A : Matrix (Fin 2) (Fin 2) ℂ) (x y : X) :
    ⁅spinBilinear X A, spinHopping x y⁆ = 0 := by
  classical
  let fA (σ τ : Fin 2) : ℂ := A σ τ
  let E (σ τ : Fin 2) (u v : X) : Module.End ℂ (SpinFermionFock X) :=
    fermionCreate σ u ∘ₗ fermionAnnih τ v
  rw [spinBilinear_apply, spinHopping_def]
  change ⁅∑ z : X, ∑ σ : Fin 2, ∑ τ : Fin 2, fA σ τ • E σ τ z z, ∑ ρ : Fin 2, E ρ ρ x y⁆ = 0
  rw [sum_lie_eq]
  have hterm (z : X) :
      ⁅∑ σ : Fin 2, ∑ τ : Fin 2, fA σ τ • E σ τ z z, ∑ ρ : Fin 2, E ρ ρ x y⁆ =
      (if z = x then ∑ σ : Fin 2, ∑ τ : Fin 2, fA σ τ • E σ τ x y else 0) -
      (if z = y then ∑ σ : Fin 2, ∑ τ : Fin 2, fA σ τ • E σ τ x y else 0) := by
    have hc (σ τ ρ : Fin 2) : ⁅E σ τ z z, E ρ ρ x y⁆ =
        (if τ = ρ ∧ z = x then E σ ρ z y else 0) -
        (if σ = ρ ∧ z = y then E ρ τ x z else 0) :=
      lie_fermionCreate_comp_fermionAnnih σ τ ρ ρ z z x y
    rw [sum_lie_eq]
    simp_rw [sum_lie_eq, smul_lie, lie_sum_eq, Finset.smul_sum, hc, smul_sub,
      Finset.sum_sub_distrib, smul_ite, smul_zero]
    congr 1
    · by_cases hzx : z = x
      · subst hzx; rw [ite_eq_left rfl]
        refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ ?_
        rw [Finset.sum_eq_single τ]
        · simp
        · intro ρ _ hρτ; simp [hρτ.symm]
        · intro hτ; exact absurd (Finset.mem_univ τ) hτ
      · simp [hzx]
    · by_cases hzy : z = y
      · subst hzy; rw [ite_eq_left rfl]
        refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ ?_
        rw [Finset.sum_eq_single σ]
        · simp
        · intro ρ _ hρσ; simp [hρσ.symm]
        · intro hσ; exact absurd (Finset.mem_univ σ) hσ
      · simp [hzy]
  simp_rw [hterm, Finset.sum_sub_distrib]; simp

end SpinBilinear

/-! ### 1. Spin $\mathfrak{su}(2)$ Generators $J^1, J^2, J^3$ and Commutation Relations -/

/-- Totally antisymmetric Levi-Civita symbol `ε^{abc}` on `Fin 3`. -/
def leviCivita3 (a b c : Fin 3) : ℤ :=
  if a = 0 ∧ b = 1 ∧ c = 2 ∨ a = 1 ∧ b = 2 ∧ c = 0 ∨ a = 2 ∧ b = 0 ∧ c = 1 then 1
  else if a = 0 ∧ b = 2 ∧ c = 1 ∨ a = 2 ∧ b = 1 ∧ c = 0 ∨ a = 1 ∧ b = 0 ∧ c = 2 then -1
  else 0

theorem leviCivita3_def (a b c : Fin 3) :
    leviCivita3 a b c =
      if a = 0 ∧ b = 1 ∧ c = 2 ∨ a = 1 ∧ b = 2 ∧ c = 0 ∨ a = 2 ∧ b = 0 ∧ c = 1 then 1
      else if a = 0 ∧ b = 2 ∧ c = 1 ∨ a = 2 ∧ b = 1 ∧ c = 0 ∨ a = 1 ∧ b = 0 ∧ c = 2 then -1
      else 0 := (rfl)

section SpinGenerators

variable {X : Type*} [Fintype X]

/-- Spin raising operator `J⁺ = ∑_x ψ₁†(x) ψ₂(x)`. -/
noncomputable def spinPlus : Module.End ℂ (SpinFermionFock X) :=
  ∑ x : X, fermionCreate 0 x ∘ₗ fermionAnnih 1 x

theorem spinPlus_def : (spinPlus : Module.End ℂ (SpinFermionFock X)) =
    ∑ x : X, fermionCreate 0 x ∘ₗ fermionAnnih 1 x := (rfl)

/-- Spin lowering operator `J⁻ = ∑_x ψ₂†(x) ψ₁(x)`. -/
noncomputable def spinMinus : Module.End ℂ (SpinFermionFock X) :=
  ∑ x : X, fermionCreate 1 x ∘ₗ fermionAnnih 0 x

theorem spinMinus_def : (spinMinus : Module.End ℂ (SpinFermionFock X)) =
    ∑ x : X, fermionCreate 1 x ∘ₗ fermionAnnih 0 x := (rfl)

/-- Total spin-$1/2$ Cartesian $\mathfrak{su}(2)$ generators `J^1, J^2, J^3` indexed by
`a : Fin 3` (`spinJ 0 = J^1`, `spinJ 1 = J^2`, `spinJ 2 = J^3`, lines 163–165). -/
noncomputable def spinJ (a : Fin 3) : Module.End ℂ (SpinFermionFock X) :=
  ![(2 : ℂ)⁻¹ • (spinPlus + spinMinus), (-(Complex.I / 2)) • (spinPlus - spinMinus),
    (2 : ℂ)⁻¹ • ∑ x : X, (fermionNumber 0 x - fermionNumber 1 x)] a

theorem spinJ_def (a : Fin 3) : (spinJ a : Module.End ℂ (SpinFermionFock X)) =
    ![(2 : ℂ)⁻¹ • (spinPlus + spinMinus), (-(Complex.I / 2)) • (spinPlus - spinMinus),
      (2 : ℂ)⁻¹ • ∑ x : X, (fermionNumber 0 x - fermionNumber 1 x)] a := (rfl)

theorem spinJ_zero :
    (spinJ 0 : Module.End ℂ (SpinFermionFock X)) = (2 : ℂ)⁻¹ • (spinPlus + spinMinus) := (rfl)

theorem spinJ_one : (spinJ 1 : Module.End ℂ (SpinFermionFock X)) =
    (-(Complex.I / 2)) • (spinPlus - spinMinus) := (rfl)

theorem spinJ_two : (spinJ 2 : Module.End ℂ (SpinFermionFock X)) =
    (2 : ℂ)⁻¹ • ∑ x : X, (fermionNumber 0 x - fermionNumber 1 x) := (rfl)

private theorem spinPlus_eq_spinBilinear : (spinPlus : Module.End ℂ (SpinFermionFock X)) =
    spinBilinear X (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ)) := by
  rw [spinPlus_def, spinBilinear_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by
    simp [Fin.sum_univ_two]

private theorem spinMinus_eq_spinBilinear : (spinMinus : Module.End ℂ (SpinFermionFock X)) =
    spinBilinear X (Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : ℂ)) := by
  rw [spinMinus_def, spinBilinear_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by
    simp [Fin.sum_univ_two]

private theorem two_spinJ_two_eq_spinBilinear :
    ((2 : ℂ) • spinJ 2 : Module.End ℂ (SpinFermionFock X)) =
      spinBilinear X (Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℂ) -
        Matrix.single (1 : Fin 2) (1 : Fin 2) (1 : ℂ)) := by
  have htwo : (2 : ℂ) * (2 : ℂ)⁻¹ = 1 := by norm_num
  rw [spinJ_two, smul_smul, htwo, one_smul, spinBilinear_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [Fin.sum_univ_two, fermionNumber_def, sub_eq_add_neg]

private theorem sum_smul_spinJ_eq_half_spinBilinear_pauli (v : Fin 3 → ℝ) :
    ∑ a : Fin 3, (v a : ℂ) • (spinJ a : Module.End ℂ (SpinFermionFock X)) =
      (2 : ℂ)⁻¹ • spinBilinear X (TauCeti.pauli v) := by
  rw [Fin.sum_univ_three, spinJ_zero, spinJ_one, spinJ_two, spinPlus_def, spinMinus_def,
    spinBilinear_apply, TauCeti.pauli_apply]
  simp only [Fin.sum_univ_two, fermionNumber_def, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Finset.smul_sum, smul_add, smul_sub, smul_smul,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  let e (σ τ : Fin 2) := fermionCreate σ x ∘ₗ fermionAnnih τ x
  change ((v 0 : ℂ) * (2 : ℂ)⁻¹) • e 0 1 + ((v 0 : ℂ) * (2 : ℂ)⁻¹) • e 1 0 +
      (((v 1 : ℂ) * -(Complex.I / 2)) • e 0 1 - ((v 1 : ℂ) * -(Complex.I / 2)) • e 1 0) +
      (((v 2 : ℂ) * (2 : ℂ)⁻¹) • e 0 0 - ((v 2 : ℂ) * (2 : ℂ)⁻¹) • e 1 1) =
    ((2 : ℂ)⁻¹ * (v 2 : ℂ)) • e 0 0 + ((2 : ℂ)⁻¹ * ((v 0 : ℂ) - (v 1 : ℂ) * Complex.I)) • e 0 1 +
      (((2 : ℂ)⁻¹ * ((v 0 : ℂ) + (v 1 : ℂ) * Complex.I)) • e 1 0 +
        ((2 : ℂ)⁻¹ * -(v 2 : ℂ)) • e 1 1)
  have h00 : ((v 2 : ℂ) * (2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ * (v 2 : ℂ) := by ring
  have h11 : -(((v 2 : ℂ) * (2 : ℂ)⁻¹) • e 1 1) = ((2 : ℂ)⁻¹ * -(v 2 : ℂ)) • e 1 1 := by
    rw [← neg_smul]; congr 1; ring
  have h01 : ((v 0 : ℂ) * (2 : ℂ)⁻¹) + ((v 1 : ℂ) * -(Complex.I / 2)) =
      (2 : ℂ)⁻¹ * ((v 0 : ℂ) - (v 1 : ℂ) * Complex.I) := by ring
  have h10 : ((v 0 : ℂ) * (2 : ℂ)⁻¹) - ((v 1 : ℂ) * -(Complex.I / 2)) =
      (2 : ℂ)⁻¹ * ((v 0 : ℂ) + (v 1 : ℂ) * Complex.I) := by ring
  rw [← h01, ← h10, ← h00, add_smul, sub_smul, sub_eq_add_neg, sub_eq_add_neg, h11]; abel

private theorem spinJ_eq_half_spinBilinear_pauli (a : Fin 3) :
    (spinJ a : Module.End ℂ (SpinFermionFock X)) =
      (2 : ℂ)⁻¹ • spinBilinear X (TauCeti.pauli (Pi.single a 1)) := by
  rw [← sum_smul_spinJ_eq_half_spinBilinear_pauli (X := X) (Pi.single a 1), Finset.sum_eq_single a]
  · simp
  · intro b _ hba; simp [Pi.single_eq_of_ne hba]
  · intro ha; exact absurd (Finset.mem_univ a) ha

@[simp] theorem adjoint_spinPlus :
    LinearMap.adjoint (spinPlus : Module.End ℂ (SpinFermionFock X)) = spinMinus := by
  rw [spinPlus_def, spinMinus_def, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [LinearMap.adjoint_comp, adjoint_fermionAnnih, adjoint_fermionCreate]

@[simp] theorem adjoint_spinMinus :
    LinearMap.adjoint (spinMinus : Module.End ℂ (SpinFermionFock X)) = spinPlus := by
  rw [← adjoint_spinPlus, LinearMap.adjoint_adjoint]

@[simp] theorem adjoint_spinJ (a : Fin 3) :
    LinearMap.adjoint (spinJ a : Module.End ℂ (SpinFermionFock X)) = spinJ a := by
  rw [spinJ_eq_half_spinBilinear_pauli, map_smulₛₗ, adjoint_spinBilinear,
    Matrix.star_eq_conjTranspose, (TauCeti.isHermitian_pauli _).eq]; simp [starRingEnd_apply]

/-- Expectation values `⟪u, J^a u⟫_ℂ` of the Hermitian spin generators have zero imaginary part. -/
theorem inner_spinJ_im (a : Fin 3) (u : SpinFermionFock X) : (⟪u, spinJ a u⟫_ℂ).im = 0 := by
  have hconj : starRingEnd ℂ ⟪u, spinJ a u⟫_ℂ = ⟪u, spinJ a u⟫_ℂ := by
    rw [inner_conj_symm, ← LinearMap.adjoint_inner_right, adjoint_spinJ]
  have him := congrArg Complex.im hconj
  rw [starRingEnd_apply, Complex.star_def, Complex.conj_im] at him; linarith

/-- Ladder commutator `[J⁺, J⁻] = 2 J^3` on `SpinFermionFock X`. -/
theorem lie_spinPlus_spinMinus :
    ⁅(spinPlus : Module.End ℂ (SpinFermionFock X)),
      (spinMinus : Module.End ℂ (SpinFermionFock X))⁆ = (2 : ℂ) • spinJ 2 := by
  rw [spinPlus_eq_spinBilinear, spinMinus_eq_spinBilinear, two_spinJ_two_eq_spinBilinear,
    lie_spinBilinear]; congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Cartan-raising commutator `[J^3, J⁺] = J⁺` on `SpinFermionFock X`. -/
theorem lie_spinJ_two_spinPlus :
    ⁅(spinJ 2 : Module.End ℂ (SpinFermionFock X)),
      (spinPlus : Module.End ℂ (SpinFermionFock X))⁆ = spinPlus := by
  have h2 : (spinJ 2 : Module.End ℂ (SpinFermionFock X)) = (2 : ℂ)⁻¹ • ((2 : ℂ) • spinJ 2) := by
    rw [smul_smul]; norm_num
  rw [h2, two_spinJ_two_eq_spinBilinear, spinPlus_eq_spinBilinear, smul_lie, lie_spinBilinear,
    ← map_smul]; congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp; norm_num

/-- Cartan-lowering commutator `[J^3, J⁻] = -J⁻` on `SpinFermionFock X`. -/
theorem lie_spinJ_two_spinMinus :
    ⁅(spinJ 2 : Module.End ℂ (SpinFermionFock X)),
      (spinMinus : Module.End ℂ (SpinFermionFock X))⁆ = -spinMinus := by
  have h2 : (spinJ 2 : Module.End ℂ (SpinFermionFock X)) = (2 : ℂ)⁻¹ • ((2 : ℂ) • spinJ 2) := by
    rw [smul_smul]; norm_num
  rw [h2, two_spinJ_two_eq_spinBilinear, spinMinus_eq_spinBilinear, smul_lie, lie_spinBilinear,
    ← map_smul, ← map_neg]; congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp; norm_num

/-- Standard $\mathfrak{sl}_2$ Cartan-raising commutator `[2 J^3, J⁺] = 2 J⁺`. -/
theorem lie_two_spinJ_two_spinPlus :
    ⁅(2 : ℂ) • (spinJ 2 : Module.End ℂ (SpinFermionFock X)),
      (spinPlus : Module.End ℂ (SpinFermionFock X))⁆ = (2 : ℂ) • spinPlus := by
  rw [smul_lie, lie_spinJ_two_spinPlus]

/-- Standard $\mathfrak{sl}_2$ Cartan-lowering commutator `[2 J^3, J⁻] = -2 J⁻`. -/
theorem lie_two_spinJ_two_spinMinus :
    ⁅(2 : ℂ) • (spinJ 2 : Module.End ℂ (SpinFermionFock X)),
      (spinMinus : Module.End ℂ (SpinFermionFock X))⁆ = -(2 : ℂ) • spinMinus := by
  rw [smul_lie, lie_spinJ_two_spinMinus, smul_neg, neg_smul]

/-- Exact $\mathfrak{su}(2)$ commutation relations `[J^a, J^b] = i ∑_c ε^{abc} J^c` (line 166). -/
theorem lie_spinJ (a b : Fin 3) :
    ⁅(spinJ a : Module.End ℂ (SpinFermionFock X)),
      (spinJ b : Module.End ℂ (SpinFermionFock X))⁆ =
      Complex.I • ∑ c : Fin 3, (leviCivita3 a b c : ℂ) • spinJ c := by
  rw [spinJ_eq_half_spinBilinear_pauli a, spinJ_eq_half_spinBilinear_pauli b, smul_lie,
    lie_smul, lie_spinBilinear, TauCeti.pauli_mul_sub_mul_pauli, map_smul, smul_smul, smul_smul]
  have hcross : (Pi.single a (1 : ℝ)) ⨯₃ (Pi.single b (1 : ℝ)) =
      fun c : Fin 3 ↦ (leviCivita3 a b c : ℝ) := by
    ext c; fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [cross_apply, leviCivita3_def]
  have hscalar : ((2 : ℂ)⁻¹ * (2 : ℂ)⁻¹ * (2 * Complex.I)) = Complex.I * (2 : ℂ)⁻¹ := by ring
  rw [hcross, hscalar, mul_smul (Complex.I : ℂ) (2 : ℂ)⁻¹,
    ← sum_smul_spinJ_eq_half_spinBilinear_pauli (X := X)]; simp

/-- Explicit Cartesian commutator `[J^1, J^2] = i J^3`. -/
theorem lie_spinJ_zero_one :
    ⁅(spinJ 0 : Module.End ℂ (SpinFermionFock X)),
      (spinJ 1 : Module.End ℂ (SpinFermionFock X))⁆ = Complex.I • spinJ 2 := by
  rw [lie_spinJ, Fin.sum_univ_three]; simp [leviCivita3_def]

/-- Explicit Cartesian commutator `[J^2, J^3] = i J^1`. -/
theorem lie_spinJ_one_two :
    ⁅(spinJ 1 : Module.End ℂ (SpinFermionFock X)),
      (spinJ 2 : Module.End ℂ (SpinFermionFock X))⁆ = Complex.I • spinJ 0 := by
  rw [lie_spinJ, Fin.sum_univ_three]; simp [leviCivita3_def]

/-- Explicit Cartesian commutator `[J^3, J^1] = i J^2`. -/
theorem lie_spinJ_two_zero :
    ⁅(spinJ 2 : Module.End ℂ (SpinFermionFock X)),
      (spinJ 0 : Module.End ℂ (SpinFermionFock X))⁆ = Complex.I • spinJ 1 := by
  rw [lie_spinJ, Fin.sum_univ_three]; simp [leviCivita3_def]

@[simp] theorem lie_spinPlus_spinHopping (x y : X) :
    ⁅(spinPlus : Module.End ℂ (SpinFermionFock X)), spinHopping x y⁆ = 0 := by
  rw [spinPlus_eq_spinBilinear, lie_spinBilinear_spinHopping]

@[simp] theorem lie_spinMinus_spinHopping (x y : X) :
    ⁅(spinMinus : Module.End ℂ (SpinFermionFock X)), spinHopping x y⁆ = 0 := by
  rw [spinMinus_eq_spinBilinear, lie_spinBilinear_spinHopping]

/-- Spin generators `J^a` commute with all spin-summed hopping operators `E_{xy}` (line 167). -/
@[simp] theorem lie_spinJ_spinHopping (a : Fin 3) (x y : X) :
    ⁅(spinJ a : Module.End ℂ (SpinFermionFock X)), spinHopping x y⁆ = 0 := by
  rw [spinJ_eq_half_spinBilinear_pauli, smul_lie, lie_spinBilinear_spinHopping, smul_zero]

/-- Spin generators `J^a` commute with site electron numbers `n(x)`. -/
@[simp] theorem lie_spinJ_siteElectronNumber (a : Fin 3) (x : X) :
    ⁅(spinJ a : Module.End ℂ (SpinFermionFock X)), siteElectronNumber x⁆ = 0 := by
  rw [siteElectronNumber_eq_spinHopping, lie_spinJ_spinHopping]

/-- Spin generators `J^a` commute with shifted site charge densities `ρ(x)` (line 167). -/
@[simp] theorem lie_spinJ_siteChargeDensity (a : Fin 3) (x : X) :
    ⁅(spinJ a : Module.End ℂ (SpinFermionFock X)), siteChargeDensity x⁆ = 0 := by
  rw [siteChargeDensity_def, lie_sub, lie_spinJ_siteElectronNumber, Ring.lie_def, mul_one,
    one_mul, sub_self, sub_zero]

/-- Spin generators `J^a` commute with the total $\mathrm{U}(1)$ charge `Q`. -/
@[simp] theorem lie_spinJ_totalCharge (a : Fin 3) :
    ⁅(spinJ a : Module.End ℂ (SpinFermionFock X)),
      (totalCharge : Module.End ℂ (SpinFermionFock X))⁆ = 0 := by
  rw [totalCharge_def, lie_sum_eq]
  exact Finset.sum_eq_zero fun x _ ↦ lie_spinJ_siteElectronNumber a x

end SpinGenerators

/-! ### 2. Canonical `sl (Fin 2) ℂ` LieModule and Spin Casimir $\vec{J}^2$ -/

private lemma isSl2Triple_slFinTwoBasis :
    IsSl2Triple (TauCeti.slFinTwoBasis ℂ 2) (TauCeti.slFinTwoBasis ℂ 0)
      (TauCeti.slFinTwoBasis ℂ 1) := by
  rw [TauCeti.slFinTwoBasis_zero, TauCeti.slFinTwoBasis_one, TauCeti.slFinTwoBasis_two]
  exact TauCeti.isSl2Triple_single (R := ℂ) zero_ne_one

private lemma toLieSubalgebra_slFinTwoBasis_eq_top :
    isSl2Triple_slFinTwoBasis.toLieSubalgebra ℂ = ⊤ := by
  have h := TauCeti.toLieSubalgebra_isSl2Triple_single_eq_top (R := ℂ)
    (zero_ne_one : (0 : Fin 2) ≠ 1)
  simpa [isSl2Triple_slFinTwoBasis] using h

private lemma end_comm_apply {X : Type*} {A B : Module.End ℂ (SpinFermionFock X)}
    (h : ⁅A, B⁆ = 0) (v : SpinFermionFock X) : A (B v) = B (A v) := by
  rw [Ring.lie_def] at h
  simpa only [mul_apply_eq_comp] using LinearMap.congr_fun (sub_eq_zero.mp h) v

section SpinSl2AndCasimir

/-- Canonical Lie algebra homomorphism `sl (Fin 2) ℂ →ₗ⁅ℂ⁆ Module.End ℂ (SpinFermionFock X)`
sending each traceless `2 × 2` matrix `M` to `∑_x ∑_{σ,τ} M_{στ} ψ_σ†(x) ψ_τ(x)`. -/
noncomputable def spinSl2Hom (X : Type*) [Fintype X] :
    LieAlgebra.SpecialLinear.sl (Fin 2) ℂ →ₗ⁅ℂ⁆ Module.End ℂ (SpinFermionFock X) where
  toFun M := spinBilinear X (M : Matrix (Fin 2) (Fin 2) ℂ)
  map_add' M N := map_add (spinBilinear X) M.1 N.1
  map_smul' c M := map_smul (spinBilinear X) c M.1
  map_lie' {M N} := by rw [LieAlgebra.SpecialLinear.sl_bracket, ← lie_spinBilinear]

variable {X : Type*} [Fintype X]

/-- Explicit matrix-entry expansion of `spinSl2Hom X M`. -/
theorem spinSl2Hom_apply (M : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) :
    spinSl2Hom X M = ∑ x : X, ∑ σ : Fin 2, ∑ τ : Fin 2,
      (M : Matrix (Fin 2) (Fin 2) ℂ) σ τ • (fermionCreate σ x ∘ₗ fermionAnnih τ x) := (rfl)

/-- Canonical `LieRingModule` structure of `sl (Fin 2) ℂ` on `SpinFermionFock X`. -/
noncomputable instance instLieRingModuleSpinFermionFock :
    LieRingModule (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) (SpinFermionFock X) :=
  LieRingModule.compLieHom (SpinFermionFock X) (spinSl2Hom X)

/-- Canonical `LieModule ℂ (sl (Fin 2) ℂ)` representation on `SpinFermionFock X`. -/
noncomputable instance instLieModuleSpinFermionFock :
    LieModule ℂ (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) (SpinFermionFock X) :=
  LieModule.compLieHom (SpinFermionFock X) (spinSl2Hom X)

/-- Elimination lemma identifying the `sl (Fin 2) ℂ` Lie-module action with `spinSl2Hom`. -/
theorem lie_eq_spinSl2Hom_apply (M : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)
    (v : SpinFermionFock X) : ⁅M, v⁆ = spinSl2Hom X M v :=
  LieRingModule.compLieHom_apply (SpinFermionFock X) (spinSl2Hom X) M v

/-- The standard raising element `e = E₀₁` of `sl (Fin 2) ℂ` acts as `spinPlus`. -/
theorem lie_slFinTwoBasis_zero (v : SpinFermionFock X) :
    ⁅TauCeti.slFinTwoBasis ℂ 0, v⁆ = spinPlus v := by
  rw [lie_eq_spinSl2Hom_apply, spinPlus_eq_spinBilinear]
  exact DFunLike.congr_fun (congrArg (spinBilinear X) (by simp)) v

/-- The standard lowering element `f = E₁₀` of `sl (Fin 2) ℂ` acts as `spinMinus`. -/
theorem lie_slFinTwoBasis_one (v : SpinFermionFock X) :
    ⁅TauCeti.slFinTwoBasis ℂ 1, v⁆ = spinMinus v := by
  rw [lie_eq_spinSl2Hom_apply, spinMinus_eq_spinBilinear]
  exact DFunLike.congr_fun (congrArg (spinBilinear X) (by simp)) v

/-- The standard Cartan element `h = E₀₀ - E₁₁` of `sl (Fin 2) ℂ` acts as `2 • spinJ 2`. -/
theorem lie_slFinTwoBasis_two (v : SpinFermionFock X) :
    ⁅TauCeti.slFinTwoBasis ℂ 2, v⁆ = ((2 : ℂ) • spinJ 2) v := by
  rw [lie_eq_spinSl2Hom_apply, two_spinJ_two_eq_spinBilinear]
  exact DFunLike.congr_fun (congrArg (spinBilinear X) (by simp)) v

/-- Every element of `spinSl2Hom X` commutes with every spin-summed hopping `spinHopping x y`. -/
@[simp] theorem lie_spinSl2Hom_spinHopping (M : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) (x y : X) :
    ⁅spinSl2Hom X M, spinHopping x y⁆ = 0 :=
  lie_spinBilinear_spinHopping M.1 x y

/-- `sl (Fin 2) ℂ`-equivariance of spin-summed hopping `spinHopping x y`. -/
@[simp] theorem lie_spinHopping_apply (M : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) (x y : X)
    (v : SpinFermionFock X) : ⁅M, spinHopping x y v⁆ = spinHopping x y ⁅M, v⁆ := by
  rw [lie_eq_spinSl2Hom_apply, lie_eq_spinSl2Hom_apply]
  exact end_comm_apply (lie_spinSl2Hom_spinHopping M x y) v

/-- `sl (Fin 2) ℂ`-equivariance of site electron number `siteElectronNumber x`. -/
@[simp] theorem lie_siteElectronNumber_apply (M : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) (x : X)
    (v : SpinFermionFock X) : ⁅M, siteElectronNumber x v⁆ = siteElectronNumber x ⁅M, v⁆ := by
  rw [siteElectronNumber_eq_spinHopping, lie_spinHopping_apply]

/-- `sl (Fin 2) ℂ`-equivariance of shifted site charge density `siteChargeDensity x`. -/
theorem lie_siteChargeDensity_apply (M : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) (x : X)
    (v : SpinFermionFock X) : ⁅M, siteChargeDensity x v⁆ = siteChargeDensity x ⁅M, v⁆ := by
  rw [siteChargeDensity_apply, siteChargeDensity_apply, lie_sub, lie_siteElectronNumber_apply]

/-- `sl (Fin 2) ℂ`-equivariance of total charge `totalCharge`. -/
@[simp] theorem lie_totalCharge_apply (M : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)
    (v : SpinFermionFock X) : ⁅M, totalCharge v⁆ = totalCharge ⁅M, v⁆ := by
  rw [totalCharge_def, LinearMap.sum_apply, lie_sum_eq, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun x _ ↦ lie_siteElectronNumber_apply M x v

/-- Quadratic spin Casimir operator `J⃗² = ∑_{a=1}^3 (J^a)²` on `SpinFermionFock X`. -/
noncomputable def spinCasimir : Module.End ℂ (SpinFermionFock X) := ∑ a : Fin 3, spinJ a ^ 2

theorem spinCasimir_def :
    (spinCasimir : Module.End ℂ (SpinFermionFock X)) = ∑ a : Fin 3, spinJ a ^ 2 := (rfl)

@[simp] theorem adjoint_spinCasimir :
    LinearMap.adjoint (spinCasimir : Module.End ℂ (SpinFermionFock X)) = spinCasimir := by
  rw [spinCasimir_def, map_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [sq, Module.End.mul_eq_comp, LinearMap.adjoint_comp, adjoint_spinJ]

/-- Exact bridge `J⃗² = (1/2) Ω_{sl₂}` relating `spinCasimir` on `SpinFermionFock X` to
`TauCeti.sl2Casimir` for the standard `sl (Fin 2) ℂ` basis `(h, e, f)`. -/
theorem spinCasimir_eq_half_sl2Casimir :
    (spinCasimir : Module.End ℂ (SpinFermionFock X)) =
      (2 : ℂ)⁻¹ • TauCeti.sl2Casimir ℂ (TauCeti.slFinTwoBasis ℂ 2)
        (TauCeti.slFinTwoBasis ℂ 0) (TauCeti.slFinTwoBasis ℂ 1) (SpinFermionFock X) := by
  ext u
  rw [spinCasimir_def, Fin.sum_univ_three, LinearMap.smul_apply, TauCeti.sl2Casimir_apply]
  simp_rw [lie_slFinTwoBasis_zero, lie_slFinTwoBasis_one, lie_slFinTwoBasis_two]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, sq, mul_apply_eq_comp, map_smul, smul_add,
    smul_smul]
  have h01 : spinJ 0 (spinJ 0 u) + spinJ 1 (spinJ 1 u) =
      (2 : ℂ)⁻¹ • spinPlus (spinMinus u) + (2 : ℂ)⁻¹ • spinMinus (spinPlus u) := by
    let q : ℂ := (2 : ℂ)⁻¹ * (2 : ℂ)⁻¹
    let a := spinPlus (spinPlus u); let b := spinPlus (spinMinus u)
    let c := spinMinus (spinPlus u); let d := spinMinus (spinMinus u)
    have h0 : spinJ 0 (spinJ 0 u) = q • (a + b + (c + d)) := by
      rw [spinJ_zero]; simp only [q, a, b, c, d, LinearMap.smul_apply, LinearMap.add_apply,
        map_smul, map_add, smul_add, smul_smul]; abel
    have h1 : spinJ 1 (spinJ 1 u) = (-q) • (a - b - (c - d)) := by
      rw [spinJ_one]; simp only [a, b, c, d, LinearMap.smul_apply, LinearMap.sub_apply, map_smul,
        map_sub, smul_sub, smul_smul]
      have hI : (-(Complex.I / 2)) * (-(Complex.I / 2)) = -q := by
        dsimp only [q]; calc (-(Complex.I / 2)) * (-(Complex.I / 2)) = Complex.I ^ 2 / 4 := by ring
          _ = (-1 : ℂ) / 4 := by rw [Complex.I_sq]
          _ = -((2 : ℂ)⁻¹ * (2 : ℂ)⁻¹) := by ring
      simp only [hI]; abel
    have hq : q + q = (2 : ℂ)⁻¹ := by dsimp only [q]; norm_num
    rw [h0, h1, ← hq, add_smul, add_smul]
    change q • (a + b + (c + d)) + (-q) • (a - b - (c - d)) = q • b + q • b + (q • c + q • c)
    simp only [smul_add, smul_sub, neg_smul]; abel
  have h2 : ((2 : ℂ)⁻¹ * ((2 : ℂ)⁻¹ * (2 * 2))) = (1 : ℂ) := by norm_num
  rw [h01, h2, one_smul]

/-- `spinCasimir` is equivariant with respect to the entire `sl (Fin 2) ℂ` action. -/
@[simp] theorem lie_spinCasimir_apply (M : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)
    (v : SpinFermionFock X) : ⁅M, spinCasimir v⁆ = spinCasimir ⁅M, v⁆ := by
  rw [spinCasimir_eq_half_sl2Casimir, LinearMap.smul_apply, LinearMap.smul_apply, lie_smul]
  congr 1; exact TauCeti.lie_sl2Casimir isSl2Triple_slFinTwoBasis
    (toLieSubalgebra_slFinTwoBasis_eq_top ▸ LieSubalgebra.mem_top M) v

/-- Every spin generator `J^a` commutes with the quadratic spin Casimir `J⃗²`. -/
@[simp] theorem lie_spinJ_spinCasimir (a : Fin 3) :
    ⁅(spinJ a : Module.End ℂ (SpinFermionFock X)),
      (spinCasimir : Module.End ℂ (SpinFermionFock X))⁆ = 0 := by
  have hladder (M : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) (T : Module.End ℂ (SpinFermionFock X))
      (hT : ∀ v, ⁅M, v⁆ = T v) :
      ⁅T, (spinCasimir : Module.End ℂ (SpinFermionFock X))⁆ = 0 := by
    ext v; rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
      ← hT, ← hT, lie_spinCasimir_apply, sub_self, LinearMap.zero_apply]
  have hplus := hladder (TauCeti.slFinTwoBasis ℂ 0) spinPlus lie_slFinTwoBasis_zero
  have hminus := hladder (TauCeti.slFinTwoBasis ℂ 1) spinMinus lie_slFinTwoBasis_one
  fin_cases a
  · change ⁅(spinJ 0 : Module.End ℂ (SpinFermionFock X)), _⁆ = 0
    rw [spinJ_zero, smul_lie, add_lie, hplus, hminus, add_zero, smul_zero]
  · change ⁅(spinJ 1 : Module.End ℂ (SpinFermionFock X)), _⁆ = 0
    rw [spinJ_one, smul_lie, sub_lie, hplus, hminus, sub_zero, smul_zero]
  · have h2 := hladder (TauCeti.slFinTwoBasis ℂ 2) ((2 : ℂ) • spinJ 2) lie_slFinTwoBasis_two
    rw [smul_lie] at h2; exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

end SpinSl2AndCasimir

/-! ### 3. Unitary `SU(2)` Action and `SO(3)` Spin-Expectation Rotation -/

section SpinSingleParticle

private lemma spinAction_left_inv {X : Type*} {A B : Matrix (Fin 2) (Fin 2) ℂ} (hAB : A * B = 1)
    (p : Fin 2 × X → ℂ) (q : Fin 2 × X) :
    (∑ σ : Fin 2, A q.1 σ * ∑ τ : Fin 2, B σ τ * p (τ, q.2)) = p q := by
  simp_rw [Finset.mul_sum, ← mul_assoc]; rw [Finset.sum_comm]
  have hrow (τ : Fin 2) : ∑ σ : Fin 2, A q.1 σ * B σ τ = (1 : Matrix (Fin 2) (Fin 2) ℂ) q.1 τ :=
    congrFun (congrFun hAB q.1) τ
  simp_rw [← Finset.sum_mul, hrow, Matrix.one_apply]; simp

/-- Single-particle unitary representation of `SU(2)` on `Fin 2 × X → ℂ`, rotating the spin index
`σ : Fin 2` by `(g : Matrix (Fin 2) (Fin 2) ℂ)`. -/
noncomputable def spinSingleParticleAction (X : Type*) (g : TauCeti.SU2) :
    (Fin 2 × X → ℂ) ≃ₗ[ℂ] (Fin 2 × X → ℂ) where
  toFun p q := ∑ τ : Fin 2, (g : Matrix (Fin 2) (Fin 2) ℂ) q.1 τ * p (τ, q.2)
  invFun p q := ∑ τ : Fin 2, star (g : Matrix (Fin 2) (Fin 2) ℂ) q.1 τ * p (τ, q.2)
  map_add' p₁ p₂ := by ext q; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c p := by
    ext q; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  left_inv p := funext <| spinAction_left_inv
    (Matrix.mem_unitaryGroup_iff'.mp (Matrix.specialUnitaryGroup_le_unitaryGroup g.2)) p
  right_inv p := funext <| spinAction_left_inv
    (Matrix.mem_unitaryGroup_iff.mp (Matrix.specialUnitaryGroup_le_unitaryGroup g.2)) p

@[simp]
theorem spinSingleParticleAction_apply {X : Type*} (g : TauCeti.SU2) (p : Fin 2 × X → ℂ)
    (σ : Fin 2) (x : X) :
    spinSingleParticleAction X g p (σ, x) =
      ∑ τ : Fin 2, (g : Matrix (Fin 2) (Fin 2) ℂ) σ τ * p (τ, x) := (rfl)

private theorem spinSingleParticleAction_one (X : Type*) :
    spinSingleParticleAction X (1 : TauCeti.SU2) = LinearEquiv.refl ℂ (Fin 2 × X → ℂ) := by
  ext p ⟨σ, x⟩; simp [Matrix.one_apply]

private theorem spinSingleParticleAction_mul (X : Type*) (g h : TauCeti.SU2) :
    spinSingleParticleAction X (g * h) =
      (spinSingleParticleAction X h).trans (spinSingleParticleAction X g) := by
  ext p ⟨σ, x⟩
  simp only [LinearEquiv.trans_apply, spinSingleParticleAction_apply, Submonoid.coe_mul,
    Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

private def su2MatrixOfSpinor (u₀ u₁ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![u₀, -starRingEnd ℂ u₁], ![u₁, starRingEnd ℂ u₀]]

private theorem su2MatrixOfSpinor_mem {u₀ u₁ : ℂ}
    (hu : Complex.normSq u₀ + Complex.normSq u₁ = 1) :
    su2MatrixOfSpinor u₀ u₁ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  have h0 : u₀ * starRingEnd ℂ u₀ = (Complex.normSq u₀ : ℂ) := Complex.mul_conj u₀
  have h1 : u₁ * starRingEnd ℂ u₁ = (Complex.normSq u₁ : ℂ) := Complex.mul_conj u₁
  have hsum : (Complex.normSq u₀ : ℂ) + (Complex.normSq u₁ : ℂ) = 1 := by exact_mod_cast hu
  refine Matrix.mem_specialUnitaryGroup_iff.mpr ⟨Matrix.mem_unitaryGroup_iff.mpr ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j
    · simp only [su2MatrixOfSpinor, Fin.zero_eta, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.star_apply,
        RCLike.star_def, map_neg, RingHomCompTriple.comp_apply, RingHom.id_apply, neg_mul_neg,
        Matrix.one_apply_eq]
      rw [mul_comm (starRingEnd ℂ u₁) u₁, h0, h1, hsum]
    · simp [su2MatrixOfSpinor, Matrix.mul_apply, Fin.sum_univ_two]; ring
    · simp [su2MatrixOfSpinor, Matrix.mul_apply, Fin.sum_univ_two]; ring
    · simp only [su2MatrixOfSpinor, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.star_apply,
        RCLike.star_def, RingHomCompTriple.comp_apply, RingHom.id_apply, Matrix.one_apply_eq]
      rw [mul_comm (starRingEnd ℂ u₀) u₀, h1, h0, add_comm, hsum]
  · simp only [su2MatrixOfSpinor, Matrix.det_fin_two_of, neg_mul, sub_neg_eq_add]
    change u₀ * starRingEnd ℂ u₀ + starRingEnd ℂ u₁ * u₁ = 1
    rw [mul_comm (starRingEnd ℂ u₁) u₁, h0, h1, hsum]

/-- **Sphere transitivity of `SU2.toSO3`**: for every unit vector `ê : EuclideanSpace ℝ (Fin 3)`
with `‖ê‖ = 1`, there exists `g : TauCeti.SU2` rotating the north pole
`e₃ = (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![0, 0, 1]` onto `ê`. -/
theorem exists_su2_toSO3_northPole_eq {ê : EuclideanSpace ℝ (Fin 3)} (hê : ‖ê‖ = 1) :
    ∃ g : TauCeti.SU2,
      (WithLp.equiv 2 (Fin 3 → ℝ)).symm
        ((TauCeti.SU2.toSO3 g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
          (fun b ↦ ((WithLp.equiv 2 (Fin 3 → ℝ)).symm ![(0 : ℝ), 0, 1]) b)) = ê := by
  have hsq : ê 0 ^ 2 + ê 1 ^ 2 + ê 2 ^ 2 = 1 := by
    have h := EuclideanSpace.real_norm_sq_eq ê
    rw [hê, one_pow, Fin.sum_univ_three] at h; linarith
  have hsingle : (fun b ↦ ((WithLp.equiv 2 (Fin 3 → ℝ)).symm ![(0 : ℝ), 0, 1]) b) =
      Pi.single (2 : Fin 3) (1 : ℝ) := by ext b; fin_cases b <;> rfl
  by_cases hz : ê 2 = -1
  · have hx0 : ê 0 = 0 := by nlinarith [sq_nonneg (ê 0), sq_nonneg (ê 1)]
    have hy0 : ê 1 = 0 := by nlinarith [sq_nonneg (ê 0), sq_nonneg (ê 1)]
    let g : TauCeti.SU2 := ⟨su2MatrixOfSpinor 0 1, su2MatrixOfSpinor_mem (by simp)⟩
    refine ⟨g, ?_⟩
    ext i; rw [hsingle, TauCeti.SU2.coe_toSO3]
    change (TauCeti.pauliRotation
      (Submonoid.inclusion Matrix.specialUnitaryGroup_le_unitaryGroup g) *ᵥ Pi.single 2 1) i = ê i
    rw [TauCeti.pauliRotation_mulVec_single_two]
    fin_cases i <;> simp [g, su2MatrixOfSpinor, hx0, hy0, hz]
  · have h1z : 0 < (1 + ê 2) / 2 := by
      have hge : -1 ≤ ê 2 := by nlinarith [sq_nonneg (ê 0), sq_nonneg (ê 1)]
      linarith [lt_of_le_of_ne hge (fun h ↦ hz h.symm)]
    let r : ℝ := Real.sqrt ((1 + ê 2) / 2)
    have hr_ne : r ≠ 0 := (Real.sqrt_pos.mpr h1z).ne'
    have hr_sq : r ^ 2 = (1 + ê 2) / 2 := Real.sq_sqrt h1z.le
    let u₀ : ℂ := (r : ℂ)
    let u₁ : ℂ := ((ê 0 : ℂ) + (ê 1 : ℂ) * Complex.I) / (2 * (r : ℂ))
    have hns0 : Complex.normSq u₀ = (1 + ê 2) / 2 := by rw [Complex.normSq_ofReal, ← sq, hr_sq]
    have hns1 : Complex.normSq u₁ = (1 - ê 2) / 2 := by
      have hnum : Complex.normSq ((ê 0 : ℂ) + (ê 1 : ℂ) * Complex.I) = ê 0 ^ 2 + ê 1 ^ 2 := by
        have hc : (ê 0 : ℂ) + (ê 1 : ℂ) * Complex.I = ⟨ê 0, ê 1⟩ := by apply Complex.ext <;> simp
        rw [hc, Complex.normSq_mk]; ring
      have hden : Complex.normSq (2 * (r : ℂ)) = 4 * r ^ 2 := by
        rw [map_mul, Complex.normSq_ofNat, Complex.normSq_ofReal]; ring
      have hxy : ê 0 ^ 2 + ê 1 ^ 2 = (1 - ê 2) * (1 + ê 2) := by linear_combination hsq
      have h1z_ne : 1 + ê 2 ≠ 0 := by linarith
      rw [map_div₀, hnum, hden, hr_sq, hxy]; field_simp [h1z_ne]; ring
    let g : TauCeti.SU2 := ⟨su2MatrixOfSpinor u₀ u₁,
      su2MatrixOfSpinor_mem (by rw [hns0, hns1]; ring)⟩
    have hprod : 2 * (u₁ * starRingEnd ℂ u₀) = (ê 0 : ℂ) + (ê 1 : ℂ) * Complex.I := by
      have hr_c : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_ne
      dsimp only [u₀, u₁]; rw [Complex.conj_ofReal]; field_simp [hr_c]
    refine ⟨g, ?_⟩
    ext i; rw [hsingle, TauCeti.SU2.coe_toSO3]
    change (TauCeti.pauliRotation
      (Submonoid.inclusion Matrix.specialUnitaryGroup_le_unitaryGroup g) *ᵥ Pi.single 2 1) i = ê i
    rw [TauCeti.pauliRotation_mulVec_single_two]
    have hg00 : ((Submonoid.inclusion Matrix.specialUnitaryGroup_le_unitaryGroup g :
        Matrix.unitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = u₀ := rfl
    have hg10 : ((Submonoid.inclusion Matrix.specialUnitaryGroup_le_unitaryGroup g :
        Matrix.unitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = u₁ := rfl
    rw [hg00, hg10]
    fin_cases i
    · have hre := congrArg Complex.re hprod
      simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero,
        Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero,
        add_zero, mul_one] at hre
      simpa only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Complex.mul_re] using hre
    · have him := congrArg Complex.im hprod
      simp only [Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul, add_zero,
        Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero,
        zero_add, mul_one] at him
      simpa only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
        Complex.mul_im] using him
    · simp only [Fin.reduceFinMk, Matrix.cons_val, hns0]; ring

end SpinSingleParticle

section SpinSU2AndSO3

variable {X : Type*} [Fintype X]

/-- `spinSingleParticleAction X g` preserves the standard single-particle `ℓ²` inner product. -/
theorem spinSingleParticleAction_unitary (g : TauCeti.SU2) (p₁ p₂ : Fin 2 × X → ℂ) :
    ∑ q : Fin 2 × X,
        starRingEnd ℂ (spinSingleParticleAction X g p₁ q) * spinSingleParticleAction X g p₂ q =
      ∑ q : Fin 2 × X, starRingEnd ℂ (p₁ q) * p₂ q := by
  let fG (σ τ : Fin 2) : ℂ := (g : Matrix (Fin 2) (Fin 2) ℂ) σ τ
  have hu : star (g : Matrix (Fin 2) (Fin 2) ℂ) * (g : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (Matrix.specialUnitaryGroup_le_unitaryGroup g.2)
  rw [Fintype.sum_prod_type]; conv_rhs => rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hexp (ρ : Fin 2) :
      starRingEnd ℂ (spinSingleParticleAction X g p₁ (ρ, x)) *
        spinSingleParticleAction X g p₂ (ρ, x) =
      ∑ σ : Fin 2, ∑ τ : Fin 2,
        (starRingEnd ℂ (fG ρ σ) * fG ρ τ) * (starRingEnd ℂ (p₁ (σ, x)) * p₂ (τ, x)) := by
    rw [spinSingleParticleAction_apply, spinSingleParticleAction_apply, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun τ _ ↦ by simp only [fG, map_mul]; ring
  simp_rw [hexp]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Finset.sum_comm]
  have hrow : ∑ τ : Fin 2, ∑ ρ : Fin 2,
      (starRingEnd ℂ (fG ρ σ) * fG ρ τ) * (starRingEnd ℂ (p₁ (σ, x)) * p₂ (τ, x)) =
      ∑ τ : Fin 2, (1 : Matrix (Fin 2) (Fin 2) ℂ) σ τ *
        (starRingEnd ℂ (p₁ (σ, x)) * p₂ (τ, x)) :=
    Finset.sum_congr rfl fun τ _ ↦ by
      rw [← Finset.sum_mul]; exact congrArg (· * _) (congrFun (congrFun hu σ) τ)
  rw [hrow]; simp [Matrix.one_apply]

/-- Second-quantized unitary `SU(2)` group action on `SpinFermionFock X`, obtained via
`fockUnitaryLift` from `spinSingleParticleAction`. -/
noncomputable def spinSU2Action (g : TauCeti.SU2) :
    SpinFermionFock X ≃ₗᵢ[ℂ] SpinFermionFock X :=
  fockUnitaryLift (spinSingleParticleAction X g) (spinSingleParticleAction_unitary g)

theorem spinSU2Action_def (g : TauCeti.SU2) :
    (spinSU2Action g : SpinFermionFock X ≃ₗᵢ[ℂ] SpinFermionFock X) =
      fockUnitaryLift (spinSingleParticleAction X g) (spinSingleParticleAction_unitary g) := (rfl)

private theorem spinSU2Action_apply_eq (g : TauCeti.SU2) (u : FermionFock (Fin 2 × X)) :
    spinSU2Action g u =
      fockUnitaryLift (spinSingleParticleAction X g) (spinSingleParticleAction_unitary g) u := rfl

@[simp]
theorem spinSU2Action_one :
    (spinSU2Action (1 : TauCeti.SU2) : SpinFermionFock X ≃ₗᵢ[ℂ] SpinFermionFock X) =
      LinearIsometryEquiv.refl ℂ (SpinFermionFock X) := by
  have h1 := spinSingleParticleAction_one X
  have hu : ∀ x y : Fin 2 × X → ℂ,
      ∑ q : Fin 2 × X,
        starRingEnd ℂ (LinearEquiv.refl ℂ (Fin 2 × X → ℂ) x q) *
          LinearEquiv.refl ℂ (Fin 2 × X → ℂ) y q =
      ∑ q : Fin 2 × X, starRingEnd ℂ (x q) * y q := fun _ _ ↦ rfl
  have hcongr :
      fockUnitaryLift (spinSingleParticleAction X 1) (spinSingleParticleAction_unitary 1) =
        fockUnitaryLift (LinearEquiv.refl ℂ (Fin 2 × X → ℂ)) hu := by congr 1
  exact hcongr.trans (fockUnitaryLift_refl hu)

/-- Multiplication law `spinSU2Action (g * h) = (spinSU2Action h).trans (spinSU2Action g)`, so
`(g * h)` acts as `u ↦ g (h u)` under left-to-right `.trans` composition. -/
theorem spinSU2Action_mul (g h : TauCeti.SU2) :
    (spinSU2Action (g * h) : SpinFermionFock X ≃ₗᵢ[ℂ] SpinFermionFock X) =
      (spinSU2Action h).trans (spinSU2Action g) := by
  have hm := spinSingleParticleAction_mul X g h
  have hu : ∀ x y : Fin 2 × X → ℂ,
      ∑ q : Fin 2 × X,
        starRingEnd ℂ (((spinSingleParticleAction X h).trans (spinSingleParticleAction X g)) x q) *
          ((spinSingleParticleAction X h).trans (spinSingleParticleAction X g)) y q =
      ∑ q : Fin 2 × X, starRingEnd ℂ (x q) * y q := by
    rw [← hm]; exact spinSingleParticleAction_unitary (g * h)
  have hcongr :
      fockUnitaryLift (spinSingleParticleAction X (g * h))
          (spinSingleParticleAction_unitary (g * h)) =
        fockUnitaryLift ((spinSingleParticleAction X h).trans (spinSingleParticleAction X g)) hu :=
    by congr 1
  exact hcongr.trans (fockUnitaryLift_trans _ _ _ _ hu)

@[simp]
theorem spinSU2Action_mul_apply (g h : TauCeti.SU2) (u : SpinFermionFock X) :
    spinSU2Action (g * h) u = spinSU2Action g (spinSU2Action h u) := by
  rw [spinSU2Action_mul, LinearIsometryEquiv.trans_apply]

@[simp]
theorem spinSU2Action_symm (g : TauCeti.SU2) :
    (spinSU2Action g : SpinFermionFock X ≃ₗᵢ[ℂ] SpinFermionFock X).symm = spinSU2Action g⁻¹ := by
  ext u; refine ((spinSU2Action g).symm_apply_eq).mpr ?_
  rw [← spinSU2Action_mul_apply, mul_inv_cancel, spinSU2Action_one]; rfl

@[simp]
theorem spinSU2Action_fermionVacuum (g : TauCeti.SU2) :
    spinSU2Action g (fermionVacuum : SpinFermionFock X) = fermionVacuum := by
  rw [fermionVacuum_def, spinSU2Action_apply_eq, fockUnitaryLift_vacuum]

private theorem sum_prod_spinSingleParticle_single {V : Type*} [AddCommGroup V] [Module ℂ V]
    {inst : DecidableEq (Fin 2 × X)} (g : TauCeti.SU2) (φ : ℂ →+* ℂ) (σ : Fin 2) (x : X)
    (F : Fin 2 × X → V) :
    ∑ j : Fin 2 × X,
        φ (spinSingleParticleAction X g
          (@Pi.single (Fin 2 × X) (fun _ ↦ ℂ) _ inst (σ, x) 1) j) • F j =
      ∑ τ : Fin 2, φ ((g : Matrix (Fin 2) (Fin 2) ℂ) τ σ) • F (τ, x) := by
  classical
  let e : Fin 2 × X → ℂ := @Pi.single (Fin 2 × X) (fun _ ↦ ℂ) _ inst (σ, x) 1
  have he_eq : e (σ, x) = 1 := @Pi.single_eq_same (Fin 2 × X) (fun _ ↦ ℂ) _ inst (σ, x) 1
  have he_ne {q : Fin 2 × X} (hq : q ≠ (σ, x)) : e q = 0 :=
    @Pi.single_eq_of_ne (Fin 2 × X) (fun _ ↦ ℂ) _ inst (σ, x) q hq 1
  change ∑ j : Fin 2 × X, φ (spinSingleParticleAction X g e j) • F j = _
  rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single x]
  · refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [spinSingleParticleAction_apply, Finset.sum_eq_single σ]
    · rw [he_eq, mul_one]
    · intro ρ _ hρσ; rw [he_ne (fun h ↦ hρσ (congrArg Prod.fst h)), mul_zero]
    · intro hσ; exact absurd (Finset.mem_univ σ) hσ
  · intro y _ hyx
    refine Finset.sum_eq_zero fun τ _ ↦ ?_
    rw [spinSingleParticleAction_apply]
    have hz : ∑ ρ : Fin 2, (g : Matrix (Fin 2) (Fin 2) ℂ) τ ρ * e (ρ, y) = 0 :=
      Finset.sum_eq_zero fun ρ _ ↦ by
        rw [he_ne (fun h ↦ hyx (congrArg Prod.snd h)), mul_zero]
    rw [hz, map_zero, zero_smul]
  · intro hx; exact absurd (Finset.mem_univ x) hx

/-- Action of `spinSU2Action g` on `fermionCreate σ x`. -/
theorem spinSU2Action_fermionCreate (g : TauCeti.SU2) (σ : Fin 2) (x : X)
    (u : SpinFermionFock X) :
    spinSU2Action g (fermionCreate σ x u) =
      ∑ τ : Fin 2, (g : Matrix (Fin 2) (Fin 2) ℂ) τ σ •
        fermionCreate τ x (spinSU2Action g u) := by
  let u' : FermionFock (Fin 2 × X) := u
  have h1 : spinSU2Action g (fermionCreate σ x u) =
      fockUnitaryLift (spinSingleParticleAction X g) (spinSingleParticleAction_unitary g)
        (fockCreate (σ, x) u') := by rw [fermionCreate_def]; rfl
  have h2 := fockUnitaryLift_fockCreate (spinSingleParticleAction X g)
    (spinSingleParticleAction_unitary g) (σ, x) u'
  have h3 := sum_prod_spinSingleParticle_single (inst := fun a b ↦ Classical.propDecidable (a = b))
    g (RingHom.id ℂ) σ x fun j ↦
      fockCreate j (fockUnitaryLift (spinSingleParticleAction X g)
        (spinSingleParticleAction_unitary g) u')
  simp only [RingHom.id_apply] at h3
  exact (h1.trans h2).trans (h3.trans (Finset.sum_congr rfl fun τ _ ↦ by
    rw [← fermionCreate_def]; rfl))

/-- Action of `spinSU2Action g` on `fermionAnnih σ x`. -/
theorem spinSU2Action_fermionAnnih (g : TauCeti.SU2) (σ : Fin 2) (x : X)
    (u : SpinFermionFock X) :
    spinSU2Action g (fermionAnnih σ x u) =
      ∑ τ : Fin 2, starRingEnd ℂ ((g : Matrix (Fin 2) (Fin 2) ℂ) τ σ) •
        fermionAnnih τ x (spinSU2Action g u) := by
  let u' : FermionFock (Fin 2 × X) := u
  have h1 : spinSU2Action g (fermionAnnih σ x u) =
      fockUnitaryLift (spinSingleParticleAction X g) (spinSingleParticleAction_unitary g)
        (fockAnnih (σ, x) u') := by rw [fermionAnnih_def]; rfl
  have h2 := fockUnitaryLift_fockAnnih (spinSingleParticleAction X g)
    (spinSingleParticleAction_unitary g) (σ, x) u'
  have h3 := sum_prod_spinSingleParticle_single (inst := fun a b ↦ Classical.propDecidable (a = b))
    g (starRingEnd ℂ) σ x fun j ↦
      fockAnnih j (fockUnitaryLift (spinSingleParticleAction X g)
        (spinSingleParticleAction_unitary g) u')
  exact (h1.trans h2).trans (h3.trans (Finset.sum_congr rfl fun τ _ ↦ by
    rw [← fermionAnnih_def]; rfl))

/-- `spinSU2Action g` commutes with every spin-summed hopping operator `spinHopping x y`. -/
@[simp] theorem spinSU2Action_spinHopping (g : TauCeti.SU2) (x y : X) (u : SpinFermionFock X) :
    spinSU2Action g (spinHopping x y u) = spinHopping x y (spinSU2Action g u) := by
  let fG (σ τ : Fin 2) : ℂ := (g : Matrix (Fin 2) (Fin 2) ℂ) σ τ
  have hu : (g : Matrix (Fin 2) (Fin 2) ℂ) * star (g : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (Matrix.specialUnitaryGroup_le_unitaryGroup g.2)
  rw [spinHopping_apply, map_sum, spinHopping_apply]
  have hexp (σ : Fin 2) : spinSU2Action g (fermionCreate σ x (fermionAnnih σ y u)) =
      ∑ τ : Fin 2, ∑ ρ : Fin 2, (fG τ σ * starRingEnd ℂ (fG ρ σ)) •
        fermionCreate τ x (fermionAnnih ρ y (spinSU2Action g u)) := by
    rw [spinSU2Action_fermionCreate]; refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [spinSU2Action_fermionAnnih, map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun ρ _ ↦ by simp only [fG, map_smul, smul_smul]
  simp_rw [hexp]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [Finset.sum_comm]
  have hrow : ∑ ρ : Fin 2, ∑ σ : Fin 2,
      (fG τ σ * starRingEnd ℂ (fG ρ σ)) •
        fermionCreate τ x (fermionAnnih ρ y (spinSU2Action g u)) =
      ∑ ρ : Fin 2, (1 : Matrix (Fin 2) (Fin 2) ℂ) τ ρ •
        fermionCreate τ x (fermionAnnih ρ y (spinSU2Action g u)) :=
    Finset.sum_congr rfl fun ρ _ ↦ by
      rw [← Finset.sum_smul]; exact congrArg (· • _) (congrFun (congrFun hu τ) ρ)
  rw [hrow]; simp [Matrix.one_apply]

/-- Commutation of `spinHopping x y` past `spinSU2Action g`. -/
theorem spinHopping_spinSU2Action (g : TauCeti.SU2) (x y : X) (u : SpinFermionFock X) :
    spinHopping x y (spinSU2Action g u) = spinSU2Action g (spinHopping x y u) :=
  (spinSU2Action_spinHopping g x y u).symm

@[simp] theorem spinSU2Action_siteElectronNumber (g : TauCeti.SU2) (x : X)
    (u : SpinFermionFock X) :
    spinSU2Action g (siteElectronNumber x u) = siteElectronNumber x (spinSU2Action g u) := by
  rw [siteElectronNumber_eq_spinHopping, spinSU2Action_spinHopping]

theorem siteElectronNumber_spinSU2Action (g : TauCeti.SU2) (x : X) (u : SpinFermionFock X) :
    siteElectronNumber x (spinSU2Action g u) = spinSU2Action g (siteElectronNumber x u) :=
  (spinSU2Action_siteElectronNumber g x u).symm

theorem spinSU2Action_siteChargeDensity (g : TauCeti.SU2) (x : X) (u : SpinFermionFock X) :
    spinSU2Action g (siteChargeDensity x u) = siteChargeDensity x (spinSU2Action g u) := by
  rw [siteChargeDensity_apply, map_sub, spinSU2Action_siteElectronNumber, siteChargeDensity_apply]

/-- Commutation of shifted site charge density `siteChargeDensity x` past `spinSU2Action g`. -/
theorem siteChargeDensity_spinSU2Action (g : TauCeti.SU2) (x : X) (u : SpinFermionFock X) :
    siteChargeDensity x (spinSU2Action g u) = spinSU2Action g (siteChargeDensity x u) :=
  (spinSU2Action_siteChargeDensity g x u).symm

@[simp] theorem spinSU2Action_totalCharge (g : TauCeti.SU2) (u : SpinFermionFock X) :
    spinSU2Action g (totalCharge u) = totalCharge (spinSU2Action g u) := by
  rw [totalCharge_def, LinearMap.sum_apply, map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun x _ ↦ spinSU2Action_siteElectronNumber g x u

theorem totalCharge_spinSU2Action (g : TauCeti.SU2) (u : SpinFermionFock X) :
    totalCharge (spinSU2Action g u) = spinSU2Action g (totalCharge u) :=
  (spinSU2Action_totalCharge g u).symm

private theorem spinSU2Action_symm_spinBilinear (g : TauCeti.SU2) (A : Matrix (Fin 2) (Fin 2) ℂ)
    (u : SpinFermionFock X) :
    (spinSU2Action g).symm (spinBilinear X A (spinSU2Action g u)) =
      spinBilinear X
        (star (g : Matrix (Fin 2) (Fin 2) ℂ) * A * (g : Matrix (Fin 2) (Fin 2) ℂ)) u := by
  let gM : Matrix (Fin 2) (Fin 2) ℂ := g
  let fA (σ τ : Fin 2) : ℂ := A σ τ
  let fGs (ρ σ : Fin 2) : ℂ := (star gM) ρ σ
  let fG (τ μ : Fin 2) : ℂ := gM τ μ
  let fRes (ρ μ : Fin 2) : ℂ := (star gM * A * gM) ρ μ
  have hsite (x : X) (σ τ : Fin 2) :
      (spinSU2Action g).symm (fermionCreate σ x (fermionAnnih τ x (spinSU2Action g u))) =
        ∑ ρ : Fin 2, ∑ μ : Fin 2,
          (fGs ρ σ * fG τ μ) • fermionCreate ρ x (fermionAnnih μ x u) := by
    rw [spinSU2Action_symm, spinSU2Action_fermionCreate, spinSU2Action_fermionAnnih]
    simp only [map_sum, map_smul, Finset.smul_sum, smul_smul, ← spinSU2Action_mul_apply,
      inv_mul_cancel, spinSU2Action_one]
    have hginv : ((g⁻¹ : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) = star gM := rfl
    rw [hginv]; refine Finset.sum_congr rfl fun ρ _ ↦ Finset.sum_congr rfl fun μ _ ↦ ?_
    simp only [fGs, fG, Matrix.star_apply, starRingEnd_apply, star_star]; rfl
  rw [spinBilinear_apply, spinBilinear_apply, LinearMap.sum_apply, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hrhs : ((∑ ρ : Fin 2, ∑ μ : Fin 2,
      (star gM * A * gM) ρ μ • (fermionCreate ρ x ∘ₗ fermionAnnih μ x)) u) =
      ∑ ρ : Fin 2, ∑ μ : Fin 2, fRes ρ μ • fermionCreate ρ x (fermionAnnih μ x u) := by
    rw [LinearMap.sum_apply]; refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    rw [LinearMap.sum_apply]; exact Finset.sum_congr rfl fun μ _ ↦ rfl
  have hexp :
      (spinSU2Action g).symm
        ((∑ σ : Fin 2, ∑ τ : Fin 2, A σ τ • (fermionCreate σ x ∘ₗ fermionAnnih τ x))
          (spinSU2Action g u)) =
      ∑ p : Fin 2 × Fin 2, ∑ q : Fin 2 × Fin 2,
        (fA p.1 p.2 * (fGs q.1 p.1 * fG p.2 q.2)) • fermionCreate q.1 x (fermionAnnih q.2 x u) := by
    rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
    rw [LinearMap.sum_apply, map_sum]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [LinearMap.sum_apply, map_sum]; refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [LinearMap.smul_apply, LinearMap.comp_apply, map_smul, hsite, Finset.smul_sum]
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun μ _ ↦ by rw [smul_smul]
  rw [hexp, hrhs, Finset.sum_comm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ρ _ ↦ Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [Fintype.sum_prod_type]; dsimp only
  simp_rw [← Finset.sum_smul]; congr 1
  dsimp only [fRes]; simp only [Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ by
    dsimp only [fA, fGs, fG]; ring

/-- Real `3`-vector of spin expectation values `(Re ⟪u, J^a u⟫_ℂ)_{a=1}^3` in
`EuclideanSpace ℝ (Fin 3)` (line 670). -/
noncomputable def spinExpectationVec (u : SpinFermionFock X) : EuclideanSpace ℝ (Fin 3) :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm fun a : Fin 3 ↦ (⟪u, spinJ a u⟫_ℂ).re

@[simp] theorem spinExpectationVec_apply (u : SpinFermionFock X) (a : Fin 3) :
    spinExpectationVec u a = (⟪u, spinJ a u⟫_ℂ).re := (rfl)

/-- Exact `SO(3)` rotation law of spin expectation under the unitary `SU(2)` action:
`⟨g u, J^a (g u)⟩ = ∑_b (SU2.toSO3 g)_{ab} ⟨u, J^b u⟩`. -/
theorem spinExpectationVec_spinSU2Action (g : TauCeti.SU2) (u : SpinFermionFock X) (a : Fin 3) :
    spinExpectationVec (spinSU2Action g u) a =
      ((TauCeti.SU2.toSO3 g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
        (fun b ↦ spinExpectationVec u b)) a := by
  let gM : Matrix (Fin 2) (Fin 2) ℂ := g
  have hso3 (v : Fin 3 → ℝ) :
      TauCeti.pauli ((TauCeti.SU2.toSO3 g⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v) =
        star gM * TauCeti.pauli v * gM := by
    have hp := TauCeti.pauli_pauliRotation_mulVec
      (Submonoid.inclusion Matrix.specialUnitaryGroup_le_unitaryGroup g⁻¹) v
    rw [← TauCeti.SU2.coe_toSO3] at hp
    have hgi : ((Submonoid.inclusion Matrix.specialUnitaryGroup_le_unitaryGroup g⁻¹ :
        Matrix.unitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = star gM := rfl
    simpa [hgi, star_star] using hp
  have hconj : (spinSU2Action g).symm (spinJ a (spinSU2Action g u)) =
      (∑ b : Fin 3,
        (((TauCeti.SU2.toSO3 g⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ Pi.single a (1 : ℝ)) b : ℂ) •
          spinJ b) u := by
    rw [spinJ_eq_half_spinBilinear_pauli a, LinearMap.smul_apply, map_smul,
      spinSU2Action_symm_spinBilinear, ← hso3, ← LinearMap.smul_apply,
      ← sum_smul_spinJ_eq_half_spinBilinear_pauli (X := X)]
  have hleft : ⟪spinSU2Action g u, spinJ a (spinSU2Action g u)⟫_ℂ =
      ⟪u, (spinSU2Action g).symm (spinJ a (spinSU2Action g u))⟫_ℂ := by
    rw [← (spinSU2Action g).inner_map_map u ((spinSU2Action g).symm (spinJ a (spinSU2Action g u))),
      LinearIsometryEquiv.apply_symm_apply]
  rw [spinExpectationVec_apply, hleft, hconj, LinearMap.sum_apply, inner_sum, Complex.re_sum]
  have hinv_eq : (TauCeti.SU2.toSO3 g⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) =
      star (TauCeti.SU2.toSO3 g : Matrix (Fin 3) (Fin 3) ℝ) :=
    (left_inv_eq_right_inv
      (Matrix.mem_unitaryGroup_iff'.mp (TauCeti.SU2.toSO3 g).2.1)
      (by rw [← Submonoid.coe_mul, ← map_mul, mul_inv_cancel, map_one, OneMemClass.coe_one])).symm
  have hmat : ((TauCeti.SU2.toSO3 g⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ Pi.single a (1 : ℝ)) =
      fun b ↦ (TauCeti.SU2.toSO3 g : Matrix (Fin 3) (Fin 3) ℝ) a b := by
    ext b; rw [hinv_eq]; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [hmat]
  simp only [LinearMap.smul_apply, inner_smul_right, Complex.re_ofReal_mul, Matrix.mulVec,
    dotProduct, spinExpectationVec_apply]

/-- Vector-level `SO(3)` rotation law for `spinExpectationVec` in `EuclideanSpace ℝ (Fin 3)`. -/
theorem spinExpectationVec_spinSU2Action_eq (g : TauCeti.SU2) (u : SpinFermionFock X) :
    spinExpectationVec (spinSU2Action g u) =
      (WithLp.equiv 2 (Fin 3 → ℝ)).symm
        ((TauCeti.SU2.toSO3 g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ (fun b ↦ spinExpectationVec u b)) :=
  PiLp.ext (spinExpectationVec_spinSU2Action g u)

/-- Unitary `SU(2)` spin rotations preserve the Euclidean norm of `spinExpectationVec`. -/
@[simp] theorem norm_spinExpectationVec_spinSU2Action (g : TauCeti.SU2) (u : SpinFermionFock X) :
    ‖spinExpectationVec (spinSU2Action g u)‖ = ‖spinExpectationVec u‖ := by
  have hsq : ‖spinExpectationVec (spinSU2Action g u)‖ ^ 2 = ‖spinExpectationVec u‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    simp_rw [spinExpectationVec_spinSU2Action]
    have hdot := TauCeti.dotProduct_pauliRotation_mulVec
      (Submonoid.inclusion Matrix.specialUnitaryGroup_le_unitaryGroup g)
      (fun b ↦ spinExpectationVec u b) (fun b ↦ spinExpectationVec u b)
    rw [← TauCeti.SU2.coe_toSO3] at hdot; simpa only [dotProduct, sq] using hdot
  nlinarith [norm_nonneg (spinExpectationVec (spinSU2Action g u)),
    norm_nonneg (spinExpectationVec u)]

/-- Any state `u` whose spin expectation is polarized along the north pole with amplitude `c` can
be rotated by `spinSU2Action g` to point along any unit vector `ê ∈ S²` with amplitude `c`
(lines 667–672). -/
theorem exists_spinSU2Action_spinExpectationVec_eq_smul {u : SpinFermionFock X} {c : ℝ}
    (hu : spinExpectationVec u = c • (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![0, 0, 1])
    {ê : EuclideanSpace ℝ (Fin 3)} (hê : ‖ê‖ = 1) :
    ∃ g : TauCeti.SU2, spinExpectationVec (spinSU2Action g u) = c • ê := by
  obtain ⟨g, hg⟩ := exists_su2_toSO3_northPole_eq hê
  refine ⟨g, ?_⟩; rw [spinExpectationVec_spinSU2Action_eq, hu]
  have hsmul : (fun b ↦ (c • (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![(0 : ℝ), 0, 1]) b) =
      c • fun b ↦ ((WithLp.equiv 2 (Fin 3 → ℝ)).symm ![(0 : ℝ), 0, 1]) b := rfl
  rw [hsmul, Matrix.mulVec_smul]; ext i
  exact congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ c * v i) hg

end SpinSU2AndSO3

end Papers.arxiv_2211_09282
