module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roger Plymen, "$2$-Spinors via Linear
   Algebra", arXiv:2204.12842 (v1), https://arxiv.org/abs/2204.12842. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.LinearAlgebra.CliffordAlgebra.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv
public import Mathlib.Topology.Algebra.PontryaginDual
public import Papers.arxiv_2204_12842.CliffordAlgebra
public import Papers.arxiv_2204_12842.CliffordSpinors
public import Papers.arxiv_2204_12842.ConjugateSpace
public import Papers.arxiv_2204_12842.SymplecticForm
public import Papers.arxiv_2204_12842.WorldMetric

import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.ModuleTopology
import TauCeti.Analysis.Complex.Circle
import TauCeti.Topology.Algebra.Module.ModuleTopology

/-!
# Momentum Space, Pontryagin Duality, and Dirac $\gamma$-Matrices

Formalization of Section 2.2 (`Momentum space`, lines 597--690) and the algebraic part of
Section 3.3 (`Dirac equation`, lines 959--983) of Roger Plymen, "$2$-Spinors via Linear Algebra"
(`arXiv:2204.12842v1`). Constructs $\pi = A \otimes \overline{A}$ on
$S \otimes_\mathbb{C} \overline{S}$ and $\tau = A \oplus \overline{A}$ on
$\mathfrak{S} = S \oplus \overline{S}$, Pontryagin duality
$V \simeq \widehat{V} = \mathbb{P}^4$, the dual basis $\{v_\mu\}$ and
$\mathrm{SL}(S)$-equivariant isometry, the Clifford morphism on
$\mathbb{P}^4$, $\gamma_\mu = \phi(v_\mu)$, and $\slashed{p}$. The
tempered-distribution Fourier equivalence for the Dirac equation (with explicit nonzero
plane-wave / delta solutions) is formalized in `Papers.arxiv_2204_12842.DiracFourier`.

## Source correspondence
- `main.tex` lines 597--690 and lines 959--983.

## Formalization Notes

None.
-/

public section

open scoped TensorProduct

namespace Papers.arxiv_2204_12842

open ConjugateSpace

/-! ### Canonical $\mathrm{SL}(S)$-representations $\pi$ and $\tau$
(`main.tex` L681-690, L726-758) -/

section SLRepresentations

variable (S : Type*) [AddCommGroup S] [Module ℂ S]

private noncomputable def spinorTensorLinearEquiv (A : SpecialLinearS S) :
    (S ⊗[ℂ] ConjugateSpace S) ≃ₗ[ℂ] (S ⊗[ℂ] ConjugateSpace S) :=
  TensorProduct.congr (A : LinearMap.GeneralLinearGroup ℂ S).toLinearEquiv
    (conjSL S A : LinearMap.GeneralLinearGroup ℂ (ConjugateSpace S)).toLinearEquiv

/-- The canonical $\mathrm{SL}(S)$-representation $\pi(A) = A \otimes \overline{A}$ on
$S \otimes_\mathbb{C} \overline{S}$ (`main.tex` lines 681--684). -/
noncomputable def spinorTensorRep :
    SpecialLinearS S →* LinearMap.GeneralLinearGroup ℂ (S ⊗[ℂ] ConjugateSpace S) where
  toFun A := LinearMap.GeneralLinearGroup.ofLinearEquiv (spinorTensorLinearEquiv S A)
  map_one' := Units.ext <| TensorProduct.ext' fun x y ↦ by
    change (spinorTensorLinearEquiv S 1) (x ⊗ₜ[ℂ] y) = x ⊗ₜ[ℂ] y; simp [spinorTensorLinearEquiv]
  map_mul' A B := Units.ext <| TensorProduct.ext' fun x y ↦ by
    change (spinorTensorLinearEquiv S (A * B)) (x ⊗ₜ[ℂ] y) =
      (spinorTensorLinearEquiv S A) ((spinorTensorLinearEquiv S B) (x ⊗ₜ[ℂ] y))
    simp [spinorTensorLinearEquiv]

variable {S}

@[simp] theorem spinorTensorRep_tmul (A : SpecialLinearS S) (x : S) (y : ConjugateSpace S) :
    spinorTensorRep S A • (x ⊗ₜ[ℂ] y) = (A • x) ⊗ₜ[ℂ] (conjSL S A • y) := by rfl

theorem spinorTensorRep_tmul_toConj (A : SpecialLinearS S) (x y : S) :
    spinorTensorRep S A • (x ⊗ₜ[ℂ] toConj y) = (A • x) ⊗ₜ[ℂ] toConj (A • y) := by
  rw [spinorTensorRep_tmul, conjSL_smul_toConj]

/-- $\pi(A)$ commutes with the conjugation involution $J$ (`main.tex` lines 729--735). -/
theorem spinorTensorRep_comm_spinorConj (A : SpecialLinearS S) (u : S ⊗[ℂ] ConjugateSpace S) :
    spinorTensorRep S A • spinorConj S u = spinorConj S (spinorTensorRep S A • u) := by
  induction u using TensorProduct.inductionOn with
  | tmul x y => obtain ⟨y, rfl⟩ : ∃ y₀, toConj y₀ = y := ⟨y.ofConj, toConj_ofConj y⟩; simp
  | add u v hu hv => rw [map_add, smul_add, smul_add, map_add, hu, hv]

/-- $\pi(A)$ leaves the real subspace $V = \mathrm{Fix}(J)$ invariant (`main.tex` line 738). -/
theorem spinorTensorRep_mem_worldSubspace {A : SpecialLinearS S}
    {u : S ⊗[ℂ] ConjugateSpace S} (hu : u ∈ worldSubspace S) :
    spinorTensorRep S A • u ∈ worldSubspace S := by
  rw [mem_worldSubspace] at hu ⊢; rw [← spinorTensorRep_comm_spinorConj, hu]

private noncomputable def worldLinearEquiv (A : SpecialLinearS S) :
    worldSubspace S ≃ₗ[ℝ] worldSubspace S where
  toFun v := ⟨spinorTensorRep S A • (v : S ⊗[ℂ] ConjugateSpace S),
    spinorTensorRep_mem_worldSubspace v.2⟩
  invFun v := ⟨spinorTensorRep S A⁻¹ • (v : S ⊗[ℂ] ConjugateSpace S),
    spinorTensorRep_mem_worldSubspace v.2⟩
  map_add' _ _ := Subtype.ext (smul_add _ _ _)
  map_smul' r v := Subtype.ext <| by
    change spinorTensorRep S A • (r • (v : S ⊗[ℂ] ConjugateSpace S)) =
      r • (spinorTensorRep S A • (v : S ⊗[ℂ] ConjugateSpace S))
    rw [← algebraMap_smul ℂ r, ← algebraMap_smul ℂ r, Complex.coe_algebraMap, smul_comm]
  left_inv v := Subtype.ext <| by
    change spinorTensorRep S A⁻¹ • (spinorTensorRep S A • (v : S ⊗[ℂ] ConjugateSpace S)) = v
    rw [← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]
  right_inv v := Subtype.ext <| by
    change spinorTensorRep S A • (spinorTensorRep S A⁻¹ • (v : S ⊗[ℂ] ConjugateSpace S)) = v
    rw [← mul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul]

variable (S) in
/-- Restriction of $\pi(A)$ to $V = \mathrm{Fix}(J)$ (`main.tex` lines 726--758). -/
noncomputable def worldRep :
    SpecialLinearS S →* LinearMap.GeneralLinearGroup ℝ (worldSubspace S) where
  toFun A := LinearMap.GeneralLinearGroup.ofLinearEquiv (worldLinearEquiv A)
  map_one' := Units.ext <| LinearMap.ext fun v ↦ Subtype.ext <| by
    change spinorTensorRep S 1 • (v : S ⊗[ℂ] ConjugateSpace S) = v; rw [map_one, one_smul]
  map_mul' A B := Units.ext <| LinearMap.ext fun v ↦ Subtype.ext <| by
    change spinorTensorRep S (A * B) • (v : S ⊗[ℂ] ConjugateSpace S) =
      spinorTensorRep S A • (spinorTensorRep S B • (v : S ⊗[ℂ] ConjugateSpace S))
    rw [map_mul, mul_smul]

@[simp] theorem coe_worldRep_smul (A : SpecialLinearS S) (v : worldSubspace S) :
    ((worldRep S A • v : worldSubspace S) : S ⊗[ℂ] ConjugateSpace S) =
      spinorTensorRep S A • (v : S ⊗[ℂ] ConjugateSpace S) := by rfl

variable (S) in
/-- The `MulAction` of $\mathrm{SL}(S)$ on the world-vector space $V$ via `worldRep`. -/
@[instance_reducible]
noncomputable def worldSLAction : MulAction (SpecialLinearS S) (worldSubspace S) where
  smul A v := worldRep S A • v
  one_smul v := by change worldRep S 1 • v = v; rw [map_one, one_smul]
  mul_smul A B v := by
    change worldRep S (A * B) • v = worldRep S A • (worldRep S B • v); rw [map_mul, mul_smul]

/-- $\pi(A)$ preserves $h = \varepsilon \otimes \overline{\varepsilon}$ (`main.tex` L740-746). -/
theorem worldBilinComplex_spinorTensorRep (hS : Module.finrank ℂ S = 2)
    (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ) (A : SpecialLinearS S) (X Y : S ⊗[ℂ] ConjugateSpace S) :
    worldBilinComplex φ (spinorTensorRep S A • X) (spinorTensorRep S A • Y) =
      worldBilinComplex φ X Y := by
  induction X using TensorProduct.inductionOn with
  | tmul a b =>
    induction Y using TensorProduct.inductionOn with
    | tmul c d =>
      simp only [spinorTensorRep_tmul, worldBilinComplex_tmul]
      rw [symplecticForm_specialLinearS_invariant hS φ A a c,
        conjSymplecticForm_conjSL_invariant hS φ A b d]
    | add _ _ h₁ h₂ => rw [smul_add, map_add, map_add, h₁, h₂]
  | add _ _ h₁ h₂ =>
    rw [smul_add, map_add, LinearMap.add_apply, map_add, LinearMap.add_apply, h₁, h₂]

/-- $\pi(A)|_V$ preserves the real Lorentz bilinear form $g = h|_V$. -/
theorem worldBilinReal_worldRep (hS : Module.finrank ℂ S = 2)
    (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ) (A : SpecialLinearS S) (x y : worldSubspace S) :
    worldBilinReal φ (worldRep S A • x) (worldRep S A • y) = worldBilinReal φ x y := by
  apply Complex.ofReal_injective
  rw [worldBilinReal_apply, worldBilinReal_apply, coe_worldRep_smul, coe_worldRep_smul]
  exact worldBilinComplex_spinorTensorRep hS φ A x y

/-- **Lemma (`main.tex` lines 726--747)**: $\pi|_V$ preserves the Lorentz quadratic form $Q$. -/
theorem worldQuadraticForm_worldRep (hS : Module.finrank ℂ S = 2)
    (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ) (A : SpecialLinearS S) (x : worldSubspace S) :
    worldQuadraticForm φ (worldRep S A • x) = worldQuadraticForm φ x := by
  rw [worldQuadraticForm_apply, worldQuadraticForm_apply]; exact worldBilinReal_worldRep hS φ A x x

private noncomputable def diracSpinorLinearEquiv (A : SpecialLinearS S) :
    DiracSpinorSpace S ≃ₗ[ℂ] DiracSpinorSpace S :=
  LinearEquiv.prodCongr (A : LinearMap.GeneralLinearGroup ℂ S).toLinearEquiv
    (conjSL S A : LinearMap.GeneralLinearGroup ℂ (ConjugateSpace S)).toLinearEquiv

variable (S) in
/-- The canonical $\mathrm{SL}(S)$-representation $\tau(A) = A \oplus \overline{A}$ on
$\mathfrak{S} = S \oplus \overline{S}$ (`main.tex` lines 686--690). -/
noncomputable def diracSpinorRep :
    SpecialLinearS S →* LinearMap.GeneralLinearGroup ℂ (DiracSpinorSpace S) where
  toFun A := LinearMap.GeneralLinearGroup.ofLinearEquiv (diracSpinorLinearEquiv A)
  map_one' := Units.ext <| LinearMap.ext fun ⟨a, b⟩ ↦ by
    change diracSpinorLinearEquiv 1 (a, b) = (a, b); simp [diracSpinorLinearEquiv]
  map_mul' A B := Units.ext <| LinearMap.ext fun ⟨a, b⟩ ↦ by
    change diracSpinorLinearEquiv (A * B) (a, b) =
      diracSpinorLinearEquiv A (diracSpinorLinearEquiv B (a, b)); simp [diracSpinorLinearEquiv]

@[simp] theorem diracSpinorRep_smul (A : SpecialLinearS S) (a : S) (b : ConjugateSpace S) :
    diracSpinorRep S A • (a, b) = (A • a, conjSL S A • b) := by rfl

theorem diracSpinorRep_smul_toConj (A : SpecialLinearS S) (a b : S) :
    diracSpinorRep S A • (a, toConj b) = (A • a, toConj (A • b)) := by
  rw [diracSpinorRep_smul, conjSL_smul_toConj]

/-- **Theorem (`main.tex` lines 695--723)**: equivariance of the Clifford map
$\phi(\pi(A) X) = \tau(A)\phi(X)\tau(A^{-1})$. -/
theorem cliffordMapComplex_spinorTensorRep (hS : Module.finrank ℂ S = 2)
    (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ) (A : SpecialLinearS S) (X : S ⊗[ℂ] ConjugateSpace S) :
    cliffordMapComplex φ (spinorTensorRep S A • X) =
      ((diracSpinorRep S A : LinearMap.GeneralLinearGroup ℂ (DiracSpinorSpace S)) :
          Module.End ℂ (DiracSpinorSpace S)) *
        cliffordMapComplex φ X *
        ((diracSpinorRep S A⁻¹ : LinearMap.GeneralLinearGroup ℂ (DiracSpinorSpace S)) :
          Module.End ℂ (DiracSpinorSpace S)) := by
  induction X using TensorProduct.inductionOn with
  | tmul p q =>
    refine LinearMap.ext fun ⟨a, b⟩ ↦ ?_
    simp only [spinorTensorRep_tmul, cliffordMapComplex_tmul_apply, mul_apply_eq_comp]
    change _ = diracSpinorRep S A •
      cliffordMapComplex φ (p ⊗ₜ[ℂ] q) (diracSpinorRep S A⁻¹ • (a, b))
    rw [diracSpinorRep_smul, cliffordMapComplex_tmul_apply, diracSpinorRep_smul]
    have h1 : conjSymplecticForm φ (conjSL S A⁻¹ • b) q =
        conjSymplecticForm φ b (conjSL S A • q) := by
      have h := conjSymplecticForm_conjSL_invariant hS φ A (conjSL S A⁻¹ • b) q
      rw [← mul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul] at h; exact h.symm
    have h2 : symplecticForm φ p (A⁻¹ • a) = symplecticForm φ (A • p) a := by
      have h := symplecticForm_specialLinearS_invariant hS φ A p (A⁻¹ • a)
      rw [← mul_smul, mul_inv_cancel, one_smul] at h; exact h.symm
    rw [h1, h2]
    let fA : S →ₗ[ℂ] S := (A : LinearMap.GeneralLinearGroup ℂ S)
    let fAc : ConjugateSpace S →ₗ[ℂ] ConjugateSpace S :=
      (conjSL S A : LinearMap.GeneralLinearGroup ℂ (ConjugateSpace S))
    refine Prod.ext ?_ ?_
    · change _ = fA ((Real.sqrt 2 : ℂ) • conjSymplecticForm φ b (conjSL S A • q) • p)
      rw [fA.map_smul, fA.map_smul]; rfl
    · change _ = fAc ((Real.sqrt 2 : ℂ) • symplecticForm φ (A • p) a • q)
      rw [fAc.map_smul, fAc.map_smul]; rfl
  | add _ _ h₁ h₂ => rw [smul_add, map_add, map_add, h₁, h₂, mul_add, add_mul]

/-- The $\mathrm{SL}_2(\mathbb{C})$-representation on $S \otimes_\mathbb{C} \overline{S}$. -/
noncomputable def sl2TensorRep (e : Module.Basis (Fin 2) ℂ S) :
    Matrix.SpecialLinearGroup (Fin 2) ℂ →*
      LinearMap.GeneralLinearGroup ℂ (S ⊗[ℂ] ConjugateSpace S) :=
  (spinorTensorRep S).comp (sl2EquivSpecialLinearS e).toMonoidHom

@[simp] theorem sl2TensorRep_apply (e : Module.Basis (Fin 2) ℂ S)
    (M : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    sl2TensorRep e M = spinorTensorRep S (sl2EquivSpecialLinearS e M) := by rfl

/-- The $\mathrm{SL}_2(\mathbb{C})$-representation on $V = \mathrm{Fix}(J)$. -/
noncomputable def sl2WorldRep (e : Module.Basis (Fin 2) ℂ S) :
    Matrix.SpecialLinearGroup (Fin 2) ℂ →* LinearMap.GeneralLinearGroup ℝ (worldSubspace S) :=
  (worldRep S).comp (sl2EquivSpecialLinearS e).toMonoidHom

@[simp] theorem sl2WorldRep_apply (e : Module.Basis (Fin 2) ℂ S)
    (M : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    sl2WorldRep e M = worldRep S (sl2EquivSpecialLinearS e M) := by rfl

/-- The $\mathrm{SL}_2(\mathbb{C})$-representation on $\mathfrak{S} = S \oplus \overline{S}$. -/
noncomputable def sl2DiracRep (e : Module.Basis (Fin 2) ℂ S) :
    Matrix.SpecialLinearGroup (Fin 2) ℂ →*
      LinearMap.GeneralLinearGroup ℂ (DiracSpinorSpace S) :=
  (diracSpinorRep S).comp (sl2EquivSpecialLinearS e).toMonoidHom

@[simp] theorem sl2DiracRep_apply (e : Module.Basis (Fin 2) ℂ S)
    (M : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    sl2DiracRep e M = diracSpinorRep S (sl2EquivSpecialLinearS e M) := by rfl

end SLRepresentations

/-! ### Pontryagin duality $V \simeq \widehat{V} = \mathbb{P}^4$ (`main.tex` L597-639) -/

section PontryaginDuality

variable {S : Type*} [AddCommGroup S] [Module ℂ S]

theorem finrank_eq_two_of_basis (e : Module.Basis (Fin 2) ℂ S) : Module.finrank ℂ S = 2 :=
  (Module.finrank_eq_card_basis e).trans (Fintype.card_fin 2)

/-- For $\dim_\mathbb{C} S = 2$, $V = \mathrm{Fix}(J)$ admits a Hausdorff real TVS topology. -/
theorem exists_worldSubspace_tvs_topology (hS : Module.finrank ℂ S = 2) :
    ∃ τ : TopologicalSpace (worldSubspace S),
      @IsTopologicalAddGroup (worldSubspace S) τ _ ∧
      @ContinuousSMul ℝ (worldSubspace S) _ _ τ ∧ @T2Space (worldSubspace S) τ := by
  let _ : TopologicalSpace (worldSubspace S) := moduleTopology ℝ (worldSubspace S)
  have _ : IsModuleTopology ℝ (worldSubspace S) := ⟨rfl⟩
  have _ : Module.Free ℝ (worldSubspace S) := Module.Free.of_divisionRing ℝ (worldSubspace S)
  have _ : FiniteDimensional ℝ (worldSubspace S) := Module.finite_of_finrank_pos (by
    rw [finrank_worldSubspace S hS]; decide)
  exact ⟨moduleTopology ℝ (worldSubspace S),
    IsModuleTopology.isTopologicalAddGroup ℝ (worldSubspace S),
    IsModuleTopology.toContinuousSMul ℝ (worldSubspace S), TauCeti.t2Space_moduleTopology⟩

private lemma exists_symplectic_basis (hS : Module.finrank ℂ S = 2)
    (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ) :
    ∃ e : Module.Basis (Fin 2) ℂ S, basisSymplecticIso e = φ := by
  have : Module.Finite ℂ S := Module.finite_of_finrank_pos (by omega)
  let b : Module.Basis (Fin 2) ℂ S := (Module.finBasis ℂ S).reindex (finCongr hS)
  let c : ℂ := symplecticForm φ (b 0) (b 1)
  have hc : c ≠ 0 := by
    intro h0
    have hcontra : symplecticForm φ (b 0) = 0 := by
      ext y
      obtain ⟨y₀, y₁, rfl⟩ : ∃ y₀ y₁ : ℂ, y₀ • b 0 + y₁ • b 1 = y := by
        refine ⟨b.repr y 0, b.repr y 1, ?_⟩
        have hsum := b.sum_repr y; rw [Fin.sum_univ_two] at hsum; exact hsum
      simp only [map_add, map_smul, smul_eq_mul, LinearMap.zero_apply]
      rw [symplecticForm_self, show symplecticForm φ (b 0) (b 1) = c from rfl, h0, mul_zero,
        mul_zero, add_zero]
    exact b.ne_zero 0 ((symplecticForm_nondegenerate hS φ).1 (b 0) fun y ↦ by rw [hcontra]; rfl)
  let e : Module.Basis (Fin 2) ℂ S := b.unitsSMul ![1, (Units.mk0 c hc)⁻¹]
  refine ⟨e, LinearEquiv.toLinearMap_injective (exteriorPower.linearMap_ext ?_)⟩
  ext v : 1
  have he_basis : symplecticForm φ (e 0) (e 1) = 1 := by
    have he0 : e 0 = b 0 := by simp [e, Module.Basis.unitsSMul_apply]
    have he1 : e 1 = c⁻¹ • b 1 := by simp [e, Module.Basis.unitsSMul_apply, Units.smul_def]
    rw [he0, he1, map_smul, smul_eq_mul]; exact inv_mul_cancel₀ hc
  have hscal : ∀ y : ⋀[ℂ]^2 S,
      φ y = symplecticForm φ (e 0) (e 1) * basisSymplecticIso e y := fun y ↦ by
    have hy : y = basisSymplecticIso e y • exteriorPower.ιMulti ℂ 2 ![e 0, e 1] := by
      apply (basisSymplecticIso e).injective; rw [map_smul, smul_eq_mul, basisSymplecticIso_self,
        mul_one]
    conv_lhs => rw [hy, map_smul, smul_eq_mul, mul_comm, ← symplecticForm_apply φ (e 0) (e 1)]
  change (basisSymplecticIso e) (exteriorPower.ιMulti ℂ 2 v) = φ (exteriorPower.ιMulti ℂ 2 v)
  rw [hscal, he_basis, one_mul]

section DualIsomorphism

variable [TopologicalSpace (worldSubspace S)] [IsTopologicalAddGroup (worldSubspace S)]
  [ContinuousSMul ℝ (worldSubspace S)] [T2Space (worldSubspace S)]

/-- The continuous character $\widehat{x}(y) = \exp(i g(x, y))$ on $V$ (`main.tex` L597-600). -/
noncomputable def worldChar (hS : Module.finrank ℂ S = 2) (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ)
    (x : worldSubspace S) : PontryaginDual (Multiplicative (worldSubspace S)) where
  toFun y := Circle.exp (worldBilinReal φ x y.toAdd)
  map_one' := by simp
  map_mul' y₁ y₂ := by
    change Circle.exp (worldBilinReal φ x (y₁.toAdd + y₂.toAdd)) =
      Circle.exp (worldBilinReal φ x y₁.toAdd) * Circle.exp (worldBilinReal φ x y₂.toAdd)
    rw [map_add, Circle.exp_add]
  continuous_toFun := by
    have _ : FiniteDimensional ℝ (worldSubspace S) := Module.finite_of_finrank_pos (by
      rw [finrank_worldSubspace S hS]; decide)
    exact Circle.exp.continuous.comp
      ((worldBilinReal φ x).continuous_of_finiteDimensional.comp continuous_toAdd)

@[simp] theorem worldChar_apply (hS : Module.finrank ℂ S = 2) (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ)
    (x y : worldSubspace S) :
    worldChar hS φ x (Multiplicative.ofAdd y) = Circle.exp (worldBilinReal φ x y) := by rfl

theorem worldChar_zero (hS : Module.finrank ℂ S = 2) (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ) :
    worldChar hS φ 0 = 1 := by
  apply PontryaginDual.ext; intro a
  rw [show a = Multiplicative.ofAdd a.toAdd from rfl, worldChar_apply, map_zero,
    LinearMap.zero_apply, Circle.exp_zero]; rfl

private lemma pontryaginDual_mul_apply {A : Type*} [Monoid A] [TopologicalSpace A]
    (f g : PontryaginDual A) (a : A) : (f * g) a = f a * g a := rfl

theorem worldChar_add (hS : Module.finrank ℂ S = 2) (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ)
    (x₁ x₂ : worldSubspace S) :
    worldChar hS φ (x₁ + x₂) = worldChar hS φ x₁ * worldChar hS φ x₂ := by
  apply PontryaginDual.ext; intro a
  rw [pontryaginDual_mul_apply, show a = Multiplicative.ofAdd a.toAdd from rfl,
    worldChar_apply, worldChar_apply, worldChar_apply, map_add, LinearMap.add_apply,
    Circle.exp_add]

theorem worldChar_smul (hS : Module.finrank ℂ S = 2) (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ)
    (r : ℝ) (x y : worldSubspace S) :
    worldChar hS φ (r • x) (Multiplicative.ofAdd y) =
      worldChar hS φ x (Multiplicative.ofAdd (r • y)) := by
  rw [worldChar_apply, worldChar_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    map_smul, smul_eq_mul]

theorem worldChar_injective (hS : Module.finrank ℂ S = 2) (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ) :
    Function.Injective (worldChar hS φ) := by
  intro x₁ x₂ h
  apply sub_eq_zero.mp
  refine (worldBilinReal_nondegenerate hS φ).1 (x₁ - x₂) fun y ↦ ?_
  by_contra hne
  let t : ℝ := Real.pi / worldBilinReal φ (x₁ - x₂) y
  have h1 : worldChar hS φ (x₁ - x₂) (Multiplicative.ofAdd (t • y)) = 1 := by
    have hadd := DFunLike.congr_fun (worldChar_add hS φ (x₁ - x₂) x₂) (Multiplicative.ofAdd (t • y))
    rw [sub_add_cancel, pontryaginDual_mul_apply,
      DFunLike.congr_fun h (Multiplicative.ofAdd (t • y))] at hadd
    simpa [mul_assoc] using
      congrArg (· * (worldChar hS φ x₂ (Multiplicative.ofAdd (t • y)))⁻¹) hadd.symm
  rw [worldChar_apply, map_smul, smul_eq_mul, div_mul_cancel₀ Real.pi hne] at h1
  have hc : (Circle.exp Real.pi : ℂ) = 1 := congrArg Subtype.val h1
  rw [Circle.coe_exp, Complex.exp_pi_mul_I] at hc; norm_num at hc

private lemma exists_freq_of_continuous_hom {ψ : ℝ → Circle}
    (h0 : ψ 0 = 1) (hadd : ∀ s t : ℝ, ψ (s + t) = ψ s * ψ t) (hcont : Continuous ψ) :
    ∃ ξ : ℝ, ∀ t : ℝ, ψ t = Circle.exp (-ξ * t) := by
  have hcircle_arg : ∀ z : Circle, Circle.exp (Complex.arg (z : ℂ)) = z := fun z ↦
    Circle.ext <| by simp
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuousAt_iff.mp
    ((Complex.continuous_re.comp (continuous_subtype_val.comp hcont)).continuousAt (x := 0))
    (1 / 2) (by norm_num)
  set δ : ℝ := δ₀ / 2
  have hδ_pos : 0 < δ := half_pos hδ₀_pos
  have harg_lt : ∀ u : ℝ, |u| ≤ δ → |Complex.arg (ψ u : ℂ)| < Real.pi / 2 := fun u hu ↦ by
    have hlt := hδ₀ (show dist u 0 < δ₀ by
      rw [Real.dist_eq, sub_zero]; exact lt_of_le_of_lt hu (half_lt_self hδ₀_pos))
    change |(ψ u : ℂ).re - (ψ 0 : ℂ).re| < 1 / 2 at hlt
    rw [h0, Circle.coe_one, Complex.one_re] at hlt
    exact Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by linarith [(abs_lt.mp hlt).1]))
  have harg_double : ∀ u : ℝ, |u| ≤ δ →
      Complex.arg (ψ (u + u) : ℂ) = 2 * Complex.arg (ψ u : ℂ) := fun u hu ↦ by
    set θ : ℝ := Complex.arg (ψ u : ℂ)
    have hθ : |θ| < Real.pi / 2 := harg_lt u hu
    have hmem : 2 * θ ∈ Set.Ioc (-Real.pi) Real.pi := by
      have habs := abs_lt.mp hθ; constructor <;> linarith
    have heq : (ψ (u + u) : ℂ) =
        Complex.cos ((2 * θ : ℝ) : ℂ) + Complex.sin ((2 * θ : ℝ) : ℂ) * Complex.I := by
      have h1 : (ψ u : ℂ) = Complex.exp (θ * Complex.I) := by
        rw [← Circle.coe_exp, hcircle_arg]
      rw [hadd u u, Circle.coe_mul, h1, ← Complex.exp_add, ← Complex.exp_mul_I]
      congr 1; push_cast; ring
    rw [heq, Complex.arg_cos_add_sin_mul_I hmem]
  set θ₀ : ℝ := Complex.arg (ψ δ : ℂ)
  have hdyadic_arg : ∀ n : ℕ, Complex.arg (ψ (δ / 2 ^ n) : ℂ) = θ₀ / 2 ^ n := fun n ↦ by
    induction n with
    | zero => simp [θ₀]
    | succ n ih =>
      have hle : |δ / 2 ^ (n + 1)| ≤ δ := by
        rw [abs_of_pos (div_pos hδ_pos (by positivity))]
        exact div_le_self hδ_pos.le (one_le_pow₀ one_le_two)
      have hsum : δ / 2 ^ (n + 1) + δ / 2 ^ (n + 1) = δ / 2 ^ n := by ring
      have hd := harg_double (δ / 2 ^ (n + 1)) hle
      rw [hsum, ih] at hd
      have hdiv : θ₀ / 2 ^ (n + 1) = (θ₀ / 2 ^ n) / 2 := by ring
      linarith
  let f : Multiplicative ℝ →* Circle :=
    { toFun := fun x ↦ ψ x.toAdd, map_one' := h0, map_mul' := fun x y ↦ hadd x.toAdd y.toAdd }
  have hzpow : ∀ (k : ℤ) (u : ℝ), ψ (k * u) = ψ u ^ k := fun k u ↦ by
    simpa [f, zsmul_eq_mul] using map_zpow f (Multiplicative.ofAdd u) k
  set ξ : ℝ := -(θ₀ / δ)
  refine ⟨ξ, fun t ↦ ?_⟩
  let seq : ℕ → ℝ := fun n ↦ (⌊t / (δ / 2 ^ n)⌋ : ℤ) * (δ / 2 ^ n)
  have hseq_eq : ∀ n : ℕ, ψ (seq n) = Circle.exp (-ξ * seq n) := fun n ↦ by
    dsimp only [seq]
    rw [hzpow, ← hcircle_arg (ψ (δ / 2 ^ n)), hdyadic_arg n, ← Circle.exp_zsmul, zsmul_eq_mul]
    congr 1; simp only [ξ, neg_neg]; field_simp [hδ_pos.ne']
  have hseq_tendsto : Filter.Tendsto seq Filter.atTop (nhds t) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hε hδ_pos) (show (1 / 2 : ℝ) < 1 by norm_num)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hstep_pos : 0 < δ / 2 ^ n := div_pos hδ_pos (by positivity)
    have hfl1 : (⌊t / (δ / 2 ^ n)⌋ : ℝ) ≤ t / (δ / 2 ^ n) := Int.floor_le _
    have hfl2 : t / (δ / 2 ^ n) - 1 < (⌊t / (δ / 2 ^ n)⌋ : ℝ) := Int.sub_one_lt_floor _
    have hle1 : seq n ≤ t := (le_div_iff₀ hstep_pos).mp hfl1
    have hlt2 : t - δ / 2 ^ n < seq n := by
      have hfl3 : t / (δ / 2 ^ n) < (⌊t / (δ / 2 ^ n)⌋ : ℝ) + 1 := sub_lt_iff_lt_add.mp hfl2
      have hmul : t < ((⌊t / (δ / 2 ^ n)⌋ : ℝ) + 1) * (δ / 2 ^ n) := (div_lt_iff₀ hstep_pos).mp hfl3
      dsimp only [seq]; linarith
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle1)]
    have hpow_le : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ N :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
    have hbound : δ / 2 ^ n < ε := by
      have hlt : (1 / 2 : ℝ) ^ n < ε / δ := lt_of_le_of_lt hpow_le hN
      have h12 : (1 / 2 : ℝ) ^ n = (2 ^ n : ℝ)⁻¹ := by rw [one_div, inv_pow]
      rw [div_eq_mul_inv, ← h12, ← lt_div_iff₀' hδ_pos]; exact hlt
    linarith
  have h1 : Filter.Tendsto (fun n ↦ ψ (seq n)) Filter.atTop (nhds (ψ t)) :=
    (hcont.tendsto t).comp hseq_tendsto
  have h2 : Filter.Tendsto (fun n ↦ Circle.exp (-ξ * seq n)) Filter.atTop
      (nhds (Circle.exp (-ξ * t))) :=
    ((Circle.exp.continuous.comp (continuous_const.mul continuous_id)).tendsto t).comp hseq_tendsto
  simp_rw [hseq_eq] at h1
  exact tendsto_nhds_unique h1 h2

theorem worldChar_surjective (hS : Module.finrank ℂ S = 2) (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ) :
    Function.Surjective (worldChar hS φ) := by
  obtain ⟨e, rfl⟩ := exists_symplectic_basis hS φ
  let u := worldBasis e
  intro χ
  have hfreq : ∀ j : Fin 4, ∃ ξ : ℝ,
      ∀ t : ℝ, χ (Multiplicative.ofAdd (t • u j)) = Circle.exp (-ξ * t) := fun j ↦
    exists_freq_of_continuous_hom (by simp)
      (fun s t ↦ by rw [add_smul, ofAdd_add, map_mul])
      (χ.continuous.comp (continuous_ofAdd.comp (continuous_id.smul continuous_const)))
  let ξ : Fin 4 → ℝ := fun j ↦ (hfreq j).choose
  have hξ : ∀ (j : Fin 4) (t : ℝ),
      χ (Multiplicative.ofAdd (t • u j)) = Circle.exp (-ξ j * t) :=
    fun j t ↦ (hfreq j).choose_spec t
  let x : worldSubspace S := ∑ j : Fin 4, (if j = 0 then -ξ j else ξ j) • u j
  refine ⟨x, PontryaginDual.ext fun a ↦ ?_⟩
  obtain ⟨y, rfl⟩ : ∃ y : worldSubspace S, Multiplicative.ofAdd y = a := ⟨a.toAdd, rfl⟩
  have hy : y = ∑ i : Fin 4, u.repr y i • u i := (u.sum_repr y).symm
  have hbilin : worldBilinReal (basisSymplecticIso e) x y = ∑ i : Fin 4, (-ξ i) * u.repr y i := by
    conv_lhs => rw [hy]
    simp only [x, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, u,
      worldBasis_apply, worldBilinReal_worldTetrad, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp only [ite_true]; fin_cases i <;> simp <;> ring
    · intro j _ hji; simp [Ne.symm hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hχ : χ (Multiplicative.ofAdd y) = ∏ i : Fin 4, Circle.exp (-ξ i * u.repr y i) := by
    conv_lhs => rw [hy]
    rw [Fin.sum_univ_four, ofAdd_add, ofAdd_add, ofAdd_add, map_mul, map_mul, map_mul,
      hξ 0, hξ 1, hξ 2, hξ 3, Fin.prod_univ_four]
  rw [worldChar_apply, hbilin, hχ, Fin.prod_univ_four, ← Circle.exp_add, ← Circle.exp_add,
    ← Circle.exp_add, Fin.sum_univ_four]

private noncomputable def worldCharMulEquiv (hS : Module.finrank ℂ S = 2)
    (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ) :
    Multiplicative (worldSubspace S) ≃* PontryaginDual (Multiplicative (worldSubspace S)) :=
  MulEquiv.ofBijective
    ({ toFun := fun a ↦ worldChar hS φ a.toAdd
       map_one' := worldChar_zero hS φ
       map_mul' := fun a b ↦ worldChar_add hS φ a.toAdd b.toAdd } :
      Multiplicative (worldSubspace S) →* PontryaginDual (Multiplicative (worldSubspace S)))
    ⟨fun _ _ hab ↦ Multiplicative.ofAdd.injective (worldChar_injective hS φ hab),
      fun χ ↦ let ⟨x, hx⟩ := worldChar_surjective hS φ χ; ⟨Multiplicative.ofAdd x, hx⟩⟩

private lemma worldCharMulEquiv_apply (hS : Module.finrank ℂ S = 2)
    (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ) (a : Multiplicative (worldSubspace S)) :
    worldCharMulEquiv hS φ a = worldChar hS φ a.toAdd :=
  MulEquiv.ofBijective_apply _ _ a

/-- **Pontryagin duality isomorphism (`main.tex` lines 601--604)**:
$V \simeq \widehat{V}$ as topological abelian groups. -/
noncomputable def worldPontryaginEquiv (hS : Module.finrank ℂ S = 2)
    (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ) :
    Multiplicative (worldSubspace S) ≃ₜ* PontryaginDual (Multiplicative (worldSubspace S)) where
  __ := worldCharMulEquiv hS φ
  continuous_toFun := by
    have _ : FiniteDimensional ℝ (worldSubspace S) := Module.finite_of_finrank_pos (by
      rw [finrank_worldSubspace S hS]; decide)
    have _ : IsModuleTopology ℝ (worldSubspace S) := isModuleTopologyOfFiniteDimensional
    refine ContinuousMonoidHom.continuous_of_continuous_uncurry
      (fun x ↦ (worldCharMulEquiv hS φ x : ContinuousMonoidHom _ Circle)) ?_
    refine (Circle.exp.continuous.comp ((IsModuleTopology.continuous_bilinear_of_finite_left
      (worldBilinReal φ)).comp ((continuous_toAdd.comp continuous_fst).prodMk
        (continuous_toAdd.comp continuous_snd)))).congr fun ⟨x, y⟩ ↦ ?_
    change Circle.exp (worldBilinReal φ x.toAdd y.toAdd) = (worldCharMulEquiv hS φ x) y
    rw [← worldChar_apply hS φ x.toAdd y.toAdd]
    exact congrArg (fun χ : PontryaginDual (Multiplicative (worldSubspace S)) ↦ χ y)
      (worldCharMulEquiv_apply hS φ x).symm
  continuous_invFun := by
    have _ : FiniteDimensional ℝ (worldSubspace S) := Module.finite_of_finrank_pos (by
      rw [finrank_worldSubspace S hS]; decide)
    have _ : IsModuleTopology ℝ (worldSubspace S) := isModuleTopologyOfFiniteDimensional
    obtain ⟨e, rfl⟩ := exists_symplectic_basis hS φ
    let u := worldBasis e
    have hcont_at_one : ContinuousAt (worldCharMulEquiv hS (basisSymplecticIso e)).symm 1 := by
      let hu_homeo : worldSubspace S ≃ₜ (Fin 4 → ℝ) :=
        TauCeti.ModuleTopology.equivFunHomeomorph u
      let hm_homeo : Multiplicative (worldSubspace S) ≃ₜ (Fin 4 → ℝ) :=
        { toEquiv := Multiplicative.toAdd.trans hu_homeo.toEquiv
          continuous_toFun := hu_homeo.continuous.comp continuous_toAdd
          continuous_invFun := continuous_ofAdd.comp hu_homeo.symm.continuous }
      have hcoord : ContinuousAt
          (fun χ ↦ hm_homeo ((worldCharMulEquiv hS (basisSymplecticIso e)).symm χ)) 1 := by
        rw [continuousAt_pi]; intro j; rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
        let K : Set (Multiplicative (worldSubspace S)) :=
          (fun t : ℝ ↦ Multiplicative.ofAdd (t • u j)) '' Set.Icc 0 (Real.pi / ε)
        have hK : IsCompact K := isCompact_Icc.image
          (continuous_ofAdd.comp (continuous_id.smul continuous_const))
        let W : Set Circle := {z : Circle | (0 : ℝ) < (z : ℂ).re}
        have hW : IsOpen W :=
          isOpen_lt continuous_const (Complex.continuous_re.comp continuous_subtype_val)
        let U : Set (PontryaginDual (Multiplicative (worldSubspace S))) :=
          {χ | Set.MapsTo χ K W}
        have hU_open : IsOpen U := isOpen_induced (ContinuousMap.isOpen_setOfPred_mapsTo hK hW)
        have h1U : (1 : PontryaginDual (Multiplicative (worldSubspace S))) ∈ U := fun _ _ ↦ by
          change (0 : ℝ) < ((1 : Circle) : ℂ).re; simp
        refine Filter.Eventually.mono (hU_open.mem_nhds h1U) fun {χ} hχ ↦ ?_
        let x : worldSubspace S := ((worldCharMulEquiv hS (basisSymplecticIso e)).symm χ).toAdd
        have hx : worldChar hS (basisSymplecticIso e) x = χ :=
          (worldCharMulEquiv_apply hS (basisSymplecticIso e) _).symm.trans
            ((worldCharMulEquiv hS (basisSymplecticIso e)).apply_symm_apply χ)
        have hval : ∀ t : ℝ, χ (Multiplicative.ofAdd (t • u j)) =
            Circle.exp (t * (u.repr x j * (if j = 0 then 1 else -1))) := fun t ↦ by
          rw [← DFunLike.congr_fun hx (Multiplicative.ofAdd (t • u j)), worldChar_apply,
            map_smul, smul_eq_mul]
          congr 2; conv_lhs => rw [← u.sum_repr x]
          simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
            u, worldBasis_apply, worldBilinReal_worldTetrad]
          rw [Finset.sum_eq_single j]
          · simp
          · intro i _ hij; simp [hij]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        have hsymm1 : hm_homeo ((worldCharMulEquiv hS (basisSymplecticIso e)).symm 1) j = 0 := by
          rw [map_one]
          change hu_homeo (Multiplicative.toAdd (1 : Multiplicative (worldSubspace S))) j = 0
          rw [toAdd_one, TauCeti.ModuleTopology.equivFunHomeomorph_apply, map_zero, Pi.zero_apply]
        have hsymmχ : hm_homeo ((worldCharMulEquiv hS (basisSymplecticIso e)).symm χ) j =
            u.repr x j := by
          change hu_homeo x j = u.repr x j
          rw [TauCeti.ModuleTopology.equivFunHomeomorph_apply]; rfl
        rw [hsymm1, hsymmχ, Real.dist_eq, sub_zero]
        by_contra! hge
        let α : ℝ := u.repr x j * (if j = 0 then 1 else -1)
        have hα_ge : ε ≤ |α| := by
          have : |α| = |u.repr x j| := by dsimp [α]; split_ifs <;> simp
          exact this.symm ▸ hge
        have hα_pos : 0 < |α| := lt_of_lt_of_le hε hα_ge
        let t₀ : ℝ := Real.pi / |α|
        have hcos : 0 < Real.cos (t₀ * α) := by
          have hre : (0 : ℝ) < (Circle.exp (t₀ * α) : ℂ).re := by
            simpa [W, hval t₀, α] using hχ ⟨t₀, ⟨div_nonneg Real.pi_nonneg hα_pos.le,
              div_le_div_of_nonneg_left Real.pi_nonneg hε hα_ge⟩, rfl⟩
          rw [Circle.coe_exp, Complex.exp_mul_I, Complex.add_re, Complex.mul_re, Complex.I_re,
            Complex.I_im, Complex.sin_ofReal_im, Complex.cos_ofReal_re] at hre
          linarith
        rcases le_or_gt 0 α with hα0 | hα0
        · rw [abs_of_nonneg hα0] at hα_pos
          have hpi : t₀ * α = Real.pi := by
            dsimp [t₀]; rw [abs_of_nonneg hα0]; exact div_mul_cancel₀ Real.pi hα_pos.ne'
          rw [hpi, Real.cos_pi] at hcos; linarith
        · have hpi : t₀ * α = -Real.pi := by
            dsimp [t₀]; rw [abs_of_neg hα0]
            calc (Real.pi / -α) * α = -((Real.pi / -α) * (-α)) := by ring
              _ = -Real.pi := by rw [div_mul_cancel₀ Real.pi (by linarith)]
          rw [hpi, Real.cos_neg, Real.cos_pi] at hcos; linarith
      have hid : (worldCharMulEquiv hS (basisSymplecticIso e)).symm =
          hm_homeo.symm ∘
            (fun χ ↦ hm_homeo ((worldCharMulEquiv hS (basisSymplecticIso e)).symm χ)) :=
        funext fun χ ↦ (hm_homeo.symm_apply_apply _).symm
      rw [hid]; exact hm_homeo.symm.continuous.continuousAt.comp hcoord
    exact continuous_of_continuousAt_one
      (worldCharMulEquiv hS (basisSymplecticIso e)).symm.toMonoidHom hcont_at_one

@[simp] theorem worldPontryaginEquiv_apply (hS : Module.finrank ℂ S = 2)
    (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ) (x : worldSubspace S) :
    worldPontryaginEquiv hS φ (Multiplicative.ofAdd x) = worldChar hS φ x :=
  MulEquiv.ofBijective_apply _ _ (Multiplicative.ofAdd x)

@[simp] theorem worldChar_worldPontryaginEquiv_symm (hS : Module.finrank ℂ S = 2)
    (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ) (χ : PontryaginDual (Multiplicative (worldSubspace S))) :
    worldChar hS φ ((worldPontryaginEquiv hS φ).symm χ).toAdd = χ := by
  have h := (worldPontryaginEquiv hS φ).apply_symm_apply χ
  rwa [← worldPontryaginEquiv_apply hS φ ((worldPontryaginEquiv hS φ).symm χ).toAdd]

end DualIsomorphism

end PontryaginDuality

/-- The momentum space $\mathbb{P}^4 = \widehat{V}$ (`main.tex` lines 601--639), equipping
`PontryaginDual (Multiplicative (worldSubspace S))` with its canonical real vector space structure
and compact-open topology without adding orphan instances on `PontryaginDual`. -/
@[ext]
structure MomentumSpace (S : Type*) [AddCommGroup S] [Module ℂ S]
    [TopologicalSpace (worldSubspace S)] where
  /-- The underlying continuous character in $\widehat{V} = \mathrm{PontryaginDual}(V)$. -/
  toDual : PontryaginDual (Multiplicative (worldSubspace S))

namespace MomentumSpace

variable {S : Type*} [AddCommGroup S] [Module ℂ S] [TopologicalSpace (worldSubspace S)]

theorem toDual_injective : Function.Injective (toDual : MomentumSpace S → _) :=
  fun _ _ h ↦ MomentumSpace.ext h

noncomputable instance instAddCommGroup : AddCommGroup (MomentumSpace S) where
  zero := ⟨1⟩
  add p q := ⟨p.toDual * q.toDual⟩
  neg p := ⟨p.toDual⁻¹⟩
  sub p q := ⟨p.toDual / q.toDual⟩
  nsmul n p := ⟨p.toDual ^ n⟩
  zsmul k p := ⟨p.toDual ^ k⟩
  add_assoc _ _ _ := MomentumSpace.ext (mul_assoc _ _ _)
  zero_add _ := MomentumSpace.ext (one_mul _)
  add_zero _ := MomentumSpace.ext (mul_one _)
  nsmul_zero _ := MomentumSpace.ext (pow_zero _)
  nsmul_succ _ _ := MomentumSpace.ext (pow_succ _ _)
  zsmul_zero' _ := MomentumSpace.ext (zpow_zero _)
  zsmul_succ' n a := MomentumSpace.ext
    (by change a.toDual ^ ((n : ℤ) + 1) = a.toDual ^ (n : ℤ) * a.toDual; exact zpow_add_one _ _)
  zsmul_neg' n a := MomentumSpace.ext (zpow_negSucc _ _)
  neg_add_cancel _ := MomentumSpace.ext (inv_mul_cancel _)
  sub_eq_add_neg _ _ := MomentumSpace.ext (div_eq_mul_inv _ _)
  add_comm _ _ := MomentumSpace.ext (mul_comm _ _)

@[simp] theorem toDual_zero : (0 : MomentumSpace S).toDual = 1 := by rfl
@[simp] theorem toDual_add (p q : MomentumSpace S) :
    (p + q).toDual = p.toDual * q.toDual := by rfl
@[simp] theorem toDual_neg (p : MomentumSpace S) : (-p).toDual = p.toDual⁻¹ := by rfl
@[simp] theorem toDual_sub (p q : MomentumSpace S) :
    (p - q).toDual = p.toDual / q.toDual := by rfl

noncomputable instance instSMulReal [ContinuousConstSMul ℝ (worldSubspace S)] :
    SMul ℝ (MomentumSpace S) where
  smul r p :=
    ⟨{ toFun := fun y ↦ p.toDual (Multiplicative.ofAdd (r • y.toAdd))
       map_one' := by simp
       map_mul' := fun y₁ y₂ ↦ by
         change p.toDual (Multiplicative.ofAdd (r • (y₁.toAdd + y₂.toAdd))) =
           p.toDual (Multiplicative.ofAdd (r • y₁.toAdd)) *
             p.toDual (Multiplicative.ofAdd (r • y₂.toAdd))
         rw [smul_add, ofAdd_add, map_mul]
       continuous_toFun := p.toDual.continuous.comp
         (continuous_ofAdd.comp ((continuous_const_smul r).comp continuous_toAdd)) }⟩

@[simp] theorem toDual_smul [ContinuousConstSMul ℝ (worldSubspace S)] (r : ℝ)
    (p : MomentumSpace S) (y : worldSubspace S) :
    (r • p).toDual (Multiplicative.ofAdd y) = p.toDual (Multiplicative.ofAdd (r • y)) := by rfl

noncomputable instance instModuleReal [ContinuousConstSMul ℝ (worldSubspace S)] :
    Module ℝ (MomentumSpace S) where
  one_smul _ := MomentumSpace.ext <| PontryaginDual.ext fun a ↦ by
    rw [show a = Multiplicative.ofAdd a.toAdd from rfl, toDual_smul, one_smul]
  mul_smul r s _ := MomentumSpace.ext <| PontryaginDual.ext fun a ↦ by
    rw [show a = Multiplicative.ofAdd a.toAdd from rfl, toDual_smul, toDual_smul, toDual_smul,
      mul_comm r s, mul_smul]
  smul_zero _ := MomentumSpace.ext <| PontryaginDual.ext fun a ↦ by
    rw [show a = Multiplicative.ofAdd a.toAdd from rfl, toDual_smul, toDual_zero]; rfl
  smul_add _ _ _ := MomentumSpace.ext <| PontryaginDual.ext fun a ↦ by
    rw [show a = Multiplicative.ofAdd a.toAdd from rfl, toDual_smul, toDual_add,
      pontryaginDual_mul_apply, toDual_add, pontryaginDual_mul_apply, toDual_smul,
        toDual_smul]
  add_smul _ _ _ := MomentumSpace.ext <| PontryaginDual.ext fun a ↦ by
    rw [show a = Multiplicative.ofAdd a.toAdd from rfl, toDual_smul, toDual_add,
      pontryaginDual_mul_apply, toDual_smul, toDual_smul, add_smul, ofAdd_add, map_mul]
  zero_smul _ := MomentumSpace.ext <| PontryaginDual.ext fun a ↦ by
    rw [show a = Multiplicative.ofAdd a.toAdd from rfl, toDual_smul, toDual_zero, zero_smul]; simp

noncomputable instance instTopologicalSpace : TopologicalSpace (MomentumSpace S) :=
  TopologicalSpace.induced toDual inferInstance

theorem continuous_toDual : Continuous (toDual : MomentumSpace S → _) := continuous_induced_dom

instance instT2Space : T2Space (MomentumSpace S) :=
  T2Space.of_injective_continuous toDual_injective continuous_toDual

end MomentumSpace

section MomentumEquiv

variable {S : Type*} [AddCommGroup S] [Module ℂ S]
  [TopologicalSpace (worldSubspace S)] [IsTopologicalAddGroup (worldSubspace S)]
  [ContinuousSMul ℝ (worldSubspace S)] [T2Space (worldSubspace S)]

/-- The real vector space isomorphism $V \simeq_\mathbb{R} \mathbb{P}^4$ sending $x \mapsto
\widehat{x}$ (`main.tex` lines 601--604). -/
noncomputable def worldToMomentumEquiv (hS : Module.finrank ℂ S = 2)
    (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ) : worldSubspace S ≃ₗ[ℝ] MomentumSpace S where
  toFun x := ⟨worldChar hS φ x⟩
  invFun p := ((worldPontryaginEquiv hS φ).symm p.toDual).toAdd
  map_add' x₁ x₂ := MomentumSpace.ext (worldChar_add hS φ x₁ x₂)
  map_smul' r x := MomentumSpace.ext <| PontryaginDual.ext fun a ↦
    worldChar_smul hS φ r x a.toAdd
  left_inv x := by
    change ((worldPontryaginEquiv hS φ).symm (worldChar hS φ x)).toAdd = x
    rw [← worldPontryaginEquiv_apply hS φ x, (worldPontryaginEquiv hS φ).symm_apply_apply]; rfl
  right_inv p := MomentumSpace.ext (worldChar_worldPontryaginEquiv_symm hS φ p.toDual)

@[simp] theorem worldToMomentumEquiv_apply (hS : Module.finrank ℂ S = 2)
    (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ) (x : worldSubspace S) :
    (worldToMomentumEquiv hS φ x).toDual = worldChar hS φ x := by rfl

theorem worldToMomentumEquiv_toDual_apply (hS : Module.finrank ℂ S = 2)
    (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ) (x y : worldSubspace S) :
    (worldToMomentumEquiv hS φ x).toDual (Multiplicative.ofAdd y) =
      Circle.exp (worldBilinReal φ x y) := by
  rw [worldToMomentumEquiv_apply, worldChar_apply]

/-- Homeomorphism $V \simeq_t \mathbb{P}^4$ under the compact-open topology on $\widehat{V}$. -/
noncomputable def worldToMomentumHomeomorph (hS : Module.finrank ℂ S = 2)
    (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ) : worldSubspace S ≃ₜ MomentumSpace S where
  toEquiv := (worldToMomentumEquiv hS φ).toEquiv
  continuous_toFun := by
    rw [continuous_induced_rng]
    have hfn : (fun x ↦ (worldToMomentumEquiv hS φ x).toDual) =
        fun x ↦ worldPontryaginEquiv hS φ (Multiplicative.ofAdd x) :=
      funext fun x ↦ (worldPontryaginEquiv_apply hS φ x).symm
    change Continuous (fun x ↦ (worldToMomentumEquiv hS φ x).toDual)
    rw [hfn]; exact (worldPontryaginEquiv hS φ).continuous_toFun.comp continuous_ofAdd
  continuous_invFun := continuous_toAdd.comp
    ((worldPontryaginEquiv hS φ).continuous_invFun.comp MomentumSpace.continuous_toDual)

/-- Continuous real linear equivalence $V \simeq_L \mathbb{P}^4$. -/
noncomputable def worldToMomentumCLE (hS : Module.finrank ℂ S = 2)
    (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ) : worldSubspace S ≃L[ℝ] MomentumSpace S where
  __ := worldToMomentumEquiv hS φ
  continuous_toFun := (worldToMomentumHomeomorph hS φ).continuous_toFun
  continuous_invFun := (worldToMomentumHomeomorph hS φ).continuous_invFun

@[simp] theorem coe_worldToMomentumCLE (hS : Module.finrank ℂ S = 2)
    (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ) :
    ((worldToMomentumCLE hS φ : worldSubspace S ≃ₗ[ℝ] MomentumSpace S)) =
      worldToMomentumEquiv hS φ := by rfl

/-- The $\mathrm{SL}(S)$-action on $\widehat{V}$ (`main.tex` line 607):
$(A \cdot \chi)(y) = \chi(A^{-1} y)$. -/
noncomputable def pontryaginWorldSMul (hS : Module.finrank ℂ S = 2)
    (A : SpecialLinearS S) (χ : PontryaginDual (Multiplicative (worldSubspace S))) :
    PontryaginDual (Multiplicative (worldSubspace S)) where
  toFun a := χ (Multiplicative.ofAdd (worldRep S A⁻¹ • a.toAdd))
  map_one' := by simp
  map_mul' a b := by
    change χ (Multiplicative.ofAdd (worldRep S A⁻¹ • (a.toAdd + b.toAdd))) = _
    rw [smul_add, ofAdd_add, map_mul]
  continuous_toFun := by
    have _ : FiniteDimensional ℝ (worldSubspace S) := Module.finite_of_finrank_pos (by
      rw [finrank_worldSubspace S hS]; decide)
    exact χ.continuous.comp (continuous_ofAdd.comp
      (((worldRep S A⁻¹).toLinearEquiv.toLinearMap.continuous_of_finiteDimensional).comp
        continuous_toAdd))

@[simp] theorem pontryaginWorldSMul_apply (hS : Module.finrank ℂ S = 2)
    (A : SpecialLinearS S) (χ : PontryaginDual (Multiplicative (worldSubspace S)))
    (y : worldSubspace S) :
    pontryaginWorldSMul hS A χ (Multiplicative.ofAdd y) =
      χ (Multiplicative.ofAdd (worldRep S A⁻¹ • y)) := by rfl

private noncomputable def momentumLinearEquiv (hS : Module.finrank ℂ S = 2)
    (A : SpecialLinearS S) : MomentumSpace S ≃ₗ[ℝ] MomentumSpace S where
  toFun p := ⟨pontryaginWorldSMul hS A p.toDual⟩
  invFun p := ⟨pontryaginWorldSMul hS A⁻¹ p.toDual⟩
  map_add' p q := MomentumSpace.ext <| PontryaginDual.ext fun a ↦ by
    obtain ⟨y, rfl⟩ : ∃ y : worldSubspace S, Multiplicative.ofAdd y = a := ⟨a.toAdd, rfl⟩
    simp [pontryaginDual_mul_apply]
  map_smul' r p := MomentumSpace.ext <| PontryaginDual.ext fun a ↦ by
    obtain ⟨y, rfl⟩ : ∃ y : worldSubspace S, Multiplicative.ofAdd y = a := ⟨a.toAdd, rfl⟩
    simp only [RingHom.id_apply, MomentumSpace.toDual_smul, pontryaginWorldSMul_apply]
    congr 2; exact (LinearEquiv.map_smul (worldRep S A⁻¹).toLinearEquiv r y).symm
  left_inv p := MomentumSpace.ext <| PontryaginDual.ext fun a ↦ by
    obtain ⟨y, rfl⟩ : ∃ y : worldSubspace S, Multiplicative.ofAdd y = a := ⟨a.toAdd, rfl⟩
    change pontryaginWorldSMul hS A⁻¹
        (pontryaginWorldSMul hS A p.toDual) (Multiplicative.ofAdd y) = _
    rw [pontryaginWorldSMul_apply, pontryaginWorldSMul_apply, inv_inv, ← mul_smul, ← map_mul,
      inv_mul_cancel, map_one, one_smul]
  right_inv p := MomentumSpace.ext <| PontryaginDual.ext fun a ↦ by
    obtain ⟨y, rfl⟩ : ∃ y : worldSubspace S, Multiplicative.ofAdd y = a := ⟨a.toAdd, rfl⟩
    change pontryaginWorldSMul hS A
        (pontryaginWorldSMul hS A⁻¹ p.toDual) (Multiplicative.ofAdd y) = _
    rw [pontryaginWorldSMul_apply, pontryaginWorldSMul_apply, inv_inv, ← mul_smul, ← map_mul,
      mul_inv_cancel, map_one, one_smul]

/-- The $\mathrm{SL}(S)$-representation on $\mathbb{P}^4 = \widehat{V}$ (`main.tex` line 607). -/
noncomputable def momentumRep (hS : Module.finrank ℂ S = 2) :
    SpecialLinearS S →* LinearMap.GeneralLinearGroup ℝ (MomentumSpace S) where
  toFun A := LinearMap.GeneralLinearGroup.ofLinearEquiv (momentumLinearEquiv hS A)
  map_one' := Units.ext <| LinearMap.ext fun p ↦ MomentumSpace.ext <| PontryaginDual.ext fun a ↦ by
    obtain ⟨y, rfl⟩ : ∃ y : worldSubspace S, Multiplicative.ofAdd y = a := ⟨a.toAdd, rfl⟩
    change pontryaginWorldSMul hS 1 p.toDual (Multiplicative.ofAdd y) =
      p.toDual (Multiplicative.ofAdd y)
    rw [pontryaginWorldSMul_apply, inv_one, map_one, one_smul]
  map_mul' A B :=
    Units.ext <| LinearMap.ext fun p ↦ MomentumSpace.ext <| PontryaginDual.ext fun a ↦ by
      obtain ⟨y, rfl⟩ : ∃ y : worldSubspace S, Multiplicative.ofAdd y = a := ⟨a.toAdd, rfl⟩
      change pontryaginWorldSMul hS (A * B) p.toDual (Multiplicative.ofAdd y) =
        pontryaginWorldSMul hS A (pontryaginWorldSMul hS B p.toDual) (Multiplicative.ofAdd y)
      rw [pontryaginWorldSMul_apply, pontryaginWorldSMul_apply, pontryaginWorldSMul_apply,
        mul_inv_rev, map_mul, mul_smul]

@[simp] theorem momentumRep_smul_apply (hS : Module.finrank ℂ S = 2) (A : SpecialLinearS S)
    (p : MomentumSpace S) (y : worldSubspace S) :
    (momentumRep hS A • p).toDual (Multiplicative.ofAdd y) =
      p.toDual (Multiplicative.ofAdd (worldRep S A⁻¹ • y)) := by rfl

/-- The $\mathrm{SL}_2(\mathbb{C})$-representation on $\mathbb{P}^4$ via a basis of $S$. -/
noncomputable def sl2MomentumRep (e : Module.Basis (Fin 2) ℂ S) :
    Matrix.SpecialLinearGroup (Fin 2) ℂ →* LinearMap.GeneralLinearGroup ℝ (MomentumSpace S) :=
  (momentumRep (finrank_eq_two_of_basis e)).comp (sl2EquivSpecialLinearS e).toMonoidHom

@[simp] theorem sl2MomentumRep_apply (e : Module.Basis (Fin 2) ℂ S)
    (M : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    sl2MomentumRep e M =
      momentumRep (finrank_eq_two_of_basis e) (sl2EquivSpecialLinearS e M) := by rfl

/-- Equivariance of $V \to \widehat{V}$ under $\mathrm{SL}(S)$ (`main.tex` line 610). -/
theorem worldToMomentumEquiv_worldRep (hS : Module.finrank ℂ S = 2)
    (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ) (A : SpecialLinearS S) (x : worldSubspace S) :
    worldToMomentumEquiv hS φ (worldRep S A • x) =
      momentumRep hS A • worldToMomentumEquiv hS φ x := by
  apply MomentumSpace.ext; apply PontryaginDual.ext; intro a
  obtain ⟨y, rfl⟩ : ∃ y : worldSubspace S, Multiplicative.ofAdd y = a := ⟨a.toAdd, rfl⟩
  simp only [worldToMomentumEquiv_toDual_apply, momentumRep_smul_apply]
  have hinv := worldBilinReal_worldRep hS φ A⁻¹ (worldRep S A • x) y
  rw [← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul] at hinv; rw [hinv]

/-- Equivariance of $V \to \widehat{V}$ on `PontryaginDual`. -/
theorem worldChar_worldRep (hS : Module.finrank ℂ S = 2) (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ)
    (A : SpecialLinearS S) (x : worldSubspace S) :
    worldChar hS φ (worldRep S A • x) = pontryaginWorldSMul hS A (worldChar hS φ x) :=
  congrArg MomentumSpace.toDual (worldToMomentumEquiv_worldRep hS φ A x)

end MomentumEquiv

/-! ### Explicit basis $\{v_0, v_1, v_2, v_3\}$ and Lemma `\label{commute}`
(`main.tex` L612-659) -/

section WorldCoords

variable {S : Type*} [AddCommGroup S] [Module ℂ S]

/-- The coordinate isomorphism $V \simeq_\mathbb{R} \mathbb{R}^4$ (`main.tex` line 625). -/
noncomputable def worldCoordsEquiv (e : Module.Basis (Fin 2) ℂ S) :
    worldSubspace S ≃ₗ[ℝ] (Fin 4 → ℝ) :=
  (worldBasis e).equivFun

@[simp] theorem worldCoordsEquiv_apply (e : Module.Basis (Fin 2) ℂ S) (x : worldSubspace S)
    (j : Fin 4) : worldCoordsEquiv e x j = (worldBasis e).repr x j := by rfl

@[simp] theorem worldCoordsEquiv_symm_apply (e : Module.Basis (Fin 2) ℂ S) (c : Fin 4 → ℝ) :
    (worldCoordsEquiv e).symm c = ∑ j : Fin 4, c j • worldBasis e j :=
  (worldBasis e).equivFun_symm_apply c

end WorldCoords

section BasisAndCoordinates

variable {S : Type*} [AddCommGroup S] [Module ℂ S]
  [TopologicalSpace (worldSubspace S)] [IsTopologicalAddGroup (worldSubspace S)]
  [ContinuousSMul ℝ (worldSubspace S)] [T2Space (worldSubspace S)]

/-- The dual basis $v_j := \widehat{u_j}$ of $\mathbb{P}^4 = \widehat{V}$ (`main.tex` L612-615). -/
noncomputable def momentumBasis (e : Module.Basis (Fin 2) ℂ S) :
    Module.Basis (Fin 4) ℝ (MomentumSpace S) :=
  (worldBasis e).map (worldToMomentumEquiv (finrank_eq_two_of_basis e) (basisSymplecticIso e))

@[simp] theorem momentumBasis_apply (e : Module.Basis (Fin 2) ℂ S) (j : Fin 4) :
    momentumBasis e j =
      worldToMomentumEquiv (finrank_eq_two_of_basis e) (basisSymplecticIso e)
        (worldBasis e j) := by rfl

theorem momentumBasis_toDual_apply (e : Module.Basis (Fin 2) ℂ S) (j : Fin 4)
    (x : worldSubspace S) :
    (momentumBasis e j).toDual (Multiplicative.ofAdd x) =
      Circle.exp (if j = 0 then (worldBasis e).repr x j else -(worldBasis e).repr x j) := by
  rw [momentumBasis_apply, worldToMomentumEquiv_toDual_apply]; congr 1
  conv_lhs => rw [← (worldBasis e).sum_repr x]
  simp only [map_sum, map_smul, smul_eq_mul, worldBasis_apply, worldBilinReal_worldTetrad]
  rw [Finset.sum_eq_single j]
  · simp only [ite_true]; split_ifs <;> ring
  · intro i _ hij; simp [Ne.symm hij]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Explicit character formula $v_0(x) = \exp(i x_0)$ (`main.tex` line 619). -/
theorem momentumBasis_zero_apply (e : Module.Basis (Fin 2) ℂ S) (x : worldSubspace S) :
    ((momentumBasis e 0).toDual (Multiplicative.ofAdd x) : ℂ) =
      Complex.exp (((worldBasis e).repr x 0 : ℂ) * Complex.I) := by
  rw [momentumBasis_toDual_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), Circle.coe_exp]

private lemma momentumBasis_spatial_apply (e : Module.Basis (Fin 2) ℂ S) {j : Fin 4}
    (hj : j ≠ 0) (x : worldSubspace S) :
    ((momentumBasis e j).toDual (Multiplicative.ofAdd x) : ℂ) =
      Complex.exp (-((worldBasis e).repr x j : ℂ) * Complex.I) := by
  rw [momentumBasis_toDual_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hj),
    Circle.coe_exp, Complex.ofReal_neg]

/-- Explicit character formula $v_1(x) = \exp(-i x_1)$ (`main.tex` line 619). -/
theorem momentumBasis_one_apply (e : Module.Basis (Fin 2) ℂ S) (x : worldSubspace S) :
    ((momentumBasis e 1).toDual (Multiplicative.ofAdd x) : ℂ) =
      Complex.exp (-((worldBasis e).repr x 1 : ℂ) * Complex.I) :=
  momentumBasis_spatial_apply e (by decide) x

/-- Explicit character formula $v_2(x) = \exp(-i x_2)$ (`main.tex` line 619). -/
theorem momentumBasis_two_apply (e : Module.Basis (Fin 2) ℂ S) (x : worldSubspace S) :
    ((momentumBasis e 2).toDual (Multiplicative.ofAdd x) : ℂ) =
      Complex.exp (-((worldBasis e).repr x 2 : ℂ) * Complex.I) :=
  momentumBasis_spatial_apply e (by decide) x

/-- Explicit character formula $v_3(x) = \exp(-i x_3)$ (`main.tex` line 619). -/
theorem momentumBasis_three_apply (e : Module.Basis (Fin 2) ℂ S) (x : worldSubspace S) :
    ((momentumBasis e 3).toDual (Multiplicative.ofAdd x) : ℂ) =
      Complex.exp (-((worldBasis e).repr x 3 : ℂ) * Complex.I) :=
  momentumBasis_spatial_apply e (by decide) x

/-- The coordinate isomorphism $\mathbb{P}^4 \simeq_\mathbb{R} \mathbb{R}^4$ (`main.tex` L629). -/
noncomputable def momentumCoordsEquiv (e : Module.Basis (Fin 2) ℂ S) :
    MomentumSpace S ≃ₗ[ℝ] (Fin 4 → ℝ) :=
  (momentumBasis e).equivFun

@[simp] theorem momentumCoordsEquiv_apply (e : Module.Basis (Fin 2) ℂ S) (p : MomentumSpace S)
    (j : Fin 4) : momentumCoordsEquiv e p j = (momentumBasis e).repr p j := by rfl

@[simp] theorem momentumCoordsEquiv_symm_apply (e : Module.Basis (Fin 2) ℂ S) (c : Fin 4 → ℝ) :
    (momentumCoordsEquiv e).symm c = ∑ j : Fin 4, c j • momentumBasis e j :=
  (momentumBasis e).equivFun_symm_apply c

@[simp] theorem momentumCoordsEquiv_worldToMomentumEquiv (e : Module.Basis (Fin 2) ℂ S)
    (x : worldSubspace S) :
    momentumCoordsEquiv e
        (worldToMomentumEquiv (finrank_eq_two_of_basis e) (basisSymplecticIso e) x) =
      worldCoordsEquiv e x := by
  ext j; simp [momentumCoordsEquiv, worldCoordsEquiv, momentumBasis]

/-- The real Lorentz bilinear form $g$ transported to $\mathbb{P}^4 = \widehat{V}$
(`main.tex` L669). -/
noncomputable def momentumBilin (hS : Module.finrank ℂ S = 2) (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ) :
    LinearMap.BilinForm ℝ (MomentumSpace S) :=
  LinearMap.mk₂ ℝ
    (fun p q ↦ worldBilinReal φ
      ((worldToMomentumEquiv hS φ).symm p) ((worldToMomentumEquiv hS φ).symm q))
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp [smul_eq_mul])
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp [smul_eq_mul])

@[simp] theorem momentumBilin_apply (hS : Module.finrank ℂ S = 2) (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ)
    (p q : MomentumSpace S) :
    momentumBilin hS φ p q = worldBilinReal φ
      ((worldToMomentumEquiv hS φ).symm p) ((worldToMomentumEquiv hS φ).symm q) := by rfl

theorem momentumBilin_worldToMomentumEquiv (hS : Module.finrank ℂ S = 2)
    (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ) (x y : worldSubspace S) :
    momentumBilin hS φ (worldToMomentumEquiv hS φ x) (worldToMomentumEquiv hS φ y) =
      worldBilinReal φ x y := by simp

theorem momentumBilin_isSymm (hS : Module.finrank ℂ S = 2) (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ) :
    (momentumBilin hS φ).IsSymm :=
  LinearMap.BilinForm.IsSymm.mk fun _ _ ↦ (worldBilinReal_isSymm φ).eq _ _

theorem momentumBilin_nondegenerate (hS : Module.finrank ℂ S = 2)
    (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ) : (momentumBilin hS φ).Nondegenerate := by
  refine ⟨fun p hp ↦ ?_, fun q hq ↦ ?_⟩
  · apply (worldToMomentumEquiv hS φ).symm.injective; rw [map_zero]
    exact (worldBilinReal_nondegenerate hS φ).1 _ fun y ↦ by
      simpa using hp (worldToMomentumEquiv hS φ y)
  · apply (worldToMomentumEquiv hS φ).symm.injective; rw [map_zero]
    exact (worldBilinReal_nondegenerate hS φ).2 _ fun x ↦ by
      simpa using hq (worldToMomentumEquiv hS φ x)

theorem momentumBilin_momentumBasis (e : Module.Basis (Fin 2) ℂ S) (i j : Fin 4) :
    momentumBilin (finrank_eq_two_of_basis e) (basisSymplecticIso e)
      (momentumBasis e i) (momentumBasis e j) =
      if i = j then if i = 0 then 1 else -1 else 0 := by
  rw [momentumBasis_apply, momentumBasis_apply, momentumBilin_worldToMomentumEquiv,
    worldBasis_apply, worldBasis_apply, worldBilinReal_worldTetrad]

/-- The Lorentz quadratic form $Q$ on $\mathbb{P}^4 = \widehat{V}$ (`main.tex` line 650). -/
noncomputable def momentumQuadraticForm (hS : Module.finrank ℂ S = 2)
    (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ) : QuadraticForm ℝ (MomentumSpace S) :=
  (momentumBilin hS φ).toQuadraticMap

@[simp] theorem momentumQuadraticForm_apply (hS : Module.finrank ℂ S = 2)
    (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ) (p : MomentumSpace S) :
    momentumQuadraticForm hS φ p = momentumBilin hS φ p p := by rfl

theorem momentumQuadraticForm_worldToMomentumEquiv (hS : Module.finrank ℂ S = 2)
    (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ) (x : worldSubspace S) :
    momentumQuadraticForm hS φ (worldToMomentumEquiv hS φ x) = worldQuadraticForm φ x := by
  rw [momentumQuadraticForm_apply, momentumBilin_worldToMomentumEquiv, worldQuadraticForm_apply]

/-- Explicit coordinate formula $Q(p) = p_0^2 - p_1^2 - p_2^2 - p_3^2$ (`main.tex` line 650). -/
theorem momentumQuadraticForm_coords (e : Module.Basis (Fin 2) ℂ S) (p : MomentumSpace S) :
    momentumQuadraticForm (finrank_eq_two_of_basis e) (basisSymplecticIso e) p =
      (momentumCoordsEquiv e p 0) ^ 2 - (momentumCoordsEquiv e p 1) ^ 2 -
        (momentumCoordsEquiv e p 2) ^ 2 - (momentumCoordsEquiv e p 3) ^ 2 := by
  have hp : p = ∑ i : Fin 4, momentumCoordsEquiv e p i • momentumBasis e i :=
    ((momentumBasis e).sum_repr p).symm
  rw [momentumQuadraticForm_apply]; conv_lhs => rw [hp]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    momentumBilin_momentumBasis]
  simp [Fin.sum_univ_four]; ring

theorem momentumBilin_momentumRep (hS : Module.finrank ℂ S = 2) (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ)
    (A : SpecialLinearS S) (p q : MomentumSpace S) :
    momentumBilin hS φ (momentumRep hS A • p) (momentumRep hS A • q) =
      momentumBilin hS φ p q := by
  simp only [momentumBilin_apply]
  have hcomm : ∀ r : MomentumSpace S,
      (worldToMomentumEquiv hS φ).symm (momentumRep hS A • r) =
        worldRep S A • ((worldToMomentumEquiv hS φ).symm r) := fun r ↦
    (worldToMomentumEquiv hS φ).injective <| by
      rw [worldToMomentumEquiv_worldRep, LinearEquiv.apply_symm_apply,
        LinearEquiv.apply_symm_apply]
  rw [hcomm p, hcomm q]; exact worldBilinReal_worldRep hS φ A _ _

theorem momentumQuadraticForm_momentumRep (hS : Module.finrank ℂ S = 2)
    (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ) (A : SpecialLinearS S) (p : MomentumSpace S) :
    momentumQuadraticForm hS φ (momentumRep hS A • p) = momentumQuadraticForm hS φ p :=
  momentumBilin_momentumRep hS φ A p p

/-- **Lemma (`main.tex` lines 653--659)**: $(V, Q) \simeq (\mathbb{P}^4, Q)$
commuting with $\mathrm{SL}(S)$ and $\mathrm{SL}_2(\mathbb{C})$. -/
noncomputable def worldToMomentumIsometryEquiv (hS : Module.finrank ℂ S = 2)
    (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ) :
    (worldQuadraticForm φ).IsometryEquiv (momentumQuadraticForm hS φ) where
  toLinearEquiv := worldToMomentumEquiv hS φ
  map_app' x := momentumQuadraticForm_worldToMomentumEquiv hS φ x

theorem worldToMomentumIsometryEquiv_comm_sl (hS : Module.finrank ℂ S = 2)
    (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ) (A : SpecialLinearS S) (x : worldSubspace S) :
    worldToMomentumIsometryEquiv hS φ (worldRep S A • x) =
      momentumRep hS A • worldToMomentumIsometryEquiv hS φ x :=
  worldToMomentumEquiv_worldRep hS φ A x

theorem worldToMomentumIsometryEquiv_comm_sl2 (e : Module.Basis (Fin 2) ℂ S)
    (M : Matrix.SpecialLinearGroup (Fin 2) ℂ) (x : worldSubspace S) :
    worldToMomentumIsometryEquiv (finrank_eq_two_of_basis e) (basisSymplecticIso e)
        (sl2WorldRep e M • x) =
      sl2MomentumRep e M •
        worldToMomentumIsometryEquiv (finrank_eq_two_of_basis e) (basisSymplecticIso e) x :=
  worldToMomentumIsometryEquiv_comm_sl (finrank_eq_two_of_basis e)
    (basisSymplecticIso e) (sl2EquivSpecialLinearS e M) x

end BasisAndCoordinates

/-! ### Clifford algebra corollary on $\mathbb{P}^4$ (`main.tex` L663-677) -/

section MomentumClifford

variable {S : Type*} [AddCommGroup S] [Module ℂ S]
  [TopologicalSpace (worldSubspace S)] [IsTopologicalAddGroup (worldSubspace S)]
  [ContinuousSMul ℝ (worldSubspace S)] [T2Space (worldSubspace S)]

/-- **Corollary (`main.tex` lines 663--666)**: Clifford representation
$\mathcal{C}\ell(\mathbb{P}^4, Q) \to_\mathbb{R} \mathrm{End}_\mathbb{C}(\mathfrak{S})$. -/
noncomputable def momentumCliffordLift (hS : Module.finrank ℂ S = 2)
    (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ) :
    CliffordAlgebra (momentumQuadraticForm hS φ) →ₐ[ℝ] Module.End ℂ (DiracSpinorSpace S) :=
  (cliffordRealLift hS φ).comp
    (CliffordAlgebra.equivOfIsometry (worldToMomentumIsometryEquiv hS φ)).symm.toAlgHom

/-- The Clifford map $\phi : \mathbb{P}^4 \to_\mathbb{R} \mathrm{End}_\mathbb{C}(\mathfrak{S})$
(`main.tex` lines 663--677). -/
noncomputable def momentumCliffordMap (hS : Module.finrank ℂ S = 2)
    (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ) :
    MomentumSpace S →ₗ[ℝ] Module.End ℂ (DiracSpinorSpace S) :=
  (momentumCliffordLift hS φ).toLinearMap.comp (CliffordAlgebra.ι (momentumQuadraticForm hS φ))

@[simp] theorem momentumCliffordLift_ι (hS : Module.finrank ℂ S = 2)
    (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ) (p : MomentumSpace S) :
    momentumCliffordLift hS φ (CliffordAlgebra.ι (momentumQuadraticForm hS φ) p) =
      momentumCliffordMap hS φ p := by rfl

@[simp] theorem momentumCliffordMap_apply (hS : Module.finrank ℂ S = 2)
    (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ) (p : MomentumSpace S) :
    momentumCliffordMap hS φ p =
      cliffordMapComplex φ ((worldToMomentumEquiv hS φ).symm p : S ⊗[ℂ] ConjugateSpace S) := by
  change cliffordRealLift hS φ
      (CliffordAlgebra.map (worldToMomentumIsometryEquiv hS φ).symm.toIsometry
        (CliffordAlgebra.ι (momentumQuadraticForm hS φ) p)) = _
  rw [CliffordAlgebra.map_apply_ι, cliffordRealLift_ι]; rfl

/-- **Corollary (`main.tex` lines 667--670)**:
$\phi(p)\phi(q) + \phi(q)\phi(p) = 2 g(p, q) I_\mathfrak{S}$. -/
theorem momentumCliffordMap_anticomm (hS : Module.finrank ℂ S = 2)
    (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ) (p q : MomentumSpace S) :
    momentumCliffordMap hS φ p * momentumCliffordMap hS φ q +
        momentumCliffordMap hS φ q * momentumCliffordMap hS φ p =
      ((2 * momentumBilin hS φ p q : ℝ) : ℂ) • 1 := by
  rw [momentumCliffordMap_apply, momentumCliffordMap_apply, momentumBilin_apply]
  exact cliffordMapComplex_worldSubspace_anticomm hS φ _ _

/-- **Corollary (`main.tex` lines 672--676)**: $\phi(p)^2 = Q(p) I_\mathfrak{S}$. -/
theorem momentumCliffordMap_sq (hS : Module.finrank ℂ S = 2)
    (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ) (p : MomentumSpace S) :
    momentumCliffordMap hS φ p * momentumCliffordMap hS φ p =
      ((momentumQuadraticForm hS φ p : ℝ) : ℂ) • 1 := by
  rw [momentumCliffordMap_apply, momentumQuadraticForm_apply, momentumBilin_apply,
    ← worldQuadraticForm_apply]
  exact cliffordMapComplex_worldSubspace_sq hS φ _

end MomentumClifford

/-! ### Dirac $\gamma$-matrices, $\slashed{p}$, and Fourier-transformed Dirac equation
(`main.tex` L959-983) -/

section DiracEquation

variable {S : Type*} [AddCommGroup S] [Module ℂ S]
  [TopologicalSpace (worldSubspace S)] [IsTopologicalAddGroup (worldSubspace S)]
  [ContinuousSMul ℝ (worldSubspace S)] [T2Space (worldSubspace S)]

/-- The Dirac $\gamma$-matrices $\gamma_\mu := \phi(v_\mu)$ ($\mu = 0,1,2,3$, `main.tex` L976). -/
noncomputable def gammaMatrix (e : Module.Basis (Fin 2) ℂ S) (μ : Fin 4) :
    Module.End ℂ (DiracSpinorSpace S) :=
  momentumCliffordMap (finrank_eq_two_of_basis e) (basisSymplecticIso e) (momentumBasis e μ)

theorem gammaMatrix_eq_cliffordMapComplex (e : Module.Basis (Fin 2) ℂ S) (μ : Fin 4) :
    gammaMatrix e μ = cliffordMapComplex (basisSymplecticIso e) (worldTetradTensor e μ) := by
  dsimp only [gammaMatrix]; rw [momentumCliffordMap_apply]; simp [momentumBasis, worldBasis_apply]

/-- $\gamma_0^2 = 1$ (`main.tex` line 978). -/
@[simp] theorem gammaMatrix_zero_sq (e : Module.Basis (Fin 2) ℂ S) :
    gammaMatrix e 0 * gammaMatrix e 0 = 1 := by
  dsimp only [gammaMatrix]
  rw [momentumCliffordMap_sq, momentumQuadraticForm_apply, momentumBilin_momentumBasis]; simp

/-- $\gamma_k^2 = -1$ for $k = 1, 2, 3$ (`main.tex` line 979). -/
theorem gammaMatrix_spatial_sq (e : Module.Basis (Fin 2) ℂ S) {μ : Fin 4} (hμ : μ ≠ 0) :
    gammaMatrix e μ * gammaMatrix e μ = -1 := by
  dsimp only [gammaMatrix]
  rw [momentumCliffordMap_sq, momentumQuadraticForm_apply, momentumBilin_momentumBasis]; simp [hμ]

/-- $\gamma_\mu \gamma_\nu = -\gamma_\nu \gamma_\mu$ for $\mu \neq \nu$ (`main.tex` L980-982). -/
theorem gammaMatrix_anticomm (e : Module.Basis (Fin 2) ℂ S) {μ ν : Fin 4} (hμν : μ ≠ ν) :
    gammaMatrix e μ * gammaMatrix e ν = -(gammaMatrix e ν * gammaMatrix e μ) := by
  have h := momentumCliffordMap_anticomm (finrank_eq_two_of_basis e)
    (basisSymplecticIso e) (momentumBasis e μ) (momentumBasis e ν)
  rw [momentumBilin_momentumBasis, ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hμν)] at h
  simp only [mul_zero, Complex.ofReal_zero, zero_smul] at h; exact eq_neg_of_add_eq_zero_left h

/-- Feynman's slashed operator $\slashed{p} = \sum_{\mu=0}^3 p_\mu \gamma_\mu$. -/
noncomputable def diracSlashedOp (e : Module.Basis (Fin 2) ℂ S) (p : Fin 4 → ℝ) :
    Module.End ℂ (DiracSpinorSpace S) :=
  ∑ μ : Fin 4, p μ • gammaMatrix e μ

@[simp] theorem diracSlashedOp_apply (e : Module.Basis (Fin 2) ℂ S) (p : Fin 4 → ℝ)
    (v : DiracSpinorSpace S) :
    diracSlashedOp e p v = ∑ μ : Fin 4, p μ • gammaMatrix e μ v := by
  dsimp only [diracSlashedOp]
  rw [LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun μ _ ↦ rfl

/-- $\slashed{p} = \phi(p)$ under $\mathbb{P}^4 \simeq \mathbb{R}^4$. -/
theorem diracSlashedOp_eq_momentumCliffordMap (e : Module.Basis (Fin 2) ℂ S) (p : Fin 4 → ℝ) :
    diracSlashedOp e p =
      momentumCliffordMap (finrank_eq_two_of_basis e) (basisSymplecticIso e)
        ((momentumCoordsEquiv e).symm p) := by
  dsimp only [diracSlashedOp, gammaMatrix]; rw [momentumCoordsEquiv_symm_apply, map_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_; rw [LinearMap.map_smul]

theorem diracSlashedOp_sq (e : Module.Basis (Fin 2) ℂ S) (p : Fin 4 → ℝ) :
    diracSlashedOp e p * diracSlashedOp e p =
      ((p 0 ^ 2 - p 1 ^ 2 - p 2 ^ 2 - p 3 ^ 2 : ℝ) : ℂ) • 1 := by
  rw [diracSlashedOp_eq_momentumCliffordMap, momentumCliffordMap_sq, momentumQuadraticForm_coords,
    LinearEquiv.apply_symm_apply]

end DiracEquation

section NonVacuity

private lemma worldSubspace_fin2_nonvacuous :
    ∃ (τ : TopologicalSpace (worldSubspace (Fin 2 → ℂ))),
      @IsTopologicalAddGroup (worldSubspace (Fin 2 → ℂ)) τ _ ∧
      @ContinuousSMul ℝ (worldSubspace (Fin 2 → ℂ)) _ _ τ ∧
      @T2Space (worldSubspace (Fin 2 → ℂ)) τ :=
  exists_worldSubspace_tvs_topology (Module.finrank_fin_fun ℂ)

private lemma momentumSpace_fin2_basis_check :
    let _ : TopologicalSpace (worldSubspace (Fin 2 → ℂ)) :=
      moduleTopology ℝ (worldSubspace (Fin 2 → ℂ))
    have _ : IsModuleTopology ℝ (worldSubspace (Fin 2 → ℂ)) := ⟨rfl⟩
    have _ : IsTopologicalAddGroup (worldSubspace (Fin 2 → ℂ)) :=
      IsModuleTopology.isTopologicalAddGroup ℝ _
    have _ : ContinuousSMul ℝ (worldSubspace (Fin 2 → ℂ)) :=
      IsModuleTopology.toContinuousSMul ℝ (worldSubspace (Fin 2 → ℂ))
    have _ : T2Space (worldSubspace (Fin 2 → ℂ)) := TauCeti.t2Space_moduleTopology
    let e := Pi.basisFun ℂ (Fin 2)
    gammaMatrix e 0 * gammaMatrix e 0 = 1 ∧ gammaMatrix e 1 * gammaMatrix e 1 = -1 ∧
      gammaMatrix e 0 * gammaMatrix e 1 = -(gammaMatrix e 1 * gammaMatrix e 0) := by
  let _ : TopologicalSpace (worldSubspace (Fin 2 → ℂ)) :=
    moduleTopology ℝ (worldSubspace (Fin 2 → ℂ))
  have _ : IsModuleTopology ℝ (worldSubspace (Fin 2 → ℂ)) := ⟨rfl⟩
  have _ : IsTopologicalAddGroup (worldSubspace (Fin 2 → ℂ)) :=
    IsModuleTopology.isTopologicalAddGroup ℝ _
  have _ : ContinuousSMul ℝ (worldSubspace (Fin 2 → ℂ)) :=
    IsModuleTopology.toContinuousSMul ℝ (worldSubspace (Fin 2 → ℂ))
  have _ : T2Space (worldSubspace (Fin 2 → ℂ)) := TauCeti.t2Space_moduleTopology
  let e := Pi.basisFun ℂ (Fin 2)
  exact ⟨gammaMatrix_zero_sq e, gammaMatrix_spatial_sq e (by decide),
    gammaMatrix_anticomm e (by decide)⟩

end NonVacuity

end Papers.arxiv_2204_12842
