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
public import Mathlib.LinearAlgebra.CliffordAlgebra.Basic
public import Mathlib.LinearAlgebra.CliffordAlgebra.Grading
public import Mathlib.RingTheory.SimpleModule.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import Papers.arxiv_2204_12842.CliffordSpinors
public import Papers.arxiv_2204_12842.ConjugateSpace
public import Papers.arxiv_2204_12842.SymplecticForm
public import Papers.arxiv_2204_12842.WorldMetric

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.TensorProduct.Maps
import TauCeti.LinearAlgebra.CliffordAlgebra.Dimension
import TauCeti.LinearAlgebra.Complex.Conjugation

/-!
# Clifford Algebra Representation, Grading, and Irreducibility

This module formalizes the second half of Section 2.1 (lines 586--593) of Roger Plymen,
"$2$-Spinors via Linear Algebra" (`arXiv:2204.12842v1`).

We extend the Clifford map $\phi$ on $V = \mathrm{Fix}(J)$ to the real Clifford algebra morphism
$\mathcal{C}\ell(V, Q) \to_\mathbb{R} \mathrm{End}_\mathbb{C}(\mathfrak{S})$, establish the
complexified algebra isomorphism $\mathcal{C}\ell(V, Q) \otimes_\mathbb{R} \mathbb{C}
\simeq_\mathbb{C} \mathrm{End}_\mathbb{C}(\mathfrak{S})$, prove that $\mathfrak{S} = S \oplus
\overline{S}$ is a $\mathbb{Z}/2\mathbb{Z}$-graded Clifford module, and prove pointwise
irreducibility (`IsSimpleModule`) over both $\mathcal{C}\ell(V, Q)$ and
$\mathbb{C} \otimes_\mathbb{R} \mathcal{C}\ell(V, Q)$.

## Main declarations

- `Papers.arxiv_2204_12842.cliffordRealLift`,
  `Papers.arxiv_2204_12842.cliffordComplexLift`,
  `Papers.arxiv_2204_12842.cliffordTensorComplexLift`: real and complexified Clifford algebra
  morphisms into $\mathrm{End}_\mathbb{C}(\mathfrak{S})$.
- `Papers.arxiv_2204_12842.cliffordAlgebraBaseChangeEquiv`,
  `Papers.arxiv_2204_12842.cliffordAlgebraTensorComplexEquiv`: the complex algebra isomorphisms
  $\mathbb{C} \otimes_\mathbb{R} \mathcal{C}\ell(V, Q) \simeq_\mathbb{C}
  \mathrm{End}_\mathbb{C}(\mathfrak{S})$ and
  $\mathcal{C}\ell(V, Q) \otimes_\mathbb{R} \mathbb{C} \simeq_\mathbb{C}
  \mathrm{End}_\mathbb{C}(\mathfrak{S})$ (`main.tex` line 591).
- `Papers.arxiv_2204_12842.diracSpinorSpace_graded_clifford_module`,
  `Papers.arxiv_2204_12842.diracSpinorSpace_isSimpleModule_real`,
  `Papers.arxiv_2204_12842.diracSpinorSpace_isSimpleModule_complex`:
  $\mathbb{Z}/2\mathbb{Z}$-grading compatibility and irreducibility of $\mathfrak{S}$
  (`main.tex` line 593).

## Source correspondence

- `main.tex` lines 586--593.

## Formalization Notes

None.
-/

public section

open scoped TensorProduct

namespace Papers.arxiv_2204_12842

open ConjugateSpace

section CliffordAlgebraLift

variable {S : Type*} [AddCommGroup S] [Module ℂ S]

private noncomputable def cliffordRealMap (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ) :
    worldSubspace S →ₗ[ℝ] Module.End ℂ (DiracSpinorSpace S) where
  toFun v := cliffordMapComplex φ (v : S ⊗[ℂ] ConjugateSpace S)
  map_add' u v := by simp [map_add]
  map_smul' r v := by
    simp only [RingHom.id_apply, Submodule.coe_smul, ← algebraMap_smul ℂ r, map_smul,
      Complex.coe_algebraMap]

/-- Real Clifford algebra morphism $\mathcal{C}\ell(V, Q) \to_\mathbb{R}
\mathrm{End}_\mathbb{C}(\mathfrak{S})$ induced by $\phi$ (`main.tex` line 589). -/
noncomputable def cliffordRealLift (hS : Module.finrank ℂ S = 2) (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ) :
    CliffordAlgebra (worldQuadraticForm φ) →ₐ[ℝ] Module.End ℂ (DiracSpinorSpace S) :=
  CliffordAlgebra.lift (worldQuadraticForm φ)
    ⟨cliffordRealMap φ, fun v ↦ by
      change cliffordMapComplex φ v * cliffordMapComplex φ v =
        algebraMap ℝ (Module.End ℂ (DiracSpinorSpace S)) (worldQuadraticForm φ v)
      rw [cliffordMapComplex_worldSubspace_sq hS φ v]
      rfl⟩

@[simp] theorem cliffordRealLift_ι (hS : Module.finrank ℂ S = 2) (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ)
    (v : worldSubspace S) :
    cliffordRealLift hS φ (CliffordAlgebra.ι (worldQuadraticForm φ) v) =
      cliffordMapComplex φ (v : S ⊗[ℂ] ConjugateSpace S) :=
  CliffordAlgebra.lift_ι_apply _ _ v

/-- Complexified Clifford algebra morphism $\mathbb{C} \otimes_\mathbb{R} \mathcal{C}\ell(V, Q)
\to_\mathbb{C} \mathrm{End}_\mathbb{C}(\mathfrak{S})$ (`main.tex` line 591). -/
noncomputable def cliffordComplexLift (hS : Module.finrank ℂ S = 2) (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ) :
    (ℂ ⊗[ℝ] CliffordAlgebra (worldQuadraticForm φ)) →ₐ[ℂ] Module.End ℂ (DiracSpinorSpace S) :=
  AlgHom.liftEquiv ℝ ℂ (CliffordAlgebra (worldQuadraticForm φ))
    (Module.End ℂ (DiracSpinorSpace S)) (cliffordRealLift hS φ)

@[simp] theorem cliffordComplexLift_tmul (hS : Module.finrank ℂ S = 2) (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ)
    (c : ℂ) (a : CliffordAlgebra (worldQuadraticForm φ)) :
    cliffordComplexLift hS φ (c ⊗ₜ[ℝ] a) = c • cliffordRealLift hS φ a :=
  AlgHom.liftEquiv_tmul _ c a

/-- Complexified Clifford algebra morphism in Plymen's factor order
$\mathcal{C}\ell(V, Q) \otimes_\mathbb{R} \mathbb{C} \to_\mathbb{C}
\mathrm{End}_\mathbb{C}(\mathfrak{S})$ (`main.tex` line 591). -/
noncomputable def cliffordTensorComplexLift (hS : Module.finrank ℂ S = 2)
    (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ) :
    let : Algebra ℂ (CliffordAlgebra (worldQuadraticForm φ) ⊗[ℝ] ℂ) :=
      Algebra.TensorProduct.rightAlgebra (R := ℝ)
        (A := CliffordAlgebra (worldQuadraticForm φ)) (B := ℂ)
    (CliffordAlgebra (worldQuadraticForm φ) ⊗[ℝ] ℂ) →ₐ[ℂ]
      Module.End ℂ (DiracSpinorSpace S) :=
  let : Algebra ℂ (CliffordAlgebra (worldQuadraticForm φ) ⊗[ℝ] ℂ) :=
    Algebra.TensorProduct.rightAlgebra (R := ℝ)
      (A := CliffordAlgebra (worldQuadraticForm φ)) (B := ℂ)
  (cliffordComplexLift hS φ).comp
    (Algebra.TensorProduct.commRight ℝ ℂ (CliffordAlgebra (worldQuadraticForm φ))).symm.toAlgHom

@[simp] theorem cliffordTensorComplexLift_tmul (hS : Module.finrank ℂ S = 2)
    (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ) (a : CliffordAlgebra (worldQuadraticForm φ)) (c : ℂ) :
    cliffordTensorComplexLift hS φ (a ⊗ₜ[ℝ] c) = c • cliffordRealLift hS φ a := by
  simp [cliffordTensorComplexLift, Algebra.TensorProduct.commRight]

theorem cliffordComplexLift_worldComplexification (hS : Module.finrank ℂ S = 2)
    (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ) (X : S ⊗[ℂ] ConjugateSpace S) :
    ∃ a : ℂ ⊗[ℝ] CliffordAlgebra (worldQuadraticForm φ),
      cliffordComplexLift hS φ a = cliffordMapComplex φ X := by
  let u := TauCeti.conjRealPart (spinorConj S) X
  let w := TauCeti.conjImaginaryPart (spinorConj S) X
  have hu : u ∈ worldSubspace S := by
    have h := TauCeti.conjRealPart_mem (spinorConj_involutive S) X
    rwa [TauCeti.mem_realPoints, ← mem_worldSubspace S] at h
  have hw : w ∈ worldSubspace S := by
    have h := TauCeti.conjImaginaryPart_mem (spinorConj_involutive S) X
    rwa [TauCeti.mem_realPoints, ← mem_worldSubspace S] at h
  refine ⟨(1 : ℂ) ⊗ₜ[ℝ] CliffordAlgebra.ι (worldQuadraticForm φ) ⟨u, hu⟩ +
      Complex.I ⊗ₜ[ℝ] CliffordAlgebra.ι (worldQuadraticForm φ) ⟨w, hw⟩, ?_⟩
  rw [map_add, cliffordComplexLift_tmul, cliffordComplexLift_tmul, cliffordRealLift_ι,
    cliffordRealLift_ι, one_smul, ← map_smul, ← map_add,
    TauCeti.conjRealPart_add_I_smul_conjImaginaryPart]

private lemma exists_symplecticDyad_of_finrank_eq_two (hS : Module.finrank ℂ S = 2)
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
        have hsum := b.sum_repr y
        rw [Fin.sum_univ_two] at hsum
        exact hsum
      simp only [map_add, map_smul, smul_eq_mul, LinearMap.zero_apply]
      rw [symplecticForm_self, show symplecticForm φ (b 0) (b 1) = c from rfl, h0, mul_zero,
        mul_zero, add_zero]
    exact b.ne_zero 0 ((symplecticForm_nondegenerate hS φ).1 (b 0) fun y ↦ by rw [hcontra]; rfl)
  let e : Module.Basis (Fin 2) ℂ S := b.unitsSMul ![1, (Units.mk0 c hc)⁻¹]
  refine ⟨e, LinearEquiv.toLinearMap_injective (exteriorPower.linearMap_ext ?_)⟩
  ext v : 1
  have he0 : e 0 = b 0 := by simp [e, Module.Basis.unitsSMul_apply]
  have he1 : e 1 = c⁻¹ • b 1 := by simp [e, Module.Basis.unitsSMul_apply, Units.smul_def]
  have he_basis : symplecticForm φ (e 0) (e 1) = 1 := by
    rw [he0, he1, map_smul, smul_eq_mul]
    exact inv_mul_cancel₀ hc
  have hscal : ∀ y : ⋀[ℂ]^2 S,
      φ y = symplecticForm φ (e 0) (e 1) * basisSymplecticIso e y := by
    intro y
    have hy : y = basisSymplecticIso e y • exteriorPower.ιMulti ℂ 2 ![e 0, e 1] := by
      apply (basisSymplecticIso e).injective
      rw [map_smul, smul_eq_mul, basisSymplecticIso_self, mul_one]
    conv_lhs => rw [hy, map_smul, smul_eq_mul, mul_comm, ← symplecticForm_apply φ (e 0) (e 1)]
  change (basisSymplecticIso e) (exteriorPower.ιMulti ℂ 2 v) = φ (exteriorPower.ιMulti ℂ 2 v)
  rw [hscal, he_basis, one_mul]

private lemma cliffordComplexLift_surjective (hS : Module.finrank ℂ S = 2)
    (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ) : Function.Surjective (cliffordComplexLift hS φ) := by
  obtain ⟨e, rfl⟩ := exists_symplecticDyad_of_finrank_eq_two hS φ
  let φe := basisSymplecticIso e
  let f := cliffordComplexLift hS φe
  let R : Subalgebra ℂ (Module.End ℂ (DiracSpinorSpace S)) := f.range
  have hphi : ∀ X : S ⊗[ℂ] ConjugateSpace S, cliffordMapComplex φe X ∈ R :=
    fun X ↦ cliffordComplexLift_worldComplexification hS φe X
  let E := fun i j : Fin 4 ↦ Matrix.toLinAlgEquiv (diracBasis e) (Matrix.single i j (1 : ℂ))
  have hE_eq : ∀ i j k : Fin 4,
      E i j (diracBasis e k) = if k = j then diracBasis e i else 0 := by
    intro i j k
    simp only [E, Matrix.toLinAlgEquiv_self, Matrix.single_apply]
    split_ifs with hkj
    · subst hkj
      rw [Finset.sum_eq_single i]
      · simp
      · intro r _ hri; simp [hri.symm]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · apply Finset.sum_eq_zero
      intro r _
      simp [Ne.symm hkj]
  have hE_mul : ∀ i k j : Fin 4, E i k * E k j = E i j := fun i k j ↦ by
    apply (diracBasis e).ext
    intro m
    rw [mul_apply_eq_comp, hE_eq k j m, hE_eq i j m]
    split_ifs with hm
    · simp [hE_eq]
    · simp
  have hE_from : ∀ T : Module.End ℂ (DiracSpinorSpace S), T ∈ R → ∀ a b : Fin 4,
      (∀ k : Fin 4, T (diracBasis e k) = if k = b then diracBasis e a else 0) → E a b ∈ R := by
    intro T hT a b hTab
    have heq : E a b = T := (diracBasis e).ext fun k ↦ (hE_eq a b k).trans (hTab k).symm
    rwa [heq]
  have forall4 : ∀ {P : Fin 4 → Prop}, P 0 → P 1 → P 2 → P 3 → ∀ k, P k :=
    fun p0 p1 p2 p3 k ↦ match k with
      | 0 => p0
      | 1 => p1
      | 2 => p2
      | 3 => p3
  have hsq2 : (Real.sqrt 2 : ℂ) * Real.sqrt 2 = 2 := by
    norm_cast
    exact Real.mul_self_sqrt (by norm_num)
  have hnhalf : (-1 / 2 : ℂ) * 2 = -1 := by norm_num
  have h01 : E 0 1 ∈ R := by
    refine hE_from _ (R.smul_mem (R.mul_mem (hphi (e 0 ⊗ₜ[ℂ] toConj (e 1)))
        (hphi (e 0 ⊗ₜ[ℂ] toConj (e 0)))) (1 / 2 : ℂ)) 0 1 (forall4 ?_ ?_ ?_ ?_)
    all_goals
      simp [φe, mul_apply_eq_comp, symplecticForm_self, -Complex.coe_smul, smul_smul, hsq2]
  have h10 : E 1 0 ∈ R := by
    refine hE_from _ (R.smul_mem (R.mul_mem (hphi (e 1 ⊗ₜ[ℂ] toConj (e 1)))
        (hphi (e 1 ⊗ₜ[ℂ] toConj (e 0)))) (-1 / 2 : ℂ)) 1 0 (forall4 ?_ ?_ ?_ ?_)
    all_goals
      simp [φe, mul_apply_eq_comp, symplecticForm_self, -Complex.coe_smul, smul_smul, hsq2,
        hnhalf]
  have h23 : E 2 3 ∈ R := by
    refine hE_from _ (R.smul_mem (R.mul_mem (hphi (e 1 ⊗ₜ[ℂ] toConj (e 0)))
        (hphi (e 0 ⊗ₜ[ℂ] toConj (e 0)))) (1 / 2 : ℂ)) 2 3 (forall4 ?_ ?_ ?_ ?_)
    all_goals
      simp [φe, mul_apply_eq_comp, symplecticForm_self, -Complex.coe_smul, smul_smul, hsq2]
  have h32 : E 3 2 ∈ R := by
    refine hE_from _ (R.smul_mem (R.mul_mem (hphi (e 1 ⊗ₜ[ℂ] toConj (e 1)))
        (hphi (e 0 ⊗ₜ[ℂ] toConj (e 1)))) (-1 / 2 : ℂ)) 3 2 (forall4 ?_ ?_ ?_ ?_)
    all_goals
      simp [φe, mul_apply_eq_comp, symplecticForm_self, -Complex.coe_smul, smul_smul, hsq2,
        hnhalf]
  have h00 : E 0 0 ∈ R := by rw [← hE_mul 0 1 0]; exact R.mul_mem h01 h10
  have h11 : E 1 1 ∈ R := by rw [← hE_mul 1 0 1]; exact R.mul_mem h10 h01
  have h22 : E 2 2 ∈ R := by rw [← hE_mul 2 3 2]; exact R.mul_mem h23 h32
  have h33 : E 3 3 ∈ R := by rw [← hE_mul 3 2 3]; exact R.mul_mem h32 h23
  have hsqrt0 : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have h21 : E 2 1 ∈ R := by
    refine hE_from _ (R.smul_mem (R.mul_mem h22 (hphi (e 0 ⊗ₜ[ℂ] toConj (e 0))))
        (Real.sqrt 2 : ℂ)⁻¹) 2 1 (forall4 ?_ ?_ ?_ ?_)
    · simp [φe, mul_apply_eq_comp, symplecticForm_self,
        show ((0 : S), (0 : ConjugateSpace S)) = 0 from rfl]
    · have hstep : cliffordMapComplex φe (e 0 ⊗ₜ[ℂ] toConj (e 0)) (diracBasis e 1) =
          (Real.sqrt 2 : ℂ) • diracBasis e 2 := by
        simp [φe, symplecticForm_basis_zero_one]
      rw [LinearMap.smul_apply, mul_apply_eq_comp, hstep, map_smul, hE_eq]
      simp only [ite_true, diracBasis_two, Prod.smul_mk, smul_zero, Prod.mk.injEq, true_and]
      rw [smul_smul, inv_mul_cancel₀ hsqrt0, one_smul]
    · simp [φe, mul_apply_eq_comp, symplecticForm_self,
        show ((0 : S), (0 : ConjugateSpace S)) = 0 from rfl]
    · have hstep : cliffordMapComplex φe (e 0 ⊗ₜ[ℂ] toConj (e 0)) (diracBasis e 3) =
          (-(Real.sqrt 2 : ℂ)) • diracBasis e 0 := by
        simp [φe, symplecticForm_basis_one_zero]
      rw [LinearMap.smul_apply, mul_apply_eq_comp, hstep, map_smul, hE_eq]
      simp
  have h03 : E 0 3 ∈ R := by
    refine hE_from _ (R.smul_mem (R.mul_mem h00 (hphi (e 0 ⊗ₜ[ℂ] toConj (e 0))))
        (-(Real.sqrt 2 : ℂ)⁻¹)) 0 3 (forall4 ?_ ?_ ?_ ?_)
    · simp [φe, mul_apply_eq_comp, symplecticForm_self,
        show ((0 : S), (0 : ConjugateSpace S)) = 0 from rfl]
    · have hstep : cliffordMapComplex φe (e 0 ⊗ₜ[ℂ] toConj (e 0)) (diracBasis e 1) =
          (Real.sqrt 2 : ℂ) • diracBasis e 2 := by
        simp [φe, symplecticForm_basis_zero_one]
      rw [LinearMap.smul_apply, mul_apply_eq_comp, hstep, map_smul, hE_eq]
      simp
    · simp [φe, mul_apply_eq_comp, symplecticForm_self,
        show ((0 : S), (0 : ConjugateSpace S)) = 0 from rfl]
    · have hstep : cliffordMapComplex φe (e 0 ⊗ₜ[ℂ] toConj (e 0)) (diracBasis e 3) =
          (-(Real.sqrt 2 : ℂ)) • diracBasis e 0 := by
        simp [φe, symplecticForm_basis_one_zero]
      rw [LinearMap.smul_apply, mul_apply_eq_comp, hstep, map_smul, hE_eq]
      simp only [ite_true, diracBasis_zero, Prod.smul_mk, smul_zero, smul_neg, neg_smul, neg_neg,
        Prod.mk.injEq, and_true]
      rw [smul_smul, inv_mul_cancel₀ hsqrt0, one_smul]
  have h12 : E 1 2 ∈ R := by
    rw [← hE_mul 1 0 2, ← hE_mul 0 3 2]
    exact R.mul_mem h10 (R.mul_mem h03 h32)
  have hE_all : ∀ i j : Fin 4, E i j ∈ R := by
    have hrow0 : ∀ j : Fin 4, E 0 j ∈ R := by
      intro j; fin_cases j
      · exact h00
      · exact h01
      · change E 0 2 ∈ R; rw [← hE_mul 0 1 2]; exact R.mul_mem h01 h12
      · exact h03
    have hrow1 : ∀ j : Fin 4, E 1 j ∈ R := fun j ↦ by
      rw [← hE_mul 1 0 j]; exact R.mul_mem h10 (hrow0 j)
    have hrow2 : ∀ j : Fin 4, E 2 j ∈ R := fun j ↦ by
      rw [← hE_mul 2 1 j]; exact R.mul_mem h21 (hrow1 j)
    have hrow3 : ∀ j : Fin 4, E 3 j ∈ R := fun j ↦ by
      rw [← hE_mul 3 2 j]; exact R.mul_mem h32 (hrow2 j)
    intro i j
    fin_cases i
    · exact hrow0 j
    · exact hrow1 j
    · exact hrow2 j
    · exact hrow3 j
  intro T
  let M : Matrix (Fin 4) (Fin 4) ℂ := (Matrix.toLinAlgEquiv (diracBasis e)).symm T
  have hM : T = ∑ i : Fin 4, ∑ j : Fin 4, M i j • E i j := by
    have hmat : M = ∑ i : Fin 4, ∑ j : Fin 4, M i j • Matrix.single i j (1 : ℂ) := by
      ext a b
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
      rw [Finset.sum_eq_single a
        (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hi])
        (fun h ↦ absurd (Finset.mem_univ a) h)]
      rw [Finset.sum_eq_single b (fun j _ hj ↦ by simp [hj])
        (fun h ↦ absurd (Finset.mem_univ b) h)]
      simp
    calc
      T = Matrix.toLinAlgEquiv (diracBasis e) M := by simp [M]
      _ = ∑ i : Fin 4, ∑ j : Fin 4, M i j • E i j := by
          conv_lhs => rw [hmat]
          simp only [E, map_sum, map_smul]
  rw [hM]
  exact R.sum_mem fun i _ ↦ R.sum_mem fun j _ ↦ R.smul_mem (hE_all i j) _

/-- **Algebra isomorphism** $\mathbb{C} \otimes_\mathbb{R} \mathcal{C}\ell(V, Q) \simeq_\mathbb{C}
\mathrm{End}_\mathbb{C}(\mathfrak{S})$ (`main.tex` line 591). -/
noncomputable def cliffordAlgebraBaseChangeEquiv (hS : Module.finrank ℂ S = 2)
    (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ) :
    (ℂ ⊗[ℝ] CliffordAlgebra (worldQuadraticForm φ)) ≃ₐ[ℂ] Module.End ℂ (DiracSpinorSpace S) := by
  have : Module.Finite ℝ (worldSubspace S) := Module.finite_of_finrank_pos (by
    rw [finrank_worldSubspace S hS]; decide)
  have : Module.Free ℝ (worldSubspace S) := Module.Free.of_divisionRing ℝ _
  have : Module.Finite ℂ S := Module.finite_of_finrank_pos (by omega)
  have : Module.Finite ℂ (DiracSpinorSpace S) := Module.finite_of_finrank_pos (by
    rw [finrank_diracSpinorSpace hS]; decide)
  have hfin_src : Module.finrank ℂ (ℂ ⊗[ℝ] CliffordAlgebra (worldQuadraticForm φ)) = 16 := by
    rw [Module.finrank_baseChange, CliffordAlgebra.finrank_eq_two_pow,
      finrank_worldSubspace S hS]
    norm_num
  have : FiniteDimensional ℂ (ℂ ⊗[ℝ] CliffordAlgebra (worldQuadraticForm φ)) :=
    Module.finite_of_finrank_pos (by rw [hfin_src]; norm_num)
  have hfin_dst : Module.finrank ℂ (Module.End ℂ (DiracSpinorSpace S)) = 16 := by
    let b : Module.Basis (Fin 4) ℂ (DiracSpinorSpace S) :=
      (Module.finBasis ℂ (DiracSpinorSpace S)).reindex (finCongr (finrank_diracSpinorSpace hS))
    rw [← (Matrix.toLinAlgEquiv b).toLinearEquiv.finrank_eq, Module.finrank_matrix,
      Fintype.card_fin, Module.finrank_self]
  have hsurj : Function.Surjective (cliffordComplexLift hS φ) :=
    cliffordComplexLift_surjective hS φ
  have hinj : Function.Injective (cliffordComplexLift hS φ) := by
    rw [← AlgHom.coe_toLinearMap]
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (hfin_src.trans hfin_dst.symm)).mpr hsurj
  exact AlgEquiv.ofBijective (cliffordComplexLift hS φ) ⟨hinj, hsurj⟩

/-- **Algebra isomorphism** in Plymen's factor order:
$\mathcal{C}\ell(V, Q) \otimes_\mathbb{R} \mathbb{C} \simeq_\mathbb{C}
\mathrm{End}_\mathbb{C}(\mathfrak{S})$ (`main.tex` line 591). -/
noncomputable def cliffordAlgebraTensorComplexEquiv (hS : Module.finrank ℂ S = 2)
    (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ) :
    let : Algebra ℂ (CliffordAlgebra (worldQuadraticForm φ) ⊗[ℝ] ℂ) :=
      Algebra.TensorProduct.rightAlgebra (R := ℝ)
        (A := CliffordAlgebra (worldQuadraticForm φ)) (B := ℂ)
    (CliffordAlgebra (worldQuadraticForm φ) ⊗[ℝ] ℂ) ≃ₐ[ℂ]
      Module.End ℂ (DiracSpinorSpace S) :=
  let : Algebra ℂ (CliffordAlgebra (worldQuadraticForm φ) ⊗[ℝ] ℂ) :=
    Algebra.TensorProduct.rightAlgebra (R := ℝ)
      (A := CliffordAlgebra (worldQuadraticForm φ)) (B := ℂ)
  (Algebra.TensorProduct.commRight ℝ ℂ (CliffordAlgebra (worldQuadraticForm φ))).symm.trans
    (cliffordAlgebraBaseChangeEquiv hS φ)

/-- $\mathfrak{S} = S \oplus \overline{S}$ is a $\mathbb{Z}/2\mathbb{Z}$-graded Clifford module
under `CliffordAlgebra.evenOdd` (`main.tex` line 593). -/
theorem diracSpinorSpace_graded_clifford_module (hS : Module.finrank ℂ S = 2)
    (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ) {i j : ZMod 2} {a : CliffordAlgebra (worldQuadraticForm φ)}
    (ha : a ∈ CliffordAlgebra.evenOdd (worldQuadraticForm φ) i)
    {x : DiracSpinorSpace S} (hx : x ∈ diracGrading S j) :
    cliffordRealLift hS φ a x ∈ diracGrading S (i + j) := by
  have zmod2_cases : ∀ k : ZMod 2, k = 0 ∨ k = 1 := fun k ↦ by
    fin_cases k
    · exact Or.inl rfl
    · exact Or.inr rfl
  have heven : ∀ (b : CliffordAlgebra (worldQuadraticForm φ)),
      b ∈ CliffordAlgebra.evenOdd (worldQuadraticForm φ) 0 →
      ∀ (k : ZMod 2) (y : DiracSpinorSpace S),
        y ∈ diracGrading S k → cliffordRealLift hS φ b y ∈ diracGrading S k := by
    intro b hb
    refine CliffordAlgebra.even_induction (Q := worldQuadraticForm φ)
      (motive := fun c _ ↦ ∀ k y, y ∈ diracGrading S k →
        cliffordRealLift hS φ c y ∈ diracGrading S k)
      ?_ ?_ ?_ b hb
    · intro r k y hy
      rw [AlgHom.commutes]
      exact (diracGrading S k).smul_mem (r : ℂ) hy
    · intro b₁ b₂ _ _ hb₁ hb₂ k y hy
      rw [map_add, LinearMap.add_apply]
      exact (diracGrading S k).add_mem (hb₁ k y hy) (hb₂ k y hy)
    · intro v₁ v₂ c _ hc_ind k y hy
      rw [mul_assoc, map_mul, mul_apply_eq_comp, map_mul, mul_apply_eq_comp,
        cliffordRealLift_ι, cliffordRealLift_ι]
      have hy' := hc_ind k y hy
      rcases zmod2_cases k with rfl | rfl
      · exact cliffordMapComplex_mem_diracGrading_zero φ v₁
          (cliffordMapComplex_mem_diracGrading_one φ v₂ hy')
      · exact cliffordMapComplex_mem_diracGrading_one φ v₁
          (cliffordMapComplex_mem_diracGrading_zero φ v₂ hy')
  have hodd : ∀ (b : CliffordAlgebra (worldQuadraticForm φ)),
      b ∈ CliffordAlgebra.evenOdd (worldQuadraticForm φ) 1 →
      ∀ (k : ZMod 2) (y : DiracSpinorSpace S),
        y ∈ diracGrading S k → cliffordRealLift hS φ b y ∈ diracGrading S (1 + k) := by
    intro b hb
    refine CliffordAlgebra.odd_induction (Q := worldQuadraticForm φ)
      (P := fun c _ ↦ ∀ k y, y ∈ diracGrading S k →
        cliffordRealLift hS φ c y ∈ diracGrading S (1 + k))
      ?_ ?_ ?_ b hb
    · intro v k y hy
      rw [cliffordRealLift_ι]
      rcases zmod2_cases k with rfl | rfl
      · rw [add_zero]
        exact cliffordMapComplex_mem_diracGrading_one φ v hy
      · rw [show (1 + 1 : ZMod 2) = 0 from by decide]
        exact cliffordMapComplex_mem_diracGrading_zero φ v hy
    · intro b₁ b₂ _ _ hb₁ hb₂ k y hy
      rw [map_add, LinearMap.add_apply]
      exact (diracGrading S (1 + k)).add_mem (hb₁ k y hy) (hb₂ k y hy)
    · intro v₁ v₂ c _ hc_ind k y hy
      rw [mul_assoc, map_mul, mul_apply_eq_comp, map_mul, mul_apply_eq_comp,
        cliffordRealLift_ι, cliffordRealLift_ι]
      have hy' := hc_ind k y hy
      rcases zmod2_cases k with rfl | rfl
      · exact cliffordMapComplex_mem_diracGrading_one φ v₁
          (cliffordMapComplex_mem_diracGrading_zero φ v₂ hy')
      · exact cliffordMapComplex_mem_diracGrading_zero φ v₁
          (cliffordMapComplex_mem_diracGrading_one φ v₂ hy')
  rcases zmod2_cases i with rfl | rfl
  · rw [zero_add]
    exact heven a ha j x hx
  · exact hodd a ha j x hx

/-- Pointwise irreducibility over $\mathbb{R}$ (`main.tex` line 593): $\mathfrak{S}$ is a
simple module over the real Clifford algebra $\mathcal{C}\ell(V, Q)$. -/
theorem diracSpinorSpace_isSimpleModule_real (hS : Module.finrank ℂ S = 2)
    (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ) :
    let : Module (CliffordAlgebra (worldQuadraticForm φ)) (DiracSpinorSpace S) :=
      Module.compHom (DiracSpinorSpace S) (cliffordRealLift hS φ).toRingHom
    IsSimpleModule (CliffordAlgebra (worldQuadraticForm φ)) (DiracSpinorSpace S) := by
  let : Module (CliffordAlgebra (worldQuadraticForm φ)) (DiracSpinorSpace S) :=
    Module.compHom (DiracSpinorSpace S) (cliffordRealLift hS φ).toRingHom
  obtain ⟨e, rfl⟩ := exists_symplecticDyad_of_finrank_eq_two hS φ
  let φe := basisSymplecticIso e
  have hnt : Nontrivial (DiracSpinorSpace S) := ⟨⟨(e 0, 0), 0, by simp [e.ne_zero 0]⟩⟩
  rw [isSimpleModule_iff_toSpanSingleton_surjective]
  refine ⟨hnt, fun x hx y ↦ ?_⟩
  let γ : Fin 4 → CliffordAlgebra (worldQuadraticForm φe) :=
    fun i ↦ CliffordAlgebra.ι (worldQuadraticForm φe) (worldTetrad e i)
  have hγ : ∀ i : Fin 4, cliffordRealLift hS φe (γ i) =
      cliffordMapComplex φe (worldTetradTensor e i) := fun i ↦ by
    simp [γ]
  have hsqrt0 : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hinv_sqrt : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ) = 1 := inv_mul_cancel₀ hsqrt0
  have hI_sqrt : (Real.sqrt 2 : ℂ)⁻¹ * Complex.I * (Real.sqrt 2 : ℂ) = Complex.I := by
    rw [mul_right_comm, hinv_sqrt, one_mul]
  have hγ0_vals :
      cliffordRealLift hS φe (γ 0) (diracBasis e 0) = -diracBasis e 3 ∧
      cliffordRealLift hS φe (γ 0) (diracBasis e 1) = diracBasis e 2 ∧
      cliffordRealLift hS φe (γ 0) (diracBasis e 2) = diracBasis e 1 ∧
      cliffordRealLift hS φe (γ 0) (diracBasis e 3) = -diracBasis e 0 := by
    simp [hγ, φe, symplecticForm_self, -Complex.coe_smul, Complex.ofReal_inv, smul_smul]
  have hγ1_vals :
      cliffordRealLift hS φe (γ 1) (diracBasis e 0) = -diracBasis e 2 ∧
      cliffordRealLift hS φe (γ 1) (diracBasis e 2) = diracBasis e 0 := by
    simp [hγ, φe, symplecticForm_self, -Complex.coe_smul, Complex.ofReal_inv, smul_smul]
  have hγ2_vals :
      cliffordRealLift hS φe (γ 2) (diracBasis e 0) = Complex.I • diracBasis e 2 ∧
      cliffordRealLift hS φe (γ 2) (diracBasis e 2) = Complex.I • diracBasis e 0 := by
    simp [hγ, φe, symplecticForm_self, -Complex.coe_smul, Complex.ofReal_inv, smul_smul, hI_sqrt]
  have hγ3_vals :
      cliffordRealLift hS φe (γ 3) (diracBasis e 0) = diracBasis e 3 ∧
      cliffordRealLift hS φe (γ 3) (diracBasis e 1) = diracBasis e 2 ∧
      cliffordRealLift hS φe (γ 3) (diracBasis e 2) = -diracBasis e 1 ∧
      cliffordRealLift hS φe (γ 3) (diracBasis e 3) = -diracBasis e 0 := by
    simp [hγ, φe, symplecticForm_self, -Complex.coe_smul, Complex.ofReal_inv, smul_smul]
  have hγ12_0 : cliffordRealLift hS φe (γ 1 * γ 2) (diracBasis e 0) =
      Complex.I • diracBasis e 0 := by
    rw [map_mul, mul_apply_eq_comp, hγ2_vals.1, map_smul, hγ1_vals.2]
  have hγ12_2 : cliffordRealLift hS φe (γ 1 * γ 2) (diracBasis e 2) =
      (-Complex.I) • diracBasis e 2 := by
    rw [map_mul, mul_apply_eq_comp, hγ2_vals.2, map_smul, hγ1_vals.1, smul_neg, neg_smul]
  let P₀ : CliffordAlgebra (worldQuadraticForm φe) := ((2 : ℝ)⁻¹ : ℝ) • (1 - γ 0 * γ 3)
  have hP0_0 : cliffordRealLift hS φe P₀ (diracBasis e 0) = diracBasis e 0 := by
    simp only [P₀, map_smul, map_sub, map_one, map_mul, LinearMap.smul_apply, LinearMap.sub_apply,
      one_apply_eq_self, mul_apply_eq_comp, hγ3_vals.1, hγ0_vals.2.2.2, sub_neg_eq_add]
    rw [← two_smul ℂ (diracBasis e 0), ← algebraMap_smul ℂ (2 : ℝ)⁻¹, Complex.coe_algebraMap,
      smul_smul]
    norm_num
  have hP0_1 : cliffordRealLift hS φe P₀ (diracBasis e 1) = 0 := by
    simp only [P₀, map_smul, map_sub, map_one, map_mul, LinearMap.smul_apply, LinearMap.sub_apply,
      one_apply_eq_self, mul_apply_eq_comp, hγ3_vals.2.1, hγ0_vals.2.2.1, sub_self, smul_zero]
  have hP0_2 : cliffordRealLift hS φe P₀ (diracBasis e 2) = diracBasis e 2 := by
    simp only [P₀, map_smul, map_sub, map_one, map_mul, LinearMap.smul_apply, LinearMap.sub_apply,
      one_apply_eq_self, mul_apply_eq_comp, hγ3_vals.2.2.1, map_neg, hγ0_vals.2.1, sub_neg_eq_add]
    rw [← two_smul ℂ (diracBasis e 2), ← algebraMap_smul ℂ (2 : ℝ)⁻¹, Complex.coe_algebraMap,
      smul_smul]
    norm_num
  have hP0_3 : cliffordRealLift hS φe P₀ (diracBasis e 3) = 0 := by
    simp only [P₀, map_smul, map_sub, map_one, map_mul, LinearMap.smul_apply, LinearMap.sub_apply,
      one_apply_eq_self, mul_apply_eq_comp, hγ3_vals.2.2.2, map_neg, hγ0_vals.1, neg_neg,
      sub_self, smul_zero]
  have hrepr : ∀ v : DiracSpinorSpace S,
      v = (diracBasis e).repr v 0 • diracBasis e 0 + (diracBasis e).repr v 1 • diracBasis e 1 +
        (diracBasis e).repr v 2 • diracBasis e 2 + (diracBasis e).repr v 3 • diracBasis e 3 := by
    intro v
    have hs := (diracBasis e).sum_repr v
    rw [Fin.sum_univ_four] at hs
    simpa [add_assoc] using hs.symm
  have hspan02 : ∀ (z₁ z₂ : ℂ), (z₁ ≠ 0 ∨ z₂ ≠ 0) → ∀ (w₁ w₂ : ℂ),
      ∃ r : CliffordAlgebra (worldQuadraticForm φe),
        cliffordRealLift hS φe r (z₁ • diracBasis e 0 + z₂ • diracBasis e 2) =
          w₁ • diracBasis e 0 + w₂ • diracBasis e 2 := by
    intro z₁ z₂ hz w₁ w₂
    let D : ℝ := Complex.normSq z₁ + Complex.normSq z₂
    have hD_pos : 0 < D := by
      rcases hz with h1 | h2
      · exact add_pos_of_pos_of_nonneg (Complex.normSq_pos.mpr h1) (Complex.normSq_nonneg z₂)
      · exact add_pos_of_nonneg_of_pos (Complex.normSq_nonneg z₁) (Complex.normSq_pos.mpr h2)
    let α : ℂ := (w₁ * starRingEnd ℂ z₁ + starRingEnd ℂ w₂ * z₂) / (D : ℂ)
    let β : ℂ := (w₁ * starRingEnd ℂ z₂ - starRingEnd ℂ w₂ * z₁) / (D : ℂ)
    refine ⟨α.re • 1 + β.re • γ 1 + β.im • γ 2 + α.im • (γ 1 * γ 2), ?_⟩
    have hα : ((α.re : ℝ) : ℂ) + ((α.im : ℝ) : ℂ) * Complex.I = α := Complex.re_add_im α
    have hβ : ((β.re : ℝ) : ℂ) + ((β.im : ℝ) : ℂ) * Complex.I = β := Complex.re_add_im β
    have hD0 : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD_pos.ne'
    have hmul_conj : ∀ z : ℂ, z * starRingEnd ℂ z = (Complex.normSq z : ℂ) :=
      fun z ↦ Complex.mul_conj z
    have hw1 : α * z₁ + β * z₂ = w₁ := by
      simp only [α, β]
      field_simp [hD0]
      simp only [D, Complex.ofReal_add]
      linear_combination w₁ * (hmul_conj z₁ + hmul_conj z₂)
    have hw2 : starRingEnd ℂ α * z₂ - starRingEnd ℂ β * z₁ = w₂ := by
      simp only [α, β, map_div₀, map_add, map_sub, map_mul, starRingEnd_self_apply,
        Complex.conj_ofReal]
      field_simp [hD0]
      simp only [D, Complex.ofReal_add]
      linear_combination w₂ * (hmul_conj z₁ + hmul_conj z₂)
    have hcalc0 : ((α.re : ℂ) * z₁ + (β.re : ℂ) * z₂ + (β.im : ℂ) * (Complex.I * z₂) +
        (α.im : ℂ) * (Complex.I * z₁)) = w₁ := by
      rw [← hw1]
      conv_rhs => rw [← hα, ← hβ]
      ring
    have hcalc2 : ((α.re : ℂ) * z₂ - (β.re : ℂ) * z₁ + (β.im : ℂ) * (Complex.I * z₁) -
        (α.im : ℂ) * (Complex.I * z₂)) = w₂ := by
      have hαc : ((α.re : ℝ) : ℂ) - ((α.im : ℝ) : ℂ) * Complex.I = starRingEnd ℂ α :=
        Complex.ext (by simp) (by simp)
      have hβc : ((β.re : ℝ) : ℂ) - ((β.im : ℝ) : ℂ) * Complex.I = starRingEnd ℂ β :=
        Complex.ext (by simp) (by simp)
      rw [← hw2]
      conv_rhs => rw [← hαc, ← hβc]
      ring
    conv_lhs =>
      arg 1
      simp only [map_add, map_smul, map_one, ← algebraMap_smul ℂ (_ : ℝ), Complex.coe_algebraMap]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self, map_add, map_smul,
      hγ1_vals.1, hγ1_vals.2, hγ2_vals.1, hγ2_vals.2, hγ12_0, hγ12_2, smul_neg, smul_smul]
    rw [← hcalc0, ← hcalc2]
    module
  let x₀ := (diracBasis e).repr x 0
  let x₁ := (diracBasis e).repr x 1
  let x₂ := (diracBasis e).repr x 2
  let x₃ := (diracBasis e).repr x 3
  have hx_ne : x₀ ≠ 0 ∨ x₁ ≠ 0 ∨ x₂ ≠ 0 ∨ x₃ ≠ 0 := by
    by_contra h0
    apply hx
    have h0' : x₀ = 0 ∧ x₁ = 0 ∧ x₂ = 0 ∧ x₃ = 0 := by tauto
    rw [hrepr x]
    change x₀ • diracBasis e 0 + x₁ • diracBasis e 1 + x₂ • diracBasis e 2 +
      x₃ • diracBasis e 3 = 0
    rw [h0'.1, h0'.2.1, h0'.2.2.1, h0'.2.2.2]
    simp
  have hex_seed : ∃ q : CliffordAlgebra (worldQuadraticForm φe), ∃ z₁ z₂ : ℂ, (z₁ ≠ 0 ∨ z₂ ≠ 0) ∧
      cliffordRealLift hS φe q x = z₁ • diracBasis e 0 + z₂ • diracBasis e 2 := by
    by_cases h02 : x₀ ≠ 0 ∨ x₂ ≠ 0
    · refine ⟨P₀, x₀, x₂, h02, ?_⟩
      conv_lhs => rw [hrepr x]
      simp only [map_add, map_smul, hP0_0, hP0_1, hP0_2, hP0_3, smul_zero, add_zero]
      rfl
    · have h13 : -x₃ ≠ 0 ∨ x₁ ≠ 0 := by
        rcases hx_ne with h | h | h | h
        · exact absurd (Or.inl h) h02
        · exact Or.inr h
        · exact absurd (Or.inr h) h02
        · exact Or.inl (neg_ne_zero.mpr h)
      refine ⟨P₀ * γ 0, -x₃, x₁, h13, ?_⟩
      rw [map_mul, mul_apply_eq_comp]
      have hγ0_x : cliffordRealLift hS φe (γ 0) x =
          -x₃ • diracBasis e 0 + x₂ • diracBasis e 1 + x₁ • diracBasis e 2 +
            (-x₀) • diracBasis e 3 := by
        conv_lhs => rw [hrepr x]
        simp only [map_add, map_smul, hγ0_vals.1, hγ0_vals.2.1, hγ0_vals.2.2.1, hγ0_vals.2.2.2,
          smul_neg]
        module
      rw [hγ0_x]
      simp only [map_add, map_smul, hP0_0, hP0_1, hP0_2, hP0_3, smul_zero, add_zero]
  obtain ⟨q, z₁, z₂, hz, hq⟩ := hex_seed
  let y₀ := (diracBasis e).repr y 0
  let y₁ := (diracBasis e).repr y 1
  let y₂ := (diracBasis e).repr y 2
  let y₃ := (diracBasis e).repr y 3
  obtain ⟨rA, hrA⟩ := hspan02 z₁ z₂ hz y₀ y₂
  obtain ⟨rB, hrB⟩ := hspan02 z₁ z₂ hz (-y₃) y₁
  refine ⟨(rA + γ 0 * rB) * q, ?_⟩
  change cliffordRealLift hS φe ((rA + γ 0 * rB) * q) x = y
  rw [map_mul, mul_apply_eq_comp, hq]
  conv_lhs =>
    arg 1
    rw [map_add, map_mul]
  rw [LinearMap.add_apply, mul_apply_eq_comp, hrA, hrB]
  have hγ0_y : cliffordRealLift hS φe (γ 0) (-y₃ • diracBasis e 0 + y₁ • diracBasis e 2) =
      y₁ • diracBasis e 1 + y₃ • diracBasis e 3 := by
    rw [map_add, map_smul, map_smul, hγ0_vals.1, hγ0_vals.2.2.1, smul_neg, neg_smul, neg_neg,
      add_comm]
  rw [hγ0_y]
  conv_rhs => rw [hrepr y]
  change (y₀ • diracBasis e 0 + y₂ • diracBasis e 2) +
      (y₁ • diracBasis e 1 + y₃ • diracBasis e 3) =
    y₀ • diracBasis e 0 + y₁ • diracBasis e 1 + y₂ • diracBasis e 2 + y₃ • diracBasis e 3
  abel

/-- Pointwise irreducibility over $\mathbb{C}$ (`main.tex` line 593): $\mathfrak{S}$ is a
simple module over $\mathbb{C} \otimes_\mathbb{R} \mathcal{C}\ell(V, Q)$. -/
theorem diracSpinorSpace_isSimpleModule_complex (hS : Module.finrank ℂ S = 2)
    (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ) :
    let : Module (ℂ ⊗[ℝ] CliffordAlgebra (worldQuadraticForm φ)) (DiracSpinorSpace S) :=
      Module.compHom (DiracSpinorSpace S) (cliffordComplexLift hS φ).toRingHom
    IsSimpleModule (ℂ ⊗[ℝ] CliffordAlgebra (worldQuadraticForm φ)) (DiracSpinorSpace S) := by
  let : Module (ℂ ⊗[ℝ] CliffordAlgebra (worldQuadraticForm φ)) (DiracSpinorSpace S) :=
    Module.compHom (DiracSpinorSpace S) (cliffordComplexLift hS φ).toRingHom
  obtain ⟨e, _⟩ := exists_symplecticDyad_of_finrank_eq_two hS φ
  have hnt : Nontrivial (DiracSpinorSpace S) := ⟨⟨(e 0, 0), 0, by simp [e.ne_zero 0]⟩⟩
  rw [isSimpleModule_iff_toSpanSingleton_surjective]
  refine ⟨hnt, fun x hx y ↦ ?_⟩
  let mReal : Module (CliffordAlgebra (worldQuadraticForm φ)) (DiracSpinorSpace S) :=
    Module.compHom (DiracSpinorSpace S) (cliffordRealLift hS φ).toRingHom
  have h_end := diracSpinorSpace_isSimpleModule_real hS φ
  rw [isSimpleModule_iff_toSpanSingleton_surjective] at h_end
  obtain ⟨r, hr⟩ := h_end.2 x hx y
  refine ⟨(1 : ℂ) ⊗ₜ[ℝ] r, ?_⟩
  change cliffordComplexLift hS φ ((1 : ℂ) ⊗ₜ[ℝ] r) x = y
  rw [cliffordComplexLift_tmul, one_smul]
  exact hr

end CliffordAlgebraLift

end Papers.arxiv_2204_12842
