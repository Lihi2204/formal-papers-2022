module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shamil Asgarli, Dragos Ghioca, Zinovy
   Reichstein, "Linear families of smooth hypersurfaces over finitely generated fields",
   arXiv:2207.00918, https://arxiv.org/abs/2207.00918. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.ProjectiveSpace.SmoothHypersurface
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.RingTheory.MvPolynomial.LinearSubst

import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Smooth.Field
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import TauCeti.RingTheory.FittingIdeal.BaseChange
import TauCeti.RingTheory.Kaehler.Hypersurface
import TauCeti.RingTheory.MvPolynomial.Dehomogenization
import TauCeti.RingTheory.Smooth.KrullDimension

/-!
# K-Smooth Hypersurfaces and K-Smooth Linear Systems

This module formalizes the foundational definitions and equivalences from Section 1 of Asgarli,
Ghioca, and Reichstein, *Linear families of smooth hypersurfaces over finitely generated fields*
(`arXiv:2207.00918`):

- `IsKSmoothHypersurface`: smoothness of a nonzero degree-`d` homogeneous polynomial
  `F : MvPolynomial (Fin (n + 1)) K` over a field `K` (meaning smoothness over `Kbar` / scheme
  smoothness of `TauCeti.AlgebraicGeometry.projectiveHypersurface hF` over `Spec (.of K)`).
- `isSmoothHypersurfaceForm_map_iff_forall_span_dehomogenize_eq_top`: chart-by-chart Jacobian
  Nullstellensatz equivalence, establishing independence of the algebraically closed extension
  `Kbar` and invariance under arbitrary field extensions.
- `isKSmoothHypersurface_iff_smoothOfRelativeDimension` and
  `isKSmoothHypersurface_iff_ne_zero_and_smooth`: equivalences between Jacobian smoothness over
  `AlgebraicClosure K` and scheme smoothness of `projectiveHypersurface hF`.
- `IsKSmoothLinearSystem` and `IsKSmoothSubspace`: equivalence between `(r + 1)`-tuples of
  linearly independent degree-`d` forms whose nonzero `K`-combinations cut out smooth
  hypersurfaces, `ℙ^r(K)`-indexed families (`Projectivization K (Fin (r + 1) → K)`), and
  `(r + 1)`-dimensional `K`-subspaces of `homogeneousSubmodule (Fin (n + 1)) K d`.

## Source correspondence

- `main.tex`, Section `\label{sect:intro}` (Question
  `\label{quest:main}`, lines 84–96, and subspace monotonicity in Section `\label{sect:finite}`,
  line 212).

## Formalization Notes

None in this module.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry MvPolynomial
open scoped LinearAlgebra.Projectivization TensorProduct

attribute [local instance] MvPolynomial.gradedAlgebra

namespace Papers.arxiv_2207_00918

section SmoothHypersurface

/-- A degree-`d` homogeneous polynomial `F : MvPolynomial (Fin (n + 1)) K` over a field `K` is
`K`-smooth if its base change to `AlgebraicClosure K` satisfies
`MvPolynomial.IsSmoothHypersurfaceForm d`. -/
def IsKSmoothHypersurface {K : Type*} [Field K] {n : ℕ} (d : ℕ)
    (F : MvPolynomial (Fin (n + 1)) K) : Prop :=
  MvPolynomial.IsSmoothHypersurfaceForm d (F.map (algebraMap K (AlgebraicClosure K)))

/-- Definitional unfolding of `IsKSmoothHypersurface`. -/
theorem isKSmoothHypersurface_def {K : Type*} [Field K] {n : ℕ} (d : ℕ)
    (F : MvPolynomial (Fin (n + 1)) K) :
    IsKSmoothHypersurface d F =
      MvPolynomial.IsSmoothHypersurfaceForm d (F.map (algebraMap K (AlgebraicClosure K))) :=
  rfl

/-- Chart-by-chart Jacobian Nullstellensatz characterization of `IsSmoothHypersurfaceForm` over any
algebraically closed extension `Kbar / K`: `F.map (algebraMap K Kbar)` is smooth iff on every
standard affine chart `i`, `dehomogenize i F` and its partial derivatives generate `(1)`. -/
theorem isSmoothHypersurfaceForm_map_iff_forall_span_dehomogenize_eq_top
    {K Kbar : Type*} [Field K] [Field Kbar] [Algebra K Kbar] [IsAlgClosed Kbar]
    {n d : ℕ} {F : MvPolynomial (Fin (n + 1)) K} (hF : F.IsHomogeneous d) :
    MvPolynomial.IsSmoothHypersurfaceForm d (F.map (algebraMap K Kbar)) ↔
      ∀ i : Fin (n + 1),
        Ideal.span (insert (TauCeti.dehomogenize i F)
          (Set.range fun j : Fin n ↦ pderiv j (TauCeti.dehomogenize i F))) = ⊤ := by
  constructor
  · intro hsm i
    refine TauCeti.span_insert_range_pderiv_dehomogenize_eq_top (K := Kbar) hF i fun a ha ↦ ?_
    have ha' : eval (i.insertNth 1 a) (map (algebraMap K Kbar) F) = 0 := by
      rwa [eval_map, ← aeval_def]
    obtain ⟨l, hl⟩ := hsm.exists_pderiv_ne_zero (Fin.insertNth_one_ne_zero i a) ha'
    exact ⟨l, by rwa [aeval_def, ← eval_map, ← pderiv_map]⟩
  · intro hspan
    rw [isSmoothHypersurfaceForm_iff]
    refine ⟨hF.map (algebraMap K Kbar), fun b hb hbF ↦ ?_⟩
    obtain ⟨i, hbi⟩ := Function.ne_iff.mp hb
    let a : Fin n → Kbar := fun j ↦ b (i.succAbove j) / b i
    have ha_eq : aeval a (TauCeti.dehomogenize i F) = 0 := by
      rw [aeval_def, ← eval_map, TauCeti.map_dehomogenize, TauCeti.eval_dehomogenize_div i
        (hF.map (algebraMap K Kbar)) b hbi, hbF, mul_zero]
    have hnot : ¬ ∀ j : Fin n, aeval a (pderiv j (TauCeti.dehomogenize i F)) = 0 := by
      intro hall
      have hle : Ideal.span (insert (TauCeti.dehomogenize i F)
          (Set.range fun j : Fin n ↦ pderiv j (TauCeti.dehomogenize i F))) ≤
          RingHom.ker (aeval a : MvPolynomial (Fin n) K →ₐ[K] Kbar).toRingHom := by
        rw [Ideal.span_le, Set.insert_subset_iff]
        refine ⟨ha_eq, ?_⟩
        rintro _ ⟨j, rfl⟩
        exact hall j
      rw [hspan i, top_le_iff] at hle
      exact RingHom.ker_ne_top (aeval a : MvPolynomial (Fin n) K →ₐ[K] Kbar).toRingHom hle
    push Not at hnot
    obtain ⟨j, hj⟩ := hnot
    have hj' : eval a (pderiv j (TauCeti.dehomogenize i (map (algebraMap K Kbar) F))) ≠ 0 := by
      rwa [← TauCeti.map_dehomogenize, pderiv_map, eval_map, ← aeval_def]
    obtain ⟨l, hl⟩ := (TauCeti.exists_eval_pderiv_ne_zero_iff_dehomogenize_div i
      (hF.map (algebraMap K Kbar)) b hbi hbF).mpr ⟨j, hj'⟩
    exact ⟨l, hl⟩

/-- Independence of the algebraically closed extension: `IsKSmoothHypersurface d F` is equivalent
to `MvPolynomial.IsSmoothHypersurfaceForm d (F.map (algebraMap K Kbar))` for any algebraically
closed field extension `Kbar / K`. -/
theorem isKSmoothHypersurface_iff_isSmoothHypersurfaceForm_of_isAlgClosed
    {K Kbar : Type*} [Field K] [Field Kbar] [Algebra K Kbar] [IsAlgClosed Kbar]
    {n d : ℕ} {F : MvPolynomial (Fin (n + 1)) K} (hF : F.IsHomogeneous d) :
    IsKSmoothHypersurface d F ↔
      MvPolynomial.IsSmoothHypersurfaceForm d (F.map (algebraMap K Kbar)) := by
  rw [isKSmoothHypersurface_def,
    isSmoothHypersurfaceForm_map_iff_forall_span_dehomogenize_eq_top hF,
    isSmoothHypersurfaceForm_map_iff_forall_span_dehomogenize_eq_top hF]

/-- Any `K`-smooth homogeneous polynomial of degree `d` is homogeneous of degree `d`. -/
theorem IsKSmoothHypersurface.isHomogeneous {K : Type*} [Field K] {n d : ℕ}
    {F : MvPolynomial (Fin (n + 1)) K} (hsm : IsKSmoothHypersurface d F) :
    F.IsHomogeneous d := fun _ hs ↦
  (isSmoothHypersurfaceForm_iff.mp hsm).1
    (by rw [coeff_map]; exact (map_ne_zero (algebraMap K (AlgebraicClosure K))).mpr hs)

/-- Any `K`-smooth homogeneous polynomial of degree `d` is nonzero. -/
theorem IsKSmoothHypersurface.ne_zero {K : Type*} [Field K] {n d : ℕ}
    {F : MvPolynomial (Fin (n + 1)) K} (hsm : IsKSmoothHypersurface d F) : F ≠ 0 := by
  intro h0
  rw [isKSmoothHypersurface_def, h0, map_zero] at hsm
  exact hsm.ne_zero rfl

/-- Scaling a homogeneous polynomial by a nonzero scalar preserves `IsKSmoothHypersurface`. -/
theorem IsKSmoothHypersurface.smul {K : Type*} [Field K] {n d : ℕ}
    {F : MvPolynomial (Fin (n + 1)) K} (hsm : IsKSmoothHypersurface d F) {c : K} (hc : c ≠ 0) :
    IsKSmoothHypersurface d (c • F) := by
  rw [isKSmoothHypersurface_def, isSmoothHypersurfaceForm_iff]
  have hhom : (c • F).IsHomogeneous d := by
    rw [smul_eq_C_mul]
    simpa using (isHomogeneous_C (Fin (n + 1)) c).mul hsm.isHomogeneous
  refine ⟨hhom.map (algebraMap K (AlgebraicClosure K)), fun v hv hcv ↦ ?_⟩
  have hcv' : algebraMap K (AlgebraicClosure K) c *
      eval v (F.map (algebraMap K (AlgebraicClosure K))) = 0 := by
    simpa [smul_eq_C_mul, map_mul, eval_mul, eval_C] using hcv
  have hvF : eval v (F.map (algebraMap K (AlgebraicClosure K))) = 0 :=
    (mul_eq_zero.mp hcv').resolve_left ((map_ne_zero (algebraMap K (AlgebraicClosure K))).mpr hc)
  obtain ⟨i, hi⟩ := hsm.exists_pderiv_ne_zero hv hvF
  refine ⟨i, ?_⟩
  have hpi : pderiv i ((c • F).map (algebraMap K (AlgebraicClosure K))) =
      C (algebraMap K (AlgebraicClosure K) c) *
        pderiv i (F.map (algebraMap K (AlgebraicClosure K))) := by
    rw [smul_eq_C_mul, map_mul, map_C, pderiv_C_mul]
  rw [hpi, eval_mul, eval_C]
  exact mul_ne_zero ((map_ne_zero _).mpr hc) hi

private lemma isSmoothHypersurfaceForm_map_ringHom_iff
    {K Kbar : Type*} [Field K] [Field Kbar] [IsAlgClosed Kbar]
    (f : K →+* Kbar) {n d : ℕ} {F : MvPolynomial (Fin (n + 1)) K} (hF : F.IsHomogeneous d) :
    MvPolynomial.IsSmoothHypersurfaceForm d (F.map f) ↔
      ∀ i : Fin (n + 1),
        Ideal.span (insert (TauCeti.dehomogenize i F)
          (Set.range fun j : Fin n ↦ pderiv j (TauCeti.dehomogenize i F))) = ⊤ := by
  let : Algebra K Kbar := f.toAlgebra
  exact isSmoothHypersurfaceForm_map_iff_forall_span_dehomogenize_eq_top hF

/-- Invariance of `IsKSmoothHypersurface` under arbitrary field extensions `E / K`. -/
theorem isKSmoothHypersurface_map_iff {K E : Type*} [Field K] [Field E] [Algebra K E]
    {n d : ℕ} {F : MvPolynomial (Fin (n + 1)) K} (hF : F.IsHomogeneous d) :
    IsKSmoothHypersurface d (F.map (algebraMap K E)) ↔ IsKSmoothHypersurface d F := by
  rw [isKSmoothHypersurface_def, map_map,
    isSmoothHypersurfaceForm_map_ringHom_iff _ hF, isKSmoothHypersurface_def,
    isSmoothHypersurfaceForm_map_iff_forall_span_dehomogenize_eq_top hF]

private lemma isSmoothHypersurfaceForm_linearSubst {Kbar : Type*} [Field Kbar]
    {n d : ℕ} {G : MvPolynomial (Fin (n + 1)) Kbar} (hG : G.IsHomogeneous d)
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) Kbar} (hM : M.det ≠ 0)
    (hsm : MvPolynomial.IsSmoothHypersurfaceForm d G) :
    MvPolynomial.IsSmoothHypersurfaceForm d (MvPolynomial.linearSubst M G) := by
  rw [isSmoothHypersurfaceForm_iff]
  refine ⟨hG.linearSubst M, fun b hb hbe ↦ ?_⟩
  simpa [aeval_def] using MvPolynomial.exists_aeval_pderiv_linearSubst_ne_zero hM
    (fun v hv hv0 ↦ by
      simpa [aeval_def] using hsm.exists_pderiv_ne_zero hv (by simpa [aeval_def] using hv0))
    hb (by simpa [aeval_def] using hbe)

/-- Invariance of `IsKSmoothHypersurface` under invertible linear changes of variables
`MvPolynomial.linearSubst M` (`M.det ≠ 0`). -/
theorem isKSmoothHypersurface_linearSubst_iff {K : Type*} [Field K] {n d : ℕ}
    {F : MvPolynomial (Fin (n + 1)) K} (hF : F.IsHomogeneous d)
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) K} (hM : M.det ≠ 0) :
    IsKSmoothHypersurface d (MvPolynomial.linearSubst M F) ↔ IsKSmoothHypersurface d F := by
  let M' : Matrix (Fin (n + 1)) (Fin (n + 1)) (AlgebraicClosure K) :=
    M.map (algebraMap K (AlgebraicClosure K))
  have hM' : M'.det ≠ 0 := by
    simpa only [M', ← RingHom.mapMatrix_apply, ← RingHom.map_det] using
      (map_ne_zero (algebraMap K (AlgebraicClosure K))).mpr hM
  have hmap : (MvPolynomial.linearSubst M F).map (algebraMap K (AlgebraicClosure K)) =
      MvPolynomial.linearSubst M' (F.map (algebraMap K (AlgebraicClosure K))) :=
    MvPolynomial.map_linearSubst (algebraMap K (AlgebraicClosure K)) M F
  rw [isKSmoothHypersurface_def, isKSmoothHypersurface_def, hmap]
  constructor
  · intro hsm
    have hinv : (M'⁻¹).det ≠ 0 := by
      rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
      exact inv_ne_zero hM'
    have heq : F.map (algebraMap K (AlgebraicClosure K)) =
        MvPolynomial.linearSubst M'⁻¹
          (MvPolynomial.linearSubst M' (F.map (algebraMap K (AlgebraicClosure K)))) := by
      rw [← MvPolynomial.linearSubst_mul_apply, Matrix.mul_nonsing_inv M' hM'.isUnit,
        MvPolynomial.linearSubst_one, AlgHom.id_apply]
    rw [heq]
    exact isSmoothHypersurfaceForm_linearSubst ((hF.map _).linearSubst M') hinv hsm
  · exact isSmoothHypersurfaceForm_linearSubst (hF.map _) hM'

private lemma fittingIdeal_ne_bot_of_isStandardSmoothOfRelativeDimension
    (K T Kbar : Type*) [Field K] [CommRing T] [Algebra K T] [Field Kbar] [Algebra K Kbar]
    (ψ : T →ₐ[K] Kbar) (k m : ℕ) (hkm : k ≤ m) [Module.Finite T Ω[T⁄K]]
    [Algebra.IsStandardSmoothOfRelativeDimension k K T] :
    (TauCeti.fittingIdeal T Ω[T⁄K] m).map ψ.toRingHom ≠ ⊥ := by
  let : Algebra T Kbar := ψ.toRingHom.toAlgebra
  have : IsScalarTower K T Kbar := .of_algebraMap_eq fun c ↦ (ψ.commutes c).symm
  have hiff := TauCeti.fittingIdeal_map_eq_bot_iff_lt_finrank (R := T) (M := Ω[T⁄K]) Kbar m
  have hmap_eq : (TauCeti.fittingIdeal T Ω[T⁄K] m).map ψ.toRingHom =
      (TauCeti.fittingIdeal T Ω[T⁄K] m).map (algebraMap T Kbar) := rfl
  obtain ⟨h, hh⟩ := Algebra.IsStandardSmoothOfRelativeDimension.exists_etale_mvPolynomial k K T
  let : Algebra (MvPolynomial (Fin k) K) T := h.toRingHom.toAlgebra
  have : IsScalarTower K (MvPolynomial (Fin k) K) T :=
    .of_algebraMap_eq fun c ↦ (h.commutes c).symm
  have : Algebra.Etale (MvPolynomial (Fin k) K) T := hh
  have hbT : Module.Basis (Fin k) T Ω[T⁄K] :=
    (KaehlerDifferential.isBaseChange_of_formallyEtale K
      (MvPolynomial (Fin k) K) T).basis (KaehlerDifferential.mvPolynomialBasis K (Fin k))
  have hbK : Module.Basis (Fin k) Kbar (Kbar ⊗[T] Ω[T⁄K]) :=
    Algebra.TensorProduct.basis Kbar hbT
  have hfin : Module.finrank Kbar (Kbar ⊗[T] Ω[T⁄K]) = k :=
    Module.finrank_eq_card_basis hbK |>.trans (Fintype.card_fin k)
  rw [hmap_eq]
  convert mt hiff.mp (hfin ▸ not_lt_of_ge hkm)

private lemma span_dehomogenize_eq_top_of_exists_away {K : Type*} [Field K] {m : ℕ}
    (F : MvPolynomial (Fin (m + 2)) K) (i : Fin (m + 2))
    (hchart : ∀ q : Ideal (MvPolynomial (Fin (m + 1)) K ⧸
        Ideal.span {TauCeti.dehomogenize i F}), q.IsPrime →
      ∃ (f : MvPolynomial (Fin (m + 1)) K ⧸ Ideal.span {TauCeti.dehomogenize i F}) (_ : f ∉ q)
        (k : ℕ) (_ : k ≤ m),
        Algebra.IsStandardSmoothOfRelativeDimension k K (Localization.Away f)) :
    Ideal.span (insert (TauCeti.dehomogenize i F)
      (Set.range fun j : Fin (m + 1) ↦ pderiv j (TauCeti.dehomogenize i F))) = ⊤ := by
  by_contra hne
  let P := MvPolynomial (Fin (m + 1)) K
  let g : P := TauCeti.dehomogenize i F
  let J : Ideal P := Ideal.span (insert g (Set.range fun j : Fin (m + 1) ↦ pderiv j g))
  obtain ⟨M, hM, hJM⟩ := Ideal.exists_le_maximal J hne
  let Kbar := M.ResidueField
  let R_i := MvPolynomial (Fin (m + 1)) K ⧸ Ideal.span {TauCeti.dehomogenize i F}
  have hgM : Ideal.span {g} ≤ M :=
    (Ideal.span_singleton_le_iff_mem M).mpr (hJM (Ideal.subset_span (Set.mem_insert _ _)))
  let φ : R_i →ₐ[K] Kbar :=
    Ideal.Quotient.liftₐ (Ideal.span {TauCeti.dehomogenize i F})
      (IsScalarTower.toAlgHom K P Kbar) fun p hp ↦ by
      rw [IsScalarTower.coe_toAlgHom', ← RingHom.mem_ker, Ideal.ker_algebraMap_residueField]
      exact hgM hp
  let q : Ideal R_i := RingHom.ker φ.toRingHom
  have hq : q.IsPrime := RingHom.ker_isPrime φ.toRingHom
  obtain ⟨f, hfq, k, hkm, hk_std⟩ := hchart q hq
  let T := Localization.Away f
  have hφf : IsUnit (φ f) := Ne.isUnit (fun h0 ↦ hfq h0)
  let ψ : T →ₐ[K] Kbar := IsLocalization.Away.liftAlgHom (S := T) f hφf
  let bP := Algebra.TensorProduct.basis R_i (KaehlerDifferential.mvPolynomialBasis K (Fin (m + 1)))
  have : Module.Finite R_i (R_i ⊗[P] Ω[P⁄K]) := .of_basis bP
  have : Module.Finite R_i Ω[R_i⁄K] :=
    Module.Finite.of_surjective _
      (KaehlerDifferential.mapBaseChange_surjective K P R_i Ideal.Quotient.mk_surjective)
  have : Module.Finite T Ω[T⁄K] :=
    Module.Finite.equiv (KaehlerDifferential.isBaseChange_of_formallyEtale K R_i T).equiv
  have hfitT : (TauCeti.fittingIdeal T Ω[T⁄K] m).map ψ.toRingHom ≠ ⊥ :=
    fittingIdeal_ne_bot_of_isStandardSmoothOfRelativeDimension K T Kbar ψ k m hkm
  have hfit_eq : TauCeti.fittingIdeal T Ω[T⁄K] m =
      (TauCeti.fittingIdeal R_i Ω[R_i⁄K] m).map (algebraMap R_i T) :=
    (KaehlerDifferential.isBaseChange_of_formallyEtale K R_i T).fittingIdeal_eq_map m
  have hcompψ : ψ.toRingHom.comp (algebraMap R_i T) = φ.toRingHom := RingHom.ext fun x ↦ by
    change ψ (algebraMap R_i T x) = φ x
    rw [IsLocalization.Away.liftAlgHom_apply (S := T) f hφf, IsLocalization.Away.lift_eq]
    rfl
  have hfitR : (TauCeti.fittingIdeal R_i Ω[R_i⁄K] m).map φ.toRingHom ≠ ⊥ := by
    rwa [← hcompψ, ← Ideal.map_map, ← hfit_eq]
  have hcomap := TauCeti.comap_fittingIdeal_kaehlerDifferential_quotient_span_singleton
    (K := K) (TauCeti.dehomogenize i F) (KaehlerDifferential.mvPolynomialBasis K (Fin (m + 1)))
  have hcard : Fintype.card (Fin (m + 1)) - 1 = m := by simp
  simp only [hcard, Module.Basis.coord_apply,
    KaehlerDifferential.mvPolynomialBasis_repr_apply] at hcomap
  have hfit_span : TauCeti.fittingIdeal R_i Ω[R_i ⁄ K] m =
      J.map (Ideal.Quotient.mk (Ideal.span {TauCeti.dehomogenize i F})) := by
    dsimp only [J, g, P]
    rw [← hcomap, Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective]
  rw [hfit_span, Ideal.map_map] at hfitR
  have hcomp : φ.toRingHom.comp (Ideal.Quotient.mk (Ideal.span {TauCeti.dehomogenize i F})) =
      algebraMap P Kbar :=
    RingHom.ext fun _ ↦ rfl
  rw [hcomp] at hfitR
  apply hfitR
  rw [Ideal.map_eq_bot_iff_le_ker, Ideal.ker_algebraMap_residueField]
  exact hJM

/-- For `n = m + 1 ≥ 1`, `IsKSmoothHypersurface d F` is equivalent to
`SmoothOfRelativeDimension m (projectiveHypersurface hF ↘ Spec (.of K))`. -/
theorem isKSmoothHypersurface_iff_smoothOfRelativeDimension {K : Type*} [Field K] {m d : ℕ}
    {F : MvPolynomial (Fin (m + 2)) K} (hF : F.IsHomogeneous d) :
    IsKSmoothHypersurface d F ↔
      SmoothOfRelativeDimension m
        (TauCeti.AlgebraicGeometry.projectiveHypersurface hF ↘ Spec (.of K)) := by
  constructor
  · intro hsm
    exact
      TauCeti.AlgebraicGeometry.projectiveHypersurface.smoothOfRelativeDimension_of_map_isSmoothForm
        hF hsm
  · intro hsm
    rw [isKSmoothHypersurface_def,
      isSmoothHypersurfaceForm_map_iff_forall_span_dehomogenize_eq_top hF]
    intro i
    let I := TauCeti.AlgebraicGeometry.projectiveHypersurface.ideal hF
    let S := HomogeneousLocalization.Away I.quotientGrading
      (Ideal.Quotient.mk I.toIdeal (X i))
    have hcomp : Proj.awayι I.quotientGrading (Ideal.Quotient.mk I.toIdeal (X i))
          (I.mk_X_mem_quotientGrading i) one_pos ≫
        (TauCeti.AlgebraicGeometry.projectiveHypersurface hF ↘ Spec (.of K)) =
        Spec.map (CommRingCat.ofHom (algebraMap K S)) := by
      rw [HomogeneousIdeal.over_proj_quotientGrading, Proj.awayι_toSpecCoeff]
    have hSmS : SmoothOfRelativeDimension m (Spec.map (CommRingCat.ofHom (algebraMap K S))) := by
      rw [← hcomp]
      have : SmoothOfRelativeDimension (0 + m)
          (Proj.awayι I.quotientGrading (Ideal.Quotient.mk I.toIdeal (X i))
            (I.mk_X_mem_quotientGrading i) one_pos ≫
          (TauCeti.AlgebraicGeometry.projectiveHypersurface hF ↘ Spec (.of K))) :=
        inferInstance
      simpa only [zero_add] using this
    rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension m),
      CommRingCat.hom_ofHom] at hSmS
    let e := TauCeti.AlgebraicGeometry.projectiveHypersurface.chartAwayAlgEquiv hF i
    let R_i := MvPolynomial (Fin (m + 1)) K ⧸ Ideal.span {TauCeti.dehomogenize i F}
    have he : e.toRingEquiv.toRingHom.comp (algebraMap K S) = algebraMap K R_i :=
      e.toAlgHom.comp_algebraMap
    have hloc : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension m)
        (algebraMap K R_i) := by
      rw [← he]
      exact (RingHom.locally_respectsIso
        (RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := m))).left
        (algebraMap K S) e.toRingEquiv hSmS
    refine span_dehomogenize_eq_top_of_exists_away F i fun q hq ↦ ?_
    obtain ⟨s, hs, hst⟩ := hloc
    have hnot : ¬ (s ⊆ q) := fun hsq ↦ hq.ne_top (eq_top_iff.mpr (hs ▸ Ideal.span_le.mpr hsq))
    obtain ⟨f, hfs, hfq⟩ := Set.not_subset.mp hnot
    have hf_std : Algebra.IsStandardSmoothOfRelativeDimension m K (Localization.Away f) := by
      rw [← RingHom.isStandardSmoothOfRelativeDimension_algebraMap,
        IsScalarTower.algebraMap_eq K R_i (Localization.Away f)]
      exact hst f hfs
    exact ⟨f, hfq, m, le_rfl, hf_std⟩

/-- For `n = m + 1 ≥ 1`, `IsKSmoothHypersurface d F` is equivalent to
`(F ≠ 0 ∧ Smooth (projectiveHypersurface hF ↘ Spec (.of K)))`. -/
theorem isKSmoothHypersurface_iff_ne_zero_and_smooth {K : Type*} [Field K] {m d : ℕ}
    {F : MvPolynomial (Fin (m + 2)) K} (hF : F.IsHomogeneous d) :
    IsKSmoothHypersurface d F ↔
      F ≠ 0 ∧ Smooth (TauCeti.AlgebraicGeometry.projectiveHypersurface hF ↘ Spec (.of K)) := by
  constructor
  · intro hsm
    have := (isKSmoothHypersurface_iff_smoothOfRelativeDimension hF).mp hsm
    exact ⟨hsm.ne_zero, SmoothOfRelativeDimension.smooth m _⟩
  · rintro ⟨hF0, hsm⟩
    rw [isKSmoothHypersurface_def,
      isSmoothHypersurfaceForm_map_iff_forall_span_dehomogenize_eq_top hF]
    intro i
    let I := TauCeti.AlgebraicGeometry.projectiveHypersurface.ideal hF
    let S := HomogeneousLocalization.Away I.quotientGrading
      (Ideal.Quotient.mk I.toIdeal (X i))
    have hcomp : Proj.awayι I.quotientGrading (Ideal.Quotient.mk I.toIdeal (X i))
          (I.mk_X_mem_quotientGrading i) one_pos ≫
        (TauCeti.AlgebraicGeometry.projectiveHypersurface hF ↘ Spec (.of K)) =
        Spec.map (CommRingCat.ofHom (algebraMap K S)) := by
      rw [HomogeneousIdeal.over_proj_quotientGrading, Proj.awayι_toSpecCoeff]
    have hSmS : Smooth (Spec.map (CommRingCat.ofHom (algebraMap K S))) := by
      rw [← hcomp]
      exact MorphismProperty.comp_mem _ _ _ inferInstance hsm
    rw [HasRingHomProperty.Spec_iff (P := @Smooth), CommRingCat.hom_ofHom,
      RingHom.smooth_iff_locally_isStandardSmooth] at hSmS
    let e := TauCeti.AlgebraicGeometry.projectiveHypersurface.chartAwayAlgEquiv hF i
    let R_i := MvPolynomial (Fin (m + 1)) K ⧸ Ideal.span {TauCeti.dehomogenize i F}
    have he : e.toRingEquiv.toRingHom.comp (algebraMap K S) = algebraMap K R_i :=
      e.toAlgHom.comp_algebraMap
    have hloc : RingHom.Locally RingHom.IsStandardSmooth (algebraMap K R_i) := by
      rw [← he]
      exact (RingHom.locally_respectsIso RingHom.isStandardSmooth_respectsIso).left
        (algebraMap K S) e.toRingEquiv hSmS
    refine span_dehomogenize_eq_top_of_exists_away F i fun q hq ↦ ?_
    obtain ⟨s, hs, hst⟩ := hloc
    have hnot : ¬ (s ⊆ q) := fun hsq ↦ hq.ne_top (eq_top_iff.mpr (hs ▸ Ideal.span_le.mpr hsq))
    obtain ⟨f, hfs, hfq⟩ := Set.not_subset.mp hnot
    have hf_std : Algebra.IsStandardSmooth K (Localization.Away f) := by
      rw [← RingHom.isStandardSmooth_algebraMap,
        IsScalarTower.algebraMap_eq K R_i (Localization.Away f)]
      exact hst f hfs
    obtain ⟨ι, σ, hσ, hι, ⟨P⟩⟩ := hf_std.out
    have hdisj : Disjoint (Submonoid.powers f : Set R_i) q :=
      (Ideal.disjoint_powers_iff_notMem f hq.isRadical).mpr hfq
    have hqT : (q.map (algebraMap R_i (Localization.Away f))).IsPrime :=
      IsLocalization.isPrime_of_isPrime_disjoint _ (Localization.Away f) q hq hdisj
    have : Nontrivial (Localization.Away f) := by
      obtain _ | _ := subsingleton_or_nontrivial (Localization.Away f)
      · exact absurd (Subsingleton.elim _ _) hqT.ne_top
      · assumption
    have : Algebra.IsStandardSmoothOfRelativeDimension P.dimension K (Localization.Away f) :=
      P.isStandardSmoothOfRelativeDimension rfl
    have hdimT : ringKrullDim (Localization.Away f) = P.dimension :=
      TauCeti.ringKrullDim_eq_of_isStandardSmoothOfRelativeDimension K P.dimension
    have hg0 : TauCeti.dehomogenize i F ≠ 0 := by
      intro h0
      exact hF0 (TauCeti.dehomogenize_injOn i d hF
        (Set.mem_ofPred_eq.mpr (@isHomogeneous_zero (Fin (m + 2)) K _ d))
        (h0.trans (map_zero _).symm))
    have hdimR : ringKrullDim R_i + 1 ≤ (m + 1 : ℕ) := by
      simpa [ringKrullDim_eq_zero_of_field] using
        ringKrullDim_quotient_succ_le_of_nonZeroDivisor (mem_nonZeroDivisors_of_ne_zero hg0)
    have hdimTR : ringKrullDim (Localization.Away f) ≤ ringKrullDim R_i :=
      Order.krullDim_le_of_strictMono _
        (Monotone.strictMono_of_injective (fun _ _ h ↦ Ideal.comap_mono h)
          (PrimeSpectrum.localization_comap_injective (Localization.Away f) (.powers f)))
    have hkm : P.dimension ≤ m := by
      have h1 : (P.dimension : WithBot ℕ∞) + 1 ≤ (m + 1 : ℕ) := by
        calc (P.dimension : WithBot ℕ∞) + 1
            = ringKrullDim (Localization.Away f) + 1 := by rw [hdimT]
          _ ≤ ringKrullDim R_i + 1 := by gcongr
          _ ≤ (m + 1 : ℕ) := hdimR
      have h2 : P.dimension + 1 ≤ m + 1 := by exact_mod_cast h1
      omega
    exact ⟨f, hfq, P.dimension, hkm, inferInstance⟩

end SmoothHypersurface

section SmoothLinearSystem

/-- A `K`-smooth linear system of (projective) dimension `r` and degree `d` in `ℙ^n` given by an
`(r + 1)`-tuple of `K`-linearly independent homogeneous polynomials `F_0, …, F_r` of degree `d`
such that `a_0 F_0 + … + a_r F_r` cuts out a `K`-smooth hypersurface for every nonzero
`(a_0, …, a_r) ∈ K^{r+1}`. -/
def IsKSmoothLinearSystem {K : Type*} [Field K] {n r : ℕ} (d : ℕ)
    (F : Fin (r + 1) → MvPolynomial (Fin (n + 1)) K) : Prop :=
  (∀ i, (F i).IsHomogeneous d) ∧ LinearIndependent K F ∧
    ∀ a : Fin (r + 1) → K, a ≠ 0 → IsKSmoothHypersurface d (∑ i, a i • F i)

/-- Definitional unfolding of `IsKSmoothLinearSystem`. -/
theorem isKSmoothLinearSystem_def {K : Type*} [Field K] {n r : ℕ} (d : ℕ)
    (F : Fin (r + 1) → MvPolynomial (Fin (n + 1)) K) :
    IsKSmoothLinearSystem d F =
      ((∀ i, (F i).IsHomogeneous d) ∧ LinearIndependent K F ∧
        ∀ a : Fin (r + 1) → K, a ≠ 0 → IsKSmoothHypersurface d (∑ i, a i • F i)) :=
  rfl

/-- `ℙ^r(K)`-indexed characterization of `IsKSmoothLinearSystem`: every `K`-rational point
`[a_0 : … : a_r] ∈ ℙ^r(K)` cuts out a `K`-smooth hypersurface in `ℙ^n`. -/
theorem isKSmoothLinearSystem_iff_projectivization {K : Type*} [Field K] {n r : ℕ} (d : ℕ)
    (F : Fin (r + 1) → MvPolynomial (Fin (n + 1)) K) :
    IsKSmoothLinearSystem d F ↔
      (∀ i, (F i).IsHomogeneous d) ∧ LinearIndependent K F ∧
        ∀ p : ℙ K (Fin (r + 1) → K), IsKSmoothHypersurface d (∑ i, p.rep i • F i) := by
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h p ↦ h p.rep p.rep_ne_zero, ?_⟩
  intro h a ha
  let p : ℙ K (Fin (r + 1) → K) := Projectivization.mk K a ha
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep K a ha
  have hsum : (∑ i, a i • F i) = (c⁻¹ : K) • (∑ i, p.rep i • F i) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : p.rep i = (c : K) * a i := by
      simpa [p, Units.smul_def, smul_eq_mul] using (congrFun hc i).symm
    rw [hi, smul_smul, ← mul_assoc, inv_mul_cancel₀ c.ne_zero, one_mul]
  rw [hsum]
  exact (h p).smul (inv_ne_zero c.ne_zero)

/-- Scheme-smoothness characterization of `IsKSmoothLinearSystem` in `ℙ^{m+1}` (`n = m + 1 ≥ 1`):
`IsKSmoothLinearSystem d F` holds iff `F_0, …, F_r` are linearly independent degree-`d` forms
such that `projectiveHypersurface hFa` is smooth of relative dimension `m` over `Spec (.of K)` for
every nonzero `a : Fin (r + 1) → K`. -/
theorem isKSmoothLinearSystem_iff_schemeSmooth {K : Type*} [Field K] {m r d : ℕ}
    (F : Fin (r + 1) → MvPolynomial (Fin (m + 2)) K) :
    IsKSmoothLinearSystem d F ↔
      (∀ i, (F i).IsHomogeneous d) ∧ LinearIndependent K F ∧
        ∀ (a : Fin (r + 1) → K), a ≠ 0 →
          ∀ (hFa : (∑ i, a i • F i).IsHomogeneous d),
            SmoothOfRelativeDimension m
              (TauCeti.AlgebraicGeometry.projectiveHypersurface hFa ↘ Spec (.of K)) := by
  refine and_congr_right fun hhom ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h a ha hFa
    exact (isKSmoothHypersurface_iff_smoothOfRelativeDimension hFa).mp (h a ha)
  · intro h a ha
    have hFa : (∑ i, a i • F i).IsHomogeneous d :=
      IsHomogeneous.sum _ _ _ fun i _ ↦ by
        rw [smul_eq_C_mul]
        simpa using (isHomogeneous_C (Fin (m + 2)) (a i)).mul (hhom i)
    exact (isKSmoothHypersurface_iff_smoothOfRelativeDimension hFa).mpr (h a ha hFa)

/-- Subspace formulation of a `K`-smooth linear system: a `K`-linear subspace
`L ≤ homogeneousSubmodule (Fin (n + 1)) K d` of affine dimension `r + 1` (projective dimension
`r`) such that every nonzero `G ∈ L` cuts out a `K`-smooth hypersurface in `ℙ^n`. -/
def IsKSmoothSubspace {K : Type*} [Field K] (n r d : ℕ)
    (L : Submodule K (homogeneousSubmodule (Fin (n + 1)) K d)) : Prop :=
  Module.finrank K L = r + 1 ∧
    ∀ G ∈ L, G ≠ 0 → IsKSmoothHypersurface d (G : MvPolynomial (Fin (n + 1)) K)

/-- Equivalence between existence of a `K`-smooth linear system via generators
`F : Fin (r + 1) → MvPolynomial (Fin (n + 1)) K` and via a subspace
`L : Submodule K (homogeneousSubmodule (Fin (n + 1)) K d)` of dimension `r + 1`. -/
theorem exists_isKSmoothLinearSystem_iff_exists_isKSmoothSubspace
    {K : Type*} [Field K] (n r d : ℕ) :
    (∃ F : Fin (r + 1) → MvPolynomial (Fin (n + 1)) K, IsKSmoothLinearSystem d F) ↔
      ∃ L : Submodule K (homogeneousSubmodule (Fin (n + 1)) K d), IsKSmoothSubspace n r d L := by
  constructor
  · rintro ⟨F, hhom, hli, hsm⟩
    let F' : Fin (r + 1) → homogeneousSubmodule (Fin (n + 1)) K d :=
      fun i ↦ ⟨F i, (mem_homogeneousSubmodule d (F i)).mpr (hhom i)⟩
    have hli' : LinearIndependent K F' := by
      rw [Fintype.linearIndependent_iff] at hli ⊢
      intro c hc i
      have hc0 : ∑ j, c j • F j = 0 := by
        simpa [F'] using congrArg Subtype.val hc
      exact hli c hc0 i
    let L : Submodule K (homogeneousSubmodule (Fin (n + 1)) K d) :=
      Submodule.span K (Set.range F')
    refine ⟨L, (finrank_span_eq_card hli').trans (Fintype.card_fin (r + 1)), fun G hG hG0 ↦ ?_⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hG
    have hc0 : c ≠ 0 := by
      rintro rfl
      apply hG0
      simp [← hc]
    have hval : (G : MvPolynomial (Fin (n + 1)) K) = ∑ i, c i • F i := by
      simpa [F'] using congrArg Subtype.val hc.symm
    rw [hval]
    exact hsm c hc0
  · rintro ⟨L, hfin, hsm⟩
    have : Module.Finite K L := Module.finite_of_finrank_pos (by omega)
    let b : Module.Basis (Fin (r + 1)) K L :=
      Module.finBasisOfFinrankEq K L hfin
    let F : Fin (r + 1) → MvPolynomial (Fin (n + 1)) K :=
      fun i ↦ ((b i : homogeneousSubmodule (Fin (n + 1)) K d) : MvPolynomial (Fin (n + 1)) K)
    refine ⟨F, fun i ↦ (mem_homogeneousSubmodule d _).mp (b i).1.2, ?_, fun a ha ↦ ?_⟩
    · rw [Fintype.linearIndependent_iff]
      intro c hc i
      have hc' : ∑ j, c j • b j = 0 := by
        ext1
        ext1
        simpa [F] using hc
      exact (Fintype.linearIndependent_iff.mp b.linearIndependent) c hc' i
    · let G : L := ∑ i, a i • b i
      have hG0 : G ≠ 0 := by
        intro h0
        exact ha (funext ((Fintype.linearIndependent_iff.mp b.linearIndependent) a h0))
      have hGval : (G.1 : MvPolynomial (Fin (n + 1)) K) = ∑ i, a i • F i := by
        simp [G, F]
      rw [← hGval]
      exact hsm G.1 G.2 (Subtype.coe_ne_coe.mpr hG0)

/-- Subspace monotonicity: any `K`-linear subspace of projective dimension `r' ≤ r` inside a
`K`-smooth linear system of projective dimension `r` is again `K`-smooth. -/
theorem exists_isKSmoothLinearSystem_of_le {K : Type*} [Field K] {n r r' d : ℕ} (hrr : r' ≤ r)
    (hex : ∃ F : Fin (r + 1) → MvPolynomial (Fin (n + 1)) K, IsKSmoothLinearSystem d F) :
    ∃ F' : Fin (r' + 1) → MvPolynomial (Fin (n + 1)) K, IsKSmoothLinearSystem d F' := by
  obtain ⟨F, hhom, hli, hsm⟩ := hex
  let emb : Fin (r' + 1) → Fin (r + 1) := Fin.castLE (Nat.succ_le_succ hrr)
  have hemb : Function.Injective emb := Fin.castLE_injective (Nat.succ_le_succ hrr)
  refine ⟨F ∘ emb, fun i ↦ hhom (emb i), hli.comp emb hemb, fun a ha ↦ ?_⟩
  let a' : Fin (r + 1) → K := fun j ↦ if h : (j : ℕ) < r' + 1 then a ⟨j, h⟩ else 0
  have ha' : a' ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
    refine Function.ne_iff.mpr ⟨emb i, ?_⟩
    have hlt : (emb i : ℕ) < r' + 1 := i.2
    change (if h : (emb i : ℕ) < r' + 1 then a ⟨emb i, h⟩ else 0) ≠ 0
    rw [dite_eq_left hlt]
    simpa [emb] using hi
  have hsum : (∑ i : Fin (r' + 1), a i • F (emb i)) = ∑ j : Fin (r + 1), a' j • F j := by
    symm
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb)),
      Finset.sum_image fun x _ y _ h ↦ hemb h]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hlt : (emb i : ℕ) < r' + 1 := i.2
      change (if h : (emb i : ℕ) < r' + 1 then a ⟨emb i, h⟩ else 0) • F (emb i) = a i • F (emb i)
      rw [dite_eq_left hlt]
      rfl
    · intro j _ hj
      have hj_ge : ¬ (j : ℕ) < r' + 1 := fun hlt ↦
        hj (Finset.mem_image.mpr ⟨⟨j, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      change (if h : (j : ℕ) < r' + 1 then a ⟨j, h⟩ else 0) • F j = 0
      rw [dite_eq_right hj_ge, zero_smul]
  change IsKSmoothHypersurface d (∑ i : Fin (r' + 1), a i • F (emb i))
  rw [hsum]
  exact hsm a' ha'

end SmoothLinearSystem

end Papers.arxiv_2207_00918
