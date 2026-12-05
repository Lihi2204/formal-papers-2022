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
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import TauCeti.LinearAlgebra.Basis.Semilinear
public import TauCeti.LinearAlgebra.Complex.Conjugation

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Finiteness.Defs

/-!
# Conjugate Complex Vector Spaces and the World-Vector Subspace

This module formalizes Section 2 (through the definition of $V$) of Roger Plymen,
"$2$-Spinors via Linear Algebra" (`arXiv:2204.12842v1`).

Given any complex vector space $W$ (without assuming any inner product or norm), we construct its
conjugate complex vector space $\overline{W}$ (`ConjugateSpace W`), sharing the underlying
additive group of $W$ with conjugated complex scalar multiplication
$\lambda \cdot \overline{v} := \overline{\overline{\lambda} v}$. We establish the duality
$\overline{\overline{W}} \simeq_\mathbb{C} W$, conjugate bases, dimension preservation, conjugate
linear maps and $\mathrm{GL}$-automorphisms $\overline{A}$, matrix conjugation, and the canonical
conjugate-linear involution $J(x \otimes \overline{y}) = y \otimes \overline{x}$ on
$S \otimes_\mathbb{C} \overline{S}$ together with its $+1$-eigenspace
$V = \mathrm{Fix}(J) \subset S \otimes_\mathbb{C} \overline{S}$ of real dimension $4$.

## Main declarations

- `Papers.arxiv_2204_12842.ConjugateSpace`: the conjugate complex vector space $\overline{W}$.
- `Papers.arxiv_2204_12842.ConjugateSpace.toConjEquiv`,
  `Papers.arxiv_2204_12842.ConjugateSpace.doubleConjEquiv`: canonical conjugate-linear
  equivalence $W \simeq_{\overline{\mathbb{C}}} \overline{W}$ and $\mathbb{C}$-linear duality
  $\overline{\overline{W}} \simeq_\mathbb{C} W$.
- `Papers.arxiv_2204_12842.ConjugateSpace.conjBasis`,
  `Papers.arxiv_2204_12842.ConjugateSpace.finrank_conjugateSpace`: conjugate basis and equality
  of complex dimensions.
- `Papers.arxiv_2204_12842.ConjugateSpace.conjLinearMap`,
  `Papers.arxiv_2204_12842.ConjugateSpace.conjLinearEquiv`,
  `Papers.arxiv_2204_12842.ConjugateSpace.conjGL`,
  `Papers.arxiv_2204_12842.ConjugateSpace.toMatrix_conjLinearMap`,
  `Papers.arxiv_2204_12842.ConjugateSpace.det_conjLinearMap`: conjugate linear maps,
  $\mathrm{GL}$ functoriality, entrywise matrix conjugation, and determinant conjugation.
- `Papers.arxiv_2204_12842.spinorConj`,
  `Papers.arxiv_2204_12842.spinorConj_involutive`,
  `Papers.arxiv_2204_12842.worldSubspace`,
  `Papers.arxiv_2204_12842.worldComplexification`,
  `Papers.arxiv_2204_12842.finrank_worldSubspace`: canonical involution $J$ on
  $S \otimes_\mathbb{C} \overline{S}$, eigenvalues $\pm 1$, real subspace $V = \mathrm{Fix}(J)$,
  complexification isomorphism $\mathbb{C} \otimes_\mathbb{R} V \simeq_\mathbb{C} S \otimes
  \overline{S}$, and $\dim_\mathbb{R} V = 4$.

## Source correspondence

- `main.tex` lines 270--337 (`\section{$2$-spinors}`).

## Formalization Notes

None.
-/

public section

open scoped TensorProduct ComplexConjugate

namespace Papers.arxiv_2204_12842

/-! ### Conjugate complex vector spaces (`main.tex` L270-312) -/

/-- The **conjugate vector space** $\overline{W}$ of a complex vector space $W$. It shares the
underlying additive group of $W$, while its complex scalar multiplication is conjugated:
$\lambda \cdot \overline{v} = \overline{\overline{\lambda} v}$. -/
@[ext]
structure ConjugateSpace (W : Type*) where
  /-- View an element of $\overline{W}$ back in the underlying abelian group $W$. -/
  ofConj : W

namespace ConjugateSpace

section Algebraic

variable {W W₁ W₂ W₃ : Type*}

/-- View $v \in W$ as an element $\overline{v} \in \overline{W}$. -/
def toConj (v : W) : ConjugateSpace W := ⟨v⟩

theorem toConj_def (v : W) : toConj v = ⟨v⟩ := (rfl)

@[simp] theorem ofConj_toConj (v : W) : (toConj v).ofConj = v := (rfl)
@[simp] theorem toConj_ofConj (x : ConjugateSpace W) : toConj x.ofConj = x := (rfl)

theorem ofConj_injective : Function.Injective (ofConj : ConjugateSpace W → W) :=
  fun _ _ h ↦ ConjugateSpace.ext h

theorem toConj_injective : Function.Injective (toConj : W → ConjugateSpace W) :=
  fun _ _ h ↦ congrArg ofConj h

instance instZero [Zero W] : Zero (ConjugateSpace W) := ⟨⟨0⟩⟩
instance instAdd [Add W] : Add (ConjugateSpace W) := ⟨fun x y ↦ ⟨x.ofConj + y.ofConj⟩⟩
instance instNeg [Neg W] : Neg (ConjugateSpace W) := ⟨fun x ↦ ⟨-x.ofConj⟩⟩
instance instSub [Sub W] : Sub (ConjugateSpace W) := ⟨fun x y ↦ ⟨x.ofConj - y.ofConj⟩⟩
instance instNSMul [SMul ℕ W] : SMul ℕ (ConjugateSpace W) := ⟨fun n x ↦ ⟨n • x.ofConj⟩⟩
instance instZSMul [SMul ℤ W] : SMul ℤ (ConjugateSpace W) := ⟨fun k x ↦ ⟨k • x.ofConj⟩⟩
instance instNontrivial [Nontrivial W] : Nontrivial (ConjugateSpace W) :=
  toConj_injective.nontrivial
instance instSubsingleton [Subsingleton W] : Subsingleton (ConjugateSpace W) :=
  ofConj_injective.subsingleton

@[simp] theorem ofConj_zero [Zero W] : (0 : ConjugateSpace W).ofConj = 0 := (rfl)
@[simp] theorem toConj_zero [Zero W] : toConj (0 : W) = 0 := (rfl)
@[simp] theorem ofConj_add [Add W] (x y : ConjugateSpace W) :
    (x + y).ofConj = x.ofConj + y.ofConj := (rfl)
@[simp] theorem toConj_add [Add W] (u v : W) : toConj (u + v) = toConj u + toConj v := (rfl)
@[simp] theorem ofConj_neg [Neg W] (x : ConjugateSpace W) : (-x).ofConj = -x.ofConj := (rfl)
@[simp] theorem toConj_neg [Neg W] (v : W) : toConj (-v) = -toConj v := (rfl)
@[simp] theorem ofConj_sub [Sub W] (x y : ConjugateSpace W) :
    (x - y).ofConj = x.ofConj - y.ofConj := (rfl)
@[simp] theorem toConj_sub [Sub W] (u v : W) : toConj (u - v) = toConj u - toConj v := (rfl)

instance instAddCommGroup [AddCommGroup W] : AddCommGroup (ConjugateSpace W) :=
  ofConj_injective.addCommGroup _ (by rfl) (fun _ _ ↦ by rfl) (fun _ ↦ by rfl)
    (fun _ _ ↦ by rfl) (fun _ _ ↦ by rfl) (fun _ _ ↦ by rfl)

/-- Conjugated complex scalar multiplication
$\lambda \cdot \overline{v} = \overline{\overline{\lambda} v}$ on `ConjugateSpace W`. -/
instance instSMulComplex [SMul ℂ W] : SMul ℂ (ConjugateSpace W) :=
  ⟨fun c x ↦ ⟨(starRingEnd ℂ c) • x.ofConj⟩⟩

@[simp] theorem ofConj_smul [SMul ℂ W] (c : ℂ) (x : ConjugateSpace W) :
    (c • x).ofConj = (starRingEnd ℂ c) • x.ofConj := (rfl)

@[simp] theorem toConj_smul [SMul ℂ W] (c : ℂ) (v : W) :
    toConj (c • v) = (starRingEnd ℂ c) • toConj v := by
  ext
  simp

instance instModuleComplex [AddCommGroup W] [Module ℂ W] : Module ℂ (ConjugateSpace W) where
  one_smul x := ConjugateSpace.ext (by simp)
  mul_smul a b x := ConjugateSpace.ext (by simp [mul_smul])
  smul_zero a := ConjugateSpace.ext (by simp)
  smul_add a x y := ConjugateSpace.ext (by simp)
  add_smul a b x := ConjugateSpace.ext (by simp [add_smul])
  zero_smul x := ConjugateSpace.ext (by simp)

/-- Real scalar multiplication coincides with restriction of scalars from `ℂ`. -/
@[simp] theorem ofConj_real_smul [AddCommGroup W] [Module ℂ W]
    (r : ℝ) (x : ConjugateSpace W) : (r • x).ofConj = r • x.ofConj := by
  rw [← algebraMap_smul ℂ r x, ← algebraMap_smul ℂ r x.ofConj, Complex.coe_algebraMap,
    ofConj_smul, Complex.conj_ofReal]

@[simp] theorem toConj_real_smul [AddCommGroup W] [Module ℂ W] (r : ℝ) (v : W) :
    toConj (r • v) = r • toConj v := by
  ext
  simp

variable [AddCommGroup W] [Module ℂ W]
variable [AddCommGroup W₁] [Module ℂ W₁]
variable [AddCommGroup W₂] [Module ℂ W₂]
variable [AddCommGroup W₃] [Module ℂ W₃]

variable (W) in
/-- Canonical conjugate-linear equivalence $W \simeq_{\overline{\mathbb{C}}} \overline{W}$. -/
def toConjEquiv : W ≃ₛₗ[starRingEnd ℂ] ConjugateSpace W where
  toFun := toConj
  invFun := ofConj
  map_add' _ _ := by rfl
  map_smul' c v := toConj_smul c v
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem toConjEquiv_apply (v : W) : toConjEquiv W v = toConj v := (rfl)
@[simp] theorem toConjEquiv_symm_apply (x : ConjugateSpace W) :
    (toConjEquiv W).symm x = x.ofConj := (rfl)

variable (W) in
/-- Canonical $\mathbb{C}$-linear duality $\overline{\overline{W}} \simeq_\mathbb{C} W$
(`main.tex` line 283). -/
def doubleConjEquiv : ConjugateSpace (ConjugateSpace W) ≃ₗ[ℂ] W where
  toFun x := x.ofConj.ofConj
  invFun v := toConj (toConj v)
  map_add' _ _ := by rfl
  map_smul' c x := by
    simp only [RingHom.id_apply, ofConj_smul, starRingEnd_self_apply]
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem doubleConjEquiv_apply (x : ConjugateSpace (ConjugateSpace W)) :
    doubleConjEquiv W x = x.ofConj.ofConj := (rfl)

@[simp] theorem doubleConjEquiv_symm_apply (v : W) :
    (doubleConjEquiv W).symm v = toConj (toConj v) := (rfl)

/-- Given a basis $\{e_i\}$ of $W$, the conjugate elements $\{\overline{e_i}\}$ form a basis
of $\overline{W}$ (`main.tex` lines 296--297). -/
noncomputable def conjBasis {ι : Type*} (b : Module.Basis ι ℂ W) :
    Module.Basis ι ℂ (ConjugateSpace W) :=
  b.mapₛₗ (toConjEquiv W)

theorem conjBasis_def {ι : Type*} (b : Module.Basis ι ℂ W) :
    conjBasis b = b.mapₛₗ (toConjEquiv W) := (rfl)

@[simp] theorem conjBasis_apply {ι : Type*} (b : Module.Basis ι ℂ W) (i : ι) :
    conjBasis b i = toConj (b i) := by
  rw [conjBasis_def, Module.Basis.mapₛₗ_apply, toConjEquiv_apply]

@[simp] theorem conjBasis_repr {ι : Type*} (b : Module.Basis ι ℂ W)
    (x : ConjugateSpace W) (i : ι) :
    (conjBasis b).repr x i = starRingEnd ℂ (b.repr x.ofConj i) := by
  classical
  let φ : ConjugateSpace W →ₗ[ℂ] (ι →₀ ℂ) :=
    (Finsupp.mapRange.linearMap (starRingEnd ℂ).toSemilinearMap) ∘ₛₗ
      b.repr.toLinearMap ∘ₛₗ (toConjEquiv W).symm.toLinearMap
  have hφ : (conjBasis b).repr.toLinearMap = φ :=
    (conjBasis b).ext fun j ↦ Finsupp.ext fun k ↦ by
      rw [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, Module.Basis.repr_self]
      simp [Module.Basis.repr_self, Finsupp.single_apply]
  exact congrArg (fun f : ι →₀ ℂ ↦ f i) (LinearMap.congr_fun hφ x)

/-- A complex vector space and its conjugate have the same complex dimension
(`main.tex` line 297). -/
theorem finrank_conjugateSpace : Module.finrank ℂ (ConjugateSpace W) = Module.finrank ℂ W :=
  (toConjEquiv W).symm.finrank_eqₛₗ

/-- Finite dimensionality over `ℂ` is preserved under passage to the conjugate space. -/
theorem finite_iff_finite_conjugateSpace :
    Module.Finite ℂ (ConjugateSpace W) ↔ Module.Finite ℂ W := by
  simp only [Module.finite_def, Submodule.fg_def]
  refine ⟨fun ⟨s, hsfin, hs⟩ ↦ ⟨ofConj '' s, hsfin.image _, eq_top_iff.mpr fun v _ ↦ ?_⟩,
    fun ⟨s, hsfin, hs⟩ ↦ ⟨toConj '' s, hsfin.image _, eq_top_iff.mpr fun x _ ↦ ?_⟩⟩
  · have hv : toConj v ∈ Submodule.span ℂ s := hs ▸ Submodule.mem_top
    change (toConj v).ofConj ∈ Submodule.span ℂ (ofConj '' s)
    refine Submodule.span_induction
      (fun x hx ↦ Submodule.subset_span ⟨x, hx, rfl⟩)
      (by simp) (fun _ _ _ _ hx hy ↦ by simp [Submodule.add_mem _ hx hy])
      (fun c _ _ hx ↦ by simp [Submodule.smul_mem _ _ hx]) hv
  · have hx : x.ofConj ∈ Submodule.span ℂ s := hs ▸ Submodule.mem_top
    change toConj x.ofConj ∈ Submodule.span ℂ (toConj '' s)
    refine Submodule.span_induction
      (fun v hv ↦ Submodule.subset_span ⟨v, hv, rfl⟩)
      (by simp) (fun _ _ _ _ hu hv ↦ by simp [Submodule.add_mem _ hu hv])
      (fun c _ _ hv ↦ by simp [Submodule.smul_mem _ _ hv]) hx

/-- The conjugate $\overline{A} : \overline{W_1} \to_\mathbb{C} \overline{W_2}$ of a
$\mathbb{C}$-linear map $A : W_1 \to_\mathbb{C} W_2$, defined by
$\overline{A}\overline{v} = \overline{Av}$ (`main.tex` lines 299--310). -/
def conjLinearMap (A : W₁ →ₗ[ℂ] W₂) : ConjugateSpace W₁ →ₗ[ℂ] ConjugateSpace W₂ where
  toFun x := toConj (A x.ofConj)
  map_add' x y := by simp
  map_smul' c x := by
    simp only [RingHom.id_apply, ofConj_smul, map_smul, toConj_smul, starRingEnd_self_apply]

@[simp] theorem conjLinearMap_apply (A : W₁ →ₗ[ℂ] W₂) (x : ConjugateSpace W₁) :
    conjLinearMap A x = toConj (A x.ofConj) := (rfl)

@[simp] theorem conjLinearMap_id :
    conjLinearMap (LinearMap.id (R := ℂ) (M := W)) = LinearMap.id := by
  ext; simp

@[simp] theorem conjLinearMap_comp (B : W₂ →ₗ[ℂ] W₃) (A : W₁ →ₗ[ℂ] W₂) :
    conjLinearMap (B.comp A) = (conjLinearMap B).comp (conjLinearMap A) := by
  ext; simp

@[simp] theorem conjLinearMap_zero : conjLinearMap (0 : W₁ →ₗ[ℂ] W₂) = 0 := by
  ext; simp

@[simp] theorem conjLinearMap_add (A B : W₁ →ₗ[ℂ] W₂) :
    conjLinearMap (A + B) = conjLinearMap A + conjLinearMap B := by
  ext; simp

@[simp] theorem conjLinearMap_neg (A : W₁ →ₗ[ℂ] W₂) :
    conjLinearMap (-A) = -conjLinearMap A := by
  ext; simp

@[simp] theorem conjLinearMap_smul (c : ℂ) (A : W₁ →ₗ[ℂ] W₂) :
    conjLinearMap (c • A) = starRingEnd ℂ c • conjLinearMap A := by
  ext; simp

/-- The conjugate $\overline{A} : \overline{W_1} \simeq_\mathbb{C} \overline{W_2}$ of a
$\mathbb{C}$-linear equivalence $A : W_1 \simeq_\mathbb{C} W_2$. -/
def conjLinearEquiv (A : W₁ ≃ₗ[ℂ] W₂) : ConjugateSpace W₁ ≃ₗ[ℂ] ConjugateSpace W₂ where
  toLinearMap := conjLinearMap A.toLinearMap
  invFun := conjLinearMap A.symm.toLinearMap
  left_inv x := ConjugateSpace.ext (A.left_inv x.ofConj)
  right_inv x := ConjugateSpace.ext (A.right_inv x.ofConj)

@[simp] theorem conjLinearEquiv_apply (A : W₁ ≃ₗ[ℂ] W₂) (x : ConjugateSpace W₁) :
    conjLinearEquiv A x = toConj (A x.ofConj) := (rfl)

@[simp] theorem conjLinearEquiv_symm (A : W₁ ≃ₗ[ℂ] W₂) :
    (conjLinearEquiv A).symm = conjLinearEquiv A.symm := (rfl)

@[simp] theorem conjLinearEquiv_toLinearMap (A : W₁ ≃ₗ[ℂ] W₂) :
    (conjLinearEquiv A).toLinearMap = conjLinearMap A.toLinearMap := (rfl)

@[simp] theorem conjLinearEquiv_refl :
    conjLinearEquiv (LinearEquiv.refl ℂ W) = LinearEquiv.refl ℂ (ConjugateSpace W) := by
  ext; simp

@[simp] theorem conjLinearEquiv_trans (A : W₁ ≃ₗ[ℂ] W₂) (B : W₂ ≃ₗ[ℂ] W₃) :
    conjLinearEquiv (A.trans B) = (conjLinearEquiv A).trans (conjLinearEquiv B) := by
  ext; simp

variable (W) in
/-- Group homomorphism $\mathrm{GL}(W) \to \mathrm{GL}(\overline{W})$ sending $A$ to
$\overline{A}$ (`main.tex` line 310). -/
def conjGL :
    LinearMap.GeneralLinearGroup ℂ W →* LinearMap.GeneralLinearGroup ℂ (ConjugateSpace W) where
  toFun A := LinearMap.GeneralLinearGroup.ofLinearEquiv (conjLinearEquiv A.toLinearEquiv)
  map_one' := by
    ext x
    simp
  map_mul' A B := by
    ext x
    simp

@[simp] theorem conjGL_apply (A : LinearMap.GeneralLinearGroup ℂ W) (x : ConjugateSpace W) :
    (conjGL W A).toLinearEquiv x = toConj (A.toLinearEquiv x.ofConj) := (rfl)

/-- The matrix of $\overline{A}$ with respect to the conjugate bases is the entrywise complex
conjugate of the matrix of $A$ (`main.tex` line 311). -/
theorem toMatrix_conjLinearMap {ι κ : Type*} [Fintype ι] [Finite κ] [DecidableEq ι]
    (b₁ : Module.Basis ι ℂ W₁) (b₂ : Module.Basis κ ℂ W₂) (A : W₁ →ₗ[ℂ] W₂) :
    LinearMap.toMatrix (conjBasis b₁) (conjBasis b₂) (conjLinearMap A) =
      (LinearMap.toMatrix b₁ b₂ A).map (starRingEnd ℂ) := by
  ext j i
  simp [LinearMap.toMatrix_apply]

/-- The determinant of $\overline{A}$ equals the complex conjugate of the determinant of $A$
(`main.tex` line 422). -/
@[simp] theorem det_conjLinearMap (A : W →ₗ[ℂ] W) :
    (conjLinearMap A).det = starRingEnd ℂ A.det := by
  classical
  by_cases hfin : Module.Finite ℂ W
  · have : Module.Finite ℂ W := hfin
    let b := Module.finBasis ℂ W
    rw [← LinearMap.det_toMatrix b A, ← LinearMap.det_toMatrix (conjBasis b) (conjLinearMap A),
      toMatrix_conjLinearMap, RingHom.map_det]
    rfl
  · have hfin' : ¬ Module.Finite ℂ (ConjugateSpace W) := by
      rwa [finite_iff_finite_conjugateSpace]
    rw [LinearMap.det_eq_one_of_not_module_finite hfin,
      LinearMap.det_eq_one_of_not_module_finite hfin', map_one]

end Algebraic

section Normed

variable {W : Type*}

noncomputable instance instNorm [Norm W] : Norm (ConjugateSpace W) := ⟨fun x ↦ ‖x.ofConj‖⟩

@[simp] theorem norm_def [Norm W] (x : ConjugateSpace W) : ‖x‖ = ‖x.ofConj‖ := (rfl)

noncomputable instance instMetricSpace [MetricSpace W] : MetricSpace (ConjugateSpace W) :=
  MetricSpace.induced ofConj ofConj_injective inferInstance

@[simp] theorem dist_eq [MetricSpace W] (x y : ConjugateSpace W) :
    dist x y = dist x.ofConj y.ofConj := (rfl)

noncomputable instance instNormedAddCommGroup [NormedAddCommGroup W] :
    NormedAddCommGroup (ConjugateSpace W) where
  toAddCommGroup := instAddCommGroup
  toMetricSpace := instMetricSpace
  dist_eq x y := by
    rw [dist_eq, norm_def, ofConj_add, ofConj_neg, dist_eq_norm_neg_add]

noncomputable instance instNormedSpace [NormedAddCommGroup W] [NormedSpace ℂ W] :
    NormedSpace ℂ (ConjugateSpace W) where
  norm_smul_le c x := by
    rw [norm_def, ofConj_smul, norm_smul, Complex.norm_conj]
    rfl

/-- Canonical conjugate-linear homeomorphism $W \simeq_{\overline{\mathbb{C}}} \overline{W}$
when $W$ carries a norm. -/
noncomputable def toConjHomeomorph [NormedAddCommGroup W] :
    W ≃ₜ ConjugateSpace W where
  toFun := toConj
  invFun := ofConj
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_rng.mpr continuous_id
  continuous_invFun := continuous_induced_dom

@[simp] theorem toConjHomeomorph_apply [NormedAddCommGroup W] (v : W) :
    toConjHomeomorph v = toConj v := (rfl)

@[simp] theorem toConjHomeomorph_symm_apply [NormedAddCommGroup W]
    (x : ConjugateSpace W) :
    toConjHomeomorph.symm x = x.ofConj := (rfl)

end Normed

end ConjugateSpace

/-! ### Spinor tensor space, conjugation involution $J$, and real space $V$ (`main.tex` L313-337) -/

section WorldSpace

open ConjugateSpace

variable (S : Type*) [AddCommGroup S] [Module ℂ S]

private noncomputable def spinorConjAux :
    S ⊗[ℂ] ConjugateSpace S →ₗ[ℂ] ConjugateSpace (S ⊗[ℂ] ConjugateSpace S) :=
  TensorProduct.lift
    { toFun x :=
        { toFun y := toConj (y.ofConj ⊗ₜ[ℂ] toConj x)
          map_add' y₁ y₂ := by simp [TensorProduct.add_tmul]
          map_smul' c y := by
            simp only [RingHom.id_apply, ofConj_smul]
            rw [← TensorProduct.smul_tmul', toConj_smul, starRingEnd_self_apply] }
      map_add' x₁ x₂ := by
        ext y
        simp [TensorProduct.tmul_add]
      map_smul' c x := by
        ext y
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
          toConj_smul, TensorProduct.tmul_smul, starRingEnd_self_apply] }

/-- Canonical conjugate-linear involution $J : S \otimes_\mathbb{C} \overline{S} \to
S \otimes_\mathbb{C} \overline{S}$ defined on elementary tensors by
$J(x \otimes \overline{y}) = y \otimes \overline{x}$ (`main.tex` line 325). -/
noncomputable def spinorConj :
    (S ⊗[ℂ] ConjugateSpace S) →ₛₗ[starRingEnd ℂ] (S ⊗[ℂ] ConjugateSpace S) where
  toFun u := (spinorConjAux S u).ofConj
  map_add' u v := by simp [map_add]
  map_smul' c u := by simp [map_smul]

@[simp] theorem spinorConj_tmul (x y : S) :
    spinorConj S (x ⊗ₜ[ℂ] toConj y) = y ⊗ₜ[ℂ] toConj x := by
  simp [spinorConj, spinorConjAux]

@[simp] theorem spinorConj_spinorConj (u : S ⊗[ℂ] ConjugateSpace S) :
    spinorConj S (spinorConj S u) = u := by
  induction u using TensorProduct.inductionOn with
  | tmul x y =>
    obtain ⟨y⟩ := y
    change spinorConj S (spinorConj S (x ⊗ₜ[ℂ] toConj y)) = x ⊗ₜ[ℂ] toConj y
    simp
  | add u v hu hv => simp [map_add, hu, hv]

/-- $J^2 = I$ on $S \otimes_\mathbb{C} \overline{S}$ (`main.tex` line 329). -/
theorem spinorConj_involutive : Function.Involutive (spinorConj S) :=
  spinorConj_spinorConj S

/-- The complex dimension of $S \otimes_\mathbb{C} \overline{S}$ is $4$ whenever
$\dim_\mathbb{C} S = 2$ (`main.tex` line 317). -/
theorem finrank_spinorTensor (hS : Module.finrank ℂ S = 2) :
    Module.finrank ℂ (S ⊗[ℂ] ConjugateSpace S) = 4 := by
  have : Module.Finite ℂ S := Module.finite_of_finrank_pos (by omega)
  have : Module.Finite ℂ (ConjugateSpace S) :=
    (finite_iff_finite_conjugateSpace).mpr inferInstance
  rw [Module.finrank_tensorProduct, finrank_conjugateSpace, hS]

/-- The real $4$-dimensional subspace $V := \{v \in S \otimes_\mathbb{C} \overline{S} : J v = v\}$
of fixed points of the canonical involution $J$ (`main.tex` lines 332--336). -/
noncomputable def worldSubspace : Submodule ℝ (S ⊗[ℂ] ConjugateSpace S) where
  carrier := {u | spinorConj S u = u}
  add_mem' {u v} (hu : spinorConj S u = u) (hv : spinorConj S v = v) := by
    rw [Set.mem_ofPred_eq, map_add, hu, hv]
  zero_mem' := map_zero (spinorConj S)
  smul_mem' r u (hu : spinorConj S u = u) := by
    rw [Set.mem_ofPred_eq, ← algebraMap_smul ℂ r u, map_smulₛₗ, Complex.coe_algebraMap,
      Complex.conj_ofReal, hu]

@[simp] theorem mem_worldSubspace {u : S ⊗[ℂ] ConjugateSpace S} :
    u ∈ worldSubspace S ↔ spinorConj S u = u :=
  (Iff.rfl)

/-- The real subspace $V$ coincides as a set with `TauCeti.realPoints (spinorConj S)`. -/
theorem coe_worldSubspace_eq_realPoints :
    (worldSubspace S : Set (S ⊗[ℂ] ConjugateSpace S)) =
      TauCeti.realPoints (spinorConj S) := by
  ext u
  simp [TauCeti.mem_realPoints]

private noncomputable def worldLift :
    ℂ ⊗[ℝ] worldSubspace S →ₗ[ℂ] (S ⊗[ℂ] ConjugateSpace S) :=
  (worldSubspace S).subtype.liftBaseChange ℂ

/-- Complexification isomorphism $\mathbb{C} \otimes_\mathbb{R} V \simeq_\mathbb{C}
S \otimes_\mathbb{C} \overline{S}$ (`main.tex` lines 336, 587). -/
noncomputable def worldComplexification :
    ℂ ⊗[ℝ] worldSubspace S ≃ₗ[ℂ] (S ⊗[ℂ] ConjugateSpace S) := by
  refine LinearEquiv.ofBijective (worldLift S) ⟨?_, ?_⟩
  · exact (worldSubspace S).subtype.liftBaseChange_complex_injective_of_conj
      Subtype.val_injective (fun w ↦ w.2)
  · intro u
    have hre : TauCeti.conjRealPart (spinorConj S) u ∈ worldSubspace S := by
      have h := TauCeti.conjRealPart_mem (spinorConj_involutive S) u
      rwa [TauCeti.mem_realPoints, ← mem_worldSubspace S] at h
    have him : TauCeti.conjImaginaryPart (spinorConj S) u ∈ worldSubspace S := by
      have h := TauCeti.conjImaginaryPart_mem (spinorConj_involutive S) u
      rwa [TauCeti.mem_realPoints, ← mem_worldSubspace S] at h
    refine ⟨1 ⊗ₜ[ℝ] ⟨TauCeti.conjRealPart (spinorConj S) u, hre⟩ +
      Complex.I ⊗ₜ[ℝ] ⟨TauCeti.conjImaginaryPart (spinorConj S) u, him⟩, ?_⟩
    simp only [worldLift, map_add, LinearMap.liftBaseChange_tmul, Submodule.coe_subtype,
      one_smul]
    exact TauCeti.conjRealPart_add_I_smul_conjImaginaryPart u

@[simp] theorem worldComplexification_tmul (c : ℂ) (w : worldSubspace S) :
    worldComplexification S (c ⊗ₜ[ℝ] w) = c • (w : S ⊗[ℂ] ConjugateSpace S) := by
  simp [worldComplexification, worldLift]

/-- The real dimension of $V$ is $4$ when $\dim_\mathbb{C} S = 2$ (`main.tex` line 336). -/
theorem finrank_worldSubspace (hS : Module.finrank ℂ S = 2) :
    Module.finrank ℝ (worldSubspace S) = 4 := by
  rw [← Module.finrank_baseChange (R := ℂ) (S := ℝ), (worldComplexification S).finrank_eq,
    finrank_spinorTensor S hS]

/-- Vectors with eigenvalue $-1$ under $J$ are precisely `I • v` for `v ∈ V` (`main.tex` line
330). -/
theorem spinorConj_eq_neg_iff {u : S ⊗[ℂ] ConjugateSpace S} :
    spinorConj S u = -u ↔ ∃ v ∈ worldSubspace S, u = Complex.I • v := by
  refine ⟨fun hu ↦ ?_, ?_⟩
  · refine ⟨-Complex.I • u, ?_, ?_⟩
    · rw [mem_worldSubspace, map_smulₛₗ, hu, map_neg, Complex.conj_I, smul_neg, neg_smul,
        neg_neg]
    · rw [smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
  · rintro ⟨v, hv, rfl⟩
    rw [mem_worldSubspace] at hv
    rw [map_smulₛₗ, hv, Complex.conj_I, neg_smul]

/-- When $\dim_\mathbb{C} S = 2$, $J$ admits nonzero eigenvectors for both eigenvalues $+1$ and
$-1$ (`main.tex` line 330). -/
theorem exists_pos_and_neg_eigenvector_spinorConj (hS : Module.finrank ℂ S = 2) :
    (∃ v : S ⊗[ℂ] ConjugateSpace S, v ≠ 0 ∧ spinorConj S v = v) ∧
      (∃ w : S ⊗[ℂ] ConjugateSpace S, w ≠ 0 ∧ spinorConj S w = -w) := by
  have hpos : 0 < Module.finrank ℝ (worldSubspace S) := by
    rw [finrank_worldSubspace S hS]
    decide
  have : Nontrivial (worldSubspace S) := Module.nontrivial_of_finrank_pos hpos
  obtain ⟨v, hv⟩ := exists_ne (0 : worldSubspace S)
  have hv0 : (v : S ⊗[ℂ] ConjugateSpace S) ≠ 0 := Subtype.coe_ne_coe.mpr hv
  refine ⟨⟨v, hv0, (mem_worldSubspace S).mp v.2⟩, ⟨Complex.I • (v : S ⊗[ℂ] ConjugateSpace S), ?_,
    (spinorConj_eq_neg_iff S).mpr ⟨v, v.2, rfl⟩⟩⟩
  simp [hv0]

end WorldSpace

end Papers.arxiv_2204_12842
