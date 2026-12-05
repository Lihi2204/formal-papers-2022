module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arezoo Zohrabi, Pasha Zusmanovich, "A
   δ-first Whitehead Lemma", arXiv:2211.06645, https://arxiv.org/abs/2211.06645, DOI:
   https://doi.org/10.1016/j.jalgebra.2020.12.040. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.DeltaDerivation.Module
public import PaperLib.Algebra.Lie.DeltaDerivation.GradedModule
public import PaperLib.Algebra.Lie.ProdIrreducible
public import PaperLib.Algebra.Lie.RankOne
public import PaperLib.Algebra.Lie.SemisimpleProduct

import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import TauCeti.Algebra.Lie.Weights.Basic
import TauCeti.Algebra.Lie.Weights.IsSimple

/-!
# Section 2: Auxiliary Lemmas on $\delta$-Derivations

Formalization of Section 2 (Lemmas 1–8) of Arezoo Zohrabi and Pasha Zusmanovich,
*"A $\delta$-first Whitehead Lemma"* (`arXiv:2211.06645v2`, *J. Algebra* **573** (2021), 476–491),
on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:

1. **Direct-sum target decomposition (Lemma 1)**:
   `derDeltaDirectSumEquiv` and `derDeltaIsInternalEquiv` decompose
   $\mathrm{Der}_\delta(L, \bigoplus_i V_i)$ into $\bigoplus_i \mathrm{Der}_\delta(L, V_i)$.
2. **Direct-product source decomposition (Lemma 2)**:
   `derDeltaProdEquiv` and `derDeltaProdEquivOfNeZero` identify
   $\mathrm{Der}_\delta(L_1 \oplus L_2, V)$ ($\delta \neq 0$) with compatible pairs
   $(D_1, D_2) \in \mathrm{Der}_\delta(L_1, V) \times \mathrm{Der}_\delta(L_2, V)$
   satisfying $x_1 \bullet D_2(x_2) = x_2 \bullet D_1(x_1)$.
3. **Tensor products over products of perfect Lie algebras (Lemma 3)**:
   `derDeltaExtTensorProdEquiv` and `derDeltaIterExtTensorPiEquiv` decompose
   $\mathrm{Der}_\delta(\bigoplus_{i=1}^n L_i, \bigotimes_{i=1}^n V_i)$ for perfect $L_i$ and
   $\delta \neq 1$ into $\bigoplus_{i=1}^n V_1^{L_1} \otimes \dots \otimes
   \mathrm{Der}_\delta(L_i, V_i) \otimes \dots \otimes V_n^{L_n}$.
4. **Irreducible tensor factors (Lemma 4)**:
   `derDeltaIterExtTensorPi_eq_bot_of_all_trivial`,
   `derDeltaIterExtTensorPi_eq_bot_of_two_nontrivial`, and `derDeltaIterExtTensorPiEquivSingle`.
5. **Graded decomposition, half-derivations, and abelian semisimple modules (Lemmas 5–7)**:
   `derDeltaGradedIsInternal`, `nonempty_lieModuleEquiv_adjoint_of_half_der`, and
   `exists_add_inner_abelian_semisimple`.
6. **Root-vanishing characterization of $\mathfrak{sl}_2$ (Lemma 8)**:
   `nonempty_lieEquiv_slFinTwo_of_root_vanishing` proves $\mathfrak{g} \simeq \mathfrak{sl}_2$
   when a nonzero $\delta$-derivation $D : \mathfrak{g} \to V$ into an irreducible module $V$ and
   a nonzero $v \in V$ satisfy $e_\alpha \bullet v = 0$ and $D(e_\alpha) = 0$ for all roots
   $\alpha \neq \beta$.

## Main declarations

`derDeltaDirectSumEquiv`, `derDeltaIsInternalEquiv`, `derDeltaProdEquiv`,
`derDeltaProdEquivOfNeZero`, `derDeltaExtTensorProdEquiv`, `derDeltaFactor`,
`derDeltaIterExtTensorPiEquiv`, `derDeltaIterExtTensorPi_eq_bot_of_all_trivial`,
`derDeltaIterExtTensorPi_eq_bot_of_two_nontrivial`, `derDeltaIterExtTensorPiEquivSingle`,
`derDeltaGradedWeightSubmodule`, `derDeltaGradedIsInternal`,
`nonempty_lieModuleEquiv_adjoint_of_half_der`, `exists_add_inner_abelian_semisimple`,
`nonempty_lieEquiv_slFinTwo_of_root_vanishing`.

## Formalization Notes

* **Lemma 8 (`\label{lemma-u}`, lines 444–451 of `arXiv:2211.06645v2`)**: the source preprint
  concludes both $\mathfrak{g} \simeq \mathfrak{sl}(2)$ and $\dim V \le 3$. While
  $\mathfrak{g} \simeq \mathfrak{sl}(2)$ holds unconditionally (formalized in
  `nonempty_lieEquiv_slFinTwo_of_root_vanishing`), $\dim V \le 3$ fails in general: for
  $\mathfrak{g} = \mathfrak{sl}(2)$, $n \ge 3$, $V = V(n)$ of dimension $n + 1 \ge 4$, and
  $\delta = -2/n$, the nonzero $\delta$-derivation of weight $-n-1$ maps $e_-, h \mapsto 0$ and
  $e_+ \mapsto v_n$ (vanishing on all roots except the positive root), while the highest-weight
  vector $v_0 \ne 0$ satisfies $e_+ \bullet v_0 = 0$.
-/

public section
open scoped DirectSum TensorProduct
namespace Papers.arxiv_2211_06645

/-! ### Lemma 1: Direct-sum target decomposition -/
section Lemma1
variable (R L : Type*) {ι : Type*} (V : ι → Type*) [CommRing R] [LieRing L] [LieAlgebra R L]
  [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)] [∀ i, LieRingModule L (V i)]
  [∀ i, LieModule R L (V i)]

/-- **Lemma 1 (`\label{lemma-dirsum}`, external direct sum)**: for a finite family of `L`-modules
`V i`, `Der_δ(L, ⨁ i, V i)` is `R`-linearly equivalent to `⨁ i, Der_δ(L, V i)`. -/
def derDeltaDirectSumEquiv [Fintype ι] (δ : R) :
    LieModule.deltaDerivationSubmodule R L (⨁ i, V i) δ ≃ₗ[R]
      ⨁ i, LieModule.deltaDerivationSubmodule R L (V i) δ :=
  LieModule.deltaDerivationSubmoduleDirectSumEquiv R L V δ

/-- Pointwise evaluation of `derDeltaDirectSumEquiv`. -/
@[simp] theorem derDeltaDirectSumEquiv_apply [Fintype ι] (δ : R)
    (D : LieModule.deltaDerivationSubmodule R L (⨁ i, V i) δ) (i : ι) (x : L) :
    (derDeltaDirectSumEquiv R L V δ D i : L →ₗ[R] V i) x = D.1 x i :=
  LieModule.deltaDerivationSubmoduleDirectSumEquiv_apply R L V δ D i x

/-- Pointwise evaluation of the inverse of `derDeltaDirectSumEquiv`. -/
@[simp] theorem derDeltaDirectSumEquiv_symm_apply [Fintype ι] (δ : R)
    (f : ⨁ i, LieModule.deltaDerivationSubmodule R L (V i) δ) (x : L) (i : ι) :
    ((derDeltaDirectSumEquiv R L V δ).symm f : L →ₗ[R] ⨁ i, V i) x i = (f i).1 x :=
  LieModule.deltaDerivationSubmoduleDirectSumEquiv_symm_apply R L V δ f x i

section Internal
variable (W : Type*) [Fintype ι] [DecidableEq ι] [AddCommGroup W] [Module R W]
  [LieRingModule L W] [LieModule R L W]
  (N : ι → LieSubmodule R L W) (hN : DirectSum.IsInternal fun i ↦ (N i).toSubmodule)

/-- **Lemma 1 (`\label{lemma-dirsum}`, internal direct sum)**: for an internal direct sum of
`L`-submodules `N i ≤ V`, `Der_δ(L, V)` is `R`-linearly equivalent to `⨁ i, Der_δ(L, N i)`. -/
noncomputable def derDeltaIsInternalEquiv (δ : R) :
    LieModule.deltaDerivationSubmodule R L W δ ≃ₗ[R]
      ⨁ i, LieModule.deltaDerivationSubmodule R L (N i) δ :=
  LieModule.deltaDerivationSubmoduleIsInternalEquiv R L W N hN δ

/-- Projection evaluation for `derDeltaIsInternalEquiv`. -/
@[simp] theorem derDeltaIsInternalEquiv_apply_coe (δ : R)
    (D : LieModule.deltaDerivationSubmodule R L W δ) (i : ι) (x : L) :
    ((derDeltaIsInternalEquiv R L W N hN δ D i : L →ₗ[R] N i) x : W) =
      hN.lieModuleProjection i (D.1 x) :=
  LieModule.deltaDerivationSubmoduleIsInternalEquiv_apply_coe R L W N hN δ D i x

/-- Inverse evaluation for `derDeltaIsInternalEquiv`. -/
@[simp] theorem derDeltaIsInternalEquiv_symm_apply (δ : R)
    (f : ⨁ i, LieModule.deltaDerivationSubmodule R L (N i) δ) (x : L) :
    ((derDeltaIsInternalEquiv R L W N hN δ).symm f : L →ₗ[R] W) x = ∑ i, ((f i).1 x : W) :=
  LieModule.deltaDerivationSubmoduleIsInternalEquiv_symm_apply R L W N hN δ f x

end Internal
end Lemma1

/-! ### Lemma 2: `δ`-derivations of a direct sum of Lie algebras -/

section Lemma2

section CommRingProd
variable (R L₁ L₂ V : Type*) [CommRing R] [LieRing L₁] [LieAlgebra R L₁]
  [LieRing L₂] [LieAlgebra R L₂] [AddCommGroup V] [Module R V]
  [LieRingModule (L₁ × L₂) V] [LieModule R (L₁ × L₂) V]

/-- Compatibility submodule of pairs `(D₁, D₂) ∈ Der_δ(L₁, V) × Der_δ(L₂, V)` satisfying
`⁅(x₁, 0), D₂ x₂⁆ = ⁅(0, x₂), D₁ x₁⁆` for all `x₁ : L₁` and `x₂ : L₂` (Lemma 2). -/
def derDeltaProdCompatSubmodule (δ : R) :
    Submodule R
      (LieModule.deltaDerivationSubmodule R L₁ (LieModule.Pullback (LieHom.inl R L₁ L₂) V) δ ×
       LieModule.deltaDerivationSubmodule R L₂ (LieModule.Pullback (LieHom.inr R L₁ L₂) V) δ) where
  carrier := { p | ∀ (x₁ : L₁) (x₂ : L₂),
    ⁅(x₁, (0 : L₂)), LieModule.Pullback.equiv (LieHom.inr R L₁ L₂) (p.2.1 x₂)⁆ =
    ⁅((0 : L₁), x₂), LieModule.Pullback.equiv (LieHom.inl R L₁ L₂) (p.1.1 x₁)⁆ }
  zero_mem' _ _ := by simp
  add_mem' {p q} hp hq x₁ x₂ := by
    simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, LinearMap.add_apply, map_add,
      lie_add, hp x₁ x₂, hq x₁ x₂]
  smul_mem' c {p} hp x₁ x₂ := by
    simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul_of_tower, LinearMap.smul_apply,
      map_smul, lie_smul, hp x₁ x₂]

private abbrev restrictFstDelta (δ : R) (D : LieModule.deltaDerivationSubmodule R (L₁ × L₂) V δ) :
    LieModule.deltaDerivationSubmodule R L₁ (LieModule.Pullback (LieHom.inl R L₁ L₂) V) δ where
  val := (LieModule.Pullback.equiv (LieHom.inl R L₁ L₂)).symm.toLinearMap.comp
    (D.1.comp (LieHom.inl R L₁ L₂).toLinearMap)
  property x₁ y₁ := by
    apply (LieModule.Pullback.equiv (LieHom.inl R L₁ L₂)).injective
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LieHom.coe_toLinearMap, LieHom.map_lie,
      map_smul, map_sub, LieModule.Pullback.equiv_lie, LinearEquiv.apply_symm_apply,
      LieHom.inl_apply]
    exact D.2 _ _

private abbrev restrictSndDelta (δ : R) (D : LieModule.deltaDerivationSubmodule R (L₁ × L₂) V δ) :
    LieModule.deltaDerivationSubmodule R L₂ (LieModule.Pullback (LieHom.inr R L₁ L₂) V) δ where
  val := (LieModule.Pullback.equiv (LieHom.inr R L₁ L₂)).symm.toLinearMap.comp
    (D.1.comp (LieHom.inr R L₁ L₂).toLinearMap)
  property x₂ y₂ := by
    apply (LieModule.Pullback.equiv (LieHom.inr R L₁ L₂)).injective
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LieHom.coe_toLinearMap, LieHom.map_lie,
      map_smul, map_sub, LieModule.Pullback.equiv_lie, LinearEquiv.apply_symm_apply,
      LieHom.inr_apply]
    exact D.2 _ _

private abbrev extendProdDelta (δ : R) (p : derDeltaProdCompatSubmodule R L₁ L₂ V δ) :
    LieModule.deltaDerivationSubmodule R (L₁ × L₂) V δ where
  val := (LieModule.Pullback.equiv (LieHom.inl R L₁ L₂)).toLinearMap.comp
      (p.1.1.1.comp (LinearMap.fst R L₁ L₂)) +
    (LieModule.Pullback.equiv (LieHom.inr R L₁ L₂)).toLinearMap.comp
      (p.1.2.1.comp (LinearMap.snd R L₁ L₂))
  property x y := by
    rcases x with ⟨x₁, x₂⟩; rcases y with ⟨y₁, y₂⟩
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearMap.fst_apply, LinearMap.snd_apply]
    rw [show ⁅(x₁, x₂), (y₁, y₂)⁆.1 = ⁅x₁, y₁⁆ from rfl,
      show ⁅(x₁, x₂), (y₁, y₂)⁆.2 = ⁅x₂, y₂⁆ from rfl,
      p.1.1.2 x₁ y₁, p.1.2.2 x₂ y₂, map_smul, map_smul, ← smul_add]; congr 1
    have hbr_split (a₁ b₁ : L₁) (a₂ b₂ : L₂) :
        ⁅(a₁, a₂), LieModule.Pullback.equiv (LieHom.inl R L₁ L₂) (p.1.1.1 b₁) +
          LieModule.Pullback.equiv (LieHom.inr R L₁ L₂) (p.1.2.1 b₂)⁆ =
          ⁅(a₁, (0 : L₂)), LieModule.Pullback.equiv (LieHom.inl R L₁ L₂) (p.1.1.1 b₁)⁆ +
          ⁅(a₁, (0 : L₂)), LieModule.Pullback.equiv (LieHom.inr R L₁ L₂) (p.1.2.1 b₂)⁆ +
          ⁅((0 : L₁), a₂), LieModule.Pullback.equiv (LieHom.inl R L₁ L₂) (p.1.1.1 b₁)⁆ +
          ⁅((0 : L₁), a₂), LieModule.Pullback.equiv (LieHom.inr R L₁ L₂) (p.1.2.1 b₂)⁆ := by
      have ha : (a₁, a₂) = (a₁, (0 : L₂)) + ((0 : L₁), a₂) := by ext <;> simp
      conv_lhs => rw [ha]; simp only [add_lie, lie_add]
      abel
    rw [hbr_split x₁ y₁ x₂ y₂, hbr_split y₁ x₁ y₂ x₂, p.2 x₁ y₂, p.2 y₁ x₂]
    simp only [map_sub, LieModule.Pullback.equiv_lie, LieHom.inl_apply, LieHom.inr_apply]; abel

/-- **Lemma 2**: when `δ` is a unit in `R`, `Der_δ(L₁ × L₂, V)` is
`R`-linearly equivalent to the submodule of pairs `(D₁, D₂) ∈ Der_δ(L₁, V) × Der_δ(L₂, V)`
satisfying `⁅(x₁, 0), D₂ x₂⁆ = ⁅(0, x₂), D₁ x₁⁆` for all `x₁ : L₁` and `x₂ : L₂`. -/
def derDeltaProdEquiv {δ : R} (hδ : IsUnit δ) :
    LieModule.deltaDerivationSubmodule R (L₁ × L₂) V δ ≃ₗ[R]
      derDeltaProdCompatSubmodule R L₁ L₂ V δ where
  toFun D := ⟨(restrictFstDelta R L₁ L₂ V δ D, restrictSndDelta R L₁ L₂ V δ D), fun x₁ x₂ ↦ by
    have hbr : ⁅((x₁, (0 : L₂)) : L₁ × L₂), ((0 : L₁), x₂)⁆ = 0 := by ext <;> simp
    have h0 : δ • (⁅(x₁, (0 : L₂)), D.1 ((0 : L₁), x₂)⁆ -
        ⁅((0 : L₁), x₂), D.1 (x₁, (0 : L₂))⁆) = 0 := by rw [← D.2, hbr, map_zero]
    obtain ⟨u, hu⟩ := hδ
    have h0' : (u : R) • (⁅(x₁, (0 : L₂)), D.1 ((0 : L₁), x₂)⁆ -
        ⁅((0 : L₁), x₂), D.1 (x₁, (0 : L₂))⁆) = 0 := by rwa [hu]
    have hmul := congrArg (fun v : V ↦ (u⁻¹ : Rˣ) • v) h0'
    simp only [Units.smul_def, smul_smul, Units.inv_mul, one_smul, smul_zero,
      sub_eq_zero] at hmul
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, LieHom.coe_toLinearMap,
      LinearEquiv.apply_symm_apply, LieHom.inl_apply, LieHom.inr_apply] using hmul⟩
  invFun := extendProdDelta R L₁ L₂ V δ
  map_add' _ _ := Subtype.ext (Prod.ext (Subtype.ext (LinearMap.ext fun _ ↦ by simp))
    (Subtype.ext (LinearMap.ext fun _ ↦ by simp)))
  map_smul' _ _ := Subtype.ext (Prod.ext (Subtype.ext (LinearMap.ext fun _ ↦ by simp))
    (Subtype.ext (LinearMap.ext fun _ ↦ by simp)))
  left_inv D := Subtype.ext (LinearMap.ext fun ⟨x₁, x₂⟩ ↦ by
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearMap.fst_apply, LinearMap.snd_apply, LinearEquiv.apply_symm_apply,
      LieHom.coe_toLinearMap, LieHom.inl_apply, LieHom.inr_apply]
    rw [← map_add]; congr 1; ext <;> simp)
  right_inv p := Subtype.ext (Prod.ext
    (Subtype.ext (LinearMap.ext fun x₁ ↦ by simp))
    (Subtype.ext (LinearMap.ext fun x₂ ↦ by simp)))

/-- First component of `derDeltaProdEquiv`. -/
@[simp] theorem derDeltaProdEquiv_apply_fst
    {δ : R} (hδ : IsUnit δ) (D : LieModule.deltaDerivationSubmodule R (L₁ × L₂) V δ) (x₁ : L₁) :
    ((derDeltaProdEquiv R L₁ L₂ V hδ D).1.1 : L₁ →ₗ[R]
      LieModule.Pullback (LieHom.inl R L₁ L₂) V) x₁ =
      (LieModule.Pullback.equiv (LieHom.inl R L₁ L₂)).symm (D.1 (x₁, 0)) := by
  simp only [derDeltaProdEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.comp_apply, LinearEquiv.coe_coe, LieHom.coe_toLinearMap, LieHom.inl_apply]

/-- Second component of `derDeltaProdEquiv`. -/
@[simp] theorem derDeltaProdEquiv_apply_snd
    {δ : R} (hδ : IsUnit δ) (D : LieModule.deltaDerivationSubmodule R (L₁ × L₂) V δ) (x₂ : L₂) :
    ((derDeltaProdEquiv R L₁ L₂ V hδ D).1.2 : L₂ →ₗ[R]
      LieModule.Pullback (LieHom.inr R L₁ L₂) V) x₂ =
      (LieModule.Pullback.equiv (LieHom.inr R L₁ L₂)).symm (D.1 (0, x₂)) := by
  simp only [derDeltaProdEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.comp_apply, LinearEquiv.coe_coe, LieHom.coe_toLinearMap, LieHom.inr_apply]

/-- Inverse evaluation for `derDeltaProdEquiv`. -/
@[simp] theorem derDeltaProdEquiv_symm_apply
    {δ : R} (hδ : IsUnit δ) (p : derDeltaProdCompatSubmodule R L₁ L₂ V δ) (x₁ : L₁) (x₂ : L₂) :
    ((derDeltaProdEquiv R L₁ L₂ V hδ).symm p : L₁ × L₂ →ₗ[R] V) (x₁, x₂) =
      LieModule.Pullback.equiv (LieHom.inl R L₁ L₂) (p.1.1.1 x₁) +
        LieModule.Pullback.equiv (LieHom.inr R L₁ L₂) (p.1.2.1 x₂) := by
  simp only [derDeltaProdEquiv, LinearEquiv.coe_symm_mk, LinearMap.add_apply,
    LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.fst_apply, LinearMap.snd_apply]

end CommRingProd

/-- **Lemma 2 (`\label{lemma-sumalg}`, field form)**: specialization of `derDeltaProdEquiv` over
a field `K` for `δ ≠ 0`. -/
def derDeltaProdEquivOfNeZero (K L₁ L₂ V : Type*) [Field K] [LieRing L₁] [LieAlgebra K L₁]
    [LieRing L₂] [LieAlgebra K L₂] [AddCommGroup V] [Module K V]
    [LieRingModule (L₁ × L₂) V] [LieModule K (L₁ × L₂) V] {δ : K} (hδ : δ ≠ 0) :
    LieModule.deltaDerivationSubmodule K (L₁ × L₂) V δ ≃ₗ[K]
      derDeltaProdCompatSubmodule K L₁ L₂ V δ := derDeltaProdEquiv K L₁ L₂ V hδ.isUnit

end Lemma2

/-! ### Lemma 3: `δ`-derivations into tensor products over perfect products -/

section Lemma3

private noncomputable def subsingletonLinearEquiv (K M N : Type*) [Field K]
    [AddCommGroup M] [Module K M] [Subsingleton M] [AddCommGroup N] [Module K N] [Subsingleton N] :
    M ≃ₗ[K] N := LinearEquiv.ofBijective (0 : M →ₗ[K] N)
  ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨0, Subsingleton.elim _ y⟩⟩

private lemma subsingleton_tensorProduct_left (K M N : Type*) [Field K]
    [AddCommGroup M] [Module K M] [Subsingleton M] [AddCommGroup N] [Module K N] :
    Subsingleton (M ⊗[K] N) :=
  ⟨fun x y ↦ by
    have hz : ∀ z : M ⊗[K] N, z = 0 := fun z ↦ by
      induction z using TensorProduct.inductionOn with
      | tmul m _ => rw [Subsingleton.elim m 0, TensorProduct.zero_tmul]
      | add _ _ ha hb => rw [ha, hb, add_zero]
    exact (hz x).trans (hz y).symm⟩

private lemma subsingleton_tensorProduct_right (K M N : Type*) [Field K]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] [Subsingleton N] :
    Subsingleton (M ⊗[K] N) :=
  ⟨fun x y ↦ by
    have hz : ∀ z : M ⊗[K] N, z = 0 := fun z ↦ by
      induction z using TensorProduct.inductionOn with
      | tmul _ n => rw [Subsingleton.elim n 0, TensorProduct.tmul_zero]
      | add _ _ ha hb => rw [ha, hb, add_zero]
    exact (hz x).trans (hz y).symm⟩

private lemma subsingleton_deltaDerivation_of_zero {K L V : Type*} [Field K]
    [LieRing L] [LieAlgebra K L] [AddCommGroup V] [Module K V]
    [LieRingModule L V] [LieModule K L V] (hL : LieAlgebra.derivedSeries K L 1 = ⊤) :
    Subsingleton (LieModule.deltaDerivationSubmodule K L V (0 : K)) :=
  ⟨fun D₁ D₂ ↦ Subtype.ext ((D₁.2.eq_zero_of_delta_eq_zero_of_derivedSeries_eq_top hL).trans
    (D₂.2.eq_zero_of_delta_eq_zero_of_derivedSeries_eq_top hL).symm)⟩

section Binary
variable (K L₁ L₂ V₁ V₂ : Type*) [Field K]
  [LieRing L₁] [LieAlgebra K L₁] [LieRing L₂] [LieAlgebra K L₂]
  [AddCommGroup V₁] [Module K V₁] [LieRingModule L₁ V₁] [LieModule K L₁ V₁]
  [AddCommGroup V₂] [Module K V₂] [LieRingModule L₂ V₂] [LieModule K L₂ V₂]

private noncomputable def coordRightLieHom {ι₂ : Type*} [DecidableEq ι₂]
    (b₂ : Module.Basis ι₂ K V₂) (j : ι₂) :
    LieModule.Pullback (LieHom.inl K L₁ L₂) (LieModule.ExtTensor K V₁ V₂) →ₗ⁅K,L₁⁆ V₁ where
  toFun t := ((TensorProduct.finsuppScalarRight K K V₁ ι₂)
    ((TensorProduct.congr (LinearEquiv.refl K V₁) b₂.repr)
      (LieModule.equivTensorProduct K V₁ V₂
        (LieModule.Pullback.equiv (LieHom.inl K L₁ L₂) t)))) j
  map_add' _ _ := by simp
  map_smul' _ _ := by simp
  map_lie' {x₁ t} := by
    simp only [LieModule.Pullback.equiv_lie, LieHom.inl_apply]
    generalize LieModule.Pullback.equiv (LieHom.inl K L₁ L₂) t = s
    refine LieModule.ExtTensor.induction_on s (by simp) (fun _ _ ↦ by simp [lie_smul])
      (fun _ _ ha hb ↦ by simp only [lie_add, map_add, Finsupp.add_apply, ha, hb])

private lemma coordRightLieHom_extTmul {ι₂ : Type*} [DecidableEq ι₂]
    (b₂ : Module.Basis ι₂ K V₂) (j : ι₂) (v₁ : V₁) (v₂ : V₂) :
    coordRightLieHom K L₁ L₂ V₁ V₂ b₂ j
      ((LieModule.Pullback.equiv (LieHom.inl K L₁ L₂)).symm (LieModule.extTmul K v₁ v₂)) =
      b₂.repr v₂ j • v₁ := by simp [coordRightLieHom]

private def insertRightLieHom (v₂ : V₂) :
    V₁ →ₗ⁅K,L₁⁆ LieModule.Pullback (LieHom.inl K L₁ L₂) (LieModule.ExtTensor K V₁ V₂) where
  toFun v₁ := (LieModule.Pullback.equiv (LieHom.inl K L₁ L₂)).symm (LieModule.extTmul K v₁ v₂)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp
  map_lie' := by
    intro _ _; apply (LieModule.Pullback.equiv (LieHom.inl K L₁ L₂)).injective; simp

private noncomputable def derDeltaPullbackInlEquiv [FiniteDimensional K V₂] (δ : K) :
    LieModule.deltaDerivationSubmodule K L₁
      (LieModule.Pullback (LieHom.inl K L₁ L₂) (LieModule.ExtTensor K V₁ V₂)) δ ≃ₗ[K]
      LieModule.deltaDerivationSubmodule K L₁ V₁ δ ⊗[K] V₂ :=
  let b₂ := Module.finBasis K V₂
  let toF :
      LieModule.deltaDerivationSubmodule K L₁
        (LieModule.Pullback (LieHom.inl K L₁ L₂) (LieModule.ExtTensor K V₁ V₂)) δ →ₗ[K]
        LieModule.deltaDerivationSubmodule K L₁ V₁ δ ⊗[K] V₂ :=
    { toFun := fun Δ₁ ↦ ∑ j : Fin (Module.finrank K V₂),
        (LieModule.deltaDerivationSubmoduleMapRange
          (coordRightLieHom K L₁ L₂ V₁ V₂ b₂ j) δ Δ₁) ⊗ₜ[K] b₂ j
      map_add' _ _ := by simp only [map_add, TensorProduct.add_tmul, Finset.sum_add_distrib]
      map_smul' _ _ := by
        simp only [map_smul, TensorProduct.smul_tmul', RingHom.id_apply, Finset.smul_sum] }
  let invF :
      LieModule.deltaDerivationSubmodule K L₁ V₁ δ ⊗[K] V₂ →ₗ[K]
        LieModule.deltaDerivationSubmodule K L₁
          (LieModule.Pullback (LieHom.inl K L₁ L₂) (LieModule.ExtTensor K V₁ V₂)) δ :=
    TensorProduct.lift (LinearMap.mk₂ K
      (fun D₁ v₂ ↦
        LieModule.deltaDerivationSubmoduleMapRange (insertRightLieHom K L₁ L₂ V₁ V₂ v₂) δ D₁)
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
      (fun _ _ _ ↦ Subtype.ext (LinearMap.ext fun _ ↦ by simp [insertRightLieHom]))
      (fun _ _ _ ↦ Subtype.ext (LinearMap.ext fun _ ↦ by simp [insertRightLieHom])))
  LinearEquiv.ofLinearMap toF invF
    (TensorProduct.ext' fun D₁ v₂ ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, toF, invF, TensorProduct.lift.tmul,
        LinearMap.mk₂_apply]
      have hterm (j : Fin (Module.finrank K V₂)) :
          LieModule.deltaDerivationSubmoduleMapRange (coordRightLieHom K L₁ L₂ V₁ V₂ b₂ j) δ
            (LieModule.deltaDerivationSubmoduleMapRange
              (insertRightLieHom K L₁ L₂ V₁ V₂ v₂) δ D₁) = b₂.repr v₂ j • D₁ :=
        Subtype.ext (LinearMap.ext fun _ ↦ by simp [insertRightLieHom, coordRightLieHom_extTmul])
      calc ∑ j, (LieModule.deltaDerivationSubmoduleMapRange
              (coordRightLieHom K L₁ L₂ V₁ V₂ b₂ j) δ
              (LieModule.deltaDerivationSubmoduleMapRange
                (insertRightLieHom K L₁ L₂ V₁ V₂ v₂) δ D₁)) ⊗ₜ[K] b₂ j
          = ∑ j, (b₂.repr v₂ j • D₁) ⊗ₜ[K] b₂ j := by simp_rw [hterm]
        _ = ∑ j, D₁ ⊗ₜ[K] (b₂.repr v₂ j • b₂ j) :=
              Finset.sum_congr rfl fun j _ ↦ TensorProduct.smul_tmul _ _ _
        _ = D₁ ⊗ₜ[K] (∑ j, b₂.repr v₂ j • b₂ j) := (TensorProduct.tmul_sum _ _ _).symm
        _ = D₁ ⊗ₜ[K] v₂ := by rw [b₂.sum_repr])
    (LinearMap.ext fun Δ₁ ↦ Subtype.ext (LinearMap.ext fun x₁ ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, toF, invF, map_sum,
        TensorProduct.lift.tmul, LinearMap.mk₂_apply, Submodule.coe_sum, LinearMap.sum_apply,
        LieModule.deltaDerivationSubmoduleMapRange_apply, insertRightLieHom,
        LieModuleHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
      apply (LieModule.Pullback.equiv (LieHom.inl K L₁ L₂)).injective
      simp only [map_sum, LinearEquiv.apply_symm_apply]
      have hterm_eval (j : Fin (Module.finrank K V₂)) (t : LieModule.ExtTensor K V₁ V₂) :
          coordRightLieHom K L₁ L₂ V₁ V₂ b₂ j
            ((LieModule.Pullback.equiv (LieHom.inl K L₁ L₂)).symm t) =
            ((TensorProduct.finsuppScalarRight K K V₁ (Fin (Module.finrank K V₂)))
              ((TensorProduct.congr (LinearEquiv.refl K V₁) b₂.repr)
                (LieModule.equivTensorProduct K V₁ V₂ t))) j := by simp [coordRightLieHom]
      have hrewrite : Δ₁.1 x₁ = (LieModule.Pullback.equiv (LieHom.inl K L₁ L₂)).symm
          (LieModule.Pullback.equiv (LieHom.inl K L₁ L₂) (Δ₁.1 x₁)) :=
        (LinearEquiv.symm_apply_apply _ _).symm
      rw [hrewrite]; generalize LieModule.Pullback.equiv (LieHom.inl K L₁ L₂) (Δ₁.1 x₁) = t
      simp_rw [hterm_eval]
      induction t using LieModule.ExtTensor.induction_on with
      | zero => simp
      | tmul v₁ v₂ =>
        simp only [LieModule.equivTensorProduct_extTmul, TensorProduct.congr_tmul,
          LinearEquiv.refl_apply, TensorProduct.finsuppScalarRight_apply_tmul_apply, map_smul,
          LinearMap.smul_apply, LinearEquiv.apply_symm_apply]
        simp_rw [← map_smul (LieModule.extTmul K v₁)]
        rw [← map_sum (LieModule.extTmul K v₁), b₂.sum_repr]
      | add a b ha hb =>
        simp only [map_add, Finsupp.add_apply, LinearMap.add_apply,
          Finset.sum_add_distrib, ha, hb]))

private noncomputable def derDeltaPullbackInrEquiv [FiniteDimensional K V₁] (δ : K) :
    LieModule.deltaDerivationSubmodule K L₂
      (LieModule.Pullback (LieHom.inr K L₁ L₂) (LieModule.ExtTensor K V₁ V₂)) δ ≃ₗ[K]
      V₁ ⊗[K] LieModule.deltaDerivationSubmodule K L₂ V₂ δ :=
  let eL : L₂ ≃ₗ⁅K⁆ L₂ := LieEquiv.refl
  let eMod :
      LieModule.Pullback (LieHom.inr K L₁ L₂) (LieModule.ExtTensor K V₁ V₂) ≃ₗ[K]
        LieModule.Pullback (LieHom.inl K L₂ L₁) (LieModule.ExtTensor K V₂ V₁) :=
    (LieModule.Pullback.equiv (LieHom.inr K L₁ L₂)).trans <|
      (LieModule.equivTensorProduct K V₁ V₂).trans <|
        (TensorProduct.comm K V₁ V₂).trans <|
          (LieModule.equivTensorProduct K V₂ V₁).symm.trans
            (LieModule.Pullback.equiv (LieHom.inl K L₂ L₁)).symm
  (LieModule.deltaDerivationSubmoduleCongr eL eMod (fun x₂ t ↦ by
    apply (LieModule.Pullback.equiv (LieHom.inl K L₂ L₁)).injective
    simp only [eMod, eL, LinearEquiv.trans_apply, LieModule.Pullback.equiv_lie,
      LieHom.inr_apply, LieHom.inl_apply, LieEquiv.refl_apply]
    generalize LieModule.Pullback.equiv (LieHom.inr K L₁ L₂) t = s
    have hs : s = (LieModule.equivTensorProduct K V₁ V₂).symm
        (LieModule.equivTensorProduct K V₁ V₂ s) := (LinearEquiv.symm_apply_apply _ _).symm
    rw [hs]; generalize LieModule.equivTensorProduct K V₁ V₂ s = z
    induction z using TensorProduct.inductionOn with
    | tmul v₁ v₂ =>
      simp [LieModule.equivTensorProduct_symm_tmul, LieModule.lie_extTmul, add_comm]
    | add a b ha hb => simp [map_add, lie_add, ha, hb]) δ).trans
    ((derDeltaPullbackInlEquiv K L₂ L₁ V₂ V₁ δ).trans (TensorProduct.comm K _ V₁))

private lemma derDeltaPullbackInlEquiv_symm_tmul [FiniteDimensional K V₂] (δ : K)
    (D₁ : LieModule.deltaDerivationSubmodule K L₁ V₁ δ) (v₂ : V₂) (x₁ : L₁) :
    ((derDeltaPullbackInlEquiv K L₁ L₂ V₁ V₂ δ).symm (D₁ ⊗ₜ[K] v₂)).1 x₁ =
      (LieModule.Pullback.equiv (LieHom.inl K L₁ L₂)).symm (LieModule.extTmul K (D₁.1 x₁) v₂) := rfl

private lemma derDeltaPullbackInrEquiv_symm_tmul [FiniteDimensional K V₁] (δ : K)
    (v₁ : V₁) (D₂ : LieModule.deltaDerivationSubmodule K L₂ V₂ δ) (x₂ : L₂) :
    ((derDeltaPullbackInrEquiv K L₁ L₂ V₁ V₂ δ).symm (v₁ ⊗ₜ[K] D₂)).1 x₂ =
      (LieModule.Pullback.equiv (LieHom.inr K L₁ L₂)).symm
        (LieModule.extTmul K v₁ (D₂.1 x₂)) := by
  apply (LieModule.Pullback.equiv (LieHom.inr K L₁ L₂)).injective
  simp [derDeltaPullbackInrEquiv, derDeltaPullbackInlEquiv_symm_tmul]

private lemma linearIndependent_family_annihilate_zero {K' α M : Type*} [Field K']
    [AddCommGroup M] [Module K' M] {d : ℕ} {φ : Fin d → (α → K')}
    (hφ : LinearIndependent K' φ) {m : Fin d → M}
    (hsum : ∀ p : α, ∑ b : Fin d, φ b p • m b = 0) (b₀ : Fin d) : m b₀ = 0 := by
  classical
  let f : (Fin d → K') →ₗ[K'] (α → K') := Fintype.linearCombination K' φ
  let S : Submodule K' (α → K') := LinearMap.range f
  have hS_eq : S = Submodule.span K' (Set.range φ) := Fintype.range_linearCombination K' φ
  have _ : FiniteDimensional K' S :=
    hS_eq ▸ FiniteDimensional.span_of_finite K' (Set.finite_range φ)
  let eS : (Fin d → K') ≃ₗ[K'] S := LinearEquiv.ofInjective f fun c₁ c₂ h ↦ funext fun i ↦ by
    rw [← sub_eq_zero]
    exact Fintype.linearIndependent_iff.mp hφ (c₁ - c₂)
      (by simpa [f, Fintype.linearCombination_apply, sub_smul, sub_eq_zero] using h) i
  let eval : α → (S →ₗ[K'] K') := fun p ↦
    { toFun := fun s ↦ s.1 p, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let E : Submodule K' (S →ₗ[K'] K') := Submodule.span K' (Set.range eval)
  have hEtop : E = ⊤ := by
    by_contra hEne
    obtain ⟨W, hW⟩ := Submodule.exists_isCompl E
    have hWnt : Nontrivial W := by
      rw [Submodule.nontrivial_iff_ne_bot]; intro hbot
      have hcod := hW.codisjoint; rw [hbot, codisjoint_bot] at hcod; exact hEne hcod
    obtain ⟨w, hw⟩ := exists_ne (0 : W)
    let eCompl := (Submodule.prodEquivOfIsCompl E W hW).symm
    have hw0 : (w : S →ₗ[K'] K') ≠ 0 := Subtype.coe_ne_coe.mpr hw
    have hex : ∃ s₀ : S, (w : S →ₗ[K'] K') s₀ ≠ 0 := by
      by_contra h; push Not at h; exact hw0 (LinearMap.ext h)
    obtain ⟨s₀, hs₀⟩ := hex
    let evalS₀ : (S →ₗ[K'] K') →ₗ[K'] K' :=
      { toFun := fun f ↦ f s₀, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    let π : (S →ₗ[K'] K') →ₗ[K'] K' :=
      evalS₀.comp (W.subtype.comp ((LinearMap.snd K' E W).comp eCompl.toLinearMap))
    let s₁ : S := (Module.evalEquiv K' S).symm π
    have hs₁_ne : s₁ ≠ 0 := fun hs₁ ↦ by
      have hπ0 : π = 0 := (Module.evalEquiv K' S).symm.injective (by simpa [s₁] using hs₁)
      have hw_symm : eCompl.symm (0, w) = (w : S →ₗ[K'] K') := by simp [eCompl]
      have hw_eq : eCompl (w : S →ₗ[K'] K') = (0, w) := (eCompl.symm_apply_eq.mp hw_symm).symm
      have hπw : π (w : S →ₗ[K'] K') = 0 := by
        have h0 := LinearMap.congr_fun hπ0 (w : S →ₗ[K'] K')
        simpa using h0
      have hπw' : (w : S →ₗ[K'] K') s₀ = 0 := by simpa [π, evalS₀, hw_eq] using hπw
      exact hs₀ hπw'
    have hs₁_zero : s₁ = 0 := by
      apply Subtype.ext; funext p
      have hev : eval p ∈ E := Submodule.subset_span ⟨p, rfl⟩
      have hev_symm : eCompl.symm (⟨eval p, hev⟩, 0) = eval p := by simp [eCompl]
      have hev_eq : eCompl (eval p) = (⟨eval p, hev⟩, 0) :=
        (eCompl.symm_apply_eq.mp hev_symm).symm
      have hπev : π (eval p) = 0 := by simp [π, evalS₀, hev_eq]
      have hval : π (eval p) = (s₁ : α → K') p :=
        (LinearMap.congr_fun ((Module.evalEquiv K' S).apply_symm_apply π) (eval p)).symm
      rw [hval] at hπev; exact hπev
    exact hs₁_ne hs₁_zero
  let proj : S →ₗ[K'] K' := (LinearMap.proj b₀).comp eS.symm.toLinearMap
  obtain ⟨c, hc⟩ :=
    Finsupp.mem_span_range_iff_exists_finsupp.mp (hEtop ▸ Submodule.mem_top : proj ∈ E)
  have hkronecker :
      ∀ b : Fin d, ∑ p ∈ c.support, c p * φ b p = if b = b₀ then 1 else 0 := fun b ↦ by
    have heS : (eS (Pi.single b 1) : S).1 = φ b := by change f (Pi.single b 1) = φ b; simp [f]
    have h1 := LinearMap.congr_fun hc (eS (Pi.single b 1))
    simp only [Finsupp.sum, LinearMap.sum_apply, LinearMap.smul_apply, eval, LinearMap.coe_mk,
      AddHom.coe_mk, smul_eq_mul, proj, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply, LinearMap.proj_apply, Pi.single_apply, heS] at h1
    simpa [eq_comm] using h1
  have htot : ∑ p ∈ c.support, c p • (∑ b : Fin d, φ b p • m b) = 0 :=
    Finset.sum_eq_zero fun p _ ↦ by rw [hsum p, smul_zero]
  simp_rw [Finset.smul_sum, smul_smul, Finset.sum_comm (s := c.support), ← Finset.sum_smul,
    hkronecker, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ] at htot
  simpa using htot

private lemma finsupp_finset_sum_apply {ι α R : Type*} [Semiring R] (s : Finset ι)
    (g : ι → α →₀ R) (a : α) : (∑ i ∈ s, g i) a = ∑ i ∈ s, g i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx _ => simp [Finset.sum_insert hx]

private abbrev ExtCompat [FiniteDimensional K V₁] [FiniteDimensional K V₂] (δ : K)
    {W₁ : Submodule K V₁} {W₂ : Submodule K V₂}
    (u₁ : LieModule.deltaDerivationSubmodule K L₁ V₁ δ ⊗[K] W₂)
    (u₂ : W₁ ⊗[K] LieModule.deltaDerivationSubmodule K L₂ V₂ δ) : Prop :=
  ∀ (x₁ : L₁) (x₂ : L₂),
    ⁅(x₁, (0 : L₂)), LieModule.Pullback.equiv (LieHom.inr K L₁ L₂)
      (((derDeltaPullbackInrEquiv K L₁ L₂ V₁ V₂ δ).symm
        (TensorProduct.map W₁.subtype LinearMap.id u₂)).1 x₂)⁆ =
    ⁅((0 : L₁), x₂), LieModule.Pullback.equiv (LieHom.inl K L₁ L₂)
      (((derDeltaPullbackInlEquiv K L₁ L₂ V₁ V₂ δ).symm
        (TensorProduct.map LinearMap.id W₂.subtype u₁)).1 x₁)⁆

private lemma non_inv_right_eq_zero [FiniteDimensional K V₁] [FiniteDimensional K V₂]
    (hL₁ : LieAlgebra.derivedSeries K L₁ 1 = ⊤) {δ : K} (hδ : δ ≠ 1)
    {W₁ : Submodule K V₁} {W₂ : Submodule K V₂}
    (hW₂ : IsCompl (LieModule.maxTrivSubmodule K L₂ V₂).toSubmodule W₂)
    (u₁ : LieModule.deltaDerivationSubmodule K L₁ V₁ δ ⊗[K] W₂)
    (u₂ : W₁ ⊗[K] LieModule.deltaDerivationSubmodule K L₂ V₂ δ)
    (hcompat : ExtCompat K L₁ L₂ V₁ V₂ δ u₁ u₂) : u₁ = 0 := by
  have _ : FiniteDimensional K W₁ := FiniteDimensional.of_injective W₁.subtype Subtype.val_injective
  have _ : FiniteDimensional K W₂ := FiniteDimensional.of_injective W₂.subtype Subtype.val_injective
  let bW₁ := Module.finBasis K W₁; let bW₂ := Module.finBasis K W₂
  let bV₁ := Module.finBasis K V₁; let bV₂ := Module.finBasis K V₂
  let D₁Space := LieModule.deltaDerivationSubmodule K L₁ V₁ δ
  let D₂Space := LieModule.deltaDerivationSubmodule K L₂ V₂ δ
  let e1 := derDeltaPullbackInlEquiv K L₁ L₂ V₁ V₂ δ
  let e2 := derDeltaPullbackInrEquiv K L₁ L₂ V₁ V₂ δ
  let eCoordR := (TensorProduct.congr (LinearEquiv.refl K D₁Space) bW₂.repr).trans
    (TensorProduct.finsuppScalarRight K K D₁Space _)
  let A₁ : Fin (Module.finrank K W₂) → D₁Space := fun b ↦ eCoordR u₁ b
  have hu₁ : u₁ = ∑ b, A₁ b ⊗ₜ[K] bW₂ b := by
    apply eCoordR.injective; ext b; simp [eCoordR, A₁, Finsupp.single_apply]
  let eCoordL := (TensorProduct.congr bW₁.repr (LinearEquiv.refl K D₂Space)).trans
    (TensorProduct.finsuppScalarLeft K D₂Space _)
  let B₂ : Fin (Module.finrank K W₁) → D₂Space := fun a ↦ eCoordL u₂ a
  have hu₂ : u₂ = ∑ a, bW₁ a ⊗ₜ[K] B₂ a := by
    apply eCoordL.injective; ext a; simp [eCoordL, B₂, Finsupp.single_apply]
  have hLHS_eval (x₂ : L₂) :
      LieModule.Pullback.equiv (LieHom.inr K L₁ L₂)
        ((e2.symm (TensorProduct.map W₁.subtype LinearMap.id (∑ a, bW₁ a ⊗ₜ[K] B₂ a))).1 x₂) =
        ∑ a, LieModule.extTmul K (bW₁ a : V₁) ((B₂ a).1 x₂) := by
    simp only [e2, map_sum, TensorProduct.map_tmul, Submodule.coe_subtype, LinearMap.id_apply,
      Submodule.coe_sum, LinearMap.sum_apply, derDeltaPullbackInrEquiv_symm_tmul,
      LinearEquiv.apply_symm_apply]
  have hRHS_eval (x₁ : L₁) :
      LieModule.Pullback.equiv (LieHom.inl K L₁ L₂)
        ((e1.symm (TensorProduct.map LinearMap.id W₂.subtype (∑ b, A₁ b ⊗ₜ[K] bW₂ b))).1 x₁) =
        ∑ b, LieModule.extTmul K ((A₁ b).1 x₁) (bW₂ b : V₂) := by
    simp only [e1, map_sum, TensorProduct.map_tmul, Submodule.coe_subtype, LinearMap.id_apply,
      Submodule.coe_sum, LinearMap.sum_apply, derDeltaPullbackInlEquiv_symm_tmul,
      LinearEquiv.apply_symm_apply]
  let φ : Fin (Module.finrank K W₂) → (L₂ × Fin (Module.finrank K V₂) → K) :=
    fun b q ↦ bV₂.repr ⁅q.1, (bW₂ b : V₂)⁆ q.2
  have hφ : LinearIndependent K φ := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hlin_comb : ∀ x₂ : L₂, ⁅x₂, ((∑ b, c b • bW₂ b : W₂) : V₂)⁆ = 0 := fun x₂ ↦ by
      apply bV₂.repr.injective; ext k
      have hck := congrFun hc (x₂, k)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, φ] at hck
      rw [Submodule.coe_sum, lie_sum, map_sum, finsupp_finset_sum_apply, map_zero,
        Finsupp.zero_apply]
      refine Eq.trans (Finset.sum_congr rfl fun b _ ↦ ?_) hck
      rw [Submodule.coe_smul_of_tower, lie_smul, map_smul, Finsupp.smul_apply, smul_eq_mul]
    have hmem : ((∑ b, c b • bW₂ b : W₂) : V₂) ∈
        (LieModule.maxTrivSubmodule K L₂ V₂).toSubmodule :=
      (LieModule.mem_maxTrivSubmodule K L₂ V₂ _).mpr hlin_comb
    have hbot : (∑ b, c b • bW₂ b : W₂) = 0 := by
      have hinf : ((∑ b, c b • bW₂ b : W₂) : V₂) ∈
          (LieModule.maxTrivSubmodule K L₂ V₂).toSubmodule ⊓ W₂ := ⟨hmem, Submodule.coe_mem _⟩
      rw [hW₂.inf_eq_bot, Submodule.mem_bot] at hinf; exact Subtype.ext hinf
    exact Fintype.linearIndependent_iff.mp bW₂.linearIndependent c hbot
  have hA₁ : ∀ b, A₁ b = 0 := by
    refine linearIndependent_family_annihilate_zero hφ fun ⟨x₂, k⟩ ↦ ?_
    refine Subtype.ext (LinearMap.ext fun x₁ ↦ ?_)
    let D₁' : L₁ →ₗ[K] V₁ := ∑ b, φ b (x₂, k) • (A₁ b).1
    have hD₁'_delta : LieModule.IsDeltaDerivation δ D₁' := by
      have hmem : D₁' ∈ D₁Space := by simpa [D₁'] using (∑ b, φ b (x₂, k) • A₁ b : D₁Space).2
      exact LieModule.mem_deltaDerivationSubmodule_iff.mp hmem
    let u₁_vec : V₁ := ∑ a, (bV₂.repr ((B₂ a).1 x₂) k) • (bW₁ a : V₁)
    have hD₁'_eq_inner : D₁' = LieModule.innerDeltaDerivation K L₁ u₁_vec := by
      refine LinearMap.ext fun y₁ ↦ bV₁.repr.injective (Finsupp.ext fun i₀ ↦ ?_)
      let proj : LieModule.ExtTensor K V₁ V₂ →ₗ[K] K := (TensorProduct.lid K K).toLinearMap.comp
        ((TensorProduct.map (bV₁.coord i₀) (bV₂.coord k)).comp
          (LieModule.equivTensorProduct K V₁ V₂).toLinearMap)
      have hproj_tmul (v₁ : V₁) (v₂ : V₂) :
          proj (LieModule.extTmul K v₁ v₂) = bV₁.repr v₁ i₀ * bV₂.repr v₂ k := by
        simp [proj, Module.Basis.coord_apply]
      have hcy : ∑ b, (bV₂.repr ⁅x₂, (bW₂ b : V₂)⁆ k) * (bV₁.repr ((A₁ b).1 y₁) i₀) =
          ∑ a, (bV₂.repr ((B₂ a).1 x₂) k) * (bV₁.repr ⁅y₁, (bW₁ a : V₁)⁆ i₀) := by
        have hcy0 := congrArg proj (hcompat y₁ x₂)
        rw [hu₁, hu₂, hLHS_eval x₂, hRHS_eval y₁, lie_sum, lie_sum, map_sum, map_sum] at hcy0
        simp only [LieModule.lie_extTmul, zero_lie, map_zero, LinearMap.zero_apply,
          zero_add, add_zero, hproj_tmul] at hcy0
        exact (Finset.sum_congr rfl fun b _ ↦ mul_comm _ _).trans
          (hcy0.symm.trans (Finset.sum_congr rfl fun a _ ↦ mul_comm _ _))
      dsimp only [D₁', u₁_vec, LieModule.innerDeltaDerivation_apply]
      rw [LinearMap.sum_apply, map_sum, finsupp_finset_sum_apply,
        lie_sum, map_sum, finsupp_finset_sum_apply]
      simp_rw [LinearMap.smul_apply, map_smul, lie_smul, map_smul, Finsupp.smul_apply, smul_eq_mul]
      exact hcy
    have hD₁'_zero : D₁' = 0 :=
      hD₁'_delta.eq_zero_of_isDeltaDerivation_of_isDeltaDerivation_one_of_ne hL₁ hδ
        (hD₁'_eq_inner ▸ LieModule.isDeltaDerivation_one_innerDeltaDerivation u₁_vec)
    simpa [D₁'] using LinearMap.congr_fun hD₁'_zero x₁
  rw [hu₁]; simp [hA₁]

private lemma non_inv_left_eq_zero [FiniteDimensional K V₁] [FiniteDimensional K V₂]
    (hL₂ : LieAlgebra.derivedSeries K L₂ 1 = ⊤) {δ : K} (hδ : δ ≠ 1)
    {W₁ : Submodule K V₁} {W₂ : Submodule K V₂}
    (hW₁ : IsCompl (LieModule.maxTrivSubmodule K L₁ V₁).toSubmodule W₁)
    (u₁ : LieModule.deltaDerivationSubmodule K L₁ V₁ δ ⊗[K] W₂)
    (u₂ : W₁ ⊗[K] LieModule.deltaDerivationSubmodule K L₂ V₂ δ)
    (hcompat : ExtCompat K L₁ L₂ V₁ V₂ δ u₁ u₂) : u₂ = 0 := by
  let swapExt : LieModule.ExtTensor K V₁ V₂ ≃ₗ[K] LieModule.ExtTensor K V₂ V₁ :=
    (LieModule.equivTensorProduct K V₁ V₂).trans
      ((TensorProduct.comm K V₁ V₂).trans (LieModule.equivTensorProduct K V₂ V₁).symm)
  let u₁' := (TensorProduct.comm K _ W₂) u₁; let u₂' := (TensorProduct.comm K W₁ _) u₂
  have hcompat' : ExtCompat K L₂ L₁ V₂ V₁ δ u₂' u₁' := fun x₂ x₁ ↦ by
    have hL_eq : LieModule.Pullback.equiv (LieHom.inr K L₂ L₁)
        (((derDeltaPullbackInrEquiv K L₂ L₁ V₂ V₁ δ).symm
          (TensorProduct.map W₂.subtype LinearMap.id u₁')).1 x₁) =
        swapExt (LieModule.Pullback.equiv (LieHom.inl K L₁ L₂)
          (((derDeltaPullbackInlEquiv K L₁ L₂ V₁ V₂ δ).symm
            (TensorProduct.map LinearMap.id W₂.subtype u₁)).1 x₁)) := by
      clear hcompat; induction u₁ using TensorProduct.inductionOn with
      | tmul D₁ w₂ => simp [swapExt, u₁', derDeltaPullbackInrEquiv_symm_tmul,
          derDeltaPullbackInlEquiv_symm_tmul]
      | add a b ha hb =>
        simp only [u₁', map_add, Submodule.coe_add, LinearMap.add_apply]; rw [ha, hb]
    have hR_eq : LieModule.Pullback.equiv (LieHom.inl K L₂ L₁)
        (((derDeltaPullbackInlEquiv K L₂ L₁ V₂ V₁ δ).symm
          (TensorProduct.map LinearMap.id W₁.subtype u₂')).1 x₂) =
        swapExt (LieModule.Pullback.equiv (LieHom.inr K L₁ L₂)
          (((derDeltaPullbackInrEquiv K L₁ L₂ V₁ V₂ δ).symm
            (TensorProduct.map W₁.subtype LinearMap.id u₂)).1 x₂)) := by
      clear hcompat; induction u₂ using TensorProduct.inductionOn with
      | tmul w₁ D₂ => simp [swapExt, u₂', derDeltaPullbackInrEquiv_symm_tmul,
          derDeltaPullbackInlEquiv_symm_tmul]
      | add a b ha hb =>
        simp only [u₂', map_add, Submodule.coe_add, LinearMap.add_apply]; rw [ha, hb]
    have hswap_lie : ∀ (y₁ : L₁) (y₂ : L₂) (t : LieModule.ExtTensor K V₁ V₂),
        swapExt ⁅(y₁, y₂), t⁆ = ⁅(y₂, y₁), swapExt t⁆ := fun y₁ y₂ t ↦ by
      induction t using LieModule.ExtTensor.induction_on with
      | zero => simp [swapExt]
      | tmul v₁ v₂ => simp [swapExt, LieModule.lie_extTmul, add_comm]
      | add a b ha hb => simp only [lie_add, map_add]; rw [ha, hb]
    rw [hL_eq, hR_eq, ← hswap_lie, ← hswap_lie]; exact congrArg swapExt (hcompat x₁ x₂).symm
  have hu₂'0 := non_inv_right_eq_zero K L₂ L₁ V₂ V₁ hL₂ hδ hW₁ u₂' u₁' hcompat'
  exact (TensorProduct.comm K W₁ _).injective (hu₂'0.trans (map_zero _).symm)

private def tensorProdRight (K' A B C : Type*) [Field K']
    [AddCommGroup A] [Module K' A] [AddCommGroup B] [Module K' B] [AddCommGroup C] [Module K' C] :
    A ⊗[K'] (B × C) ≃ₗ[K'] (A ⊗[K'] B) × (A ⊗[K'] C) :=
  LinearEquiv.ofLinearMap
    ((TensorProduct.map (LinearMap.id : A →ₗ[K'] A) (LinearMap.fst K' B C)).prod
      (TensorProduct.map (LinearMap.id : A →ₗ[K'] A) (LinearMap.snd K' B C)))
    ((TensorProduct.map (LinearMap.id : A →ₗ[K'] A) (LinearMap.inl K' B C)).coprod
      (TensorProduct.map (LinearMap.id : A →ₗ[K'] A) (LinearMap.inr K' B C)))
    (LinearMap.ext fun ⟨x, y⟩ ↦ Prod.ext
      (by have hx : (TensorProduct.map (LinearMap.id : A →ₗ[K'] A) (LinearMap.fst K' B C))
              ((TensorProduct.map (LinearMap.id : A →ₗ[K'] A) (LinearMap.inl K' B C)) x) = x := by
            clear y; induction x using TensorProduct.inductionOn <;> simp_all
          have hy : (TensorProduct.map (LinearMap.id : A →ₗ[K'] A) (LinearMap.fst K' B C))
              ((TensorProduct.map (LinearMap.id : A →ₗ[K'] A) (LinearMap.inr K' B C)) y) = 0 := by
            clear hx x; induction y using TensorProduct.inductionOn <;> simp_all
          simp [hx, hy])
      (by have hx : (TensorProduct.map (LinearMap.id : A →ₗ[K'] A) (LinearMap.snd K' B C))
              ((TensorProduct.map (LinearMap.id : A →ₗ[K'] A) (LinearMap.inl K' B C)) x) = 0 := by
            clear y; induction x using TensorProduct.inductionOn <;> simp_all
          have hy : (TensorProduct.map (LinearMap.id : A →ₗ[K'] A) (LinearMap.snd K' B C))
              ((TensorProduct.map (LinearMap.id : A →ₗ[K'] A) (LinearMap.inr K' B C)) y) = y := by
            clear hx x; induction y using TensorProduct.inductionOn <;> simp_all
          simp [hx, hy]))
    (TensorProduct.ext' fun a ⟨b, c⟩ ↦ by simp [← TensorProduct.tmul_add])

private def tensorProdLeft (K' A B C : Type*) [Field K']
    [AddCommGroup A] [Module K' A] [AddCommGroup B] [Module K' B] [AddCommGroup C] [Module K' C] :
    (A × B) ⊗[K'] C ≃ₗ[K'] (A ⊗[K'] C) × (B ⊗[K'] C) :=
  (TensorProduct.comm K' (A × B) C).trans ((tensorProdRight K' C A B).trans
    (LinearEquiv.prodCongr (TensorProduct.comm K' C A) (TensorProduct.comm K' C B)))

private lemma compat_inv_of_maxTriv [FiniteDimensional K V₁] [FiniteDimensional K V₂] (δ : K)
    (q₁ : LieModule.deltaDerivationSubmodule K L₁ V₁ δ ⊗[K]
      (LieModule.maxTrivSubmodule K L₂ V₂).toSubmodule)
    (q₂ : (LieModule.maxTrivSubmodule K L₁ V₁).toSubmodule ⊗[K]
      LieModule.deltaDerivationSubmodule K L₂ V₂ δ) (x₁ : L₁) (x₂ : L₂) :
    ⁅(x₁, (0 : L₂)), LieModule.Pullback.equiv (LieHom.inr K L₁ L₂)
      (((derDeltaPullbackInrEquiv K L₁ L₂ V₁ V₂ δ).symm
        (TensorProduct.map (LieModule.maxTrivSubmodule K L₁ V₁).toSubmodule.subtype
          LinearMap.id q₂)).1 x₂)⁆ =
    ⁅((0 : L₁), x₂), LieModule.Pullback.equiv (LieHom.inl K L₁ L₂)
      (((derDeltaPullbackInlEquiv K L₁ L₂ V₁ V₂ δ).symm
        (TensorProduct.map LinearMap.id
          (LieModule.maxTrivSubmodule K L₂ V₂).toSubmodule.subtype q₁)).1 x₁)⁆ := by
  have hLHS : ⁅(x₁, (0 : L₂)), LieModule.Pullback.equiv (LieHom.inr K L₁ L₂)
      (((derDeltaPullbackInrEquiv K L₁ L₂ V₁ V₂ δ).symm
        (TensorProduct.map (LieModule.maxTrivSubmodule K L₁ V₁).toSubmodule.subtype
          LinearMap.id q₂)).1 x₂)⁆ = 0 := by
    induction q₂ using TensorProduct.inductionOn with
    | tmul m₁ D₂ =>
      have hm₁ := (LieModule.mem_maxTrivSubmodule K L₁ V₁ (m₁ : V₁)).mp m₁.2 x₁
      rw [TensorProduct.map_tmul, Submodule.coe_subtype, LinearMap.id_apply,
        derDeltaPullbackInrEquiv_symm_tmul, LinearEquiv.apply_symm_apply]; simp [hm₁]
    | add _ _ ha hb =>
      simp only [map_add, Submodule.coe_add, LinearMap.add_apply, lie_add, ha, hb, add_zero]
  have hRHS : ⁅((0 : L₁), x₂), LieModule.Pullback.equiv (LieHom.inl K L₁ L₂)
      (((derDeltaPullbackInlEquiv K L₁ L₂ V₁ V₂ δ).symm
        (TensorProduct.map LinearMap.id
          (LieModule.maxTrivSubmodule K L₂ V₂).toSubmodule.subtype q₁)).1 x₁)⁆ = 0 := by
    induction q₁ using TensorProduct.inductionOn with
    | tmul D₁ m₂ =>
      have hm₂ := (LieModule.mem_maxTrivSubmodule K L₂ V₂ (m₂ : V₂)).mp m₂.2 x₂
      rw [TensorProduct.map_tmul, Submodule.coe_subtype, LinearMap.id_apply,
        derDeltaPullbackInlEquiv_symm_tmul, LinearEquiv.apply_symm_apply]; simp [hm₂]
    | add _ _ ha hb =>
      simp only [map_add, Submodule.coe_add, LinearMap.add_apply, lie_add, ha, hb, add_zero]
  exact hLHS.trans hRHS.symm

private lemma split_tensor_right (K' A V : Type*) [Field K'] [AddCommGroup A] [Module K' A]
    [AddCommGroup V] [Module K' V] {M W : Submodule K' V} (hW : IsCompl M W) (z : A ⊗[K'] V) :
    let eT := (TensorProduct.congr (LinearEquiv.refl K' A) (M.prodEquivOfIsCompl W hW).symm).trans
      (tensorProdRight K' A M W)
    TensorProduct.map LinearMap.id M.subtype (eT z).1 +
      TensorProduct.map LinearMap.id W.subtype (eT z).2 = z := by
  intro eT; induction z using TensorProduct.inductionOn with
  | tmul a v =>
    have hv : (((M.prodEquivOfIsCompl W hW).symm v).1 : V) +
        ((M.prodEquivOfIsCompl W hW).symm v).2 = v := (M.prodEquivOfIsCompl W hW).apply_symm_apply v
    change a ⊗ₜ[K'] ((M.prodEquivOfIsCompl W hW).symm v).1.1 +
      a ⊗ₜ[K'] ((M.prodEquivOfIsCompl W hW).symm v).2.1 = a ⊗ₜ[K'] v
    rw [← TensorProduct.tmul_add, hv]
  | add _ _ hx hy => simp only [map_add, Prod.fst_add, Prod.snd_add]; rw [add_add_add_comm, hx, hy]

private lemma split_tensor_left (K' V B : Type*) [Field K'] [AddCommGroup V] [Module K' V]
    [AddCommGroup B] [Module K' B] {M W : Submodule K' V} (hW : IsCompl M W) (z : V ⊗[K'] B) :
    let eT := (TensorProduct.congr (M.prodEquivOfIsCompl W hW).symm (LinearEquiv.refl K' B)).trans
      (tensorProdLeft K' M W B)
    TensorProduct.map M.subtype LinearMap.id (eT z).1 +
      TensorProduct.map W.subtype LinearMap.id (eT z).2 = z := by
  intro eT; induction z using TensorProduct.inductionOn with
  | tmul v b =>
    have hv : (((M.prodEquivOfIsCompl W hW).symm v).1 : V) +
        ((M.prodEquivOfIsCompl W hW).symm v).2 = v := (M.prodEquivOfIsCompl W hW).apply_symm_apply v
    change ((M.prodEquivOfIsCompl W hW).symm v).1.1 ⊗ₜ[K'] b +
      ((M.prodEquivOfIsCompl W hW).symm v).2.1 ⊗ₜ[K'] b = v ⊗ₜ[K'] b
    rw [← TensorProduct.add_tmul, hv]
  | add _ _ hx hy => simp only [map_add, Prod.fst_add, Prod.snd_add]; rw [add_add_add_comm, hx, hy]

private lemma proj_right_inc (K' A V : Type*) [Field K'] [AddCommGroup A] [Module K' A]
    [AddCommGroup V] [Module K' V] {M W : Submodule K' V} (hW : IsCompl M W) (q : A ⊗[K'] M) :
    (((TensorProduct.congr (LinearEquiv.refl K' A) (M.prodEquivOfIsCompl W hW).symm).trans
      (tensorProdRight K' A M W)) (TensorProduct.map LinearMap.id M.subtype q)).1 = q := by
  induction q using TensorProduct.inductionOn with
  | tmul a m =>
    have hm : (M.prodEquivOfIsCompl W hW).symm (m : V) = (m, 0) :=
      (M.prodEquivOfIsCompl W hW).symm_apply_eq.mpr (by simp)
    simp [hm, tensorProdRight]
  | add _ _ hx hy => simp only [map_add, Prod.fst_add, hx, hy]

private lemma proj_left_inc (K' V B : Type*) [Field K'] [AddCommGroup V] [Module K' V]
    [AddCommGroup B] [Module K' B] {M W : Submodule K' V} (hW : IsCompl M W) (q : M ⊗[K'] B) :
    (((TensorProduct.congr (M.prodEquivOfIsCompl W hW).symm (LinearEquiv.refl K' B)).trans
      (tensorProdLeft K' M W B)) (TensorProduct.map M.subtype LinearMap.id q)).1 = q := by
  induction q using TensorProduct.inductionOn with
  | tmul m b =>
    have hm : (M.prodEquivOfIsCompl W hW).symm (m : V) = (m, 0) :=
      (M.prodEquivOfIsCompl W hW).symm_apply_eq.mpr (by simp)
    simp [hm, tensorProdLeft, tensorProdRight]
  | add _ _ hx hy => simp only [map_add, Prod.fst_add, hx, hy]

private noncomputable def derDeltaExtTensorProdToF
    [FiniteDimensional K V₁] [FiniteDimensional K V₂] {δ : K} (hδ0 : δ ≠ 0)
    {W₁ : Submodule K V₁} {W₂ : Submodule K V₂}
    (hW₁ : IsCompl (LieModule.maxTrivSubmodule K L₁ V₁).toSubmodule W₁)
    (hW₂ : IsCompl (LieModule.maxTrivSubmodule K L₂ V₂).toSubmodule W₂) :
    LieModule.deltaDerivationSubmodule K (L₁ × L₂) (LieModule.ExtTensor K V₁ V₂) δ →ₗ[K]
      (LieModule.deltaDerivationSubmodule K L₁ V₁ δ ⊗[K]
        (LieModule.maxTrivSubmodule K L₂ V₂).toSubmodule) ×
      ((LieModule.maxTrivSubmodule K L₁ V₁).toSubmodule ⊗[K]
        LieModule.deltaDerivationSubmodule K L₂ V₂ δ) where
  toFun D :=
    ((((TensorProduct.congr (LinearEquiv.refl K _)
        ((LieModule.maxTrivSubmodule K L₂ V₂).toSubmodule.prodEquivOfIsCompl W₂ hW₂).symm).trans
        (tensorProdRight K _ _ W₂))
      (derDeltaPullbackInlEquiv K L₁ L₂ V₁ V₂ δ
        (derDeltaProdEquivOfNeZero K L₁ L₂ (LieModule.ExtTensor K V₁ V₂) hδ0 D).1.1)).1,
     (((TensorProduct.congr
        ((LieModule.maxTrivSubmodule K L₁ V₁).toSubmodule.prodEquivOfIsCompl W₁ hW₁).symm
        (LinearEquiv.refl K _)).trans (tensorProdLeft K _ W₁ _))
      (derDeltaPullbackInrEquiv K L₁ L₂ V₁ V₂ δ
        (derDeltaProdEquivOfNeZero K L₁ L₂ (LieModule.ExtTensor K V₁ V₂) hδ0 D).1.2)).1)
  map_add' _ _ := by simp only [map_add, Submodule.coe_add, Prod.fst_add, Prod.snd_add]; rfl
  map_smul' _ _ := by
    simp only [map_smul, Submodule.coe_smul_of_tower, Prod.smul_fst, Prod.smul_snd]; rfl

private noncomputable def derDeltaExtTensorProdInvF
    [FiniteDimensional K V₁] [FiniteDimensional K V₂] {δ : K} (hδ0 : δ ≠ 0) :
    (LieModule.deltaDerivationSubmodule K L₁ V₁ δ ⊗[K]
      (LieModule.maxTrivSubmodule K L₂ V₂).toSubmodule) ×
    ((LieModule.maxTrivSubmodule K L₁ V₁).toSubmodule ⊗[K]
      LieModule.deltaDerivationSubmodule K L₂ V₂ δ) →ₗ[K]
      LieModule.deltaDerivationSubmodule K (L₁ × L₂) (LieModule.ExtTensor K V₁ V₂) δ where
  toFun q := (derDeltaProdEquivOfNeZero K L₁ L₂ (LieModule.ExtTensor K V₁ V₂) hδ0).symm
    ⟨((derDeltaPullbackInlEquiv K L₁ L₂ V₁ V₂ δ).symm (TensorProduct.map LinearMap.id
        (LieModule.maxTrivSubmodule K L₂ V₂).toSubmodule.subtype q.1),
      (derDeltaPullbackInrEquiv K L₁ L₂ V₁ V₂ δ).symm (TensorProduct.map
        (LieModule.maxTrivSubmodule K L₁ V₁).toSubmodule.subtype LinearMap.id q.2)),
     compat_inv_of_maxTriv K L₁ L₂ V₁ V₂ δ q.1 q.2⟩
  map_add' _ _ := by rw [← map_add]; congr 1; ext <;> simp [map_add]
  map_smul' _ _ := by rw [← map_smul]; congr 1; ext <;> simp [map_smul]

private noncomputable def derDeltaExtTensorProdEquivOfCompl
    [FiniteDimensional K V₁] [FiniteDimensional K V₂]
    (hL₁ : LieAlgebra.derivedSeries K L₁ 1 = ⊤) (hL₂ : LieAlgebra.derivedSeries K L₂ 1 = ⊤)
    {δ : K} (hδ : δ ≠ 1) (hδ0 : δ ≠ 0) {W₁ : Submodule K V₁} {W₂ : Submodule K V₂}
    (hW₁ : IsCompl (LieModule.maxTrivSubmodule K L₁ V₁).toSubmodule W₁)
    (hW₂ : IsCompl (LieModule.maxTrivSubmodule K L₂ V₂).toSubmodule W₂) :
    LieModule.deltaDerivationSubmodule K (L₁ × L₂) (LieModule.ExtTensor K V₁ V₂) δ ≃ₗ[K]
      (LieModule.deltaDerivationSubmodule K L₁ V₁ δ ⊗[K]
        (LieModule.maxTrivSubmodule K L₂ V₂).toSubmodule) ×
      ((LieModule.maxTrivSubmodule K L₁ V₁).toSubmodule ⊗[K]
        LieModule.deltaDerivationSubmodule K L₂ V₂ δ) :=
  LinearEquiv.ofLinearMap
    (derDeltaExtTensorProdToF K L₁ L₂ V₁ V₂ hδ0 hW₁ hW₂)
    (derDeltaExtTensorProdInvF K L₁ L₂ V₁ V₂ hδ0)
    (LinearMap.ext fun ⟨q₁, q₂⟩ ↦ Prod.ext
      (by dsimp only [LinearMap.comp_apply, LinearMap.id_apply, derDeltaExtTensorProdToF,
            derDeltaExtTensorProdInvF, LinearMap.coe_mk, AddHom.coe_mk]
          rw [(derDeltaProdEquivOfNeZero K L₁ L₂ (LieModule.ExtTensor K V₁ V₂)
            hδ0).apply_symm_apply]
          rw [(derDeltaPullbackInlEquiv K L₁ L₂ V₁ V₂ δ).apply_symm_apply]
          exact proj_right_inc K _ V₂ hW₂ q₁)
      (by dsimp only [LinearMap.comp_apply, LinearMap.id_apply, derDeltaExtTensorProdToF,
            derDeltaExtTensorProdInvF, LinearMap.coe_mk, AddHom.coe_mk]
          rw [(derDeltaProdEquivOfNeZero K L₁ L₂ (LieModule.ExtTensor K V₁ V₂)
            hδ0).apply_symm_apply]
          rw [(derDeltaPullbackInrEquiv K L₁ L₂ V₁ V₂ δ).apply_symm_apply]
          exact proj_left_inc K V₁ _ hW₁ q₂))
    (LinearMap.ext fun D ↦ by
      let M₁ := (LieModule.maxTrivSubmodule K L₁ V₁).toSubmodule
      let M₂ := (LieModule.maxTrivSubmodule K L₂ V₂).toSubmodule
      let D₁Space := LieModule.deltaDerivationSubmodule K L₁ V₁ δ
      let D₂Space := LieModule.deltaDerivationSubmodule K L₂ V₂ δ
      let eT₁ := (TensorProduct.congr (LinearEquiv.refl K D₁Space)
        (M₂.prodEquivOfIsCompl W₂ hW₂).symm).trans (tensorProdRight K D₁Space M₂ W₂)
      let eT₂ := (TensorProduct.congr (M₁.prodEquivOfIsCompl W₁ hW₁).symm
        (LinearEquiv.refl K D₂Space)).trans (tensorProdLeft K M₁ W₁ D₂Space)
      let e1 := derDeltaPullbackInlEquiv K L₁ L₂ V₁ V₂ δ
      let e2 := derDeltaPullbackInrEquiv K L₁ L₂ V₁ V₂ δ
      let eProd := derDeltaProdEquivOfNeZero K L₁ L₂ (LieModule.ExtTensor K V₁ V₂) hδ0
      let p := (eProd D).1; let u₁ := (eT₁ (e1 p.1)).2; let u₂ := (eT₂ (e2 p.2)).2
      have hcompat_u : ExtCompat K L₁ L₂ V₁ V₂ δ u₁ u₂ := fun x₁ x₂ ↦ by
        have hp := (eProd D).2 x₁ x₂
        have hp1 : p.1 = e1.symm (TensorProduct.map LinearMap.id M₂.subtype (eT₁ (e1 p.1)).1) +
            e1.symm (TensorProduct.map LinearMap.id W₂.subtype u₁) := by
          rw [← map_add, split_tensor_right K D₁Space V₂ hW₂, LinearEquiv.symm_apply_apply]
        have hp2 : p.2 = e2.symm (TensorProduct.map M₁.subtype LinearMap.id (eT₂ (e2 p.2)).1) +
            e2.symm (TensorProduct.map W₁.subtype LinearMap.id u₂) := by
          rw [← map_add, split_tensor_left K V₁ D₂Space hW₁, LinearEquiv.symm_apply_apply]
        rw [hp1, hp2] at hp
        simp only [Submodule.coe_add, LinearMap.add_apply, map_add, lie_add] at hp
        rw [compat_inv_of_maxTriv K L₁ L₂ V₁ V₂ δ (eT₁ (e1 p.1)).1 (eT₂ (e2 p.2)).1 x₁ x₂] at hp
        exact add_left_cancel hp
      have hnon₁ := non_inv_right_eq_zero K L₁ L₂ V₁ V₂ hL₁ hδ hW₂ u₁ u₂ hcompat_u
      have hnon₂ := non_inv_left_eq_zero K L₁ L₂ V₁ V₂ hL₂ hδ hW₁ u₁ u₂ hcompat_u
      have hp1 : e1.symm (TensorProduct.map LinearMap.id M₂.subtype (eT₁ (e1 p.1)).1) = p.1 := by
        have hsp := split_tensor_right K D₁Space V₂ hW₂ (e1 p.1)
        change _ + TensorProduct.map LinearMap.id W₂.subtype u₁ = _ at hsp
        rw [hnon₁, map_zero, add_zero] at hsp
        exact (congrArg e1.symm hsp).trans (e1.symm_apply_apply _)
      have hp2 : e2.symm (TensorProduct.map M₁.subtype LinearMap.id (eT₂ (e2 p.2)).1) = p.2 := by
        have hsp := split_tensor_left K V₁ D₂Space hW₁ (e2 p.2)
        change _ + TensorProduct.map W₁.subtype LinearMap.id u₂ = _ at hsp
        rw [hnon₂, map_zero, add_zero] at hsp
        exact (congrArg e2.symm hsp).trans (e2.symm_apply_apply _)
      have hpair : (⟨(e1.symm (TensorProduct.map LinearMap.id M₂.subtype (eT₁ (e1 p.1)).1),
          e2.symm (TensorProduct.map M₁.subtype LinearMap.id (eT₂ (e2 p.2)).1)),
          compat_inv_of_maxTriv K L₁ L₂ V₁ V₂ δ (eT₁ (e1 p.1)).1 (eT₂ (e2 p.2)).1⟩ :
          derDeltaProdCompatSubmodule K L₁ L₂ (LieModule.ExtTensor K V₁ V₂) δ) = eProd D :=
        Subtype.ext (Prod.ext hp1 hp2)
      dsimp only [LinearMap.comp_apply, LinearMap.id_apply, derDeltaExtTensorProdToF,
        derDeltaExtTensorProdInvF, LinearMap.coe_mk, AddHom.coe_mk]
      change eProd.symm _ = D; rw [hpair]; exact eProd.symm_apply_apply D)

/-- **Lemma 3 (`\label{lemma-n}`, binary case)**: for perfect Lie `K`-algebras `L₁, L₂`,
finite-dimensional modules `V₁, V₂`, and `δ ≠ 1`, `Der_δ(L₁ × L₂, V₁ ⊗ V₂)` decomposes as
`(Der_δ(L₁, V₁) ⊗ V₂^{L₂}) × (V₁^{L₁} ⊗ Der_δ(L₂, V₂))`. -/
noncomputable def derDeltaExtTensorProdEquiv
    [FiniteDimensional K V₁] [FiniteDimensional K V₂]
    (hL₁ : LieAlgebra.derivedSeries K L₁ 1 = ⊤) (hL₂ : LieAlgebra.derivedSeries K L₂ 1 = ⊤)
    {δ : K} (hδ : δ ≠ 1) :
    LieModule.deltaDerivationSubmodule K (L₁ × L₂) (LieModule.ExtTensor K V₁ V₂) δ ≃ₗ[K]
      (LieModule.deltaDerivationSubmodule K L₁ V₁ δ ⊗[K]
        (LieModule.maxTrivSubmodule K L₂ V₂).toSubmodule) ×
      ((LieModule.maxTrivSubmodule K L₁ V₁).toSubmodule ⊗[K]
        LieModule.deltaDerivationSubmodule K L₂ V₂ δ) := by
  by_cases hδ0 : δ = 0
  · subst hδ0
    have _ := subsingleton_deltaDerivation_of_zero (L := L₁ × L₂)
      (V := LieModule.ExtTensor K V₁ V₂) (LieAlgebra.derivedSeries_one_eq_top_prod hL₁ hL₂)
    have _ := subsingleton_deltaDerivation_of_zero (L := L₁) (V := V₁) hL₁
    have _ := subsingleton_deltaDerivation_of_zero (L := L₂) (V := V₂) hL₂
    have _ := subsingleton_tensorProduct_left K (LieModule.deltaDerivationSubmodule K L₁ V₁ (0 : K))
      (LieModule.maxTrivSubmodule K L₂ V₂).toSubmodule
    have _ := subsingleton_tensorProduct_right K (LieModule.maxTrivSubmodule K L₁ V₁).toSubmodule
      (LieModule.deltaDerivationSubmodule K L₂ V₂ (0 : K))
    exact subsingletonLinearEquiv K
      (LieModule.deltaDerivationSubmodule K (L₁ × L₂) (LieModule.ExtTensor K V₁ V₂) (0 : K))
      ((LieModule.deltaDerivationSubmodule K L₁ V₁ (0 : K) ⊗[K]
          (LieModule.maxTrivSubmodule K L₂ V₂).toSubmodule) ×
        ((LieModule.maxTrivSubmodule K L₁ V₁).toSubmodule ⊗[K]
          LieModule.deltaDerivationSubmodule K L₂ V₂ (0 : K)))
  · let ex₁ := Submodule.exists_isCompl (LieModule.maxTrivSubmodule K L₁ V₁).toSubmodule
    let ex₂ := Submodule.exists_isCompl (LieModule.maxTrivSubmodule K L₂ V₂).toSubmodule
    exact derDeltaExtTensorProdEquivOfCompl K L₁ L₂ V₁ V₂ hL₁ hL₂ hδ hδ0
      ex₁.choose_spec ex₂.choose_spec
end Binary
section FinitePi
universe u v w
@[instance_reducible] private def instAddCommGroupIterExtTensor {R : Type u} [CommRing R]
    {m : ℕ} {V : Fin m → Type w} [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)] :
    AddCommGroup (LieModule.iterExtTensorBundle R V).1 := LieModule.IterExtTensor.instAddCommGroup V
attribute [local instance] instAddCommGroupIterExtTensor
@[instance_reducible] private def instModuleIterExtTensor {R : Type u} [CommRing R]
    {m : ℕ} {V : Fin m → Type w} [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)] :
    Module R (LieModule.iterExtTensorBundle R V).1 := LieModule.IterExtTensor.instModule V
attribute [local instance] instModuleIterExtTensor
section FactorDefs
variable (K : Type u) [Field K] {m : ℕ}
  (L : Fin m → Type v) [∀ j, LieRing (L j)] [∀ j, LieAlgebra K (L j)]
  (V : Fin m → Type w) [∀ j, AddCommGroup (V j)] [∀ j, Module K (V j)]
  [∀ j, LieRingModule (L j) (V j)] [∀ j, LieModule K (L j) (V j)]

/-- Underlying target type of the `(i, j)` tensor factor in `derDeltaFactor`. -/
def derDeltaFactorTarget (δ : K) (i j : Fin m) : Type (max v w) :=
  if j = i then LieModule.deltaDerivationSubmodule K (L j) (V j) δ
  else ULift.{v} (LieModule.maxTrivSubmodule K (L j) (V j)).toSubmodule

/-- Bundled `AddCommGroup` and `Module K` structures on `derDeltaFactorTarget`. -/
noncomputable def targetModuleBundle (δ : K) (i j : Fin m) :
    Σ' (inst : AddCommGroup (derDeltaFactorTarget.{u, v, w} K L V δ i j)),
      @Module K (derDeltaFactorTarget.{u, v, w} K L V δ i j) _ inst.toAddCommMonoid :=
  if hji : j = i then
    have hEq : derDeltaFactorTarget.{u, v, w} K L V δ i j =
        LieModule.deltaDerivationSubmodule K (L j) (V j) δ := ite_eq_left hji
    hEq ▸ ⟨inferInstance, inferInstance⟩
  else
    have hEq : derDeltaFactorTarget.{u, v, w} K L V δ i j =
        ULift.{v} (LieModule.maxTrivSubmodule K (L j) (V j)).toSubmodule := ite_eq_right hji
    hEq ▸ ⟨inferInstance, inferInstance⟩

end FactorDefs

/-- Auxiliary `AddCommGroup` instance on `derDeltaFactorTarget`. -/
@[instance_reducible] noncomputable def instAddCommGroupTarget {K : Type u} [Field K] {m : ℕ}
    {L : Fin m → Type v} [∀ j, LieRing (L j)] [∀ j, LieAlgebra K (L j)]
    {V : Fin m → Type w} [∀ j, AddCommGroup (V j)] [∀ j, Module K (V j)]
    [∀ j, LieRingModule (L j) (V j)] [∀ j, LieModule K (L j) (V j)]
    {δ : K} {i j : Fin m} : AddCommGroup (derDeltaFactorTarget.{u, v, w} K L V δ i j) :=
  (targetModuleBundle.{u, v, w} K L V δ i j).1
attribute [local instance] instAddCommGroupTarget

/-- Auxiliary `Module K` instance on `derDeltaFactorTarget`. -/
@[instance_reducible] noncomputable def instModuleTarget {K : Type u} [Field K] {m : ℕ}
    {L : Fin m → Type v} [∀ j, LieRing (L j)] [∀ j, LieAlgebra K (L j)]
    {V : Fin m → Type w} [∀ j, AddCommGroup (V j)] [∀ j, Module K (V j)]
    [∀ j, LieRingModule (L j) (V j)] [∀ j, LieModule K (L j) (V j)]
    {δ : K} {i j : Fin m} : Module K (derDeltaFactorTarget.{u, v, w} K L V δ i j) :=
  (targetModuleBundle.{u, v, w} K L V δ i j).2
attribute [local instance] instModuleTarget

private noncomputable def bundleCastLinearEquiv {K : Type u} [Field K]
    {A B : Type v} [instB1 : AddCommGroup B] [instB2 : Module K B] (hEq : A = B)
    (b : Σ' (inst : AddCommGroup A), @Module K A _ inst.toAddCommMonoid)
    (hb : b = hEq ▸ ⟨instB1, instB2⟩) :
    @LinearEquiv K K _ _ (RingHom.id K) (RingHom.id K) _ _ A B
      b.1.toAddCommMonoid instB1.toAddCommMonoid b.2 instB2 := by
  subst hEq; subst hb; exact LinearEquiv.refl K _

section FactorStruct
variable (K : Type u) [Field K] {m : ℕ}
  (L : Fin m → Type v) [∀ j, LieRing (L j)] [∀ j, LieAlgebra K (L j)]
  (V : Fin m → Type w) [∀ j, AddCommGroup (V j)] [∀ j, Module K (V j)]
  [∀ j, LieRingModule (L j) (V j)] [∀ j, LieModule K (L j) (V j)]

/-- The `j`-th tensor factor in the `i`-th direct summand of Lemma 3:
`Der_δ(L i, V i)` at position `j = i` and `ULift (maxTrivSubmodule K (L j) (V j))` at positions
`j ≠ i`, living uniformly in `Type (max v w)`. -/
@[ext] structure derDeltaFactor (δ : K) (i j : Fin m) : Type (max v w) where
  /-- Underlying element in `Der_δ(L j, V j)` if `j = i`, or in `V j^{L j}` if `j ≠ i`. -/
  val : derDeltaFactorTarget.{u, v, w} K L V δ i j

noncomputable instance (δ : K) (i j : Fin m) :
    AddCommGroup (derDeltaFactor.{u, v, w} K L V δ i j) :=
  (Equiv.mk derDeltaFactor.val derDeltaFactor.mk (fun _ ↦ rfl) (fun _ ↦ rfl)).addCommGroup

noncomputable instance (δ : K) (i j : Fin m) :
    Module K (derDeltaFactor.{u, v, w} K L V δ i j) :=
  (Equiv.mk derDeltaFactor.val derDeltaFactor.mk (fun _ ↦ rfl) (fun _ ↦ rfl)).addEquiv.module K

private noncomputable def derDeltaFactorLinearEquivTarget (δ : K) (i j : Fin m) :
    derDeltaFactor.{u, v, w} K L V δ i j ≃ₗ[K] derDeltaFactorTarget.{u, v, w} K L V δ i j :=
  LinearEquiv.ofBijective
    { toFun := derDeltaFactor.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    ⟨fun _ _ h ↦ derDeltaFactor.ext h, fun y ↦ ⟨⟨y⟩, rfl⟩⟩

private noncomputable def derDeltaFactorSelfEquiv (δ : K) (i : Fin m) :
    derDeltaFactor.{u, v, w} K L V δ i i ≃ₗ[K]
      LieModule.deltaDerivationSubmodule K (L i) (V i) δ :=
  have hEq : derDeltaFactorTarget.{u, v, w} K L V δ i i =
      LieModule.deltaDerivationSubmodule K (L i) (V i) δ := ite_eq_left rfl
  (derDeltaFactorLinearEquivTarget K L V δ i i).trans
    (bundleCastLinearEquiv hEq (targetModuleBundle.{u, v, w} K L V δ i i)
      (by unfold targetModuleBundle; exact dite_eq_left rfl))

private noncomputable def derDeltaFactorNeEquiv (δ : K) {i j : Fin m} (hji : j ≠ i) :
    derDeltaFactor.{u, v, w} K L V δ i j ≃ₗ[K]
      (LieModule.maxTrivSubmodule K (L j) (V j)).toSubmodule :=
  have hEq : derDeltaFactorTarget.{u, v, w} K L V δ i j =
      ULift.{v} (LieModule.maxTrivSubmodule K (L j) (V j)).toSubmodule := ite_eq_right hji
  (derDeltaFactorLinearEquivTarget K L V δ i j).trans
    ((bundleCastLinearEquiv hEq (targetModuleBundle.{u, v, w} K L V δ i j)
      (by unfold targetModuleBundle; exact dite_eq_right hji)).trans (ULift.moduleEquiv (R := K)))
end FactorStruct

private noncomputable def maxTrivCongrOfEquiv {K L₁ L₂ V₁ V₂ : Type*} [Field K]
    [LieRing L₁] [LieAlgebra K L₁] [LieRing L₂] [LieAlgebra K L₂]
    [AddCommGroup V₁] [Module K V₁] [LieRingModule L₁ V₁] [LieModule K L₁ V₁]
    [AddCommGroup V₂] [Module K V₂] [LieRingModule L₂ V₂] [LieModule K L₂ V₂]
    (e : L₁ ≃ₗ⁅K⁆ L₂) (f : V₁ ≃ₗ[K] V₂) (hf : ∀ x v, f ⁅x, v⁆ = ⁅e x, f v⁆) :
    (LieModule.maxTrivSubmodule K L₁ V₁).toSubmodule ≃ₗ[K]
      (LieModule.maxTrivSubmodule K L₂ V₂).toSubmodule := LinearEquiv.ofBijective
  { toFun := fun v₁ ↦ ⟨f v₁.1, (LieModule.mem_maxTrivSubmodule K L₂ V₂ _).mpr fun x₂ ↦ by
      have h1 := (LieModule.mem_maxTrivSubmodule K L₁ V₁ v₁.1).mp v₁.2 (e.symm x₂)
      have h2 := hf (e.symm x₂) v₁.1
      rw [h1, map_zero, e.apply_symm_apply] at h2; exact h2.symm⟩
    map_add' := fun _ _ ↦ Subtype.ext (map_add f _ _)
    map_smul' := fun _ _ ↦ Subtype.ext (map_smul f _ _) }
  ⟨fun _ _ h ↦ Subtype.ext (f.injective (congrArg Subtype.val h)),
   fun v₂ ↦ ⟨⟨f.symm v₂.1, (LieModule.mem_maxTrivSubmodule K L₁ V₁ _).mpr fun x₁ ↦
     f.injective (by
       rw [hf x₁ (f.symm v₂.1), f.apply_symm_apply, map_zero]
       exact (LieModule.mem_maxTrivSubmodule K L₂ V₂ v₂.1).mp v₂.2 (e x₁))⟩,
     Subtype.ext (f.apply_symm_apply v₂.1)⟩⟩

private noncomputable def iterExtTensorMaxTrivEquiv (K : Type u) [Field K] :
    ∀ {m : ℕ} (L : Fin m → Type v) [∀ j, LieRing (L j)] [∀ j, LieAlgebra K (L j)]
      (V : Fin m → Type w) [∀ j, AddCommGroup (V j)] [∀ j, Module K (V j)]
      [∀ j, LieRingModule (L j) (V j)] [∀ j, LieModule K (L j) (V j)],
      (LieModule.maxTrivSubmodule K (∀ j, L j) (LieModule.IterExtTensor K V)).toSubmodule ≃ₗ[K]
        LieModule.IterExtTensor K
          (fun j : Fin m ↦ ULift.{v} (LieModule.maxTrivSubmodule K (L j) (V j)).toSubmodule)
  | 0, L, _, _, V, _, _, _, _ =>
    let htop : LieModule.maxTrivSubmodule K (∀ j : Fin 0, L j) (LieModule.IterExtTensor K V) = ⊤ :=
      eq_top_iff.mpr fun t _ ↦ (LieModule.mem_maxTrivSubmodule K _ _ t).mpr fun x ↦ by
        rw [Subsingleton.elim x 0, zero_lie]
    (LinearEquiv.ofTop _ (congrArg LieSubmodule.toSubmodule htop)).trans <|
      (LieModule.IterExtTensor.equivZero (R := K) V).trans <|
        (ULift.moduleEquiv (R := K)).trans <| (ULift.moduleEquiv (R := K)).symm.trans
          (LieModule.IterExtTensor.equivZero (R := K) fun j : Fin 0 ↦
            ULift.{v} (LieModule.maxTrivSubmodule K (L j) (V j)).toSubmodule).symm
  | m + 1, L, _, _, V, _, _, _, _ =>
    let L' := fun j : Fin m ↦ L j.succ; let V' := fun j : Fin m ↦ V j.succ
    let eL := LieEquiv.piFinSucc K L; let eV := LieModule.IterExtTensor.equivSucc (L := L) V
    let e1 := maxTrivCongrOfEquiv eL
      ((eV.toLinearEquiv).trans (LieModule.Pullback.equiv eL.toLieHom)) fun x t ↦ by
        change LieModule.Pullback.equiv eL.toLieHom (eV.toLieModuleHom ⁅x, t⁆) = _
        rw [eV.toLieModuleHom.map_lie, LieModule.Pullback.equiv_lie]; rfl
    let e2 := (LieModule.ExtTensor.maxTrivEquiv (K := K) (L₁ := L 0) (L₂ := ∀ j : Fin m, L' j)
      (V₁ := V 0) (V₂ := LieModule.IterExtTensor K V')).symm.toLinearEquiv.trans
      (LieModule.equivTensorProduct K _ _)
    e1.trans (e2.trans (TensorProduct.congr (ULift.moduleEquiv (R := K)).symm
      (iterExtTensorMaxTrivEquiv K L' V')))

private noncomputable def iterExtTensorCongr (K : Type u) [Field K] :
    ∀ {m : ℕ} (F G : Fin m → Type w) [∀ j, AddCommGroup (F j)] [∀ j, Module K (F j)]
      [∀ j, AddCommGroup (G j)] [∀ j, Module K (G j)],
      (∀ j, F j ≃ₗ[K] G j) → (LieModule.IterExtTensor K F ≃ₗ[K] LieModule.IterExtTensor K G)
  | 0, _, _, _, _, _, _, _ => LinearEquiv.refl K (ULift.{w} K)
  | _ + 1, F, G, _, _, _, _, e => TensorProduct.congr (e 0)
      (iterExtTensorCongr K (fun j ↦ F j.succ) (fun j ↦ G j.succ) fun j ↦ e j.succ)

section FactorSteps
variable (K : Type u) [Field K] {m : ℕ}
  (L : Fin (m + 1) → Type v) [∀ j, LieRing (L j)] [∀ j, LieAlgebra K (L j)]
  (V : Fin (m + 1) → Type w) [∀ j, AddCommGroup (V j)] [∀ j, Module K (V j)]
  [∀ j, LieRingModule (L j) (V j)] [∀ j, LieModule K (L j) (V j)]

private noncomputable def derDeltaFactorZeroEquiv (δ : K) :
    LieModule.deltaDerivationSubmodule K (L 0) (V 0) δ ⊗[K]
      (LieModule.maxTrivSubmodule K (∀ j : Fin m, L j.succ)
        (LieModule.IterExtTensor K (fun j : Fin m ↦ V j.succ))).toSubmodule ≃ₗ[K]
      LieModule.IterExtTensor K (derDeltaFactor K L V δ 0) :=
  TensorProduct.congr (derDeltaFactorSelfEquiv K L V δ 0).symm
    ((iterExtTensorMaxTrivEquiv K (fun j : Fin m ↦ L j.succ) (fun j : Fin m ↦ V j.succ)).trans
      (iterExtTensorCongr K _ _ fun j : Fin m ↦ (ULift.moduleEquiv (R := K)).trans
        (derDeltaFactorNeEquiv K L V δ (Fin.succ_ne_zero j)).symm))

private noncomputable def derDeltaFactorSuccEquiv (δ : K) (i : Fin m) :
    (LieModule.maxTrivSubmodule K (L 0) (V 0)).toSubmodule ⊗[K]
      LieModule.IterExtTensor K
        (derDeltaFactor K (fun j : Fin m ↦ L j.succ) (fun j : Fin m ↦ V j.succ) δ i) ≃ₗ[K]
      LieModule.IterExtTensor K (derDeltaFactor K L V δ i.succ) :=
  TensorProduct.congr (derDeltaFactorNeEquiv K L V δ (Fin.succ_ne_zero i).symm).symm
    (iterExtTensorCongr K _ _ fun j : Fin m ↦ by
      by_cases hji : j = i
      · subst hji
        exact (derDeltaFactorSelfEquiv K (fun k : Fin m ↦ L k.succ) (fun k : Fin m ↦ V k.succ)
          δ j).trans (derDeltaFactorSelfEquiv K L V δ j.succ).symm
      · exact (derDeltaFactorNeEquiv K (fun k : Fin m ↦ L k.succ) (fun k : Fin m ↦ V k.succ)
          δ hji).trans (derDeltaFactorNeEquiv K L V δ fun h ↦ hji (Fin.succ_injective _ h)).symm)
end FactorSteps

/-- **Lemma 3 (`\label{lemma-n}`, `n`-fold finite product case)**: for `m : ℕ`, perfect Lie
`K`-algebras `L : Fin m → Type v`, finite-dimensional `L i`-modules `V : Fin m → Type w`, and
`δ ≠ 1`, `Der_δ(∀ i, L i, IterExtTensor K V)` is `K`-linearly equivalent to the direct sum over
`i : Fin m` of the tensor products where factor `i` is `Der_δ(L i, V i)` and factors `j ≠ i`
are `V j^{L j}`. -/
noncomputable def derDeltaIterExtTensorPiEquiv (K : Type u) [Field K] :
    ∀ {m : ℕ} (L : Fin m → Type v) [∀ j, LieRing (L j)] [∀ j, LieAlgebra K (L j)]
      (V : Fin m → Type w) [∀ j, AddCommGroup (V j)] [∀ j, Module K (V j)]
      [∀ j, LieRingModule (L j) (V j)] [∀ j, LieModule K (L j) (V j)]
      [∀ j, FiniteDimensional K (V j)] (_hL : ∀ j, LieAlgebra.derivedSeries K (L j) 1 = ⊤)
      {δ : K} (_hδ : δ ≠ 1),
      LieModule.deltaDerivationSubmodule K (∀ j, L j) (LieModule.IterExtTensor K V) δ ≃ₗ[K]
        ⨁ i : Fin m, LieModule.IterExtTensor K (derDeltaFactor K L V δ i)
  | 0, L, _, _, V, _, _, _, _, _, _, δ, _ => by
    have _ : Subsingleton (LieModule.deltaDerivationSubmodule K (∀ j : Fin 0, L j)
        (LieModule.IterExtTensor K V) δ) :=
      ⟨fun _ _ ↦ Subtype.ext (LinearMap.ext fun x ↦ by
        rw [Subsingleton.elim x 0, map_zero, map_zero])⟩
    exact subsingletonLinearEquiv K _ _
  | m + 1, L, _, _, V, _, _, _, _, _, hL, δ, hδ => by
    let L' := fun j : Fin m ↦ L j.succ; let V' := fun j : Fin m ↦ V j.succ
    let eL := LieEquiv.piFinSucc K L
    let eV := LieModule.IterExtTensor.equivSucc (R := K) (L := L) V
    let step1 := LieModule.deltaDerivationSubmoduleCongr eL
      ((eV.toLinearEquiv).trans (LieModule.Pullback.equiv eL.toLieHom)) (fun x t ↦ by
        change LieModule.Pullback.equiv eL.toLieHom (eV.toLieModuleHom ⁅x, t⁆) = _
        rw [eV.toLieModuleHom.map_lie, LieModule.Pullback.equiv_lie]; rfl) δ
    let step2 := derDeltaExtTensorProdEquiv K (L 0) (∀ j : Fin m, L' j)
      (V 0) (LieModule.IterExtTensor K V') (hL 0)
      (LieAlgebra.derivedSeries_one_eq_top_pi fun j ↦ hL j.succ) hδ
    let M₀ := (LieModule.maxTrivSubmodule K (L 0) (V 0)).toSubmodule
    let step3Right :
        M₀ ⊗[K] (⨁ i : Fin m, LieModule.IterExtTensor K (derDeltaFactor K L' V' δ i)) ≃ₗ[K]
          ⨁ i : Fin m, LieModule.IterExtTensor K (derDeltaFactor K L V δ i.succ) :=
      (TensorProduct.congr (LinearEquiv.refl K M₀)
        (DirectSum.linearEquivFunOnFintype K (Fin m) _)).trans
        ((TensorProduct.piRight K K M₀ _).trans
          ((LinearEquiv.piCongrRight fun i ↦ derDeltaFactorSuccEquiv K L V δ i).trans
            (DirectSum.linearEquivFunOnFintype K (Fin m) _).symm))
    let step3 := (derDeltaFactorZeroEquiv K L V δ).prodCongr
      ((TensorProduct.congr (LinearEquiv.refl K M₀)
        (derDeltaIterExtTensorPiEquiv K L' V' (fun j ↦ hL j.succ) hδ)).trans step3Right)
    let step4 :=
      ((LinearEquiv.prodCongr
        (LinearEquiv.refl K (LieModule.IterExtTensor K (derDeltaFactor K L V δ 0)))
        (DirectSum.linearEquivFunOnFintype K (Fin m)
          fun i ↦ LieModule.IterExtTensor K (derDeltaFactor K L V δ i.succ))).trans
        (Fin.consLinearEquiv K
          fun i : Fin (m + 1) ↦ LieModule.IterExtTensor K (derDeltaFactor K L V δ i))).trans
        (DirectSum.linearEquivFunOnFintype K (Fin (m + 1))
          fun i ↦ LieModule.IterExtTensor K (derDeltaFactor K L V δ i)).symm
    exact step1.trans (step2.trans (step3.trans step4))

end FinitePi
end Lemma3

/-! ### Lemma 4: Tensor products of irreducible modules -/
section Lemma4

universe u v w

attribute [local instance] instAddCommGroupIterExtTensor instModuleIterExtTensor

private lemma subsingleton_iterExtTensor_of_exists (K : Type u) [Field K] :
    ∀ {m : ℕ} (F : Fin m → Type w) [∀ j, AddCommGroup (F j)] [∀ j, Module K (F j)],
      (∃ j : Fin m, Subsingleton (F j)) → Subsingleton (LieModule.IterExtTensor K F)
  | 0, _, _, _, ⟨j, _⟩ => Fin.elim0 j
  | _ + 1, F, _, _, ⟨j, _⟩ => by induction j using Fin.cases with
    | zero => exact subsingleton_tensorProduct_left K (F 0) _
    | succ j' =>
      exact @subsingleton_tensorProduct_right K (F 0) (LieModule.IterExtTensor K fun k ↦ F k.succ)
        _ _ _ _ _ (subsingleton_iterExtTensor_of_exists K (fun k ↦ F k.succ) ⟨j', inferInstance⟩)

private noncomputable def linearEquivSelfOfFinrankEqOne {K M : Type*} [Field K]
    [AddCommGroup M] [Module K M] (hdim : Module.finrank K M = 1) : M ≃ₗ[K] K :=
  let ex := finrank_eq_one_iff'.mp hdim
  (LinearEquiv.ofBijective
    { toFun := fun c : K ↦ c • ex.choose, map_add' := fun a b ↦ add_smul a b ex.choose,
      map_smul' := fun r a ↦ mul_smul r a ex.choose }
    ⟨fun _ _ h ↦ smul_left_injective K ex.choose_spec.1 h, ex.choose_spec.2⟩).symm

private noncomputable def iterExtTensorSingleEquiv (K : Type u) [Field K] :
    ∀ {m : ℕ} (F : Fin m → Type w) [∀ j, AddCommGroup (F j)] [∀ j, Module K (F j)] (k : Fin m),
      (∀ j : Fin m, j ≠ k → Module.finrank K (F j) = 1) → (LieModule.IterExtTensor K F ≃ₗ[K] F k)
  | 0, _, _, _, k, _ => Fin.elim0 k
  | m + 1, F, _, _, k, hdim => by induction k using Fin.cases with
    | zero =>
      have hfin_rest :
          Module.finrank K (LieModule.IterExtTensor K (fun j : Fin m ↦ F j.succ)) = 1 := by
        rw [LieModule.IterExtTensor.finrank]
        exact Finset.prod_eq_one fun j _ ↦ hdim j.succ (Fin.succ_ne_zero j)
      exact (TensorProduct.congr (LinearEquiv.refl K (F 0))
        (linearEquivSelfOfFinrankEqOne hfin_rest)).trans (TensorProduct.rid K (F 0))
    | succ k' =>
      have hfin0 : Module.finrank K (F 0) = 1 := hdim 0 (Fin.succ_ne_zero k').symm
      exact (TensorProduct.congr (linearEquivSelfOfFinrankEqOne hfin0)
        (iterExtTensorSingleEquiv K (fun j : Fin m ↦ F j.succ) k' fun j hjk ↦
          hdim j.succ fun h ↦ hjk (Fin.succ_injective _ h))).trans (TensorProduct.lid K (F k'.succ))

private lemma maxTrivSubmodule_eq_bot_of_isIrreducible_of_not_isTrivial
    {K L V : Type*} [Field K] [LieRing L] [LieAlgebra K L] [AddCommGroup V] [Module K V]
    [LieRingModule L V] [LieModule K L V] [LieModule.IsIrreducible K L V]
    (hnt : ¬ LieModule.IsTrivial L V) : LieModule.maxTrivSubmodule K L V = ⊥ :=
  (IsSimpleOrder.eq_bot_or_eq_top (LieModule.maxTrivSubmodule K L V)).resolve_right fun htop ↦
    hnt ⟨fun x v ↦ (LieModule.mem_maxTrivSubmodule K L V v).mp (htop ▸ LieSubmodule.mem_top v) x⟩

private lemma subsingleton_submodule_of_eq_bot {R M : Type*} [Ring R] [AddCommMonoid M]
    [Module R M] {N : Submodule R M} (hN : N = ⊥) : Subsingleton N :=
  ⟨fun ⟨_, hx⟩ ⟨_, hy⟩ ↦
    Subtype.ext (by rw [hN, Submodule.mem_bot] at hx hy; exact hx.trans hy.symm)⟩

private lemma eq_bot_of_directSum_subsingleton {K : Type u} [Field K] {m : ℕ}
    {L : Fin m → Type v} [∀ j, LieRing (L j)] [∀ j, LieAlgebra K (L j)]
    {V : Fin m → Type w} [∀ j, AddCommGroup (V j)] [∀ j, Module K (V j)]
    [∀ j, LieRingModule (L j) (V j)] [∀ j, LieModule K (L j) (V j)] {δ : K}
    (e : LieModule.deltaDerivationSubmodule K (∀ j, L j) (LieModule.IterExtTensor K V) δ ≃ₗ[K]
      ⨁ i : Fin m, LieModule.IterExtTensor K (derDeltaFactor K L V δ i))
    (hsub : ∀ i : Fin m, Subsingleton (LieModule.IterExtTensor K (derDeltaFactor K L V δ i))) :
    LieModule.deltaDerivationSubmodule K (∀ j, L j) (LieModule.IterExtTensor K V) δ = ⊥ := by
  have hds : Subsingleton (⨁ i : Fin m, LieModule.IterExtTensor K (derDeltaFactor K L V δ i)) :=
    ⟨fun _ _ ↦ DirectSum.ext fun i ↦ @Subsingleton.elim _ (hsub i) _ _⟩
  exact eq_bot_iff.mpr fun D hD ↦ (Submodule.mem_bot K).mpr
    (congrArg Subtype.val (@Subsingleton.elim _ e.toEquiv.subsingleton ⟨D, hD⟩ 0))

section IrreduciblePi
variable (K : Type u) [Field K] [IsAlgClosed K] {m : ℕ}
  (L : Fin m → Type v) [∀ j, LieRing (L j)] [∀ j, LieAlgebra K (L j)]
  (V : Fin m → Type w) [∀ j, AddCommGroup (V j)] [∀ j, Module K (V j)]
  [∀ j, LieRingModule (L j) (V j)] [∀ j, LieModule K (L j) (V j)]
  [∀ j, FiniteDimensional K (V j)] [∀ j, LieModule.IsIrreducible K (L j) (V j)]
  (hL : ∀ j, LieAlgebra.derivedSeries K (L j) 1 = ⊤) {δ : K} (hδ : δ ≠ 1)

include hL hδ

omit [IsAlgClosed K] [∀ j, LieModule.IsIrreducible K (L j) (V j)] in
/-- **Lemma 4 (`\label{lemma-4}`, part (i)(a))**: if every irreducible factor `V i` is a trivial
`L i`-module, then `Der_δ(∀ i, L i, IterExtTensor K V) = ⊥` for all `δ ≠ 1`. -/
theorem derDeltaIterExtTensorPi_eq_bot_of_all_trivial
    (htriv : ∀ j : Fin m, LieModule.IsTrivial (L j) (V j)) :
    LieModule.deltaDerivationSubmodule K (∀ j, L j) (LieModule.IterExtTensor K V) δ = ⊥ :=
  eq_bot_of_directSum_subsingleton (derDeltaIterExtTensorPiEquiv K L V hL hδ) fun i ↦
    subsingleton_iterExtTensor_of_exists K (derDeltaFactor K L V δ i) ⟨i, by
      have _ := htriv i
      have _ := subsingleton_submodule_of_eq_bot
        ((Submodule.eq_bot_iff (LieModule.deltaDerivationSubmodule K (L i) (V i) δ)).mpr
          fun D hD ↦ (LieModule.mem_deltaDerivationSubmodule_iff.mp
            hD).eq_zero_of_isTrivial_of_derivedSeries_eq_top (hL i))
      exact (derDeltaFactorSelfEquiv K L V δ i).toEquiv.subsingleton⟩

omit [IsAlgClosed K] in
/-- **Lemma 4 (`\label{lemma-4}`, part (i)(b))**: if at least two distinct irreducible factors
`V i` and `V j` (`i ≠ j`) are nontrivial, then `Der_δ(∀ i, L i, IterExtTensor K V) = ⊥` for all
`δ ≠ 1`. -/
theorem derDeltaIterExtTensorPi_eq_bot_of_two_nontrivial
    (htwo : ∃ i j : Fin m, i ≠ j ∧
      ¬ LieModule.IsTrivial (L i) (V i) ∧ ¬ LieModule.IsTrivial (L j) (V j)) :
    LieModule.deltaDerivationSubmodule K (∀ j, L j) (LieModule.IterExtTensor K V) δ = ⊥ := by
  obtain ⟨i₁, i₂, hne12, hnt1, hnt2⟩ := htwo
  refine eq_bot_of_directSum_subsingleton (derDeltaIterExtTensorPiEquiv K L V hL hδ) fun i ↦ ?_
  have ⟨j, hji, hntj⟩ : ∃ j : Fin m, j ≠ i ∧ ¬ LieModule.IsTrivial (L j) (V j) :=
    if hi1 : i₁ = i then ⟨i₂, fun h ↦ hne12 (hi1.trans h.symm), hnt2⟩ else ⟨i₁, hi1, hnt1⟩
  refine subsingleton_iterExtTensor_of_exists K (derDeltaFactor K L V δ i) ⟨j, ?_⟩
  have _ := subsingleton_submodule_of_eq_bot (congrArg LieSubmodule.toSubmodule
    (maxTrivSubmodule_eq_bot_of_isIrreducible_of_not_isTrivial (K := K) hntj))
  exact (derDeltaFactorNeEquiv K L V δ hji).toEquiv.subsingleton

/-- **Lemma 4 (`\label{lemma-4}`, part (ii))**: if a unique irreducible factor `V k` is nontrivial
while `V j` is trivial for every `j ≠ k`, then `Der_δ(∀ i, L i, IterExtTensor K V)` is
`K`-linearly equivalent to `Der_δ(L k, V k)` for all `δ ≠ 1`. -/
noncomputable def derDeltaIterExtTensorPiEquivSingle (k : Fin m)
    (hnt : ¬ LieModule.IsTrivial (L k) (V k))
    (htriv : ∀ j : Fin m, j ≠ k → LieModule.IsTrivial (L j) (V j)) :
    LieModule.deltaDerivationSubmodule K (∀ j, L j) (LieModule.IterExtTensor K V) δ ≃ₗ[K]
      LieModule.deltaDerivationSubmodule K (L k) (V k) δ := by
  have _ := subsingleton_submodule_of_eq_bot (congrArg LieSubmodule.toSubmodule
    (maxTrivSubmodule_eq_bot_of_isIrreducible_of_not_isTrivial (K := K) hnt))
  have hds_sub_other : ∀ i : Fin m, i ≠ k →
      ∀ z : LieModule.IterExtTensor K (derDeltaFactor K L V δ i), z = 0 := fun i hik z ↦
    @Subsingleton.elim _ (subsingleton_iterExtTensor_of_exists K (derDeltaFactor K L V δ i) ⟨k,
      (derDeltaFactorNeEquiv K L V δ hik.symm).toEquiv.subsingleton⟩) z 0
  let e2 :
      (⨁ i : Fin m, LieModule.IterExtTensor K (derDeltaFactor K L V δ i)) ≃ₗ[K]
        LieModule.IterExtTensor K (derDeltaFactor K L V δ k) :=
    LinearEquiv.ofLinearMap
      (DirectSum.toModule K (Fin m) _ fun i ↦
        if hik : i = k then by subst hik; exact LinearMap.id else 0)
      (DirectSum.lof K (Fin m) (fun i ↦ LieModule.IterExtTensor K (derDeltaFactor K L V δ i)) k)
      (LinearMap.ext fun _ ↦ by simp)
      (DirectSum.linearMap_ext K fun i ↦ LinearMap.ext fun z ↦ by
        by_cases hik : i = k; · subst hik; simp
        · simp [hds_sub_other i hik z])
  let e3 := iterExtTensorSingleEquiv K (derDeltaFactor K L V δ k) k fun j hjk ↦ by
    have _ := htriv j hjk
    have htop : (LieModule.maxTrivSubmodule K (L j) (V j)).toSubmodule = ⊤ :=
      congrArg LieSubmodule.toSubmodule (eq_top_iff.mpr fun v _ ↦
        (LieModule.mem_maxTrivSubmodule K (L j) (V j) v).mpr
          fun x ↦ LieModule.IsTrivial.trivial x v)
    rw [(derDeltaFactorNeEquiv K L V δ hjk).finrank_eq, htop, finrank_top]
    exact LieModule.finrank_eq_one_of_isIrreducible_of_isTrivial (K := K) (L := L j) (V := V j)
  exact (derDeltaIterExtTensorPiEquiv K L V hL hδ).trans
    (e2.trans (e3.trans (derDeltaFactorSelfEquiv K L V δ k)))

end IrreduciblePi
end Lemma4

/-! ### Lemmas 5, 6, 7 -/
section Lemmas567

/-- The weight-`α` homogeneous `δ`-derivation submodule `Der_δ^α(L, V)` consisting of
`δ`-derivations mapping `ℒ β` into `ℳ (β - α)` for every `β : G` (Lemma 5). -/
abbrev derDeltaGradedWeightSubmodule {G R L V : Type*} [AddCommGroup G] [CommRing R]
    [LieRing L] [LieAlgebra R L] [AddCommGroup V] [Module R V] [LieRingModule L V]
    [LieModule R L V] (ℒ : G → Submodule R L) (ℳ : G → Submodule R V) (δ : R) (α : G) :
    Submodule R (LieModule.deltaDerivationSubmodule R L V δ) :=
  LieModule.homogeneousDeltaDerivationSubmodule R L V ℒ ℳ δ (-α)

/-- **Lemma 5**: for a finite-dimensional `G`-graded Lie algebra
`L = ⨁_{α ∈ G} ℒ α` and a `G`-graded `L`-module `V = ⨁_{α ∈ G} ℳ α`, the space `Der_δ(L, V)` is
the internal direct sum of its weight subspaces `Der_δ^α(L, V)`. -/
theorem derDeltaGradedIsInternal {G R L V : Type*} [AddCommGroup G] [DecidableEq G] [CommRing R]
    [LieRing L] [LieAlgebra R L] [AddCommGroup V] [Module R V] [LieRingModule L V]
    [LieModule R L V] (ℒ : G → Submodule R L) (ℳ : G → Submodule R V) [GradedLieAlgebra ℒ]
    [DirectSum.Decomposition ℳ] [GradedLieModule ℒ ℳ] [Module.Finite R L] (δ : R) :
    DirectSum.IsInternal fun α : G ↦ derDeltaGradedWeightSubmodule ℒ ℳ δ α :=
  LieModule.isInternal_homogeneousDeltaDerivationSubmodule_neg R L V ℒ ℳ δ

/-- **Lemma 6**: if `L` is a simple Lie algebra, `V` is an irreducible
`L`-module, and `D : L →ₗ[K] V` is a nonzero linear map satisfying `D ⁅x, y⁆ = ⁅x, D y⁆` for all
`x, y : L`, then `V` is isomorphic to the adjoint module `L`. -/
theorem nonempty_lieModuleEquiv_adjoint_of_half_der {K L V : Type*} [Field K] [LieRing L]
    [LieAlgebra K L] [LieAlgebra.IsSimple K L] [AddCommGroup V] [Module K V] [LieRingModule L V]
    [LieModule.IsIrreducible K L V] {D : L →ₗ[K] V}
    (hD : ∀ x y : L, D ⁅x, y⁆ = ⁅x, D y⁆) (hDne : D ≠ 0) : Nonempty (L ≃ₗ⁅K,L⁆ V) :=
  LieModule.nonempty_lieModuleEquiv_adjoint_of_map_lie_eq hD hDne

/-- **Lemma 7**: for an abelian Lie algebra `H` over an algebraically
closed field `K`, a finite-dimensional semisimple `H`-module `V`, and `δ ≠ 0`, every
`δ`-derivation `D : H →ₗ[K] V` decomposes as `D x = φ x + ⁅x, v⁆` for some linear map
`φ : H →ₗ[K] V^H` and some `v : V`. -/
theorem exists_add_inner_abelian_semisimple {K H V : Type*} [Field K] [IsAlgClosed K] [LieRing H]
    [LieAlgebra K H] [IsLieAbelian H] [AddCommGroup V] [Module K V] [LieRingModule H V]
    [LieModule K H V] [FiniteDimensional K V] [ComplementedLattice (LieSubmodule K H V)]
    {δ : K} (hδ : δ ≠ 0) {D : H →ₗ[K] V} (hD : LieModule.IsDeltaDerivation δ D) :
    ∃ (φ : H →ₗ[K] LieModule.maxTrivSubmodule K H V) (v : V), ∀ x : H, D x = (φ x : V) + ⁅x, v⁆ :=
  hD.exists_add_inner_of_isLieAbelian_of_complementedLattice hδ
end Lemmas567

/-! ### Lemma 8: Root-vanishing characterization of `sl₂` -/
section Lemma8

private lemma eq_zero_of_forall_rootSpace_eq_zero {K g V : Type*} [Field K] [CharZero K]
    [LieRing g] [LieAlgebra K g] [FiniteDimensional K g] [LieAlgebra.IsKilling K g]
    {H : LieSubalgebra K g} [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H g]
    [AddCommGroup V] [Module K V] [LieRingModule g V]
    {δ : K} {D : g →ₗ[K] V} (hD : LieModule.IsDeltaDerivation δ D)
    (hroot : ∀ γ : H.root, ∀ e ∈ LieAlgebra.rootSpace H γ.1, D e = 0) : D = 0 := by
  have hcoroot : ∀ γ : H.root,
      D (LieAlgebra.IsKilling.coroot (γ : LieModule.Weight K H g) : g) = 0 := fun γ ↦ by
    obtain ⟨_, eγ, fγ, t, heγ, hfγ⟩ :=
      LieAlgebra.IsKilling.exists_isSl2Triple_of_weight_isNonZero (H.isNonZero_coe_root γ)
    obtain rfl := t.h_eq_coroot (H.isNonZero_coe_root γ) heγ hfγ
    rw [← t.lie_e_f, hD eγ fγ, hroot γ eγ heγ, hroot (-γ) fγ hfγ, lie_zero, lie_zero, sub_self,
      smul_zero]
  have hH : ∀ h : H, D (h : g) = 0 := fun h ↦ by
    have hh : h ∈ Submodule.span K (Set.range (LieAlgebra.IsKilling.rootSystem H).coroot) :=
      (RootPairing.IsRootSystem.span_coroot_eq_top (P := LieAlgebra.IsKilling.rootSystem H)) ▸
        Submodule.mem_top
    induction hh using Submodule.span_induction with
    | mem _ hx => obtain ⟨γ, rfl⟩ := hx; exact hcoroot γ
    | zero => simp
    | add _ _ _ _ ha hb => rw [Submodule.coe_add, map_add, ha, hb, add_zero]
    | smul _ _ _ ha => rw [Submodule.coe_smul_of_tower, map_smul, ha, smul_zero]
  have hker :
      (⨆ χ : LieModule.Weight K H g, (LieAlgebra.rootSpace H χ).toSubmodule) ≤ LinearMap.ker D :=
    iSup_le fun χ x hx ↦ by
      rw [LinearMap.mem_ker]; by_cases hχ : χ.IsNonZero
      · exact hroot ⟨χ, by simpa [LieSubalgebra.root] using hχ⟩ x hx
      · have hxH : x ∈ H.toSubmodule := by
          rw [← TauCeti.toSubmodule_rootSpace_eq_of_isZero (not_not.mp hχ)]; exact hx
        exact hH ⟨x, hxH⟩
  rw [LieSubmodule.iSup_toSubmodule_eq_top.mpr (LieModule.iSup_genWeightSpace_eq_top' K H g),
    top_le_iff] at hker; exact LinearMap.ker_eq_top.mp hker

/-- **Lemma 8**: let `g` be a finite-dimensional simple Lie algebra over a
characteristic-zero field `K` with splitting Cartan subalgebra `H`, let `V` be an irreducible
`g`-module, and let `D : g →ₗ[K] V` be a nonzero `δ`-derivation. If there exist `v ≠ 0` in `V`
and a root `β : H.root` such that `⁅e, v⁆ = 0` and `D e = 0` for every root vector
`e ∈ rootSpace H α.1` with `α ≠ β`, then `g` is isomorphic to `sl (Fin 2) K`. -/
theorem nonempty_lieEquiv_slFinTwo_of_root_vanishing {K g V : Type*}
    [Field K] [CharZero K] [LieRing g] [LieAlgebra K g]
    [FiniteDimensional K g] [LieAlgebra.IsSimple K g] (H : LieSubalgebra K g)
    [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H g] [AddCommGroup V] [Module K V]
    [LieRingModule g V] [LieModule K g V] [LieModule.IsIrreducible K g V]
    {δ : K} {D : g →ₗ[K] V} (hD : LieModule.IsDeltaDerivation δ D) (hDne : D ≠ 0)
    (v : V) (hv : v ≠ 0) (β : H.root)
    (hv_root : ∀ α : H.root, α ≠ β → ∀ e ∈ LieAlgebra.rootSpace H α.1, ⁅e, v⁆ = 0)
    (hD_root : ∀ α : H.root, α ≠ β → ∀ e ∈ LieAlgebra.rootSpace H α.1, D e = 0) :
    Nonempty (g ≃ₗ⁅K⁆ LieAlgebra.SpecialLinear.sl (Fin 2) K) := by
  classical
  have _ : LieAlgebra.IsKilling K g := inferInstance
  have hv_beta : ¬ ∀ e ∈ LieAlgebra.rootSpace H β.1, ⁅e, v⁆ = 0 := fun hall_beta ↦ by
    have hinner0 := eq_zero_of_forall_rootSpace_eq_zero (H := H)
      (LieModule.isDeltaDerivation_one_innerDeltaDerivation v) fun γ e he ↦
      if hγβ : γ = β then by subst hγβ; exact hall_beta e he else hv_root γ hγβ e he
    have hmax : LieModule.maxTrivSubmodule K g V = ⊤ :=
      (IsSimpleOrder.eq_bot_or_eq_top (LieModule.maxTrivSubmodule K g V)).resolve_left fun hbot ↦
        hv ((LieSubmodule.mem_bot _).mp (hbot ▸
          (LieModule.mem_maxTrivSubmodule K g V v).mpr fun x ↦ LinearMap.congr_fun hinner0 x))
    have htriv : LieModule.IsTrivial g V :=
      ⟨fun x w ↦ (LieModule.mem_maxTrivSubmodule K g V w).mp (hmax ▸ LieSubmodule.mem_top w) x⟩
    exact hDne (hD.eq_zero_of_isTrivial_of_derivedSeries_eq_top
      (LieAlgebra.derivedSeries_one_eq_top_of_isSimple K g))
  by_contra hnot; rw [not_nonempty_iff] at hnot
  obtain ⟨α, α', hαβ, hα'β, _, hlie⟩ :=
    LieAlgebra.IsKilling.exists_rootSpace_lie_ne_zero_of_two_le_finrank_cartan (H := H)
      (LieAlgebra.IsKilling.two_le_finrank_cartan_of_isEmpty_lieEquiv_slFinTwo (H := H) hnot) β
  obtain ⟨e₁, he₁, he₁0⟩ : ∃ e₁ ∈ LieAlgebra.rootSpace H α.1, e₁ ≠ 0 := by
    by_contra h; push Not at h; exact α.1.genWeightSpace_ne_bot g (eq_bot_iff.mpr h)
  obtain ⟨e₂, he₂, he₂0⟩ : ∃ e₂ ∈ LieAlgebra.rootSpace H α'.1, e₂ ≠ 0 := by
    by_contra h; push Not at h; exact α'.1.genWeightSpace_ne_bot g (eq_bot_iff.mpr h)
  obtain ⟨hbr_mem, hbr_ne⟩ := hlie he₁ he₁0 he₂ he₂0
  have hDbr : D ⁅e₁, e₂⁆ = 0 := by
    rw [hD e₁ e₂, hD_root α hαβ e₁ he₁, hD_root α' hα'β e₂ he₂, lie_zero, lie_zero, sub_self,
      smul_zero]
  have hspan_beta : (LieAlgebra.rootSpace H β.1).toSubmodule = K ∙ ⁅e₁, e₂⁆ :=
    LieAlgebra.IsKilling.toSubmodule_rootSpace_eq_span β.1 (H.isNonZero_coe_root β)
      ⁅e₁, e₂⁆ hbr_ne hbr_mem
  have hD_beta : ∀ e ∈ LieAlgebra.rootSpace H β.1, D e = 0 := fun e he ↦ by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (show e ∈ K ∙ ⁅e₁, e₂⁆ from hspan_beta ▸ he)
    rw [map_smul, hDbr, smul_zero]
  exact hDne (eq_zero_of_forall_rootSpace_eq_zero (H := H) hD fun γ e he ↦
    if hγβ : γ = β then by subst hγβ; exact hD_beta e he else hD_root γ hγβ e he)
end Lemma8
end Papers.arxiv_2211_06645
