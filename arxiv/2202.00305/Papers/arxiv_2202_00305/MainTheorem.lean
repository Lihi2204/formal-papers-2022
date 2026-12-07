module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Papers.arxiv_2202_00305.AdjointCase
public import Papers.arxiv_2202_00305.NonAdjointCase
public import Papers.arxiv_2202_00305.Structure

import Mathlib.Algebra.Lie.CartanCriterion
import Mathlib.Algebra.Lie.DirectSum
import Mathlib.Algebra.Lie.Killing
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Main Theorem: Local Derivations on Semisimple Right Leibniz Algebras

This module completes the formalization of Ivan Kaygorodov, Karimbergen Kudaybergenov, and
Inomjon Yuldashev, *Local derivations of semisimple Leibniz algebras* (`arXiv:2202.00305v2`):

- The finite product decomposition of any finite-dimensional semisimple right Leibniz algebra into
  indecomposable semisimple summands (`\eqref{semisimplest}`, proved in
  `exists_pi_ideal_indecomposable_equiv_of_isSemisimple` and
  `exists_pi_semiDirect_indecomposable_equiv_of_isSemisimple`).
- **Theorem 2.1**: over any algebraically closed field `K` of
  characteristic zero (and in particular over `ℂ`), every local derivation on a finite-dimensional
  semisimple right Leibniz algebra `A` (including arbitrary `SemiDirect K S (∀ k, V k)` with mixed
  adjoint and non-adjoint irreducible summands and arbitrary semisimple `S`) is a global right
  Leibniz derivation.

All declarations in this module use only standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `Papers.arxiv_2202_00305.isIndecomposable_of_equiv`,
  `Papers.arxiv_2202_00305.isSemisimple_prod_iff`: invariance of indecomposability under
  equivalence and binary-product characterization of semisimplicity.
* `Papers.arxiv_2202_00305.exists_pi_ideal_indecomposable_equiv_of_isSemisimple`,
  `Papers.arxiv_2202_00305.exists_pi_semiDirect_indecomposable_equiv_of_isSemisimple`:
  indecomposable semisimple direct-product decomposition (`\eqref{semisimplest}`).
* `Papers.arxiv_2202_00305.exists_derivation_of_isLocalDerivation_semiDirect_pi`: Theorem 2.1
  for arbitrary finite families of nontrivial irreducible `S`-modules `V : κ → Type*` over any
  semisimple `S`.
* `Papers.arxiv_2202_00305.exists_derivation_of_isLocalDerivation_of_isSemisimple`,
  `Papers.arxiv_2202_00305.not_isProperLocalDerivation_of_isSemisimple`,
  `Papers.arxiv_2202_00305.exists_derivation_of_isLocalDerivation_complex`,
  `Papers.arxiv_2202_00305.exists_derivation_of_isLocalDerivation_semiDirect_complex`,
  `Papers.arxiv_2202_00305.derivationSubmodule`,
  `Papers.arxiv_2202_00305.localDerivationSubmodule_eq_derivationSubmodule_of_isSemisimple`:
  full Theorem 2.1 over `K` and over `ℂ`.

## Source correspondence

- `959-Kaygorodov_Kudaybergenov_Yuldashev.tex`, lines 128–136
  (`\eqref{semisimplest}`): `exists_pi_ideal_indecomposable_equiv_of_isSemisimple`,
  `exists_pi_semiDirect_indecomposable_equiv_of_isSemisimple`.
- Lines 173–175 & 539–558 (Theorem 2.1, ):
  `exists_derivation_of_isLocalDerivation_semiDirect_pi`,
  `exists_derivation_of_isLocalDerivation_of_isSemisimple`,
  `not_isProperLocalDerivation_of_isSemisimple`,
  `exists_derivation_of_isLocalDerivation_complex`,
  `exists_derivation_of_isLocalDerivation_semiDirect_complex`,
  `localDerivationSubmodule_eq_derivationSubmodule_of_isSemisimple`.
-/

public section

namespace Papers.arxiv_2202_00305

open RightLeibnizAlgebra LieAlgebra LieModule
open scoped Papers.arxiv_2202_00305

/-! ### Indecomposable direct-product decomposition (`\eqref{semisimplest}`) -/

section IndecomposableDecomposition

private local instance instFiniteDimensionalRightLeibnizIdeal {K A : Type*} [Field K]
    [RightLeibnizRing A] [RightLeibnizAlgebra K A] [FiniteDimensional K A]
    (I : RightLeibnizIdeal K A) : FiniteDimensional K ↥I :=
  inferInstanceAs (FiniteDimensional K ↥I.toSubmodule)

private lemma isCompl_map_linearEquiv {R M₁ M₂ : Type*} [CommRing R]
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    (e : M₁ ≃ₗ[R] M₂) {p q : Submodule R M₁} (h : IsCompl p q) :
    IsCompl (p.map e.toLinearMap) (q.map e.toLinearMap) := by
  refine ⟨Submodule.disjoint_def.mpr fun _ ⟨a, ha, hae⟩ ⟨b, hb, hbe⟩ ↦ ?_,
    codisjoint_iff.mpr (Submodule.eq_top_iff'.mpr fun y ↦ ?_)⟩
  · have hab : a = b := e.injective (hae.trans hbe.symm)
    rw [← hae, Submodule.disjoint_def.mp h.disjoint a ha (hab ▸ hb), map_zero]
  · obtain ⟨a, ha, b, hb, hab⟩ :=
      Submodule.mem_sup.mp (h.codisjoint.eq_top ▸ Submodule.mem_top (x := e.symm y))
    exact Submodule.mem_sup.mpr ⟨e a, ⟨a, ha, rfl⟩, e b, ⟨b, hb, rfl⟩,
      by rw [← map_add, hab, e.apply_symm_apply]⟩

private lemma isDecomposable_of_equiv {R A B : Type*} [CommRing R]
    [RightLeibnizRing A] [RightLeibnizAlgebra R A]
    [RightLeibnizRing B] [RightLeibnizAlgebra R B]
    (e : RightLeibnizEquiv R A B) (hA : IsDecomposable R A) : IsDecomposable R B := by
  obtain ⟨I₁, I₂, hI₁, hI₂, hcompl⟩ := hA
  let J₁ : RightLeibnizIdeal R B := I₁.comap e.symm.toRightLeibnizHom
  let J₂ : RightLeibnizIdeal R B := I₂.comap e.symm.toRightLeibnizHom
  have hmap₁ : J₁.toSubmodule = I₁.toSubmodule.map e.toLinearEquiv.toLinearMap := by
    ext y
    simp only [J₁, RightLeibnizIdeal.comap_toSubmodule, Submodule.mem_comap,
      RightLeibnizEquiv.coe_toLinearEquiv, Submodule.mem_map, LinearEquiv.coe_coe]
    exact ⟨fun hy ↦ ⟨e.symm y, hy, e.apply_symm_apply y⟩,
      fun ⟨x, hx, hxy⟩ ↦ by subst hxy; simpa using hx⟩
  have hmap₂ : J₂.toSubmodule = I₂.toSubmodule.map e.toLinearEquiv.toLinearMap := by
    ext y
    simp only [J₂, RightLeibnizIdeal.comap_toSubmodule, Submodule.mem_comap,
      RightLeibnizEquiv.coe_toLinearEquiv, Submodule.mem_map, LinearEquiv.coe_coe]
    exact ⟨fun hy ↦ ⟨e.symm y, hy, e.apply_symm_apply y⟩,
      fun ⟨x, hx, hxy⟩ ↦ by subst hxy; simpa using hx⟩
  refine ⟨J₁, J₂, ?_, ?_, ?_⟩
  · intro hbot
    apply hI₁
    ext x
    have hmem : e x ∈ J₁ ↔ e x ∈ (⊥ : RightLeibnizIdeal R B) := by rw [hbot]
    simpa [J₁, RightLeibnizIdeal.mem_comap] using hmem
  · intro hbot
    apply hI₂
    ext x
    have hmem : e x ∈ J₂ ↔ e x ∈ (⊥ : RightLeibnizIdeal R B) := by rw [hbot]
    simpa [J₂, RightLeibnizIdeal.mem_comap] using hmem
  · rw [hmap₁, hmap₂]
    exact isCompl_map_linearEquiv e.toLinearEquiv hcompl

/-- Indecomposability of right Leibniz algebras is preserved by `RightLeibnizEquiv`. -/
theorem isIndecomposable_of_equiv {R A B : Type*} [CommRing R]
    [RightLeibnizRing A] [RightLeibnizAlgebra R A]
    [RightLeibnizRing B] [RightLeibnizAlgebra R B]
    (e : RightLeibnizEquiv R A B) (hA : IsIndecomposable R A) : IsIndecomposable R B := by
  refine ⟨?_, fun hdec ↦ hA.2 (isDecomposable_of_equiv e.symm hdec)⟩
  obtain ⟨x, y, hxy⟩ := hA.1.exists_pair_ne
  exact ⟨⟨e x, e y, fun h ↦ hxy (e.injective h)⟩⟩

private lemma map_mem_leibnizKernel {R A B : Type*} [CommRing R]
    [RightLeibnizRing A] [RightLeibnizAlgebra R A]
    [RightLeibnizRing B] [RightLeibnizAlgebra R B]
    (f : RightLeibnizHom R A B) {x : A} (hx : x ∈ leibnizKernel R A) :
    f x ∈ leibnizKernel R B := by
  rw [leibnizKernel_def] at hx ⊢
  induction hx using Submodule.span_induction with
  | mem _ hy =>
    obtain ⟨y, rfl⟩ := hy
    rw [f.map_lie]
    exact Submodule.subset_span ⟨f y, rfl⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add u v _ _ hu hv => rw [map_add]; exact Submodule.add_mem _ hu hv
  | smul r u _ hu => rw [map_smul]; exact Submodule.smul_mem _ r hu

private noncomputable def liezationProdEquiv {R A₁ A₂ : Type*} [CommRing R]
    [RightLeibnizRing A₁] [RightLeibnizAlgebra R A₁]
    [RightLeibnizRing A₂] [RightLeibnizAlgebra R A₂] :
    Liezation R (A₁ × A₂) ≃ₗ⁅R⁆ Liezation R A₁ × Liezation R A₂ :=
  let φ : Liezation R (A₁ × A₂) →ₗ⁅R⁆ Liezation R A₁ × Liezation R A₂ :=
    liftLiezation (RightLeibnizHom.prod
      ((mkLiezation R A₁).comp (RightLeibnizHom.fst R A₁ A₂))
      ((mkLiezation R A₂).comp (RightLeibnizHom.snd R A₁ A₂)))
  LieEquiv.ofBijective φ
    ⟨by
      rw [← LieHom.ker_eq_bot, LieSubmodule.eq_bot_iff]
      intro q hq
      obtain ⟨⟨a₁, a₂⟩, rfl⟩ := mkLiezation_surjective q
      have hφ : φ (mkLiezation R (A₁ × A₂) (a₁, a₂)) =
          (mkLiezation R A₁ a₁, mkLiezation R A₂ a₂) :=
        liftLiezation_mkLiezation _ _
      have hq' : φ (mkLiezation R (A₁ × A₂) (a₁, a₂)) = 0 := LieHom.mem_ker.mp hq
      rw [hφ] at hq'
      have hq₁ : mkLiezation R A₁ a₁ = 0 := congrArg Prod.fst hq'
      have hq₂ : mkLiezation R A₂ a₂ = 0 := congrArg Prod.snd hq'
      rw [mkLiezation_eq_zero_iff] at hq₁ hq₂ ⊢
      have h1 : (a₁, (0 : A₂)) ∈ leibnizKernel R (A₁ × A₂) :=
        map_mem_leibnizKernel (RightLeibnizHom.inl R A₁ A₂) hq₁
      have h2 : ((0 : A₁), a₂) ∈ leibnizKernel R (A₁ × A₂) :=
        map_mem_leibnizKernel (RightLeibnizHom.inr R A₁ A₂) hq₂
      have hsum : (a₁, a₂) = (a₁, (0 : A₂)) + ((0 : A₁), a₂) := by ext <;> simp
      rw [hsum]
      exact Submodule.add_mem _ h1 h2,
     fun ⟨q₁, q₂⟩ ↦ by
      obtain ⟨a₁, rfl⟩ := mkLiezation_surjective q₁
      obtain ⟨a₂, rfl⟩ := mkLiezation_surjective q₂
      exact ⟨mkLiezation R (A₁ × A₂) (a₁, a₂), liftLiezation_mkLiezation _ _⟩⟩

private lemma isKilling_of_hasTrivialRadical {K L : Type*} [Field K] [CharZero K]
    [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
    (h : LieAlgebra.HasTrivialRadical K L) : LieAlgebra.IsKilling K L := by
  let _ := h
  exact inferInstance

/-- A binary product `A₁ × A₂` of finite-dimensional right Leibniz algebras over a
characteristic-zero field is semisimple if and only if both `A₁` and `A₂` are semisimple. -/
theorem isSemisimple_prod_iff {K A₁ A₂ : Type*} [Field K] [CharZero K]
    [RightLeibnizRing A₁] [RightLeibnizAlgebra K A₁] [FiniteDimensional K A₁]
    [RightLeibnizRing A₂] [RightLeibnizAlgebra K A₂] [FiniteDimensional K A₂] :
    IsSemisimple K (A₁ × A₂) ↔ IsSemisimple K A₁ ∧ IsSemisimple K A₂ := by
  let L₁ := Liezation K A₁
  let L₂ := Liezation K A₂
  have htriv :
      LieAlgebra.HasTrivialRadical K (L₁ × L₂) ↔
        LieAlgebra.HasTrivialRadical K L₁ ∧ LieAlgebra.HasTrivialRadical K L₂ := by
    rw [LieAlgebra.hasTrivialRadical_iff_no_abelian_ideals,
      LieAlgebra.hasTrivialRadical_iff_no_abelian_ideals,
      LieAlgebra.hasTrivialRadical_iff_no_abelian_ideals]
    constructor
    · intro h
      refine ⟨fun I hI ↦ ?_, fun I hI ↦ ?_⟩
      · let I' : LieIdeal K (L₁ × L₂) :=
          { toSubmodule :=
              { carrier := {p | p.1 ∈ I ∧ p.2 = 0}
                add_mem' := fun ⟨ha1, ha2⟩ ⟨hb1, hb2⟩ ↦
                  ⟨I.add_mem ha1 hb1, by simp [ha2, hb2]⟩
                zero_mem' := ⟨I.zero_mem, rfl⟩
                smul_mem' := fun r _ ⟨ha1, ha2⟩ ↦ ⟨I.smul_mem r ha1, by simp [ha2]⟩ }
            lie_mem := fun {x _} ⟨ha1, ha2⟩ ↦ ⟨I.lie_mem ha1, by simp [ha2]⟩ }
        have hI' : IsLieAbelian I' :=
          ⟨fun ⟨a, ha1, ha2⟩ ⟨b, hb1, hb2⟩ ↦ Subtype.ext (Prod.ext
            (congrArg Subtype.val (trivial_lie_zero I I ⟨a.1, ha1⟩ ⟨b.1, hb1⟩))
            (by change ⁅a.2, b.2⁆ = 0; simp [ha2, hb2]))⟩
        have hbot := h I' hI'
        rw [eq_bot_iff]
        intro x hx
        have hmem : (x, (0 : L₂)) ∈ I' := ⟨hx, rfl⟩
        rw [hbot, LieSubmodule.mem_bot] at hmem
        exact congrArg Prod.fst hmem
      · let I' : LieIdeal K (L₁ × L₂) :=
          { toSubmodule :=
              { carrier := {p | p.1 = 0 ∧ p.2 ∈ I}
                add_mem' := fun ⟨ha1, ha2⟩ ⟨hb1, hb2⟩ ↦
                  ⟨by simp [ha1, hb1], I.add_mem ha2 hb2⟩
                zero_mem' := ⟨rfl, I.zero_mem⟩
                smul_mem' := fun r _ ⟨ha1, ha2⟩ ↦ ⟨by simp [ha1], I.smul_mem r ha2⟩ }
            lie_mem := fun {x _} ⟨ha1, ha2⟩ ↦ ⟨by simp [ha1], I.lie_mem ha2⟩ }
        have hI' : IsLieAbelian I' :=
          ⟨fun ⟨a, ha1, ha2⟩ ⟨b, hb1, hb2⟩ ↦ Subtype.ext (Prod.ext
            (by change ⁅a.1, b.1⁆ = 0; simp [ha1, hb1])
            (congrArg Subtype.val (trivial_lie_zero I I ⟨a.2, ha2⟩ ⟨b.2, hb2⟩)))⟩
        have hbot := h I' hI'
        rw [eq_bot_iff]
        intro x hx
        have hmem : ((0 : L₁), x) ∈ I' := ⟨rfl, hx⟩
        rw [hbot, LieSubmodule.mem_bot] at hmem
        exact congrArg Prod.snd hmem
    · rintro ⟨h1, h2⟩ I hI
      let I₁ : LieIdeal K L₁ :=
        { toSubmodule := I.toSubmodule.map (LinearMap.fst K L₁ L₂)
          lie_mem := fun {x y} ⟨p, hp, hpx⟩ ↦ by
            refine ⟨⁅(x, (0 : L₂)), p⁆, I.lie_mem hp, ?_⟩
            simpa using congrArg (fun u ↦ ⁅x, u⁆) hpx }
      let I₂ : LieIdeal K L₂ :=
        { toSubmodule := I.toSubmodule.map (LinearMap.snd K L₁ L₂)
          lie_mem := fun {x y} ⟨p, hp, hpx⟩ ↦ by
            refine ⟨⁅((0 : L₁), x), p⁆, I.lie_mem hp, ?_⟩
            simpa using congrArg (fun u ↦ ⁅x, u⁆) hpx }
      have hI₁ : IsLieAbelian I₁ :=
        ⟨fun ⟨x₁, p, hp, hpx⟩ ⟨y₁, q, hq, hqy⟩ ↦ Subtype.ext <| by
          have htr := trivial_lie_zero I I ⟨p, hp⟩ ⟨q, hq⟩
          have hpq : ⁅p.1, q.1⁆ = 0 := congrArg (fun u : I ↦ (u : L₁ × L₂).1) htr
          change ⁅x₁, y₁⁆ = 0
          rw [← hpx, ← hqy]
          exact hpq⟩
      have hI₂ : IsLieAbelian I₂ :=
        ⟨fun ⟨x₂, p, hp, hpx⟩ ⟨y₂, q, hq, hqy⟩ ↦ Subtype.ext <| by
          have htr := trivial_lie_zero I I ⟨p, hp⟩ ⟨q, hq⟩
          have hpq : ⁅p.2, q.2⁆ = 0 := congrArg (fun u : I ↦ (u : L₁ × L₂).2) htr
          change ⁅x₂, y₂⁆ = 0
          rw [← hpx, ← hqy]
          exact hpq⟩
      have hb₁ := h1 I₁ hI₁
      have hb₂ := h2 I₂ hI₂
      rw [eq_bot_iff]
      rintro ⟨x₁, x₂⟩ hx
      have hx₁ : x₁ ∈ I₁ := ⟨(x₁, x₂), hx, rfl⟩
      have hx₂ : x₂ ∈ I₂ := ⟨(x₁, x₂), hx, rfl⟩
      rw [hb₁, LieSubmodule.mem_bot] at hx₁
      rw [hb₂, LieSubmodule.mem_bot] at hx₂
      exact Prod.ext hx₁ hx₂
  rw [isSemisimple_iff, isSemisimple_iff, isSemisimple_iff]
  constructor
  · intro hprod
    let _ := hprod
    have hkill : LieAlgebra.IsKilling K (L₁ × L₂) :=
      LieAlgebra.isKilling_of_equiv (liezationProdEquiv (R := K) (A₁ := A₁) (A₂ := A₂))
    have htr : LieAlgebra.HasTrivialRadical K (L₁ × L₂) := inferInstance
    obtain ⟨ht1, ht2⟩ := htriv.mp htr
    have _ := isKilling_of_hasTrivialRadical ht1
    have _ := isKilling_of_hasTrivialRadical ht2
    exact ⟨inferInstance, inferInstance⟩
  · rintro ⟨hs1, hs2⟩
    let _ := hs1
    let _ := hs2
    have htr : LieAlgebra.HasTrivialRadical K (L₁ × L₂) :=
      htriv.mpr ⟨inferInstance, inferInstance⟩
    have _ : LieAlgebra.IsKilling K (L₁ × L₂) := isKilling_of_hasTrivialRadical htr
    have _ : LieAlgebra.IsKilling K (Liezation K (A₁ × A₂)) :=
      LieAlgebra.isKilling_of_equiv (liezationProdEquiv (R := K) (A₁ := A₁) (A₂ := A₂)).symm
    exact inferInstance

private noncomputable def idealProdEquivOfIsCompl {R A : Type*} [CommRing R]
    [RightLeibnizRing A] [RightLeibnizAlgebra R A]
    {I₁ I₂ : RightLeibnizIdeal R A} (hcompl : IsCompl I₁.toSubmodule I₂.toSubmodule) :
    RightLeibnizEquiv R (↥I₁ × ↥I₂) A :=
  let f : RightLeibnizHom R (↥I₁ × ↥I₂) A :=
    { toFun := fun p ↦ (p.1 : A) + (p.2 : A)
      map_add' := fun p q ↦ by
        change (p.1.1 + q.1.1) + (p.2.1 + q.2.1) = (p.1.1 + p.2.1) + (q.1.1 + q.2.1)
        abel
      map_smul' := fun r p ↦ by
        change r • p.1.1 + r • p.2.1 = r • (p.1.1 + p.2.1)
        rw [smul_add]
      map_lie' := fun p q ↦ by
        have h12 : ⁅(p.1 : A), (q.2 : A)⁆ = 0 := by
          have hmem : ⁅(p.1 : A), (q.2 : A)⁆ ∈ I₁.toSubmodule ⊓ I₂.toSubmodule :=
            ⟨I₁.lie_mem_left p.1.2, I₂.lie_mem_right q.2.2⟩
          rw [hcompl.disjoint.eq_bot, Submodule.mem_bot] at hmem
          exact hmem
        have h21 : ⁅(p.2 : A), (q.1 : A)⁆ = 0 := by
          have hmem : ⁅(p.2 : A), (q.1 : A)⁆ ∈ I₁.toSubmodule ⊓ I₂.toSubmodule :=
            ⟨I₁.lie_mem_right q.1.2, I₂.lie_mem_left p.2.2⟩
          rw [hcompl.disjoint.eq_bot, Submodule.mem_bot] at hmem
          exact hmem
        change ⁅(p.1 : A), (q.1 : A)⁆ + ⁅(p.2 : A), (q.2 : A)⁆ =
          ⁅(p.1 : A) + (p.2 : A), (q.1 : A) + (q.2 : A)⁆
        rw [RightLeibnizRing.add_lie, RightLeibnizRing.lie_add, RightLeibnizRing.lie_add,
          h12, h21, add_zero, zero_add] }
  RightLeibnizEquiv.ofBijective f
    ⟨fun ⟨u₁, u₂⟩ ⟨v₁, v₂⟩ h ↦ by
      have h' : (u₁ : A) + (u₂ : A) = (v₁ : A) + (v₂ : A) := h
      have hdiff : ((u₁ : A) - (v₁ : A)) = -((u₂ : A) - (v₂ : A)) := by
        apply eq_neg_iff_add_eq_zero.mpr
        rw [show ((u₁ : A) - (v₁ : A)) + ((u₂ : A) - (v₂ : A)) =
          ((u₁ : A) + (u₂ : A)) - ((v₁ : A) + (v₂ : A)) by abel, h', sub_self]
      have hbot : (u₁ : A) - (v₁ : A) ∈ I₁.toSubmodule ⊓ I₂.toSubmodule :=
        ⟨I₁.toSubmodule.sub_mem u₁.2 v₁.2,
          hdiff ▸ I₂.toSubmodule.neg_mem (I₂.toSubmodule.sub_mem u₂.2 v₂.2)⟩
      rw [hcompl.disjoint.eq_bot, Submodule.mem_bot] at hbot
      have heq₁ : u₁ = v₁ := Subtype.ext (sub_eq_zero.mp hbot)
      have heq₂ : u₂ = v₂ := Subtype.ext (sub_eq_zero.mp (neg_eq_zero.mp (by rw [← hdiff, hbot])))
      exact Prod.ext heq₁ heq₂,
     fun x ↦ by
      obtain ⟨a, ha, b, hb, hab⟩ :=
        Submodule.mem_sup.mp (hcompl.codisjoint.eq_top ▸ Submodule.mem_top (x := x))
      exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), hab⟩⟩

private lemma finset_sum_lie_rightLeibniz {A ι : Type*} [RightLeibnizRing A]
    (s : Finset ι) (f : ι → A) (y : A) :
    ⁅∑ i ∈ s, f i, y⁆ = ∑ i ∈ s, ⁅f i, y⁆ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [RightLeibnizRing.zero_lie]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, RightLeibnizRing.add_lie, ih, Finset.sum_insert ha]

private lemma finset_lie_sum_rightLeibniz {A ι : Type*} [RightLeibnizRing A]
    (s : Finset ι) (x : A) (f : ι → A) :
    ⁅x, ∑ i ∈ s, f i⁆ = ∑ i ∈ s, ⁅x, f i⁆ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [RightLeibnizRing.lie_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, RightLeibnizRing.lie_add, ih, Finset.sum_insert ha]

private noncomputable def piIdealEquivOfIsInternal {R A : Type*} [CommRing R]
    [RightLeibnizRing A] [RightLeibnizAlgebra R A] {n : ℕ} (L : Fin n → RightLeibnizIdeal R A)
    (hInt : DirectSum.IsInternal (fun i ↦ (L i).toSubmodule)) :
    RightLeibnizEquiv R (∀ i, ↥(L i)) A :=
  let eLin : (∀ i, ↥(L i)) ≃ₗ[R] A :=
    (DirectSum.linearEquivFunOnFintype R (Fin n) (fun i ↦ ↥(L i))).symm.trans
      (LinearEquiv.ofBijective (DirectSum.coeLinearMap (fun i ↦ (L i).toSubmodule)) hInt)
  have heLin_apply : ∀ u : ∀ i, ↥(L i), eLin u = ∑ i : Fin n, (u i : A) := fun u ↦ by
    change DirectSum.coeLinearMap (fun i ↦ (L i).toSubmodule)
      ((DirectSum.linearEquivFunOnFintype R (Fin n) (fun i ↦ ↥(L i))).symm u) =
      ∑ i : Fin n, (u i : A)
    have hsum : (DirectSum.linearEquivFunOnFintype R (Fin n) (fun i ↦ ↥(L i))).symm u =
        ∑ i : Fin n, DirectSum.of (fun j ↦ ↥((L j).toSubmodule)) i (u i) := by
      apply (DirectSum.linearEquivFunOnFintype R (Fin n) (fun i ↦ ↥(L i))).injective
      rw [LinearEquiv.apply_symm_apply, map_sum]
      funext i
      rw [Finset.sum_apply, Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp [DirectSum.of_apply, hji]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    rw [hsum, map_sum]
    simp
  { toLinearEquiv := eLin
    map_lie' := fun u v ↦ by
      change eLin ⁅u, v⁆ = ⁅eLin u, eLin v⁆
      rw [heLin_apply, heLin_apply, heLin_apply]
      have hlie_sum :
          ⁅∑ i : Fin n, (u i : A), ∑ j : Fin n, (v j : A)⁆ =
            ∑ i : Fin n, ∑ j : Fin n, ⁅(u i : A), (v j : A)⁆ := by
        rw [finset_sum_lie_rightLeibniz]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [finset_lie_sum_rightLeibniz]
      rw [hlie_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · rfl
      · intro j _ hji
        have hdisj : Disjoint (L i).toSubmodule (L j).toSubmodule :=
          hInt.submodule_iSupIndep.pairwiseDisjoint hji.symm
        have hmem : ⁅(u i : A), (v j : A)⁆ ∈ (L i).toSubmodule ⊓ (L j).toSubmodule :=
          ⟨(L i).lie_mem_left (u i).2, (L j).lie_mem_right (v j).2⟩
        rw [hdisj.eq_bot, Submodule.mem_bot] at hmem
        exact hmem
      · intro hi
        exact absurd (Finset.mem_univ i) hi }

private def idealOfComplement {R A : Type*} [CommRing R]
    [RightLeibnizRing A] [RightLeibnizAlgebra R A]
    {I₁ I₂ : RightLeibnizIdeal R A} (hcompl : IsCompl I₁.toSubmodule I₂.toSubmodule)
    (J : RightLeibnizIdeal R ↥I₁) : RightLeibnizIdeal R A where
  toSubmodule := J.toSubmodule.map I₁.incl.toLinearMap
  lie_mem_left' {x y} hx := by
    obtain ⟨x', hx', hxx'⟩ := hx
    obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ :=
      Submodule.mem_sup.mp (hcompl.codisjoint.eq_top ▸ Submodule.mem_top (x := y))
    have hx₂ : ⁅(x' : A), y₂⁆ = 0 := by
      have hmem : ⁅(x' : A), y₂⁆ ∈ I₁.toSubmodule ⊓ I₂.toSubmodule :=
        ⟨I₁.lie_mem_left x'.2, I₂.lie_mem_right hy₂⟩
      rw [hcompl.disjoint.eq_bot, Submodule.mem_bot] at hmem
      exact hmem
    refine ⟨⁅x', (⟨y₁, hy₁⟩ : ↥I₁)⁆, J.lie_mem_left hx', ?_⟩
    rw [← hxx']
    change ⁅(x' : A), y₁⁆ = ⁅(x' : A), y₁ + y₂⁆
    rw [RightLeibnizRing.lie_add, hx₂, add_zero]
  lie_mem_right' {x y} hy := by
    obtain ⟨y', hy', hyy'⟩ := hy
    obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ :=
      Submodule.mem_sup.mp (hcompl.codisjoint.eq_top ▸ Submodule.mem_top (x := x))
    have hx₂y : ⁅x₂, (y' : A)⁆ = 0 := by
      have hmem : ⁅x₂, (y' : A)⁆ ∈ I₁.toSubmodule ⊓ I₂.toSubmodule :=
        ⟨I₁.lie_mem_right y'.2, I₂.lie_mem_left hx₂⟩
      rw [hcompl.disjoint.eq_bot, Submodule.mem_bot] at hmem
      exact hmem
    refine ⟨⁅(⟨x₁, hx₁⟩ : ↥I₁), y'⁆, J.lie_mem_right hy', ?_⟩
    rw [← hyy']
    change ⁅x₁, (y' : A)⁆ = ⁅x₁ + x₂, (y' : A)⁆
    rw [RightLeibnizRing.add_lie, hx₂y, add_zero]

private noncomputable def equivIdealOfComplement {R A : Type*} [CommRing R]
    [RightLeibnizRing A] [RightLeibnizAlgebra R A]
    {I₁ I₂ : RightLeibnizIdeal R A} (hcompl : IsCompl I₁.toSubmodule I₂.toSubmodule)
    (J : RightLeibnizIdeal R ↥I₁) :
    RightLeibnizEquiv R ↥J ↥(idealOfComplement hcompl J) :=
  let g : RightLeibnizHom R ↥J ↥(idealOfComplement hcompl J) :=
    { toFun := fun x ↦ ⟨(x.1 : A), x.1, x.2, rfl⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      map_lie' := fun _ _ ↦ rfl }
  RightLeibnizEquiv.ofBijective g
    ⟨fun x y h ↦ Subtype.ext (Subtype.ext
        (congrArg (fun u : ↥(idealOfComplement hcompl J) ↦ (u : A)) h)),
     fun y ↦ by
       obtain ⟨x', hx', hxy⟩ := y.2
       exact ⟨⟨x', hx'⟩, Subtype.ext hxy⟩⟩

private lemma iSup_idealOfComplement_eq {R A : Type*} [CommRing R]
    [RightLeibnizRing A] [RightLeibnizAlgebra R A]
    {I₁ I₂ : RightLeibnizIdeal R A} (hcompl : IsCompl I₁.toSubmodule I₂.toSubmodule)
    {n : ℕ} (J : Fin n → RightLeibnizIdeal R ↥I₁)
    (hInt : DirectSum.IsInternal (fun i ↦ (J i).toSubmodule)) :
    (⨆ i : Fin n, (idealOfComplement hcompl (J i)).toSubmodule) = I₁.toSubmodule := by
  change (⨆ i : Fin n, (J i).toSubmodule.map I₁.incl.toLinearMap) = I₁.toSubmodule
  rw [← Submodule.map_iSup, hInt.submodule_iSup_eq_top, Submodule.map_top]
  ext x
  exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ y.2, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩

private lemma isInternal_addCases_idealOfComplement {R A : Type*} [CommRing R]
    [RightLeibnizRing A] [RightLeibnizAlgebra R A]
    {I₁ I₂ : RightLeibnizIdeal R A} (hcompl : IsCompl I₁.toSubmodule I₂.toSubmodule)
    {n₁ n₂ : ℕ} (J₁ : Fin n₁ → RightLeibnizIdeal R ↥I₁) (J₂ : Fin n₂ → RightLeibnizIdeal R ↥I₂)
    (hInt₁ : DirectSum.IsInternal (fun i ↦ (J₁ i).toSubmodule))
    (hInt₂ : DirectSum.IsInternal (fun j ↦ (J₂ j).toSubmodule)) :
    DirectSum.IsInternal (fun k ↦ (Fin.addCases (motive := fun _ ↦ RightLeibnizIdeal R A)
      (fun i ↦ idealOfComplement hcompl (J₁ i))
      (fun j ↦ idealOfComplement hcompl.symm (J₂ j)) k).toSubmodule) := by
  let L₁ : Fin n₁ → RightLeibnizIdeal R A := fun i ↦ idealOfComplement hcompl (J₁ i)
  let L₂ : Fin n₂ → RightLeibnizIdeal R A := fun j ↦ idealOfComplement hcompl.symm (J₂ j)
  let L : Fin (n₁ + n₂) → RightLeibnizIdeal R A :=
    Fin.addCases (motive := fun _ ↦ RightLeibnizIdeal R A) L₁ L₂
  change DirectSum.IsInternal (fun k ↦ (L k).toSubmodule)
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  have hsup1 : (⨆ i : Fin n₁, (L₁ i).toSubmodule) = I₁.toSubmodule :=
    iSup_idealOfComplement_eq hcompl J₁ hInt₁
  have hsup2 : (⨆ j : Fin n₂, (L₂ j).toSubmodule) = I₂.toSubmodule :=
    iSup_idealOfComplement_eq hcompl.symm J₂ hInt₂
  have hle1 : ∀ i : Fin n₁, (L₁ i).toSubmodule ≤ I₁.toSubmodule :=
    fun i ↦ hsup1 ▸ le_iSup (fun t ↦ (L₁ t).toSubmodule) i
  have hle2 : ∀ j : Fin n₂, (L₂ j).toSubmodule ≤ I₂.toSubmodule :=
    fun j ↦ hsup2 ▸ le_iSup (fun t ↦ (L₂ t).toSubmodule) j
  refine ⟨?_, ?_⟩
  · intro k
    induction k using Fin.addCases with
    | left i₀ =>
      have hbiSup_le : (⨆ (k') (_ : k' ≠ Fin.castAdd n₂ i₀), (L k').toSubmodule) ≤
          (⨆ (i) (_ : i ≠ i₀), (L₁ i).toSubmodule) ⊔ I₂.toSubmodule := by
        refine iSup₂_le fun k' hk' ↦ ?_
        induction k' using Fin.addCases with
        | left i =>
          have hii₀ : i ≠ i₀ := fun h ↦ hk' (by subst h; rfl)
          simp only [L, Fin.addCases_left]
          exact le_sup_of_le_left
            (le_trans (le_iSup (fun _ : i ≠ i₀ ↦ (L₁ i).toSubmodule) hii₀)
              (le_iSup (fun t ↦ ⨆ (_ : t ≠ i₀), (L₁ t).toSubmodule) i))
        | right j =>
          simp only [L, Fin.addCases_right]
          exact le_sup_of_le_right (hle2 j)
      refine Disjoint.mono_right hbiSup_le ?_
      simp only [L, Fin.addCases_left]
      rw [disjoint_iff, eq_bot_iff]
      rintro x ⟨hx_left, hx_right⟩
      obtain ⟨b, hb, c, hc, hbc⟩ := Submodule.mem_sup.mp hx_right
      have hble : b ∈ I₁.toSubmodule :=
        (iSup₂_le fun i _ ↦ hle1 i) hb
      have hdiff : x - b = c := by rw [← hbc]; abel
      have hc_bot : c ∈ I₁.toSubmodule ⊓ I₂.toSubmodule :=
        ⟨hdiff ▸ I₁.toSubmodule.sub_mem (hle1 i₀ hx_left) hble, hc⟩
      rw [hcompl.disjoint.eq_bot, Submodule.mem_bot] at hc_bot
      have hxb : x = b := by rw [← hbc, hc_bot, add_zero]
      have hb_map : b ∈ (⨆ (i) (_ : i ≠ i₀), (J₁ i).toSubmodule).map I₁.incl.toLinearMap := by
        have hsup_map :
            (⨆ (i) (_ : i ≠ i₀), (L₁ i).toSubmodule) =
              (⨆ (i) (_ : i ≠ i₀), (J₁ i).toSubmodule).map I₁.incl.toLinearMap := by
          simp only [L₁, idealOfComplement, Submodule.map_iSup]
        rwa [← hsup_map]
      obtain ⟨x₁, hx₁, rfl⟩ := hx_left
      obtain ⟨b₁, hb₁, hxb₁⟩ := hb_map
      have heq_sub : x₁ = b₁ := Subtype.ext (hxb.trans hxb₁.symm)
      have hx₁_bot : x₁ ∈ (J₁ i₀).toSubmodule ⊓ ⨆ (i) (_ : i ≠ i₀), (J₁ i).toSubmodule :=
        ⟨hx₁, heq_sub ▸ hb₁⟩
      rw [(hInt₁.submodule_iSupIndep i₀).eq_bot, Submodule.mem_bot] at hx₁_bot
      simp [hx₁_bot]
    | right j₀ =>
      have hbiSup_le : (⨆ (k') (_ : k' ≠ Fin.natAdd n₁ j₀), (L k').toSubmodule) ≤
          I₁.toSubmodule ⊔ (⨆ (j) (_ : j ≠ j₀), (L₂ j).toSubmodule) := by
        refine iSup₂_le fun k' hk' ↦ ?_
        induction k' using Fin.addCases with
        | left i =>
          simp only [L, Fin.addCases_left]
          exact le_sup_of_le_left (hle1 i)
        | right j =>
          have hjj₀ : j ≠ j₀ := fun h ↦ hk' (by subst h; rfl)
          simp only [L, Fin.addCases_right]
          exact le_sup_of_le_right
            (le_trans (le_iSup (fun _ : j ≠ j₀ ↦ (L₂ j).toSubmodule) hjj₀)
              (le_iSup (fun t ↦ ⨆ (_ : t ≠ j₀), (L₂ t).toSubmodule) j))
      refine Disjoint.mono_right hbiSup_le ?_
      simp only [L, Fin.addCases_right]
      rw [disjoint_iff, eq_bot_iff]
      rintro x ⟨hx_left, hx_right⟩
      obtain ⟨b, hb, c, hc, hbc⟩ := Submodule.mem_sup.mp hx_right
      have hcle : c ∈ I₂.toSubmodule :=
        (iSup₂_le fun j _ ↦ hle2 j) hc
      have hdiff : x - c = b := by rw [← hbc]; abel
      have hb_bot : b ∈ I₁.toSubmodule ⊓ I₂.toSubmodule :=
        ⟨hb, hdiff ▸ I₂.toSubmodule.sub_mem (hle2 j₀ hx_left) hcle⟩
      rw [hcompl.disjoint.eq_bot, Submodule.mem_bot] at hb_bot
      have hxc : x = c := by rw [← hbc, hb_bot, zero_add]
      have hc_map : c ∈ (⨆ (j) (_ : j ≠ j₀), (J₂ j).toSubmodule).map I₂.incl.toLinearMap := by
        have hsup_map :
            (⨆ (j) (_ : j ≠ j₀), (L₂ j).toSubmodule) =
              (⨆ (j) (_ : j ≠ j₀), (J₂ j).toSubmodule).map I₂.incl.toLinearMap := by
          simp only [L₂, idealOfComplement, Submodule.map_iSup]
        rwa [← hsup_map]
      obtain ⟨x₂, hx₂, rfl⟩ := hx_left
      obtain ⟨c₂, hc₂, hxc₂⟩ := hc_map
      have heq_sub : x₂ = c₂ := Subtype.ext (hxc.trans hxc₂.symm)
      have hx₂_bot : x₂ ∈ (J₂ j₀).toSubmodule ⊓ ⨆ (j) (_ : j ≠ j₀), (J₂ j).toSubmodule :=
        ⟨hx₂, heq_sub ▸ hc₂⟩
      rw [(hInt₂.submodule_iSupIndep j₀).eq_bot, Submodule.mem_bot] at hx₂_bot
      simp [hx₂_bot]
  · refine le_antisymm le_top ?_
    calc
      ⊤ = I₁.toSubmodule ⊔ I₂.toSubmodule := hcompl.sup_eq_top.symm
      _ = (⨆ i : Fin n₁, (L₁ i).toSubmodule) ⊔ (⨆ j : Fin n₂, (L₂ j).toSubmodule) := by
          rw [hsup1, hsup2]
      _ ≤ ⨆ k : Fin (n₁ + n₂), (L k).toSubmodule := by
          refine sup_le (iSup_le fun i ↦ ?_) (iSup_le fun j ↦ ?_)
          · simpa only [L, Fin.addCases_left] using
              le_iSup (fun k ↦ (L k).toSubmodule) (Fin.castAdd n₂ i)
          · simpa only [L, Fin.addCases_right] using
              le_iSup (fun k ↦ (L k).toSubmodule) (Fin.natAdd n₁ j)

private lemma exists_pi_ideal_indecomposable_aux {K : Type*} [Field K] [CharZero K] :
    ∀ (d : ℕ) (A : Type*) [RightLeibnizRing A] [RightLeibnizAlgebra K A] [FiniteDimensional K A],
      Module.finrank K A ≤ d → IsSemisimple K A →
      ∃ (n : ℕ) (L : Fin n → RightLeibnizIdeal K A),
        DirectSum.IsInternal (fun i ↦ (L i).toSubmodule) ∧
        (∀ i : Fin n, IsSemisimple K ↥(L i) ∧ IsIndecomposable K ↥(L i)) := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro A _ _ _ hfin hss
    by_cases hnt : Nontrivial A
    · by_cases hdec : IsDecomposable K A
      · obtain ⟨I₁, I₂, hI₁, hI₂, hcompl⟩ := hdec
        let eProd := idealProdEquivOfIsCompl hcompl
        have hssProd : IsSemisimple K (↥I₁ × ↥I₂) := isSemisimple_of_equiv eProd.symm hss
        obtain ⟨hss₁, hss₂⟩ := isSemisimple_prod_iff.mp hssProd
        have hnt₁ : Nontrivial ↥I₁ := by
          by_contra hsub
          apply hI₁
          rw [eq_bot_iff]
          intro x hx
          exact congrArg Subtype.val ((not_nontrivial_iff_subsingleton.mp hsub).elim ⟨x, hx⟩ 0)
        have hnt₂ : Nontrivial ↥I₂ := by
          by_contra hsub
          apply hI₂
          rw [eq_bot_iff]
          intro x hx
          exact congrArg Subtype.val ((not_nontrivial_iff_subsingleton.mp hsub).elim ⟨x, hx⟩ 0)
        have hfin_sum : Module.finrank K ↥I₁ + Module.finrank K ↥I₂ = Module.finrank K A :=
          Submodule.finrank_add_eq_of_isCompl hcompl
        have hpos₁ : 0 < Module.finrank K ↥I₁ := Module.finrank_pos
        have hpos₂ : 0 < Module.finrank K ↥I₂ := Module.finrank_pos
        have hlt₁ : Module.finrank K ↥I₁ < d := by omega
        have hlt₂ : Module.finrank K ↥I₂ < d := by omega
        obtain ⟨n₁, J₁, hInt₁, hProp₁⟩ := ih _ hlt₁ ↥I₁ le_rfl hss₁
        obtain ⟨n₂, J₂, hInt₂, hProp₂⟩ := ih _ hlt₂ ↥I₂ le_rfl hss₂
        let L₁ : Fin n₁ → RightLeibnizIdeal K A := fun i ↦ idealOfComplement hcompl (J₁ i)
        let L₂ : Fin n₂ → RightLeibnizIdeal K A := fun j ↦ idealOfComplement hcompl.symm (J₂ j)
        let L : Fin (n₁ + n₂) → RightLeibnizIdeal K A :=
          Fin.addCases (motive := fun _ ↦ RightLeibnizIdeal K A) L₁ L₂
        have hInt : DirectSum.IsInternal (fun k ↦ (L k).toSubmodule) :=
          isInternal_addCases_idealOfComplement hcompl J₁ J₂ hInt₁ hInt₂
        refine ⟨n₁ + n₂, L, hInt, ?_⟩
        intro k
        induction k using Fin.addCases with
        | left i =>
          have hL : idealOfComplement hcompl (J₁ i) = L (Fin.castAdd n₂ i) := by
            dsimp [L, L₁]
            rw [Fin.addCases_left]
          have e := equivIdealOfComplement hcompl (J₁ i)
          exact hL ▸ ⟨isSemisimple_of_equiv e (hProp₁ i).1,
            isIndecomposable_of_equiv e (hProp₁ i).2⟩
        | right j =>
          have hL : idealOfComplement hcompl.symm (J₂ j) = L (Fin.natAdd n₁ j) := by
            dsimp [L, L₂]
            rw [Fin.addCases_right]
          have e := equivIdealOfComplement hcompl.symm (J₂ j)
          exact hL ▸ ⟨isSemisimple_of_equiv e (hProp₂ j).1,
            isIndecomposable_of_equiv e (hProp₂ j).2⟩
      · refine ⟨1, fun _ ↦ ⊤, ?_, fun _ ↦ ?_⟩
        · rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
          refine ⟨fun i ↦ ?_, by simp⟩
          have hbot :
              (⨆ (j : Fin 1) (_ : j ≠ i), (⊤ : RightLeibnizIdeal K A).toSubmodule) = ⊥ := by
            simp only [iSup_eq_bot]
            intro j hij
            exact absurd (Subsingleton.elim j i) hij
          rw [hbot]
          exact disjoint_bot_right
        · let e : RightLeibnizEquiv K A ↥(⊤ : RightLeibnizIdeal K A) :=
            RightLeibnizEquiv.ofBijective
              { toFun := fun x ↦ ⟨x, trivial⟩
                map_add' := fun _ _ ↦ rfl
                map_smul' := fun _ _ ↦ rfl
                map_lie' := fun _ _ ↦ rfl }
              ⟨fun _ _ h ↦ congrArg Subtype.val h, fun x ↦ ⟨x.1, Subtype.ext rfl⟩⟩
          exact ⟨isSemisimple_of_equiv e hss, isIndecomposable_of_equiv e ⟨hnt, hdec⟩⟩
    · refine ⟨0, Fin.elim0, ?_, fun i ↦ Fin.elim0 i⟩
      rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
      refine ⟨fun i ↦ Fin.elim0 i, eq_top_iff.mpr fun a _ ↦ ?_⟩
      rw [(not_nontrivial_iff_subsingleton.mp hnt).elim a 0]
      exact zero_mem _

/-- Every finite-dimensional semisimple right Leibniz algebra `A` over a field of
characteristic zero decomposes internally into a finite direct product of indecomposable semisimple
ideals `L i`. -/
theorem exists_pi_ideal_indecomposable_equiv_of_isSemisimple
    {K A : Type*} [Field K] [CharZero K]
    [RightLeibnizRing A] [RightLeibnizAlgebra K A] [FiniteDimensional K A]
    (hss : IsSemisimple K A) :
    ∃ (n : ℕ) (L : Fin n → RightLeibnizIdeal K A),
      DirectSum.IsInternal (fun i ↦ (L i).toSubmodule) ∧
      (∀ i : Fin n, IsSemisimple K ↥(L i) ∧ IsIndecomposable K ↥(L i)) ∧
      Nonempty (RightLeibnizEquiv K (∀ i : Fin n, ↥(L i)) A) := by
  obtain ⟨n, L, hInt, hProp⟩ :=
    exists_pi_ideal_indecomposable_aux (Module.finrank K A) A le_rfl hss
  exact ⟨n, L, hInt, hProp, ⟨piIdealEquivOfIsInternal L hInt⟩⟩

/-- Every finite-dimensional semisimple right Leibniz algebra `A` over a field of
characteristic zero decomposes into a finite direct product of indecomposable semisimple
hemisemidirect products `SemiDirect K ↥Sᵢ (∀ k, N k)` with nontrivial irreducible
`↥Sᵢ`-modules `N k`. -/
theorem exists_pi_semiDirect_indecomposable_equiv_of_isSemisimple
    {K A : Type*} [Field K] [CharZero K]
    [RightLeibnizRing A] [RightLeibnizAlgebra K A] [FiniteDimensional K A]
    (hss : IsSemisimple K A) :
    ∃ (n : ℕ) (L : Fin n → RightLeibnizIdeal K A),
      DirectSum.IsInternal (fun i ↦ (L i).toSubmodule) ∧
      (∀ i : Fin n,
        IsSemisimple K ↥(L i) ∧ IsIndecomposable K ↥(L i) ∧
        ∃ (Sᵢ : RightLeibnizSubalgebra K ↥(L i))
          (hcompl : IsCompl (leibnizKernel K ↥(L i)) Sᵢ.toSubmodule) (m : ℕ),
          let _ := Sᵢ.toLieRingOfDisjoint hcompl.disjoint
          let _ := Sᵢ.toLieAlgebraOfDisjoint hcompl.disjoint
          let _ := Sᵢ.leibnizKernelLieRingModule hcompl.disjoint
          let _ := Sᵢ.leibnizKernelLieModule hcompl.disjoint
          ∃ (N : Fin m → LieSubmodule K ↥Sᵢ (leibnizKernel K ↥(L i))),
            LieAlgebra.IsSemisimple K ↥Sᵢ ∧
            DirectSum.IsInternal (fun k ↦ (N k).toSubmodule) ∧
            (∀ k, LieModule.IsIrreducible K ↥Sᵢ (N k)) ∧
            (∀ k, ¬ LieModule.IsTrivial ↥Sᵢ (N k)) ∧
            IsIndecomposable K (SemiDirect K ↥Sᵢ (∀ k, N k)) ∧
            IsSemisimple K (SemiDirect K ↥Sᵢ (∀ k, N k)) ∧
            Nonempty (RightLeibnizEquiv K (SemiDirect K ↥Sᵢ (∀ k, N k)) ↥(L i))) ∧
      Nonempty (RightLeibnizEquiv K (∀ i : Fin n, ↥(L i)) A) := by
  obtain ⟨n, L, hInt, hProp, ⟨eA⟩⟩ := exists_pi_ideal_indecomposable_equiv_of_isSemisimple hss
  refine ⟨n, L, hInt, fun i ↦ ?_, ⟨eA⟩⟩
  let _ : FiniteDimensional K ↥(L i) :=
    inferInstanceAs (FiniteDimensional K ↥(L i).toSubmodule)
  obtain ⟨hssi, hindeci⟩ := hProp i
  obtain ⟨Sᵢ, hcompl, m, N, hSss, hIntN, hIrr, hNtriv, ⟨eᵢ⟩⟩ :=
    exists_semiDirect_irreducible_equiv_of_isSemisimple hssi
  let _ := Sᵢ.toLieRingOfDisjoint hcompl.disjoint
  let _ := Sᵢ.toLieAlgebraOfDisjoint hcompl.disjoint
  let _ := Sᵢ.leibnizKernelLieRingModule hcompl.disjoint
  let _ := Sᵢ.leibnizKernelLieModule hcompl.disjoint
  exact ⟨hssi, hindeci, Sᵢ, hcompl, m, N, hSss, hIntN, hIrr, hNtriv,
    isIndecomposable_of_equiv eᵢ.symm hindeci, isSemisimple_of_equiv eᵢ.symm hssi, ⟨eᵢ⟩⟩

end IndecomposableDecomposition

/-! ### Main Theorem: all local derivations are derivations -/

section MainTheorem

/-- Over any algebraically closed field `K` of characteristic zero, every local derivation on
`SemiDirect K S (∀ k, V k)` (for any finite-dimensional semisimple Lie algebra `S` and any finite
family `V : κ → Type*` of nontrivial irreducible `S`-modules) is a global right Leibniz
derivation. -/
theorem exists_derivation_of_isLocalDerivation_semiDirect_pi
    {K S : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [LieRing S] [LieAlgebra K S] [FiniteDimensional K S] [LieAlgebra.IsSemisimple K S]
    {κ : Type*} [Finite κ] {V : κ → Type*}
    [∀ k, AddCommGroup (V k)] [∀ k, Module K (V k)]
    [∀ k, LieRingModule S (V k)] [∀ k, LieModule K S (V k)] [∀ k, FiniteDimensional K (V k)]
    (hIrr : ∀ k, LieModule.IsIrreducible K S (V k))
    (hNtriv : ∀ k, ¬ LieModule.IsTrivial S (V k))
    {Δ : SemiDirect K S (∀ k, V k) →ₗ[K] SemiDirect K S (∀ k, V k)}
    (hΔ : IsLocalDerivation K (SemiDirect K S (∀ k, V k)) Δ) :
    ∃ D : RightLeibnizDerivation K (SemiDirect K S (∀ k, V k)),
      (D : SemiDirect K S (∀ k, V k) →ₗ[K] SemiDirect K S (∀ k, V k)) = Δ := by
  classical
  let _ : Fintype κ := Fintype.ofFinite κ
  have hV : LieModule.maxTrivSubmodule K S (∀ k, V k) = ⊥ :=
    maxTrivSubmodule_pi_eq_bot hIrr hNtriv
  let Δ_S : S →ₗ[K] S :=
    { toFun := fun x ↦ (Δ ⟨x, 0⟩).fst
      map_add' := fun x y ↦ by
        have hadd : (⟨x + y, 0⟩ : SemiDirect K S (∀ k, V k)) = ⟨x, 0⟩ + ⟨y, 0⟩ := by
          ext <;> simp
        change (Δ ⟨x + y, 0⟩).fst = (Δ ⟨x, 0⟩).fst + (Δ ⟨y, 0⟩).fst
        rw [hadd, map_add, SemiDirect.add_fst]
      map_smul' := fun r x ↦ by
        have hsmul : (⟨r • x, 0⟩ : SemiDirect K S (∀ k, V k)) = r • ⟨x, 0⟩ := by
          ext <;> simp
        change (Δ ⟨r • x, 0⟩).fst = r • (Δ ⟨x, 0⟩).fst
        rw [hsmul, map_smul, SemiDirect.smul_fst] }
  have hΔ_S : LieDerivation.IsLocalDerivation Δ_S := by
    rw [LieDerivation.isLocalDerivation_iff]
    intro x
    obtain ⟨D, hD⟩ := hΔ ⟨x, 0⟩
    obtain ⟨a, _, _, rfl⟩ := exists_derivation_of_isSemisimple_semiDirect hV D
    refine ⟨LieDerivation.ad K S (-a), ?_⟩
    change (Δ ⟨x, 0⟩).fst = (LieDerivation.ad K S (-a) : S →ₗ[K] S) x
    rw [LieDerivation.coe_ad_apply_eq_ad_apply, LieAlgebra.ad_apply, neg_lie, lie_skew x a]
    have hfst := congrArg SemiDirect.fst hD
    simpa only [semiDirectDerivOfParts_fst] using hfst
  obtain ⟨a₀, ha₀⟩ := LieDerivation.IsLocalDerivation.exists_eq_ad_of_isSemisimple hΔ_S
  let a : S := -a₀
  have hΔ_fst_x : ∀ x : S, (Δ ⟨x, 0⟩).fst = ⁅x, a⁆ := fun x ↦ by
    have had : (LieDerivation.ad K S a₀ : S →ₗ[K] S) x = Δ_S x :=
      congrArg (fun f : S →ₗ[K] S ↦ f x) ha₀
    rw [LieDerivation.coe_ad_apply_eq_ad_apply, LieAlgebra.ad_apply] at had
    change ⁅a₀, x⁆ = (Δ ⟨x, 0⟩).fst at had
    rw [← had, ← lie_skew a₀ x, lie_neg]
  have hΔ_fst_v : ∀ v : ∀ k, V k, (Δ ⟨0, v⟩).fst = 0 := fun v ↦ by
    have hmem : (⟨0, v⟩ : SemiDirect K S (∀ k, V k)) ∈
        leibnizKernel K (SemiDirect K S (∀ k, V k)) := by
      rw [leibnizKernel_semiDirect_eq_range_inr hV]
      exact ⟨v, rfl⟩
    have hΔmem := hΔ.map_mem_leibnizKernel hmem
    rw [leibnizKernel_semiDirect_eq_range_inr hV] at hΔmem
    obtain ⟨w, hw⟩ := hΔmem
    exact congrArg SemiDirect.fst hw.symm
  let D_a : RightLeibnizDerivation K (SemiDirect K S (∀ k, V k)) :=
    rightMulDeriv K (SemiDirect K S (∀ k, V k)) ⟨a, 0⟩
  let Δ₁ : SemiDirect K S (∀ k, V k) →ₗ[K] SemiDirect K S (∀ k, V k) :=
    Δ - (D_a : SemiDirect K S (∀ k, V k) →ₗ[K] SemiDirect K S (∀ k, V k))
  have hΔ₁ : IsLocalDerivation K (SemiDirect K S (∀ k, V k)) Δ₁ := hΔ.sub_derivation D_a
  have hfst₁ : ∀ z, (Δ₁ z).fst = 0 := fun z ↦ by
    have hz : z = ⟨z.fst, 0⟩ + ⟨0, z.snd⟩ := by ext <;> simp
    change (Δ z).fst - ⁅z, (⟨a, 0⟩ : SemiDirect K S (∀ k, V k))⁆.fst = 0
    have h1 : (Δ z).fst = ⁅z.fst, a⁆ := by
      conv_lhs => rw [hz, map_add, SemiDirect.add_fst, hΔ_fst_v z.snd, add_zero, hΔ_fst_x z.fst]
    rw [h1, SemiDirect.bracket_fst, sub_self]
  obtain ⟨Θ, hΘ⟩ := exists_lieModuleHom_pi_of_vanish_fst hIrr hNtriv hΔ₁ hfst₁
  let θ₀ : S →ₗ⁅K,S⁆ (∀ k, V k) :=
    { toFun := fun x q ↦ Θ q x
      map_add' := fun x y ↦ funext fun q ↦ (Θ q).map_add x y
      map_smul' := fun r x ↦ funext fun q ↦ (Θ q).map_smul r x
      map_lie' := fun {x y} ↦ funext fun q ↦ (Θ q).map_lie x y }
  let D_θ : RightLeibnizDerivation K (SemiDirect K S (∀ k, V k)) :=
    semiDirectDerivOfParts (0 : S) θ₀ 0
  let Δ₂ : SemiDirect K S (∀ k, V k) →ₗ[K] SemiDirect K S (∀ k, V k) :=
    Δ₁ - (D_θ : SemiDirect K S (∀ k, V k) →ₗ[K] SemiDirect K S (∀ k, V k))
  have hΔ₂ : IsLocalDerivation K (SemiDirect K S (∀ k, V k)) Δ₂ := hΔ₁.sub_derivation D_θ
  have hfst₂ : ∀ z, (Δ₂ z).fst = 0 := fun z ↦ by
    change (Δ₁ z).fst - ⁅z.fst, (0 : S)⁆ = 0
    rw [hfst₁ z, lie_zero, sub_zero]
  have hinl₂ : ∀ x : S, Δ₂ ⟨x, 0⟩ = 0 := fun x ↦ by
    change Δ₁ ⟨x, 0⟩ - D_θ ⟨x, 0⟩ = 0
    rw [sub_eq_zero, hΘ x]
    ext q <;> simp [D_θ, θ₀]
  have hblk : ∀ p q : κ, ∃ π : V p →ₗ⁅K,S⁆ V q,
      ∀ v : V p, deltaProj Δ₂ p q ⟨0, v⟩ = π v := by
    intro p q
    by_cases hpq : p = q
    · subst hpq
      by_cases hex : ∃ θ_p : S →ₗ⁅K,S⁆ V p, θ_p ≠ 0
      · obtain ⟨θ_p, hθ_p⟩ := hex
        exact exists_lieModuleHom_block_of_exists_adj_hom hIrr hNtriv hΔ₂ hfst₂ p p hθ_p
      · push Not at hex
        have hsub : Subsingleton (S →ₗ⁅K,S⁆ V p) := ⟨fun a b ↦ by rw [hex a, hex b]⟩
        obtain ⟨c, hc⟩ :=
          exists_scalar_diag_of_vanish_fst_zero_inl hIrr hNtriv hΔ₂ hfst₂ hinl₂ hsub
        exact ⟨{ toLinearMap := c • LinearMap.id
                 map_lie' := fun {s v} ↦ by
                   change c • ⁅s, v⁆ = ⁅s, c • v⁆
                   rw [lie_smul] }, hc⟩
    · exact exists_lieModuleHom_offdiag hIrr hNtriv hΔ₂ hpq
  choose P_blk hP_blk using hblk
  let π₀ : (∀ k, V k) →ₗ⁅K,S⁆ (∀ k, V k) :=
    { toFun := fun v q ↦ ∑ p : κ, P_blk p q (v p)
      map_add' := fun u v ↦ funext fun q ↦ by
        simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
      map_smul' := fun r v ↦ funext fun q ↦ by
        simp only [Pi.smul_apply, map_smul, RingHom.id_apply, Finset.smul_sum]
      map_lie' := fun {s v} ↦ funext fun q ↦ by
        simp only [pi_lie_apply, LieModuleHom.map_lie, lie_sum] }
  let D_π : RightLeibnizDerivation K (SemiDirect K S (∀ k, V k)) :=
    semiDirectDerivOfParts (0 : S) (0 : S →ₗ⁅K,S⁆ (∀ k, V k)) π₀
  have hD_π : (D_π : SemiDirect K S (∀ k, V k) →ₗ[K] SemiDirect K S (∀ k, V k)) = Δ₂ := by
    let sndHom : SemiDirect K S (∀ k, V k) →ₗ[K] (∀ k, V k) :=
      { toFun := SemiDirect.snd
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    refine LinearMap.ext fun z ↦ ?_
    ext q
    · change ⁅z.fst, (0 : S)⁆ = (Δ₂ z).fst
      rw [lie_zero, hfst₂ z]
    · change -⁅(0 : S), z.snd q⁆ + (0 : S →ₗ⁅K,S⁆ (∀ k, V k)) z.fst q +
        ∑ p : κ, P_blk p q (z.snd p) = (Δ₂ z).snd q
      rw [zero_lie, neg_zero, zero_add]
      simp only [FunLike.coe_zero, Pi.zero_apply, zero_add]
      have hz : z = ⟨z.fst, 0⟩ + ∑ p : κ, (⟨0, Pi.single p (z.snd p)⟩ :
          SemiDirect K S (∀ k, V k)) := by
        have hsum_snd : ∑ p : κ, (⟨0, Pi.single p (z.snd p)⟩ :
            SemiDirect K S (∀ k, V k)) = ⟨0, z.snd⟩ := by
          ext k
          · change (SemiDirect.fstHom K S (∀ k, V k))
              (∑ p : κ, (⟨0, Pi.single p (z.snd p)⟩ : SemiDirect K S (∀ k, V k))) = 0
            rw [map_sum]
            simp
          · change (sndHom (∑ p : κ, (⟨0, Pi.single p (z.snd p)⟩ :
              SemiDirect K S (∀ k, V k)))) k = z.snd k
            rw [map_sum, Finset.sum_apply]
            simp [sndHom]
        rw [hsum_snd]
        ext <;> simp
      conv_rhs => rw [hz, map_add, hinl₂ z.fst, zero_add, map_sum]
      have hΔsum : (∑ p : κ, Δ₂ ⟨0, Pi.single p (z.snd p)⟩).snd q =
          ∑ p : κ, (Δ₂ ⟨0, Pi.single p (z.snd p)⟩).snd q := by
        change sndHom (∑ p : κ, Δ₂ ⟨0, Pi.single p (z.snd p)⟩) q =
          ∑ p : κ, sndHom (Δ₂ ⟨0, Pi.single p (z.snd p)⟩) q
        rw [map_sum, Finset.sum_apply]
      rw [hΔsum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      exact (hP_blk p q (z.snd p)).symm
  refine ⟨D_a + D_θ + D_π, LinearMap.ext fun z ↦ ?_⟩
  change D_a z + D_θ z + D_π z = Δ z
  have h1 : D_π z = Δ₁ z - D_θ z := LinearMap.congr_fun hD_π z
  have h2 : Δ₁ z = Δ z - D_a z := rfl
  rw [h1, h2]
  abel

/-- Over any algebraically closed field `K` of characteristic zero, every local derivation on a
finite-dimensional semisimple right Leibniz algebra `A` is a global right Leibniz derivation. -/
theorem exists_derivation_of_isLocalDerivation_of_isSemisimple
    {K A : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [RightLeibnizRing A] [RightLeibnizAlgebra K A] [FiniteDimensional K A]
    (hss : IsSemisimple K A)
    {Δ : A →ₗ[K] A} (hΔ : IsLocalDerivation K A Δ) :
    ∃ D : RightLeibnizDerivation K A, (D : A →ₗ[K] A) = Δ := by
  obtain ⟨S, hcompl, m, N, hSss, _, hIrr, hNtriv, ⟨e⟩⟩ :=
    exists_semiDirect_irreducible_equiv_of_isSemisimple hss
  let _ := S.toLieRingOfDisjoint hcompl.disjoint
  let _ := S.toLieAlgebraOfDisjoint hcompl.disjoint
  let _ := S.leibnizKernelLieRingModule hcompl.disjoint
  let _ := S.leibnizKernelLieModule hcompl.disjoint
  have hΔ' : IsLocalDerivation K (SemiDirect K ↥S (∀ k, N k)) (e.symm.toLinearEquiv.conj Δ) :=
    (isLocalDerivation_conj_iff K e.symm Δ).mpr hΔ
  rw [← exists_derivation_conj_iff K e.symm Δ]
  exact exists_derivation_of_isLocalDerivation_semiDirect_pi hIrr hNtriv hΔ'

/-- Over any algebraically closed field `K` of characteristic zero, a finite-dimensional semisimple
right Leibniz algebra admits no proper local derivations. -/
theorem not_isProperLocalDerivation_of_isSemisimple
    {K A : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [RightLeibnizRing A] [RightLeibnizAlgebra K A] [FiniteDimensional K A]
    (hss : IsSemisimple K A) (Δ : A →ₗ[K] A) :
    ¬ IsProperLocalDerivation K A Δ := by
  rintro ⟨hΔ, hnot⟩
  obtain ⟨D, rfl⟩ := exists_derivation_of_isLocalDerivation_of_isSemisimple hss hΔ
  exact hnot ⟨D, rfl⟩

/-- Every local derivation on a finite-dimensional complex semisimple right Leibniz algebra is a
global right Leibniz derivation. -/
theorem exists_derivation_of_isLocalDerivation_complex
    {A : Type*} [RightLeibnizRing A] [RightLeibnizAlgebra ℂ A] [FiniteDimensional ℂ A]
    (hss : IsSemisimple ℂ A) {Δ : A →ₗ[ℂ] A} (hΔ : IsLocalDerivation ℂ A Δ) :
    ∃ D : RightLeibnizDerivation ℂ A, (D : A →ₗ[ℂ] A) = Δ :=
  exists_derivation_of_isLocalDerivation_of_isSemisimple hss hΔ

/-- Every local derivation on a finite-dimensional complex semisimple hemisemidirect product
`SemiDirect ℂ S (∀ k, V k)` with nontrivial irreducible `S`-modules `V k` is a global derivation. -/
theorem exists_derivation_of_isLocalDerivation_semiDirect_complex
    {S : Type*} [LieRing S] [LieAlgebra ℂ S] [FiniteDimensional ℂ S] [LieAlgebra.IsSemisimple ℂ S]
    {κ : Type*} [Finite κ] {V : κ → Type*}
    [∀ k, AddCommGroup (V k)] [∀ k, Module ℂ (V k)]
    [∀ k, LieRingModule S (V k)] [∀ k, LieModule ℂ S (V k)] [∀ k, FiniteDimensional ℂ (V k)]
    (hIrr : ∀ k, LieModule.IsIrreducible ℂ S (V k))
    (hNtriv : ∀ k, ¬ LieModule.IsTrivial S (V k))
    {Δ : SemiDirect ℂ S (∀ k, V k) →ₗ[ℂ] SemiDirect ℂ S (∀ k, V k)}
    (hΔ : IsLocalDerivation ℂ (SemiDirect ℂ S (∀ k, V k)) Δ) :
    ∃ D : RightLeibnizDerivation ℂ (SemiDirect ℂ S (∀ k, V k)),
      (D : SemiDirect ℂ S (∀ k, V k) →ₗ[ℂ] SemiDirect ℂ S (∀ k, V k)) = Δ :=
  exists_derivation_of_isLocalDerivation_semiDirect_pi hIrr hNtriv hΔ

/-- The `R`-submodule of global right Leibniz derivations inside `A →ₗ[R] A`. -/
def derivationSubmodule (R : Type*) {A : Type*} [CommRing R]
    [RightLeibnizRing A] [RightLeibnizAlgebra R A] : Submodule R (A →ₗ[R] A) where
  carrier := {D₀ : A →ₗ[R] A | ∃ D : RightLeibnizDerivation R A, (D : A →ₗ[R] A) = D₀}
  zero_mem' := ⟨0, rfl⟩
  add_mem' := fun ⟨D₁, h₁⟩ ⟨D₂, h₂⟩ ↦ ⟨D₁ + D₂, by simp [h₁, h₂]⟩
  smul_mem' := fun r _ ⟨D, h⟩ ↦ ⟨r • D, by simp [h]⟩

@[simp]
theorem mem_derivationSubmodule {R A : Type*} [CommRing R]
    [RightLeibnizRing A] [RightLeibnizAlgebra R A] {Δ : A →ₗ[R] A} :
    Δ ∈ derivationSubmodule R (A := A) ↔
      ∃ D : RightLeibnizDerivation R A, (D : A →ₗ[R] A) = Δ :=
  Iff.rfl

/-- For any finite-dimensional semisimple right Leibniz algebra over an algebraically closed
field `K` of characteristic zero, `localDerivationSubmodule K` equals `derivationSubmodule K`. -/
theorem localDerivationSubmodule_eq_derivationSubmodule_of_isSemisimple
    {K A : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [RightLeibnizRing A] [RightLeibnizAlgebra K A] [FiniteDimensional K A]
    (hss : IsSemisimple K A) :
    localDerivationSubmodule K (A := A) = derivationSubmodule K (A := A) := by
  ext Δ
  constructor
  · intro hΔ
    rw [mem_localDerivationSubmodule] at hΔ
    exact exists_derivation_of_isLocalDerivation_of_isSemisimple hss hΔ
  · rintro ⟨D, rfl⟩
    rw [mem_localDerivationSubmodule]
    exact isLocalDerivation_of_derivation D

end MainTheorem

end Papers.arxiv_2202_00305
