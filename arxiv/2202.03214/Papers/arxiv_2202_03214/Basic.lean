module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Ceballos, David A. Towers, "Abelian
   subalgebras and ideals of maximal dimension in Zinbiel algebras", arXiv:2202.03214,
   https://arxiv.org/abs/2202.03214, DOI: https://doi.org/10.1080/00927872.2022.2134409.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.RotaBaxter.Tridendriform
public import Mathlib.Algebra.Free
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Quotient.Defs
public import Mathlib.RingTheory.Finiteness.Defs

import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Foundations, Nilpotency Series, and Codimension-One Abelian Subalgebras of Zinbiel Algebras

Core substructures, lower central and derived series, nilpotency, solvability, supersolvability,
$p$-filiformity, and the maximal abelian dimension invariants $\alpha(Z)$ and $\beta(Z)$ for
Zinbiel algebras, together with Sections 1–2 of Ceballos–Towers (`arXiv:2202.03214`):
left-normed word reduction, codimension-one abelian subalgebra ideality, and $\alpha(Z) = n - 1
\implies \beta(Z) = n - 1$.

## Main declarations

- `Papers.arxiv_2202_03214.IsSubalgebra`, `IsIdeal`, `IsAbelian`, `centre`, `subalgebraAlg`
- `Papers.arxiv_2202_03214.mulSubmodule`, `lowerSeries`, `derivedSeries`, `IsNilpotent`,
  `IsSolvable`, `nilradical`, `radical`, `IsSupersolvable`, `IsPFiliform`, `IsKAbelian`
- `Papers.arxiv_2202_03214.magmaLeaves`, `evalMagma`, `leftNormed`, `nilp_lemma`,
  `nilpotent_evalMagma_eq_zero`
- `Papers.arxiv_2202_03214.alphaInv`, `betaInv`, `finrank_sub_one_inter_pair`
- `Papers.arxiv_2202_03214.abelian_subalgebra_codim_one_isIdeal`,
  `betaInv_eq_sub_one_of_alphaInv_eq_sub_one`
- `Papers.arxiv_2202_03214.structPrec`, `ofStruct`, `isZinbielOp_structPrec_iff`,
  `isZinbielOp_structPrec_ratCast`, `finrank_span_range_eq_of_tri`

## Source correspondence

- `main.tex` (`arXiv:2202.03214`):
  - Section 1 (L43–67): definitions and .
  - Section 2 (L80–96): Theorem  and Corollary .

## Formalization Notes

- At L48, the paper writes `$Z^{(1)} = Z, Z^{(k+1)} = [Z^{(k)}, Z^{(k)}]$ for all
  $k = 2, 3, \ldots$`, omitting `$k = 1$` (obviously intended so `$Z^{(2)} = [Z, Z]$`).
-/

public section

namespace Papers.arxiv_2202_03214

/-! ### 1. Subalgebras, ideals, abelianness, and the centre -/

section Substructures

variable {R A : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A]

/-- A submodule `S` of a Zinbiel algebra `Z` is a subalgebra if `[x, y] ∈ S` for all
`x, y ∈ S`. -/
def IsSubalgebra (Z : ZinbielAlgebra R A) (S : Submodule R A) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, Z.prec x y ∈ S

theorem isSubalgebra_def (Z : ZinbielAlgebra R A) (S : Submodule R A) :
    IsSubalgebra Z S = ∀ x ∈ S, ∀ y ∈ S, Z.prec x y ∈ S := by rfl

@[simp] theorem isSubalgebra_iff {Z : ZinbielAlgebra R A} {S : Submodule R A} :
    IsSubalgebra Z S ↔ ∀ x ∈ S, ∀ y ∈ S, Z.prec x y ∈ S := Iff.rfl

/-- A submodule `I` of a Zinbiel algebra `Z` is a two-sided ideal if `[x, y] ∈ I` and
`[y, x] ∈ I` for all `x ∈ I` and `y ∈ A`. -/
def IsIdeal (Z : ZinbielAlgebra R A) (I : Submodule R A) : Prop :=
  ∀ x ∈ I, ∀ y : A, Z.prec x y ∈ I ∧ Z.prec y x ∈ I

theorem isIdeal_def (Z : ZinbielAlgebra R A) (I : Submodule R A) :
    IsIdeal Z I = ∀ x ∈ I, ∀ y : A, Z.prec x y ∈ I ∧ Z.prec y x ∈ I := by rfl

@[simp] theorem isIdeal_iff {Z : ZinbielAlgebra R A} {I : Submodule R A} :
    IsIdeal Z I ↔ ∀ x ∈ I, ∀ y : A, Z.prec x y ∈ I ∧ Z.prec y x ∈ I := Iff.rfl

/-- Every ideal of a Zinbiel algebra is a subalgebra. -/
theorem IsIdeal.isSubalgebra {Z : ZinbielAlgebra R A} {I : Submodule R A} (hI : IsIdeal Z I) :
    IsSubalgebra Z I := fun x hx y _ ↦ (hI x hx y).1

/-- A submodule `S` of a Zinbiel algebra `Z` is abelian if `[x, y] = 0` for all `x, y ∈ S`. -/
def IsAbelian (Z : ZinbielAlgebra R A) (S : Submodule R A) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, Z.prec x y = 0

theorem isAbelian_def (Z : ZinbielAlgebra R A) (S : Submodule R A) :
    IsAbelian Z S = ∀ x ∈ S, ∀ y ∈ S, Z.prec x y = 0 := by rfl

@[simp] theorem isAbelian_iff {Z : ZinbielAlgebra R A} {S : Submodule R A} :
    IsAbelian Z S ↔ ∀ x ∈ S, ∀ y ∈ S, Z.prec x y = 0 := Iff.rfl

/-- Every abelian submodule of a Zinbiel algebra is a subalgebra. -/
theorem IsAbelian.isSubalgebra {Z : ZinbielAlgebra R A} {S : Submodule R A} (hS : IsAbelian Z S) :
    IsSubalgebra Z S := fun x hx y hy ↦ by rw [hS x hx y hy]; exact S.zero_mem

/-- The zero submodule is a subalgebra, ideal, and abelian. -/
theorem isSubalgebra_bot (Z : ZinbielAlgebra R A) : IsSubalgebra Z ⊥ := by
  intro x hx _ _; rw [(Submodule.mem_bot R).mp hx, map_zero, LinearMap.zero_apply]
  exact Submodule.zero_mem _

theorem isIdeal_bot (Z : ZinbielAlgebra R A) : IsIdeal Z ⊥ := by
  intro x hx y; rw [(Submodule.mem_bot R).mp hx, map_zero, LinearMap.zero_apply, map_zero]
  exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩

theorem isAbelian_bot (Z : ZinbielAlgebra R A) : IsAbelian Z ⊥ := by
  intro x hx _ _; rw [(Submodule.mem_bot R).mp hx, map_zero, LinearMap.zero_apply]

/-- The top submodule is a subalgebra and an ideal. -/
theorem isSubalgebra_top (Z : ZinbielAlgebra R A) : IsSubalgebra Z ⊤ :=
  fun _ _ _ _ ↦ Submodule.mem_top

theorem isIdeal_top (Z : ZinbielAlgebra R A) : IsIdeal Z ⊤ :=
  fun _ _ _ ↦ ⟨Submodule.mem_top, Submodule.mem_top⟩

/-- Intersection of subalgebras is a subalgebra. -/
theorem IsSubalgebra.inf {Z : ZinbielAlgebra R A} {S T : Submodule R A}
    (hS : IsSubalgebra Z S) (hT : IsSubalgebra Z T) : IsSubalgebra Z (S ⊓ T) :=
  fun x hx y hy ↦ ⟨hS x hx.1 y hy.1, hT x hx.2 y hy.2⟩

/-- Intersection of ideals is an ideal. -/
theorem IsIdeal.inf {Z : ZinbielAlgebra R A} {I J : Submodule R A}
    (hI : IsIdeal Z I) (hJ : IsIdeal Z J) : IsIdeal Z (I ⊓ J) :=
  fun x hx y ↦ ⟨⟨(hI x hx.1 y).1, (hJ x hx.2 y).1⟩, ⟨(hI x hx.1 y).2, (hJ x hx.2 y).2⟩⟩

/-- Sum of two ideals is an ideal. -/
theorem IsIdeal.sup {Z : ZinbielAlgebra R A} {I J : Submodule R A}
    (hI : IsIdeal Z I) (hJ : IsIdeal Z J) : IsIdeal Z (I ⊔ J) := by
  intro x hx y
  rcases Submodule.mem_sup.mp hx with ⟨a, ha, b, hb, rfl⟩
  rw [map_add, LinearMap.add_apply, map_add]
  exact ⟨Submodule.add_mem _ (Submodule.mem_sup_left (hI a ha y).1)
      (Submodule.mem_sup_right (hJ b hb y).1),
    Submodule.add_mem _ (Submodule.mem_sup_left (hI a ha y).2)
      (Submodule.mem_sup_right (hJ b hb y).2)⟩

/-- Sum of a subalgebra and an ideal is a subalgebra. -/
theorem IsSubalgebra.sup_ideal {Z : ZinbielAlgebra R A} {S I : Submodule R A}
    (hS : IsSubalgebra Z S) (hI : IsIdeal Z I) : IsSubalgebra Z (S ⊔ I) := by
  intro x hx y hy
  rcases Submodule.mem_sup.mp hx with ⟨s₁, hs₁, i₁, hi₁, rfl⟩
  rcases Submodule.mem_sup.mp hy with ⟨s₂, hs₂, i₂, hi₂, rfl⟩
  simp only [map_add, LinearMap.add_apply]
  exact Submodule.add_mem _
    (Submodule.add_mem _ (Submodule.mem_sup_left (hS s₁ hs₁ s₂ hs₂))
      (Submodule.mem_sup_right (hI i₁ hi₁ s₂).1))
    (Submodule.add_mem _ (Submodule.mem_sup_right (hI i₂ hi₂ s₁).2)
      (Submodule.mem_sup_right (hI i₁ hi₁ i₂).1))

/-- The centre `Cen(Z) = {x ∈ Z | ∀ y, [x, y] = 0 ∧ [y, x] = 0}` as an `R`-submodule. -/
def centre (Z : ZinbielAlgebra R A) : Submodule R A where
  carrier := {x | ∀ y : A, Z.prec x y = 0 ∧ Z.prec y x = 0}
  add_mem' {a b} ha hb y := by
    rw [map_add, LinearMap.add_apply, map_add, (ha y).1, (hb y).1, (ha y).2, (hb y).2, add_zero]
    exact ⟨rfl, rfl⟩
  zero_mem' y := by rw [map_zero, LinearMap.zero_apply, map_zero]; exact ⟨rfl, rfl⟩
  smul_mem' r {x} hx y := by
    rw [map_smul, LinearMap.smul_apply, map_smul, (hx y).1, (hx y).2, smul_zero]; exact ⟨rfl, rfl⟩

theorem centre_def (Z : ZinbielAlgebra R A) :
    (centre Z : Set A) = {x : A | ∀ y : A, Z.prec x y = 0 ∧ Z.prec y x = 0} := by rfl

@[simp] theorem mem_centre_iff {Z : ZinbielAlgebra R A} {x : A} :
    x ∈ centre Z ↔ ∀ y : A, Z.prec x y = 0 ∧ Z.prec y x = 0 := Iff.rfl

theorem isIdeal_centre (Z : ZinbielAlgebra R A) : IsIdeal Z (centre Z) :=
  fun x hx y ↦ by rw [(hx y).1, (hx y).2]; exact ⟨(centre Z).zero_mem, (centre Z).zero_mem⟩

theorem isAbelian_centre (Z : ZinbielAlgebra R A) : IsAbelian Z (centre Z) :=
  fun _ hx y _ ↦ (hx y).1

/-- Any element of `centre Z` yields a larger or equal abelian ideal when joined with an abelian
ideal `I`. -/
theorem IsAbelian.sup_centre {Z : ZinbielAlgebra R A} {I : Submodule R A}
    (hab : IsAbelian Z I) : IsAbelian Z (I ⊔ centre Z) := by
  intro x hx y hy
  rcases Submodule.mem_sup.mp hx with ⟨a₁, ha₁, c₁, hc₁, rfl⟩
  rcases Submodule.mem_sup.mp hy with ⟨a₂, ha₂, c₂, hc₂, rfl⟩
  simp only [map_add, LinearMap.add_apply]
  rw [hab a₁ ha₁ a₂ ha₂, (hc₁ a₂).1, (hc₂ a₁).2, (hc₁ c₂).1, add_zero, zero_add]

/-- Any maximal abelian ideal contains the centre `centre Z`. -/
theorem centre_le_of_max_abelianIdeal {Z : ZinbielAlgebra R A} {I : Submodule R A}
    (hI : IsIdeal Z I) (hab : IsAbelian Z I)
    (hmax : ∀ J : Submodule R A, IsIdeal Z J → IsAbelian Z J → I ≤ J → J = I) :
    centre Z ≤ I := by
  have hsup := hmax (I ⊔ centre Z) (hI.sup (isIdeal_centre Z)) hab.sup_centre le_sup_left
  exact le_sup_right.trans hsup.le

/-- Induced Zinbiel algebra structure on a subalgebra `S`. -/
def subalgebraAlg (Z : ZinbielAlgebra R A) {S : Submodule R A} (hS : IsSubalgebra Z S) :
    ZinbielAlgebra R S where
  prec :=
    LinearMap.mk₂ R (fun x y ↦ ⟨Z.prec x.1 y.1, hS x.1 x.2 y.1 y.2⟩)
      (fun x₁ x₂ y ↦ Subtype.ext (by simp))
      (fun r x y ↦ Subtype.ext (by simp))
      (fun x y₁ y₂ ↦ Subtype.ext (by simp))
      (fun r x y ↦ Subtype.ext (by simp))
  prec_prec' x y z := Subtype.ext (Z.prec_prec x.1 y.1 z.1)

@[simp] theorem subalgebraAlg_prec_apply (Z : ZinbielAlgebra R A) {S : Submodule R A}
    (hS : IsSubalgebra Z S) (x y : S) :
    ((subalgebraAlg Z hS).prec x y : A) = Z.prec x.1 y.1 := by rfl

/-- Characterization of `IsAbelian` on a `Set.range v` span. -/
theorem isAbelian_span_range_iff {Z : ZinbielAlgebra R A} {ι : Type*} (v : ι → A) :
    IsAbelian Z (Submodule.span R (Set.range v)) ↔ ∀ i j : ι, Z.prec (v i) (v j) = 0 := by
  refine ⟨fun h i j ↦ h (v i) (Submodule.subset_span ⟨i, rfl⟩)
      (v j) (Submodule.subset_span ⟨j, rfl⟩), fun h x hx y hy ↦ ?_⟩
  refine Submodule.span_induction (p := fun u _ ↦ ∀ w ∈ Submodule.span R (Set.range v),
      Z.prec u w = 0) ?_ (fun w _ ↦ by simp)
    (fun a b _ _ ha hb w hw ↦ by simp [ha w hw, hb w hw])
    (fun r a _ ha w hw ↦ by simp [ha w hw]) hx y hy
  rintro _ ⟨i, rfl⟩ w hw
  refine Submodule.span_induction (p := fun u _ ↦ Z.prec (v i) u = 0) ?_ (by simp)
    (fun a b _ _ ha hb ↦ by simp [ha, hb]) (fun r a _ ha ↦ by simp [ha]) hw
  rintro _ ⟨j, rfl⟩
  exact h i j

/-- Characterization of `IsIdeal` on a `Set.range v` span when `A` is spanned by `Set.range b`. -/
theorem isIdeal_span_range_iff {Z : ZinbielAlgebra R A} {ι κ : Type*} (v : ι → A)
    (b : κ → A) (hb : Submodule.span R (Set.range b) = ⊤) :
    IsIdeal Z (Submodule.span R (Set.range v)) ↔
      ∀ (i : ι) (j : κ), Z.prec (v i) (b j) ∈ Submodule.span R (Set.range v) ∧
        Z.prec (b j) (v i) ∈ Submodule.span R (Set.range v) := by
  let S := Submodule.span R (Set.range v)
  refine ⟨fun h i j ↦ h (v i) (Submodule.subset_span ⟨i, rfl⟩) (b j), fun h x hx y ↦ ?_⟩
  have hy : y ∈ Submodule.span R (Set.range b) := hb.symm ▸ Submodule.mem_top
  refine Submodule.span_induction (p := fun u _ ↦ ∀ w ∈ Submodule.span R (Set.range b),
      Z.prec u w ∈ S ∧ Z.prec w u ∈ S) ?_
    (fun w _ ↦ by simp [S.zero_mem])
    (fun a₁ a₂ _ _ h₁ h₂ w hw ↦ by
      simp only [map_add, LinearMap.add_apply]
      exact ⟨S.add_mem (h₁ w hw).1 (h₂ w hw).1, S.add_mem (h₁ w hw).2 (h₂ w hw).2⟩)
    (fun r a _ ha w hw ↦ by
      simp only [map_smul, LinearMap.smul_apply]
      exact ⟨S.smul_mem r (ha w hw).1, S.smul_mem r (ha w hw).2⟩) hx y hy
  rintro _ ⟨i, rfl⟩ w hw
  refine Submodule.span_induction (p := fun z _ ↦ Z.prec (v i) z ∈ S ∧ Z.prec z (v i) ∈ S)
    ?_ (by simp [S.zero_mem])
    (fun a₁ a₂ _ _ h₁ h₂ ↦ by
      simp only [map_add, LinearMap.add_apply]
      exact ⟨S.add_mem h₁.1 h₂.1, S.add_mem h₁.2 h₂.2⟩)
    (fun r a _ ha ↦ by
      simp only [map_smul, LinearMap.smul_apply]
      exact ⟨S.smul_mem r ha.1, S.smul_mem r ha.2⟩) hw
  rintro _ ⟨j, rfl⟩
  exact h i j

/-- Transport of subalgebra, ideal, and abelianness under a Zinbiel isomorphism `e : A ≃ₗ[R] B`. -/
theorem isSubalgebra_map_iff {B : Type*} [AddCommMonoid B] [Module R B]
    {Z₁ : ZinbielAlgebra R A} {Z₂ : ZinbielAlgebra R B} (e : A ≃ₗ[R] B)
    (he : IsZinbielHom Z₁.prec Z₂.prec e.toLinearMap) (S : Submodule R A) :
    IsSubalgebra Z₂ (S.map e.toLinearMap) ↔ IsSubalgebra Z₁ S := by
  refine ⟨fun h x hx y hy ↦ ?_, fun h u hu v hv ↦ ?_⟩
  · have hmem := h (e x) (Submodule.mem_map_of_mem hx) (e y) (Submodule.mem_map_of_mem hy)
    rcases Submodule.mem_map.mp hmem with ⟨z, hz, hzEq⟩
    have hxy : e (Z₁.prec x y) = Z₂.prec (e x) (e y) := he x y
    have hzEq' : e z = Z₂.prec (e x) (e y) := hzEq
    exact (e.injective (hzEq'.trans hxy.symm)).symm ▸ hz
  · rcases Submodule.mem_map.mp hu with ⟨x, hx, rfl⟩
    rcases Submodule.mem_map.mp hv with ⟨y, hy, rfl⟩
    have hxy : e.toLinearMap (Z₁.prec x y) = Z₂.prec (e.toLinearMap x) (e.toLinearMap y) := he x y
    exact Submodule.mem_map.mpr ⟨Z₁.prec x y, h x hx y hy, hxy⟩

theorem isIdeal_map_iff {B : Type*} [AddCommMonoid B] [Module R B]
    {Z₁ : ZinbielAlgebra R A} {Z₂ : ZinbielAlgebra R B} (e : A ≃ₗ[R] B)
    (he : IsZinbielHom Z₁.prec Z₂.prec e.toLinearMap) (I : Submodule R A) :
    IsIdeal Z₂ (I.map e.toLinearMap) ↔ IsIdeal Z₁ I := by
  refine ⟨fun h x hx y ↦ ?_, fun h u hu v ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := h (e x) (Submodule.mem_map_of_mem hx) (e y)
    rcases Submodule.mem_map.mp h1 with ⟨z₁, hz₁, hz₁Eq⟩
    rcases Submodule.mem_map.mp h2 with ⟨z₂, hz₂, hz₂Eq⟩
    have hxy : e (Z₁.prec x y) = Z₂.prec (e x) (e y) := he x y
    have hyx : e (Z₁.prec y x) = Z₂.prec (e y) (e x) := he y x
    have hz₁' : e z₁ = Z₂.prec (e x) (e y) := hz₁Eq
    have hz₂' : e z₂ = Z₂.prec (e y) (e x) := hz₂Eq
    exact ⟨(e.injective (hz₁'.trans hxy.symm)).symm ▸ hz₁,
      (e.injective (hz₂'.trans hyx.symm)).symm ▸ hz₂⟩
  · rcases Submodule.mem_map.mp hu with ⟨x, hx, rfl⟩
    obtain ⟨y, rfl⟩ := e.surjective v
    have hxy : e.toLinearMap (Z₁.prec x y) = Z₂.prec (e.toLinearMap x) (e y) := he x y
    have hyx : e.toLinearMap (Z₁.prec y x) = Z₂.prec (e y) (e.toLinearMap x) := he y x
    exact ⟨Submodule.mem_map.mpr ⟨Z₁.prec x y, (h x hx y).1, hxy⟩,
      Submodule.mem_map.mpr ⟨Z₁.prec y x, (h x hx y).2, hyx⟩⟩

theorem isAbelian_map_iff {B : Type*} [AddCommMonoid B] [Module R B]
    {Z₁ : ZinbielAlgebra R A} {Z₂ : ZinbielAlgebra R B} (e : A ≃ₗ[R] B)
    (he : IsZinbielHom Z₁.prec Z₂.prec e.toLinearMap) (S : Submodule R A) :
    IsAbelian Z₂ (S.map e.toLinearMap) ↔ IsAbelian Z₁ S := by
  refine ⟨fun h x hx y hy ↦ ?_, fun h u hu v hv ↦ ?_⟩
  · have hxy := h (e x) (Submodule.mem_map_of_mem hx) (e y) (Submodule.mem_map_of_mem hy)
    have hexy : e (Z₁.prec x y) = Z₂.prec (e x) (e y) := he x y
    rw [← hexy] at hxy
    exact (map_eq_zero_iff e e.injective).mp hxy
  · rcases Submodule.mem_map.mp hu with ⟨x, hx, rfl⟩
    rcases Submodule.mem_map.mp hv with ⟨y, hy, rfl⟩
    have hexy : e (Z₁.prec x y) = Z₂.prec (e.toLinearMap x) (e.toLinearMap y) := he x y
    rw [← hexy, h x hx y hy, map_zero]

end Substructures

/-! ### 2. Product submodules, lower/derived series, nilpotency, solvability, filiformity -/

section Series

variable {R A : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A]

/-- The product submodule `[I, J]` spanned by `{Z.prec x y | x ∈ I, y ∈ J}`. -/
def mulSubmodule (Z : ZinbielAlgebra R A) (I J : Submodule R A) : Submodule R A :=
  Submodule.span R {z : A | ∃ x ∈ I, ∃ y ∈ J, z = Z.prec x y}

theorem mulSubmodule_def (Z : ZinbielAlgebra R A) (I J : Submodule R A) :
    mulSubmodule Z I J = Submodule.span R {z : A | ∃ x ∈ I, ∃ y ∈ J, z = Z.prec x y} := by rfl

theorem prec_mem_mulSubmodule {Z : ZinbielAlgebra R A} {I J : Submodule R A} {x y : A}
    (hx : x ∈ I) (hy : y ∈ J) : Z.prec x y ∈ mulSubmodule Z I J :=
  Submodule.subset_span ⟨x, hx, y, hy, rfl⟩

theorem mulSubmodule_le_iff {Z : ZinbielAlgebra R A} {I J K : Submodule R A} :
    mulSubmodule Z I J ≤ K ↔ ∀ x ∈ I, ∀ y ∈ J, Z.prec x y ∈ K := by
  rw [mulSubmodule_def, Submodule.span_le]
  exact ⟨fun h x hx y hy ↦ h ⟨x, hx, y, hy, rfl⟩,
    fun h _ ⟨x, hx, y, hy, hz⟩ ↦ hz ▸ h x hx y hy⟩

@[gcongr, mono] theorem mulSubmodule_mono {Z : ZinbielAlgebra R A} {I₁ I₂ J₁ J₂ : Submodule R A}
    (hI : I₁ ≤ I₂) (hJ : J₁ ≤ J₂) : mulSubmodule Z I₁ J₁ ≤ mulSubmodule Z I₂ J₂ :=
  mulSubmodule_le_iff.mpr fun _ hx _ hy ↦ prec_mem_mulSubmodule (hI hx) (hJ hy)

@[simp] theorem mulSubmodule_bot_left (Z : ZinbielAlgebra R A) (J : Submodule R A) :
    mulSubmodule Z ⊥ J = ⊥ :=
  le_bot_iff.mp <| mulSubmodule_le_iff.mpr fun x hx _ _ ↦ by
    rw [(Submodule.mem_bot R).mp hx, map_zero, LinearMap.zero_apply]; exact Submodule.zero_mem _

@[simp] theorem mulSubmodule_bot_right (Z : ZinbielAlgebra R A) (I : Submodule R A) :
    mulSubmodule Z I ⊥ = ⊥ :=
  le_bot_iff.mp <| mulSubmodule_le_iff.mpr fun _ _ y hy ↦ by
    rw [(Submodule.mem_bot R).mp hy, map_zero]; exact Submodule.zero_mem _

theorem mulSubmodule_eq_bot_iff {Z : ZinbielAlgebra R A} {I J : Submodule R A} :
    mulSubmodule Z I J = ⊥ ↔ ∀ x ∈ I, ∀ y ∈ J, Z.prec x y = 0 := by
  rw [← le_bot_iff, mulSubmodule_le_iff]
  simp only [Submodule.mem_bot]

theorem isAbelian_iff_mulSubmodule_eq_bot {Z : ZinbielAlgebra R A} {S : Submodule R A} :
    IsAbelian Z S ↔ mulSubmodule Z S S = ⊥ := by
  rw [isAbelian_iff, mulSubmodule_eq_bot_iff]

/-- The lower central series: `Z^1 = Z` (`0 ↦ ⊤`, `1 ↦ ⊤`) and `Z^{k+1} = [Z, Z^k]`
for `k ≥ 1`. -/
def lowerSeries (Z : ZinbielAlgebra R A) : ℕ → Submodule R A
  | 0 => ⊤
  | 1 => ⊤
  | k + 2 => mulSubmodule Z ⊤ (lowerSeries Z (k + 1))

@[simp] theorem lowerSeries_zero (Z : ZinbielAlgebra R A) : lowerSeries Z 0 = ⊤ := by rfl
@[simp] theorem lowerSeries_one (Z : ZinbielAlgebra R A) : lowerSeries Z 1 = ⊤ := by rfl

@[simp] theorem lowerSeries_succ (Z : ZinbielAlgebra R A) {k : ℕ} (hk : 1 ≤ k) :
    lowerSeries Z (k + 1) = mulSubmodule Z ⊤ (lowerSeries Z k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; rfl

theorem lowerSeries_two (Z : ZinbielAlgebra R A) :
    lowerSeries Z 2 = mulSubmodule Z ⊤ ⊤ := by rfl

private theorem lowerSeries_succ_le (Z : ZinbielAlgebra R A) (k : ℕ) :
    lowerSeries Z (k + 1) ≤ lowerSeries Z k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases k with _ | k
    · simp
    · rw [lowerSeries_succ Z (by omega), lowerSeries_succ Z (by omega)]
      exact mulSubmodule_mono le_rfl ih

theorem lowerSeries_antitone (Z : ZinbielAlgebra R A) : Antitone (lowerSeries Z) :=
  antitone_nat_of_succ_le (lowerSeries_succ_le Z)

/-- Every `lowerSeries Z k` satisfies `[Z^i, Z^j] ⊆ Z^{i+j}` for all `i, j ≥ 1`. -/
theorem mulSubmodule_lowerSeries_le (Z : ZinbielAlgebra R A) :
    ∀ s : ℕ, ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → i + j = s →
      mulSubmodule Z (lowerSeries Z i) (lowerSeries Z j) ≤ lowerSeries Z (i + j)
  | s => fun i j hi hj hs ↦ by
    rcases Nat.eq_or_lt_of_le hi with rfl | hi2
    · rw [lowerSeries_one, Nat.add_comm 1 j, ← lowerSeries_succ Z hj]
    · obtain ⟨i₀, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ i)
      rw [lowerSeries_succ Z (by omega), mulSubmodule_le_iff]
      intro x hx y hy
      change x ∈ mulSubmodule Z ⊤ (lowerSeries Z (i₀ + 1)) at hx
      refine Submodule.span_induction (p := fun u _ ↦ Z.prec u y ∈ lowerSeries Z (i₀ + 2 + j))
        ?_ (by simp only [map_zero, LinearMap.zero_apply]; exact Submodule.zero_mem _)
        (fun a b _ _ ha hb ↦ by
          rw [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ ha hb)
        (fun r a _ ha ↦ by
          rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ r ha) hx
      rintro _ ⟨a, _, b, hb, rfl⟩
      rw [Z.prec_prec a b y]
      have h1 : Z.prec b y ∈ lowerSeries Z (i₀ + 1 + j) :=
        mulSubmodule_lowerSeries_le Z (i₀ + 1 + j) (i₀ + 1) j (by omega) hj rfl
          (prec_mem_mulSubmodule hb hy)
      have h2 : Z.prec y b ∈ lowerSeries Z (j + (i₀ + 1)) :=
        mulSubmodule_lowerSeries_le Z (j + (i₀ + 1)) j (i₀ + 1) hj (by omega) rfl
          (prec_mem_mulSubmodule hy hb)
      rw [Nat.add_comm j (i₀ + 1)] at h2
      have hsum : Z.prec b y + Z.prec y b ∈ lowerSeries Z (i₀ + 1 + j) :=
        Submodule.add_mem _ h1 h2
      have hmem : Z.prec a (Z.prec b y + Z.prec y b) ∈
          mulSubmodule Z ⊤ (lowerSeries Z (i₀ + 1 + j)) :=
        prec_mem_mulSubmodule Submodule.mem_top hsum
      rw [← lowerSeries_succ Z (by omega)] at hmem
      rwa [show i₀ + 2 + j = i₀ + 1 + j + 1 by omega]
termination_by s => s

theorem prec_mem_lowerSeries {Z : ZinbielAlgebra R A} {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    {x y : A} (hx : x ∈ lowerSeries Z i) (hy : y ∈ lowerSeries Z j) :
    Z.prec x y ∈ lowerSeries Z (i + j) :=
  mulSubmodule_lowerSeries_le Z (i + j) i j hi hj rfl (prec_mem_mulSubmodule hx hy)

theorem isIdeal_lowerSeries (Z : ZinbielAlgebra R A) (k : ℕ) : IsIdeal Z (lowerSeries Z k) := by
  rcases k with _ | k
  · rw [lowerSeries_zero]; exact isIdeal_top Z
  · intro x hx y
    have h1 : Z.prec x y ∈ lowerSeries Z (k + 1 + 1) :=
      prec_mem_lowerSeries (i := k + 1) (j := 1) (by omega) le_rfl hx (by simp)
    have h2 : Z.prec y x ∈ lowerSeries Z (1 + (k + 1)) :=
      prec_mem_lowerSeries (i := 1) (j := k + 1) le_rfl (by omega) (by simp) hx
    exact ⟨lowerSeries_antitone Z (by omega) h1, lowerSeries_antitone Z (by omega) h2⟩

/-- The derived series: `Z^{(1)} = Z` (`0 ↦ ⊤`, `1 ↦ ⊤`) and `Z^{(k+1)} = [Z^{(k)}, Z^{(k)}]`
for `k ≥ 1`. -/
def derivedSeries (Z : ZinbielAlgebra R A) : ℕ → Submodule R A
  | 0 => ⊤
  | 1 => ⊤
  | k + 2 => mulSubmodule Z (derivedSeries Z (k + 1)) (derivedSeries Z (k + 1))

@[simp] theorem derivedSeries_zero (Z : ZinbielAlgebra R A) : derivedSeries Z 0 = ⊤ := by rfl
@[simp] theorem derivedSeries_one (Z : ZinbielAlgebra R A) : derivedSeries Z 1 = ⊤ := by rfl

@[simp] theorem derivedSeries_succ (Z : ZinbielAlgebra R A) {k : ℕ} (hk : 1 ≤ k) :
    derivedSeries Z (k + 1) = mulSubmodule Z (derivedSeries Z k) (derivedSeries Z k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; rfl

theorem derivedSeries_le_lowerSeries (Z : ZinbielAlgebra R A) {k : ℕ} (hk : 1 ≤ k) :
    derivedSeries Z k ≤ lowerSeries Z k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; clear hk
  induction m with
  | zero => simp
  | succ m ih =>
    rw [derivedSeries_succ Z (by omega), lowerSeries_succ Z (by omega)]
    exact mulSubmodule_mono le_top ih

/-- A Zinbiel algebra `Z` is nilpotent if `Z^n = ⊥` for some `n ≥ 1`. -/
def IsNilpotent (Z : ZinbielAlgebra R A) : Prop :=
  ∃ n ≥ 1, lowerSeries Z n = ⊥

theorem isNilpotent_def (Z : ZinbielAlgebra R A) :
    IsNilpotent Z = ∃ n ≥ 1, lowerSeries Z n = ⊥ := by rfl

@[simp] theorem isNilpotent_iff {Z : ZinbielAlgebra R A} :
    IsNilpotent Z ↔ ∃ n ≥ 1, lowerSeries Z n = ⊥ := Iff.rfl

/-- A Zinbiel algebra `Z` is solvable if `Z^{(n)} = ⊥` for some `n ≥ 1`. -/
def IsSolvable (Z : ZinbielAlgebra R A) : Prop :=
  ∃ n ≥ 1, derivedSeries Z n = ⊥

theorem isSolvable_def (Z : ZinbielAlgebra R A) :
    IsSolvable Z = ∃ n ≥ 1, derivedSeries Z n = ⊥ := by rfl

@[simp] theorem isSolvable_iff {Z : ZinbielAlgebra R A} :
    IsSolvable Z ↔ ∃ n ≥ 1, derivedSeries Z n = ⊥ := Iff.rfl

/-- Every nilpotent Zinbiel algebra is solvable. -/
theorem IsNilpotent.isSolvable {Z : ZinbielAlgebra R A} (h : IsNilpotent Z) : IsSolvable Z := by
  rcases h with ⟨n, hn, hbot⟩
  exact ⟨n, hn, le_bot_iff.mp (hbot ▸ derivedSeries_le_lowerSeries Z hn)⟩

/-- Join of all nilpotent ideals of `Z` (the nilradical `N(Z)`). -/
def nilradical (Z : ZinbielAlgebra R A) : Submodule R A :=
  sSup {I : Submodule R A | ∃ hI : IsIdeal Z I, IsNilpotent (subalgebraAlg Z hI.isSubalgebra)}

/-- Join of all solvable ideals of `Z` (the radical `R(Z)`). -/
def radical (Z : ZinbielAlgebra R A) : Submodule R A :=
  sSup {I : Submodule R A | ∃ hI : IsIdeal Z I, IsSolvable (subalgebraAlg Z hI.isSubalgebra)}

theorem nilradical_def (Z : ZinbielAlgebra R A) :
    nilradical Z = sSup {I : Submodule R A |
      ∃ hI : IsIdeal Z I, IsNilpotent (subalgebraAlg Z hI.isSubalgebra)} := by rfl

theorem radical_def (Z : ZinbielAlgebra R A) :
    radical Z = sSup {I : Submodule R A |
      ∃ hI : IsIdeal Z I, IsSolvable (subalgebraAlg Z hI.isSubalgebra)} := by rfl

theorem le_nilradical {Z : ZinbielAlgebra R A} {I : Submodule R A} (hI : IsIdeal Z I)
    (hn : IsNilpotent (subalgebraAlg Z hI.isSubalgebra)) : I ≤ nilradical Z :=
  le_sSup ⟨hI, hn⟩

theorem le_radical {Z : ZinbielAlgebra R A} {I : Submodule R A} (hI : IsIdeal Z I)
    (hs : IsSolvable (subalgebraAlg Z hI.isSubalgebra)) : I ≤ radical Z :=
  le_sSup ⟨hI, hs⟩

/-- A Zinbiel algebra `Z` is `k`-abelian if `k ≥ 1` is the smallest positive integer such that
`Z^k` is abelian. -/
def IsKAbelian (Z : ZinbielAlgebra R A) (k : ℕ) : Prop :=
  1 ≤ k ∧ IsAbelian Z (lowerSeries Z k) ∧ ∀ j, 1 ≤ j → j < k → ¬ IsAbelian Z (lowerSeries Z j)

theorem isKAbelian_def (Z : ZinbielAlgebra R A) (k : ℕ) :
    IsKAbelian Z k = (1 ≤ k ∧ IsAbelian Z (lowerSeries Z k) ∧
      ∀ j, 1 ≤ j → j < k → ¬ IsAbelian Z (lowerSeries Z j)) := by rfl

@[simp] theorem isKAbelian_iff {Z : ZinbielAlgebra R A} {k : ℕ} :
    IsKAbelian Z k ↔ 1 ≤ k ∧ IsAbelian Z (lowerSeries Z k) ∧
      ∀ j, 1 ≤ j → j < k → ¬ IsAbelian Z (lowerSeries Z j) := Iff.rfl

end Series

section FieldDefs

variable {F A : Type*} [Field F] [AddCommGroup A] [Module F A]

/-- A Zinbiel algebra `Z` of dimension `n = finrank F A` is supersolvable if there exists a chain
`0 = Z_0 ⊂ Z_1 ⊂ ... ⊂ Z_n = Z` of ideals with `finrank F Z_i = i`. -/
def IsSupersolvable (Z : ZinbielAlgebra F A) : Prop :=
  ∃ chain : Fin (Module.finrank F A + 1) → Submodule F A,
    chain 0 = ⊥ ∧
    chain ⟨Module.finrank F A, Nat.lt_succ_self _⟩ = ⊤ ∧
    Monotone chain ∧
    (∀ i, IsIdeal Z (chain i)) ∧
    (∀ i, Module.finrank F (chain i) = i.1)

theorem isSupersolvable_def (Z : ZinbielAlgebra F A) :
    IsSupersolvable Z =
      (∃ chain : Fin (Module.finrank F A + 1) → Submodule F A,
        chain 0 = ⊥ ∧ chain ⟨Module.finrank F A, Nat.lt_succ_self _⟩ = ⊤ ∧
        Monotone chain ∧ (∀ i, IsIdeal Z (chain i)) ∧
        (∀ i, Module.finrank F (chain i) = i.1)) := by rfl

@[simp] theorem isSupersolvable_iff {Z : ZinbielAlgebra F A} :
    IsSupersolvable Z ↔
      ∃ chain : Fin (Module.finrank F A + 1) → Submodule F A,
        chain 0 = ⊥ ∧ chain ⟨Module.finrank F A, Nat.lt_succ_self _⟩ = ⊤ ∧
        Monotone chain ∧ (∀ i, IsIdeal Z (chain i)) ∧
        (∀ i, Module.finrank F (chain i) = i.1) := Iff.rfl

/-- An `n`-dimensional nilpotent Zinbiel algebra `Z` is `p`-filiform if
`dim(Z^i) = n - p - i + 1` (written in `ℕ` as `n - p + 1 - i`) for `2 ≤ i ≤ n - p + 1`,
with `p < n` when `0 < n` (and `p = 0` when `n = 0`). -/
def IsPFiliform (Z : ZinbielAlgebra F A) (p : ℕ) : Prop :=
  IsNilpotent Z ∧
    (p < Module.finrank F A ∨ (Module.finrank F A = 0 ∧ p = 0)) ∧
    ∀ i, 2 ≤ i → i ≤ Module.finrank F A - p + 1 →
      Module.finrank F (lowerSeries Z i) = Module.finrank F A - p + 1 - i

theorem isPFiliform_def (Z : ZinbielAlgebra F A) (p : ℕ) :
    IsPFiliform Z p =
      (IsNilpotent Z ∧ (p < Module.finrank F A ∨ (Module.finrank F A = 0 ∧ p = 0)) ∧
        ∀ i, 2 ≤ i → i ≤ Module.finrank F A - p + 1 →
          Module.finrank F (lowerSeries Z i) = Module.finrank F A - p + 1 - i) := by rfl

@[simp] theorem isPFiliform_iff {Z : ZinbielAlgebra F A} {p : ℕ} :
    IsPFiliform Z p ↔
      IsNilpotent Z ∧ (p < Module.finrank F A ∨ (Module.finrank F A = 0 ∧ p = 0)) ∧
      ∀ i, 2 ≤ i → i ≤ Module.finrank F A - p + 1 →
        Module.finrank F (lowerSeries Z i) = Module.finrank F A - p + 1 - i := Iff.rfl

/-- Maximum dimension `α(Z)` of an abelian subalgebra of `Z`. -/
noncomputable def alphaInv (Z : ZinbielAlgebra F A) : ℕ :=
  sSup {d : ℕ | ∃ S : Submodule F A, IsSubalgebra Z S ∧ IsAbelian Z S ∧ Module.finrank F S = d}

/-- Maximum dimension `β(Z)` of an abelian ideal of `Z`. -/
noncomputable def betaInv (Z : ZinbielAlgebra F A) : ℕ :=
  sSup {d : ℕ | ∃ I : Submodule F A, IsIdeal Z I ∧ IsAbelian Z I ∧ Module.finrank F I = d}

theorem alphaInv_def (Z : ZinbielAlgebra F A) :
    alphaInv Z = sSup {d : ℕ | ∃ S : Submodule F A,
      IsSubalgebra Z S ∧ IsAbelian Z S ∧ Module.finrank F S = d} := by rfl

theorem betaInv_def (Z : ZinbielAlgebra F A) :
    betaInv Z = sSup {d : ℕ | ∃ I : Submodule F A,
      IsIdeal Z I ∧ IsAbelian Z I ∧ Module.finrank F I = d} := by rfl

section FiniteInvariants

variable [Module.Finite F A]

private theorem bddAbove_alphaInv_set (Z : ZinbielAlgebra F A) :
    BddAbove {d : ℕ | ∃ S : Submodule F A,
      IsSubalgebra Z S ∧ IsAbelian Z S ∧ Module.finrank F S = d} :=
  ⟨Module.finrank F A, fun _ ⟨S, _, _, hd⟩ ↦ hd ▸ Submodule.finrank_le S⟩

private theorem bddAbove_betaInv_set (Z : ZinbielAlgebra F A) :
    BddAbove {d : ℕ | ∃ I : Submodule F A,
      IsIdeal Z I ∧ IsAbelian Z I ∧ Module.finrank F I = d} :=
  ⟨Module.finrank F A, fun _ ⟨I, _, _, hd⟩ ↦ hd ▸ Submodule.finrank_le I⟩

omit [Module.Finite F A] in
private theorem nonempty_alphaInv_set (Z : ZinbielAlgebra F A) :
    ({d : ℕ | ∃ S : Submodule F A,
      IsSubalgebra Z S ∧ IsAbelian Z S ∧ Module.finrank F S = d}).Nonempty :=
  ⟨0, ⊥, isSubalgebra_bot Z, isAbelian_bot Z, finrank_bot F A⟩

omit [Module.Finite F A] in
private theorem nonempty_betaInv_set (Z : ZinbielAlgebra F A) :
    ({d : ℕ | ∃ I : Submodule F A,
      IsIdeal Z I ∧ IsAbelian Z I ∧ Module.finrank F I = d}).Nonempty :=
  ⟨0, ⊥, isIdeal_bot Z, isAbelian_bot Z, finrank_bot F A⟩

theorem finrank_le_alphaInv {Z : ZinbielAlgebra F A} {S : Submodule F A}
    (hsub : IsSubalgebra Z S) (hab : IsAbelian Z S) :
    Module.finrank F S ≤ alphaInv Z :=
  le_csSup (bddAbove_alphaInv_set Z) ⟨S, hsub, hab, rfl⟩

theorem finrank_le_betaInv {Z : ZinbielAlgebra F A} {I : Submodule F A}
    (hid : IsIdeal Z I) (hab : IsAbelian Z I) :
    Module.finrank F I ≤ betaInv Z :=
  le_csSup (bddAbove_betaInv_set Z) ⟨I, hid, hab, rfl⟩

theorem alphaInv_le_iff {Z : ZinbielAlgebra F A} {k : ℕ} :
    alphaInv Z ≤ k ↔
      ∀ S : Submodule F A, IsSubalgebra Z S → IsAbelian Z S → Module.finrank F S ≤ k := by
  refine ⟨fun h S hsub hab ↦ le_trans (finrank_le_alphaInv hsub hab) h, fun h ↦ ?_⟩
  exact csSup_le (nonempty_alphaInv_set Z) fun _ ⟨S, hsub, hab, hd⟩ ↦ hd ▸ h S hsub hab

theorem betaInv_le_iff {Z : ZinbielAlgebra F A} {k : ℕ} :
    betaInv Z ≤ k ↔
      ∀ I : Submodule F A, IsIdeal Z I → IsAbelian Z I → Module.finrank F I ≤ k := by
  refine ⟨fun h I hid hab ↦ le_trans (finrank_le_betaInv hid hab) h, fun h ↦ ?_⟩
  exact csSup_le (nonempty_betaInv_set Z) fun _ ⟨I, hid, hab, hd⟩ ↦ hd ▸ h I hid hab

theorem exists_abelianSubalgebra_finrank_eq_alphaInv (Z : ZinbielAlgebra F A) :
    ∃ S : Submodule F A, IsSubalgebra Z S ∧ IsAbelian Z S ∧ Module.finrank F S = alphaInv Z := by
  have hmem := Nat.sSup_mem (nonempty_alphaInv_set Z) (bddAbove_alphaInv_set Z)
  simpa [alphaInv] using hmem

theorem exists_abelianIdeal_finrank_eq_betaInv (Z : ZinbielAlgebra F A) :
    ∃ I : Submodule F A, IsIdeal Z I ∧ IsAbelian Z I ∧ Module.finrank F I = betaInv Z := by
  have hmem := Nat.sSup_mem (nonempty_betaInv_set Z) (bddAbove_betaInv_set Z)
  simpa [betaInv] using hmem

theorem betaInv_le_alphaInv (Z : ZinbielAlgebra F A) : betaInv Z ≤ alphaInv Z := by
  obtain ⟨I, hI, hab, hd⟩ := exists_abelianIdeal_finrank_eq_betaInv Z
  exact hd ▸ finrank_le_alphaInv hI.isSubalgebra hab

theorem alphaInv_le_finrank (Z : ZinbielAlgebra F A) : alphaInv Z ≤ Module.finrank F A :=
  alphaInv_le_iff.mpr fun S _ _ ↦ Submodule.finrank_le S

theorem alphaInv_lt_finrank_of_not_abelian {Z : ZinbielAlgebra F A}
    (h : ∃ x y : A, Z.prec x y ≠ 0) :
    alphaInv Z < Module.finrank F A := by
  refine Nat.lt_of_le_of_ne (alphaInv_le_finrank Z) ?_
  intro heq
  obtain ⟨S, _, hab, hdim⟩ := exists_abelianSubalgebra_finrank_eq_alphaInv Z
  have htop : S = ⊤ := Submodule.eq_top_of_finrank_eq (hdim.trans heq)
  rcases h with ⟨x, y, hxy⟩
  exact hxy (hab x (htop ▸ Submodule.mem_top) y (htop ▸ Submodule.mem_top))

theorem alphaInv_congr {B : Type*} [AddCommGroup B] [Module F B] [Module.Finite F B]
    {Z₁ : ZinbielAlgebra F A} {Z₂ : ZinbielAlgebra F B} (e : A ≃ₗ[F] B)
    (he : IsZinbielHom Z₁.prec Z₂.prec e.toLinearMap) :
    alphaInv Z₁ = alphaInv Z₂ := by
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hsub, hab, hd⟩ := exists_abelianSubalgebra_finrank_eq_alphaInv Z₁
    rw [← hd, (e.submoduleMap S).finrank_eq]
    exact finrank_le_alphaInv
      ((isSubalgebra_map_iff e he S).mpr hsub) ((isAbelian_map_iff e he S).mpr hab)
  · obtain ⟨T, hsub, hab, hd⟩ := exists_abelianSubalgebra_finrank_eq_alphaInv Z₂
    have he' : IsZinbielHom Z₂.prec Z₁.prec e.symm.toLinearMap := fun x y ↦ e.injective <| by
      simpa using (he (e.symm x) (e.symm y)).symm
    rw [← hd, (e.symm.submoduleMap T).finrank_eq]
    exact finrank_le_alphaInv
      ((isSubalgebra_map_iff e.symm he' T).mpr hsub) ((isAbelian_map_iff e.symm he' T).mpr hab)

theorem betaInv_congr {B : Type*} [AddCommGroup B] [Module F B] [Module.Finite F B]
    {Z₁ : ZinbielAlgebra F A} {Z₂ : ZinbielAlgebra F B} (e : A ≃ₗ[F] B)
    (he : IsZinbielHom Z₁.prec Z₂.prec e.toLinearMap) :
    betaInv Z₁ = betaInv Z₂ := by
  refine le_antisymm ?_ ?_
  · obtain ⟨I, hid, hab, hd⟩ := exists_abelianIdeal_finrank_eq_betaInv Z₁
    rw [← hd, (e.submoduleMap I).finrank_eq]
    exact finrank_le_betaInv
      ((isIdeal_map_iff e he I).mpr hid) ((isAbelian_map_iff e he I).mpr hab)
  · obtain ⟨J, hid, hab, hd⟩ := exists_abelianIdeal_finrank_eq_betaInv Z₂
    have he' : IsZinbielHom Z₂.prec Z₁.prec e.symm.toLinearMap := fun x y ↦ e.injective <| by
      simpa using (he (e.symm x) (e.symm y)).symm
    rw [← hd, (e.symm.submoduleMap J).finrank_eq]
    exact finrank_le_betaInv
      ((isIdeal_map_iff e.symm he' J).mpr hid) ((isAbelian_map_iff e.symm he' J).mpr hab)

/-- If a subspace `S` has codimension at most `1` (`finrank F A - 1 ≤ finrank F S`), then any two
vectors `u, v : A` have a nontrivial linear combination `a • u + b • v ∈ S`. -/
theorem finrank_sub_one_inter_pair {S : Submodule F A}
    (hS : Module.finrank F A - 1 ≤ Module.finrank F S) (u v : A) :
    ∃ a b : F, (a ≠ 0 ∨ b ≠ 0) ∧ a • u + b • v ∈ S := by
  let f : (F × F) →ₗ[F] (A ⧸ S) :=
    { toFun := fun p ↦ S.mkQ (p.1 • u + p.2 • v)
      map_add' := fun p q ↦ by simp [add_smul, add_add_add_comm]
      map_smul' := fun r p ↦ by simp [smul_smul, smul_add] }
  have hq : Module.finrank F (A ⧸ S) ≤ 1 := by
    have := S.finrank_quotient_add_finrank
    omega
  have hker : 0 < Module.finrank F (LinearMap.ker f) := by
    have hrk := f.finrank_range_add_finrank_ker
    have hr : Module.finrank F (LinearMap.range f) ≤ 1 :=
      le_trans (Submodule.finrank_le _) hq
    have h2 : Module.finrank F (F × F) = 2 := by simp
    omega
  have hne : LinearMap.ker f ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hker
    omega
  obtain ⟨p, hp0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine ⟨p.1, p.2, ?_, (Submodule.Quotient.mk_eq_zero S).mp hp0.1⟩
  by_contra hzero
  push Not at hzero
  exact hp0.2 (Prod.ext hzero.1 hzero.2)

end FiniteInvariants

end FieldDefs

/-! ### 3. Section 1 (`nilp`) and Section 2 (`cod1`, `solvcodim1`) -/

section NilpLemma

variable {R A : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A]

/-- Leaf list of a free magma expression `w : FreeMagma α`. -/
def magmaLeaves {α : Type*} : FreeMagma α → List α
  | .of x => [x]
  | .mul w₁ w₂ => magmaLeaves w₁ ++ magmaLeaves w₂

@[simp] theorem magmaLeaves_of {α : Type*} (x : α) : magmaLeaves (FreeMagma.of x) = [x] := by rfl
@[simp] theorem magmaLeaves_mul {α : Type*} (w₁ w₂ : FreeMagma α) :
    magmaLeaves (w₁ * w₂) = magmaLeaves w₁ ++ magmaLeaves w₂ := by rfl

theorem length_magmaLeaves {α : Type*} (w : FreeMagma α) : (magmaLeaves w).length = w.length := by
  induction w with
  | ih1 _ => rfl
  | ih2 _ _ ih₁ ih₂ => simp [FreeMagma.length, ih₁, ih₂]

theorem magmaLeaves_ne_nil {α : Type*} (w : FreeMagma α) : magmaLeaves w ≠ [] := by
  intro h
  have hlen := congrArg List.length h
  rw [length_magmaLeaves, List.length_nil] at hlen
  exact w.length_pos.ne' hlen

/-- Evaluates a magma expression `w : FreeMagma α` in a Zinbiel algebra `Z` along `a : α → A`. -/
def evalMagma (Z : ZinbielAlgebra R A) {α : Type*} (a : α → A) : FreeMagma α → A
  | .of x => a x
  | .mul w₁ w₂ => Z.prec (evalMagma Z a w₁) (evalMagma Z a w₂)

@[simp] theorem evalMagma_of (Z : ZinbielAlgebra R A) {α : Type*} (a : α → A) (x : α) :
    evalMagma Z a (FreeMagma.of x) = a x := by rfl

@[simp] theorem evalMagma_mul (Z : ZinbielAlgebra R A) {α : Type*} (a : α → A)
    (w₁ w₂ : FreeMagma α) :
    evalMagma Z a (w₁ * w₂) = Z.prec (evalMagma Z a w₁) (evalMagma Z a w₂) := by rfl

/-- Left-normed product `[x₁, [x₂, [..., [x_{n-1}, x_n]...]]]` of a nonempty list (returning `0` on
the empty list). -/
def leftNormed (Z : ZinbielAlgebra R A) : List A → A
  | [] => 0
  | [x] => x
  | x :: y :: xs => Z.prec x (leftNormed Z (y :: xs))

@[simp] theorem leftNormed_nil (Z : ZinbielAlgebra R A) : leftNormed Z [] = 0 := by rfl
@[simp] theorem leftNormed_singleton (Z : ZinbielAlgebra R A) (x : A) :
    leftNormed Z [x] = x := by rfl
@[simp] theorem leftNormed_cons_cons (Z : ZinbielAlgebra R A) (x y : A) (xs : List A) :
    leftNormed Z (x :: y :: xs) = Z.prec x (leftNormed Z (y :: xs)) := by rfl

private theorem leftNormed_cons_nonempty (Z : ZinbielAlgebra R A) (x : A)
    {xs : List A} (hxs : xs ≠ []) :
    leftNormed Z (x :: xs) = Z.prec x (leftNormed Z xs) := by
  cases xs with
  | nil => exact (hxs rfl).elim
  | cons y ys => rfl

private theorem leftNormed_prec_mem_span (Z : ZinbielAlgebra R A) {α : Type*} (a : α → A)
    (k : ℕ) (xs ys : List α) (hxs : xs ≠ []) (hys : ys ≠ []) (hk : xs.length + ys.length = k) :
    Z.prec (leftNormed Z (xs.map a)) (leftNormed Z (ys.map a)) ∈ Submodule.span R
      {z : A | ∃ l : List α, l.Perm (xs ++ ys) ∧ z = leftNormed Z (l.map a)} := by
  cases xs with
  | nil => exact (hxs rfl).elim
  | cons x₀ xs' =>
    cases xs' with
    | nil =>
      simp only [List.map_cons, List.map_nil, leftNormed_singleton]
      have hmap : ys.map a ≠ [] := by simpa using hys
      rw [← leftNormed_cons_nonempty Z (a x₀) hmap]
      exact Submodule.subset_span ⟨x₀ :: ys, List.Perm.refl _, rfl⟩
    | cons x₁ xs'' =>
      have hxs' : x₁ :: xs'' ≠ [] := List.cons_ne_nil _ _
      simp only [List.map_cons, leftNormed_cons_cons]
      change Z.prec (Z.prec (a x₀) (leftNormed Z ((x₁ :: xs'').map a)))
        (leftNormed Z (ys.map a)) ∈ _
      rw [Z.prec_prec (a x₀) (leftNormed Z ((x₁ :: xs'').map a)) (leftNormed Z (ys.map a))]
      have hk₁ : (x₁ :: xs'').length + ys.length < k := by rw [← hk]; simp
      have hk₂ : ys.length + (x₁ :: xs'').length < k := by rw [← hk]; simp; omega
      have ih₁ := leftNormed_prec_mem_span Z a ((x₁ :: xs'').length + ys.length)
        (x₁ :: xs'') ys hxs' hys rfl
      have ih₂ := leftNormed_prec_mem_span Z a (ys.length + (x₁ :: xs'').length)
        ys (x₁ :: xs'') hys hxs' rfl
      let T : Submodule R A := Submodule.span R
        {z : A | ∃ l : List α, l.Perm ((x₀ :: x₁ :: xs'') ++ ys) ∧ z = leftNormed Z (l.map a)}
      have hp : ∀ u, u ∈ Submodule.span R
          {z : A | ∃ l : List α, l.Perm ((x₁ :: xs'') ++ ys) ∧ z = leftNormed Z (l.map a)} →
          Z.prec (a x₀) u ∈ T := by
        intro u hu
        refine Submodule.span_induction ?_ (by simp [T.zero_mem])
          (fun u₁ u₂ _ _ h₁ h₂ ↦ by rw [map_add]; exact T.add_mem h₁ h₂)
          (fun r u₁ _ h₁ ↦ by rw [map_smul]; exact T.smul_mem r h₁) hu
        rintro _ ⟨l, hl, rfl⟩
        have hlne : l ≠ [] := by
          intro hnil; subst hnil
          have := hl.length_eq
          simp at this
        have hmap : l.map a ≠ [] := by simpa using hlne
        rw [← leftNormed_cons_nonempty Z (a x₀) hmap]
        exact Submodule.subset_span ⟨x₀ :: l, hl.cons x₀, rfl⟩
      have hp₂ : ∀ u, u ∈ Submodule.span R
          {z : A | ∃ l : List α, l.Perm (ys ++ (x₁ :: xs'')) ∧ z = leftNormed Z (l.map a)} →
          Z.prec (a x₀) u ∈ T := by
        intro u hu
        refine Submodule.span_induction ?_ (by simp [T.zero_mem])
          (fun u₁ u₂ _ _ h₁ h₂ ↦ by rw [map_add]; exact T.add_mem h₁ h₂)
          (fun r u₁ _ h₁ ↦ by rw [map_smul]; exact T.smul_mem r h₁) hu
        rintro _ ⟨l, hl, rfl⟩
        have hlne : l ≠ [] := by
          intro hnil; subst hnil
          have := hl.length_eq
          simp at this
        have hmap : l.map a ≠ [] := by simpa using hlne
        rw [← leftNormed_cons_nonempty Z (a x₀) hmap]
        have hperm : (x₀ :: l).Perm ((x₀ :: x₁ :: xs'') ++ ys) :=
          ((hl.trans List.perm_append_comm).cons x₀)
        exact Submodule.subset_span ⟨x₀ :: l, hperm, rfl⟩
      rw [map_add]
      exact T.add_mem (hp _ ih₁) (hp₂ _ ih₂)
termination_by k

/-- Every magma product of elements in a Zinbiel algebra can be expressed as a linear combination
of left-normed products of permutations of its leaf elements. -/
theorem nilp_lemma (Z : ZinbielAlgebra R A) {α : Type*} (a : α → A) (w : FreeMagma α) :
    evalMagma Z a w ∈ Submodule.span R
      {z : A | ∃ l : List α, l.Perm (magmaLeaves w) ∧ z = leftNormed Z (l.map a)} := by
  induction w with
  | ih1 x => exact Submodule.subset_span ⟨[x], List.Perm.refl _, rfl⟩
  | ih2 w₁ w₂ ih₁ ih₂ =>
    let T : Submodule R A := Submodule.span R
      {z : A | ∃ l : List α, l.Perm (magmaLeaves (w₁ * w₂)) ∧ z = leftNormed Z (l.map a)}
    rw [evalMagma_mul]
    refine Submodule.span_induction
      (p := fun r _ ↦ ∀ s ∈ Submodule.span R
        {z : A | ∃ l : List α, l.Perm (magmaLeaves w₂) ∧ z = leftNormed Z (l.map a)},
        Z.prec r s ∈ T)
      ?_ (fun s _ ↦ by simp [T.zero_mem])
      (fun r₁ r₂ _ _ h₁ h₂ s hs ↦ by
        rw [map_add, LinearMap.add_apply]; exact T.add_mem (h₁ s hs) (h₂ s hs))
      (fun c r _ hr s hs ↦ by
        rw [map_smul, LinearMap.smul_apply]; exact T.smul_mem c (hr s hs))
      ih₁ (evalMagma Z a w₂) ih₂
    rintro _ ⟨l₁, hl₁, rfl⟩ s hs
    have hl₁ne : l₁ ≠ [] := fun h ↦
      magmaLeaves_ne_nil w₁ (List.Perm.eq_nil (h ▸ hl₁.symm))
    refine Submodule.span_induction (p := fun s' _ ↦
        Z.prec (leftNormed Z (l₁.map a)) s' ∈ T) ?_ (by simp [T.zero_mem])
      (fun s₁ s₂ _ _ h₁ h₂ ↦ by rw [map_add]; exact T.add_mem h₁ h₂)
      (fun c s' _ h' ↦ by rw [map_smul]; exact T.smul_mem c h') hs
    rintro _ ⟨l₂, hl₂, rfl⟩
    have hl₂ne : l₂ ≠ [] := fun h ↦
      magmaLeaves_ne_nil w₂ (List.Perm.eq_nil (h ▸ hl₂.symm))
    have hmem := leftNormed_prec_mem_span Z a (l₁.length + l₂.length) l₁ l₂ hl₁ne hl₂ne rfl
    refine Submodule.span_le.mpr ?_ hmem
    rintro _ ⟨l, hl, rfl⟩
    exact Submodule.subset_span ⟨l, hl.trans (by rw [magmaLeaves_mul]; exact hl₁.append hl₂), rfl⟩

/-- Any left-normed product of `k ≥ 1` elements belongs to `lowerSeries Z k`. -/
theorem leftNormed_mem_lowerSeries (Z : ZinbielAlgebra R A) :
    ∀ l : List A, ∀ k : ℕ, 1 ≤ k → l.length = k → leftNormed Z l ∈ lowerSeries Z k
  | [], k, hk, hl => by simp at hl; omega
  | [x], 1, _, _ => by simp
  | [x], k + 2, _, hl => by simp at hl
  | x :: y :: xs, 1, _, hl => by simp at hl
  | x :: y :: xs, k + 2, _, hl => by
    have hxs : (y :: xs).length = k + 1 := by simp only [List.length_cons] at hl ⊢; omega
    have ih := leftNormed_mem_lowerSeries Z (y :: xs) (k + 1) (by omega) hxs
    rw [leftNormed_cons_cons, lowerSeries_succ Z (by omega)]
    exact prec_mem_mulSubmodule Submodule.mem_top ih

/-- If `Z^n = ⊥` (`n ≥ 1`), then every magma product of `≥ n` elements in `Z` is zero. -/
theorem nilpotent_evalMagma_eq_zero {Z : ZinbielAlgebra R A} {n : ℕ} (hn : 1 ≤ n)
    (hbot : lowerSeries Z n = ⊥) {α : Type*} (a : α → A) (w : FreeMagma α)
    (hw : n ≤ w.length) : evalMagma Z a w = 0 := by
  have hmem := nilp_lemma Z a w
  have hle : Submodule.span R
      {z : A | ∃ l : List α, l.Perm (magmaLeaves w) ∧ z = leftNormed Z (l.map a)} ≤
      lowerSeries Z w.length := by
    rw [Submodule.span_le]
    rintro _ ⟨l, hl, rfl⟩
    have hlen : (l.map a).length = w.length := by
      rw [List.length_map, hl.length_eq, length_magmaLeaves]
    exact leftNormed_mem_lowerSeries Z (l.map a) w.length (by omega) hlen
  have hfin : evalMagma Z a w ∈ lowerSeries Z n :=
    lowerSeries_antitone Z hw (hle hmem)
  rwa [hbot, Submodule.mem_bot] at hfin

end NilpLemma

/-! ### 4. Section 2: Codimension-one abelian subalgebras (`cod1` and `solvcodim1`) -/

section CodimOne

variable {F A : Type*} [Field F] [AddCommGroup A] [Module F A]

/-- Helper: if `A ⧸ S` has dimension `1` and `z ∉ S`, then `S ⊔ F ∙ z = ⊤`. -/
theorem sup_span_singleton_eq_top_of_finrank_quot_eq_one {S : Submodule F A}
    (hq : Module.finrank F (A ⧸ S) = 1) {z : A} (hz : z ∉ S) :
    S ⊔ Submodule.span F {z} = ⊤ := by
  have : Module.Finite F (A ⧸ S) := Module.finite_of_finrank_eq_succ hq
  have hq0 : S.mkQ z ≠ 0 := fun h ↦ hz ((Submodule.Quotient.mk_eq_zero S).mp h)
  have hspan : Submodule.span F {S.mkQ z} = (⊤ : Submodule F (A ⧸ S)) := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [finrank_span_singleton hq0, hq]
  rw [eq_top_iff]
  intro y _
  have hy : S.mkQ y ∈ Submodule.span F {S.mkQ z} := hspan.symm ▸ Submodule.mem_top
  rcases Submodule.mem_span_singleton.mp hy with ⟨c, hc⟩
  have hdiff : y - c • z ∈ S := by
    rw [← Submodule.Quotient.mk_eq_zero S]
    change S.mkQ (y - c • z) = 0
    rw [map_sub, map_smul, hc, sub_self]
  have heq : y = (y - c • z) + c • z := by abel
  rw [heq]
  exact Submodule.add_mem _ (Submodule.mem_sup_left hdiff)
    (Submodule.mem_sup_right (Submodule.mem_span_singleton.mpr ⟨c, rfl⟩))

/-- Over any field, every abelian subalgebra of codimension one in a Zinbiel algebra is a two-sided
ideal. -/
theorem abelian_subalgebra_codim_one_isIdeal (Z : ZinbielAlgebra F A) (S : Submodule F A)
    (hab : IsAbelian Z S) (hcod : Module.finrank F (A ⧸ S) = 1) :
    IsIdeal Z S := by
  have hnt : Nontrivial (A ⧸ S) := Module.nontrivial_of_finrank_eq_succ hcod
  obtain ⟨q, hq⟩ := exists_ne (0 : A ⧸ S)
  obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective S q
  have hz : z ∉ S := fun hmem ↦ hq ((Submodule.Quotient.mk_eq_zero S).mpr hmem)
  have htop : S ⊔ Submodule.span F {z} = ⊤ :=
    sup_span_singleton_eq_top_of_finrank_quot_eq_one hcod hz
  have hleft : ∀ a ∈ S, Z.prec z a ∈ S := by
    intro a ha
    by_contra hnot
    have htop' := sup_span_singleton_eq_top_of_finrank_quot_eq_one hcod hnot
    have hzmem : z ∈ S ⊔ Submodule.span F {Z.prec z a} := htop' ▸ Submodule.mem_top
    rcases Submodule.mem_sup.mp hzmem with ⟨s₁, hs₁, w, hw, hzw⟩
    rcases Submodule.mem_span_singleton.mp hw with ⟨c, rfl⟩
    have hz' : z = s₁ + c • Z.prec z a := hzw.symm
    have hcalc : Z.prec z a = 0 := by
      calc Z.prec z a = Z.prec (s₁ + c • Z.prec z a) a := by rw [← hz']
        _ = Z.prec s₁ a + c • Z.prec (Z.prec z a) a := by simp
        _ = 0 + c • Z.prec z (Z.prec a a + Z.prec a a) := by
          rw [hab s₁ hs₁ a ha, Z.prec_prec z a a]
        _ = 0 := by rw [hab a ha a ha, add_zero, map_zero, smul_zero, zero_add]
    exact hnot (hcalc ▸ S.zero_mem)
  have hright : ∀ a ∈ S, Z.prec a z ∈ S := by
    intro a ha
    by_contra hnot
    have htop' := sup_span_singleton_eq_top_of_finrank_quot_eq_one hcod hnot
    have hzmem : z ∈ S ⊔ Submodule.span F {Z.prec a z} := htop' ▸ Submodule.mem_top
    rcases Submodule.mem_sup.mp hzmem with ⟨s₁, hs₁, w, hw, hzw⟩
    rcases Submodule.mem_span_singleton.mp hw with ⟨c, rfl⟩
    have hz' : z = s₁ + c • Z.prec a z := hzw.symm
    have hza : Z.prec z a ∈ S := hleft a ha
    have hmid : Z.prec a (Z.prec a z) = 0 := by
      have h0 : Z.prec (Z.prec a a) z = 0 := by rw [hab a ha a ha, map_zero, LinearMap.zero_apply]
      rw [Z.prec_prec a a z, map_add, hab a ha (Z.prec z a) hza, add_zero] at h0
      exact h0
    have hcalc : Z.prec a z = 0 := by
      calc Z.prec a z = Z.prec a (s₁ + c • Z.prec a z) := by rw [← hz']
        _ = Z.prec a s₁ + c • Z.prec a (Z.prec a z) := by simp
        _ = 0 := by rw [hab a ha s₁ hs₁, hmid, smul_zero, zero_add]
    exact hnot (hcalc ▸ S.zero_mem)
  intro x hx y
  have hymem : y ∈ S ⊔ Submodule.span F {z} := htop ▸ Submodule.mem_top
  rcases Submodule.mem_sup.mp hymem with ⟨s, hs, w, hw, hy⟩
  rcases Submodule.mem_span_singleton.mp hw with ⟨c, rfl⟩
  rw [← hy]
  simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply]
  exact ⟨S.add_mem (hab.isSubalgebra x hx s hs) (S.smul_mem c (hright x hx)),
    S.add_mem (hab.isSubalgebra s hs x hx) (S.smul_mem c (hleft x hx))⟩

/-- If an `n`-dimensional Zinbiel algebra over a field `F` satisfies `α(Z) = n - 1`, then
`β(Z) = n - 1`. -/
theorem betaInv_eq_sub_one_of_alphaInv_eq_sub_one [Module.Finite F A]
    (Z : ZinbielAlgebra F A) (hα : alphaInv Z = Module.finrank F A - 1) :
    betaInv Z = Module.finrank F A - 1 := by
  refine le_antisymm (hα ▸ betaInv_le_alphaInv Z) ?_
  rcases Nat.eq_zero_or_pos (Module.finrank F A) with h0 | hpos
  · rw [h0]; simp
  · obtain ⟨S, _, hab, hdim⟩ := exists_abelianSubalgebra_finrank_eq_alphaInv Z
    have hcod : Module.finrank F (A ⧸ S) = 1 := by
      have := S.finrank_quotient_add_finrank
      omega
    have hid := abelian_subalgebra_codim_one_isIdeal Z S hab hcod
    calc Module.finrank F A - 1 = alphaInv Z := hα.symm
      _ = Module.finrank F S := hdim.symm
      _ ≤ betaInv Z := finrank_le_betaInv hid hab

end CodimOne

/-! ### 5. Structure-constants builders and coordinate linear independence helpers -/

section StructConstants

variable {R : Type*} [CommSemiring R]

/-- Bilinear Zinbiel-type operation on `Fin d → R` defined by structure constants `c i j m`,
where `[eᵢ, eⱼ] = ∑ m, c i j m • eₘ`. -/
def structPrec {d : ℕ} (c : Fin d → Fin d → Fin d → R) :
    (Fin d → R) →ₗ[R] (Fin d → R) →ₗ[R] (Fin d → R) :=
  LinearMap.mk₂ R (fun x y m ↦ ∑ i : Fin d, ∑ j : Fin d, x i * y j * c i j m)
    (fun x₁ x₂ y ↦ funext fun m ↦ by
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib])
    (fun r x y ↦ funext fun m ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum])
    (fun x y₁ y₂ ↦ funext fun m ↦ by
      simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib])
    (fun r x y ↦ funext fun m ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring)

theorem structPrec_apply {d : ℕ} (c : Fin d → Fin d → Fin d → R)
    (x y : Fin d → R) (m : Fin d) :
    structPrec c x y m = ∑ i : Fin d, ∑ j : Fin d, x i * y j * c i j m := by rfl

@[simp] theorem structPrec_single {d : ℕ} (c : Fin d → Fin d → Fin d → R) (i j m : Fin d) :
    structPrec c (Pi.single i 1) (Pi.single j 1) m = c i j m := by
  rw [structPrec_apply]
  rw [Finset.sum_eq_single i _ (fun h ↦ (h (Finset.mem_univ i)).elim)]
  · rw [Finset.sum_eq_single j _ (fun h ↦ (h (Finset.mem_univ j)).elim)]
    · simp
    · intro b _ hb; simp [hb]
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    simp [ha]

theorem isZinbielOp_structPrec_iff {d : ℕ} (c : Fin d → Fin d → Fin d → R) :
    IsZinbielOp (structPrec c) ↔
      ∀ i j k m : Fin d,
        ∑ p : Fin d, c i j p * c p k m = ∑ q : Fin d, c i q m * (c j k q + c k j q) := by
  rw [isZinbielOp_iff]
  constructor
  · intro h i j k m
    have hijk := congrFun (h (Pi.single i 1) (Pi.single j 1) (Pi.single k 1)) m
    have h1 : structPrec c (Pi.single i (1 : R)) (Pi.single j (1 : R)) = c i j :=
      funext (structPrec_single c i j)
    have h2 : structPrec c (Pi.single j (1 : R)) (Pi.single k (1 : R)) = c j k :=
      funext (structPrec_single c j k)
    have h3 : structPrec c (Pi.single k (1 : R)) (Pi.single j (1 : R)) = c k j :=
      funext (structPrec_single c k j)
    rw [h1, h2, h3] at hijk
    simp only [structPrec_apply, Pi.add_apply] at hijk
    have hsum1 :
        (∑ p : Fin d, ∑ q : Fin d, c i j p * (Pi.single k (1 : R) : Fin d → R) q * c p q m) =
        ∑ p : Fin d, c i j p * c p k m := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.sum_eq_single k _ (fun hb ↦ (hb (Finset.mem_univ k)).elim)]
      · simp
      · intro q _ hq; simp [hq]
    have hsum2 :
        (∑ a : Fin d, ∑ q : Fin d,
          (Pi.single i (1 : R) : Fin d → R) a * (c j k q + c k j q) * c a q m) =
        ∑ q : Fin d, c i q m * (c j k q + c k j q) := by
      rw [Finset.sum_eq_single i _ (fun hb ↦ (hb (Finset.mem_univ i)).elim)]
      · refine Finset.sum_congr rfl fun q _ ↦ ?_
        simp [mul_comm]
      · intro a _ ha
        exact Finset.sum_eq_zero fun q _ ↦ by simp [ha]
    rw [hsum1, hsum2] at hijk
    exact hijk
  · intro h x y z
    ext m
    simp only [structPrec_apply, Pi.add_apply]
    have hL : (∑ p : Fin d, ∑ k : Fin d,
        (∑ i : Fin d, ∑ j : Fin d, x i * y j * c i j p) * z k * c p k m) =
        ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
          x i * y j * z k * ∑ p : Fin d, c i j p * c p k m := by
      calc (∑ p : Fin d, ∑ k : Fin d,
            (∑ i : Fin d, ∑ j : Fin d, x i * y j * c i j p) * z k * c p k m)
          = ∑ p : Fin d, ∑ k : Fin d, ∑ i : Fin d, ∑ j : Fin d,
              x i * y j * z k * (c i j p * c p k m) := by
            refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
            simp_rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            ring
        _ = ∑ p : Fin d, ∑ i : Fin d, ∑ k : Fin d, ∑ j : Fin d,
              x i * y j * z k * (c i j p * c p k m) := by
            refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_comm
        _ = ∑ i : Fin d, ∑ p : Fin d, ∑ k : Fin d, ∑ j : Fin d,
              x i * y j * z k * (c i j p * c p k m) := Finset.sum_comm
        _ = ∑ i : Fin d, ∑ p : Fin d, ∑ j : Fin d, ∑ k : Fin d,
              x i * y j * z k * (c i j p * c p k m) := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun p _ ↦ Finset.sum_comm
        _ = ∑ i : Fin d, ∑ j : Fin d, ∑ p : Fin d, ∑ k : Fin d,
              x i * y j * z k * (c i j p * c p k m) := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
        _ = ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ p : Fin d,
              x i * y j * z k * (c i j p * c p k m) := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
        _ = ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
              x i * y j * z k * ∑ p : Fin d, c i j p * c p k m := by
            simp_rw [← Finset.mul_sum]
    have hR : (∑ i : Fin d, ∑ q : Fin d, x i *
        ((∑ j : Fin d, ∑ k : Fin d, y j * z k * c j k q) +
          (∑ k : Fin d, ∑ j : Fin d, z k * y j * c k j q)) * c i q m) =
        ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
          x i * y j * z k * ∑ q : Fin d, c i q m * (c j k q + c k j q) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : ∀ q : Fin d,
          x i * ((∑ j : Fin d, ∑ k : Fin d, y j * z k * c j k q) +
            (∑ k : Fin d, ∑ j : Fin d, z k * y j * c k j q)) * c i q m =
          ∑ j : Fin d, ∑ k : Fin d, x i * y j * z k * (c i q m * (c j k q + c k j q)) := by
        intro q
        rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
          (f := fun k j ↦ z k * y j * c k j q)]
        rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring
      calc (∑ q : Fin d, x i * ((∑ j : Fin d, ∑ k : Fin d, y j * z k * c j k q) +
              (∑ k : Fin d, ∑ j : Fin d, z k * y j * c k j q)) * c i q m)
          = ∑ q : Fin d, ∑ j : Fin d, ∑ k : Fin d,
              x i * y j * z k * (c i q m * (c j k q + c k j q)) := by
            refine Finset.sum_congr rfl fun q _ ↦ hi q
        _ = ∑ j : Fin d, ∑ q : Fin d, ∑ k : Fin d,
              x i * y j * z k * (c i q m * (c j k q + c k j q)) := Finset.sum_comm
        _ = ∑ j : Fin d, ∑ k : Fin d, ∑ q : Fin d,
              x i * y j * z k * (c i q m * (c j k q + c k j q)) := by
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
        _ = ∑ j : Fin d, ∑ k : Fin d,
              x i * y j * z k * ∑ q : Fin d, c i q m * (c j k q + c k j q) := by
            simp_rw [← Finset.mul_sum]
    rw [hL, hR]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ ?_
    rw [h i j k m]

/-- Builds a `ZinbielAlgebra R (Fin d → R)` from structure constants `c`. -/
def ofStruct {d : ℕ} (c : Fin d → Fin d → Fin d → R)
    (hc : IsZinbielOp (structPrec c)) : ZinbielAlgebra R (Fin d → R) :=
  ZinbielAlgebra.ofIsZinbielOp (structPrec c) hc

theorem ofStruct_prec_apply {d : ℕ} (c : Fin d → Fin d → Fin d → R)
    (hc : IsZinbielOp (structPrec c)) (x y : Fin d → R) (m : Fin d) :
    (ofStruct c hc).prec x y m = ∑ i : Fin d, ∑ j : Fin d, x i * y j * c i j m := by rfl

@[simp] theorem ofStruct_prec_single {d : ℕ} (c : Fin d → Fin d → Fin d → R)
    (hc : IsZinbielOp (structPrec c)) (i j m : Fin d) :
    (ofStruct c hc).prec (Pi.single i 1) (Pi.single j 1) m = c i j m :=
  structPrec_single c i j m

/-- Pushes a `ℚ`-verified structure-constant Zinbiel condition to any `F`-algebra over `ℚ`
(such as `ℂ`). -/
theorem isZinbielOp_structPrec_ratCast {F : Type*} [Field F] [CharZero F] {d : ℕ}
    (c : Fin d → Fin d → Fin d → ℚ)
    (h : ∀ i j k m : Fin d,
      ∑ p : Fin d, c i j p * c p k m = ∑ q : Fin d, c i q m * (c j k q + c k j q)) :
    IsZinbielOp (structPrec (fun i j m ↦ (c i j m : F))) := by
  rw [isZinbielOp_structPrec_iff]
  intro i j k m
  have hcast := congrArg (Rat.cast : ℚ → F) (h i j k m)
  simpa [Rat.cast_sum, Rat.cast_mul, Rat.cast_add] using hcast

/-- Every finite-dimensional space `Fin d → F` is spanned by the standard basis vectors
`Pi.single j 1`. -/
theorem span_range_piSingle_eq_top (F : Type*) [Field F] (d : ℕ) :
    Submodule.span F (Set.range (fun j : Fin d ↦ Pi.single j (1 : F))) = ⊤ := by
  rw [show (fun j : Fin d ↦ Pi.single j (1 : F)) = ⇑(Pi.basisFun F (Fin d)) from
    funext fun j ↦ (Pi.basisFun_apply F (Fin d) j).symm]
  exact (Pi.basisFun F (Fin d)).span_eq

/-- Lower-triangular pivot criterion: if `v : Fin k → (Fin d → F)` has `p : Fin k → Fin d` with
`v i (p i) ≠ 0` and `v i (p j) = 0` for `j < i`, then `v` is linearly independent and its span
has dimension `k`. -/
theorem finrank_span_range_eq_of_tri {F : Type*} [Field F] {k d : ℕ}
    (v : Fin k → (Fin d → F)) (p : Fin k → Fin d)
    (hdiag : ∀ i : Fin k, v i (p i) ≠ 0)
    (hbelow : ∀ i j : Fin k, j < i → v i (p j) = 0) :
    Module.finrank F (Submodule.span F (Set.range v)) = k := by
  have hli : LinearIndependent F v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hidx : ∀ m : ℕ, ∀ j : Fin k, j.1 = m → g j = 0 := by
      intro m
      induction m using Nat.strongRecOn with
      | ind m ih =>
        intro j hjm
        have hcoord := congrFun hg (p j)
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hcoord
        have hsplit : ∑ x : Fin k, g x * v x (p j) = g j * v j (p j) := by
          refine Finset.sum_eq_single j ?_ (fun h ↦ (h (Finset.mem_univ j)).elim)
          intro x _ hxj
          rcases lt_or_gt_of_ne hxj with hlt | hgt
          · rw [ih x.1 (hjm ▸ hlt) x rfl, zero_mul]
          · rw [hbelow x j hgt, mul_zero]
        rw [hsplit] at hcoord
        exact (mul_eq_zero.mp hcoord).resolve_right (hdiag j)
    exact hidx i.1 i rfl
  rw [finrank_span_eq_card hli, Fintype.card_fin]

end StructConstants

end Papers.arxiv_2202_03214
