module

/- Source paper attribution (adapted work):
   Adapted from: Huarong Zhang and Dongsheng Zhao, "The Sheaf Representation of Residuated
   Lattices", arXiv:2211.15922 (v2), https://arxiv.org/abs/2211.15922 (ENTICS Vol. 2, 2023,
   entics:10399, https://doi.org/10.46298/entics.10399). Copyright (c) 2022-2023 H. Zhang,
   D. Zhao, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (CC BY 4.0
   Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source paper;
   no endorsement by the original authors is implied.
-/

public import Mathlib.Topology.Bases
public import Papers.arxiv_2211_15922.FilterQuotient

/-!
# Prime Spectrum, Stone Topology, and Germ Filters of Residuated Lattices

This module develops the prime filter theory and spectral topology of bounded commutative
residuated lattices: prime filters and their filter-intersection characterization, the prime
spectrum `PrimeSpectrum L` equipped with its Stone topology `{D(X) | X ⊆ L}` and principal basic
open basis `{D(a) | a ∈ L}`, the stalk germ filters `O(P)` and associated open sets `V(a)`, Zorn
separation of filters from outside elements by prime filters, and the intersection formulas
`⋂ P, P = {1}` and `⋂ P, O(P) = {1}`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2211_15922`:

- `exists_topologicalSpace_isTopologicalBasis_iff`: characterization of families of subsets forming
  a topological basis for some topology on a type `X`.
- `ResiduatedFilter.IsPrime`, `ResiduatedFilter.isPrime_iff_inf_le`,
  `ResiduatedFilter.isPrime_iff_inter_subset`, `ResiduatedFilter.comap`: prime filters of a
  bounded commutative residuated lattice, their characterization via binary filter intersections,
  and pullbacks along residuated lattice morphisms.
- `PrimeSpectrum`, `PrimeSpectrum.comap`: bundled prime spectrum `Spec(L)` and contravariant
  functoriality along residuated lattice morphisms.
- `PrimeSpectrum.basicOpenSet`, `PrimeSpectrum.basicOpen`, `PrimeSpectrum.instTopologicalSpace`,
  `PrimeSpectrum.isOpen_iff_exists_filter`, `PrimeSpectrum.isTopologicalBasis_range_basicOpen`:
  open sets `D(X)` and `D(a)`, the Stone topology on `PrimeSpectrum L`, filter representation of
  open sets, and the topological basis `{D(a) | a ∈ L}`.
- `PrimeSpectrum.germsFilter`, `PrimeSpectrum.germsOpen`, `PrimeSpectrum.isOpen_germsOpen`:
  proper subfilter `O(P) ≤ P` and openness of `V(a) = {P ∈ Spec(L) | a ∈ O(P)}`.
- `ResiduatedFilter.exists_prime_ge_notMem`, `ResiduatedFilter.mem_iff_forall_prime`,
  `PrimeSpectrum.iInter_coe_eq_singleton_one`, `PrimeSpectrum.iInter_germsFilter_eq_singleton_one`:
  prime filter separation and intersections of all prime filters and all germ filters.
- `exists_prime_germsFilter_eq_and_proper_not_isPrime`, `exists_prime_germsFilter_lt`: concrete
  non-idempotent and Heyting chain benchmarks witnessing proper non-prime filters, `O(P) = P`, and
  strict inclusion `O(P) < P`.

## Source correspondence

Corresponds to
`The_sheaf_representations_of_residuated_lattices.tex`:

- Definition 2.8: `Papers.arxiv_2211_15922.ResiduatedFilter.IsPrime`,
  `Papers.arxiv_2211_15922.PrimeSpectrum`.
- Lemma 2.9: `Papers.arxiv_2211_15922.ResiduatedFilter.isPrime_iff_inf_le`,
  `Papers.arxiv_2211_15922.ResiduatedFilter.isPrime_iff_inter_subset`.
- Lemma 2.10: `Papers.arxiv_2211_15922.PrimeSpectrum.basicOpenSet`,
  `Papers.arxiv_2211_15922.PrimeSpectrum.basicOpen`,
  `Papers.arxiv_2211_15922.PrimeSpectrum.basicOpenSet_mono`,
  `Papers.arxiv_2211_15922.PrimeSpectrum.basicOpenSet_span`.
- Lemma 2.11:
  `Papers.arxiv_2211_15922.exists_topologicalSpace_isTopologicalBasis_iff`.
- Theorem 2.12: `Papers.arxiv_2211_15922.PrimeSpectrum.basicOpenSet_univ`,
  `Papers.arxiv_2211_15922.PrimeSpectrum.basicOpen_one`,
  `Papers.arxiv_2211_15922.PrimeSpectrum.basicOpenSet_inter`,
  `Papers.arxiv_2211_15922.PrimeSpectrum.basicOpenSet_iUnion`,
  `Papers.arxiv_2211_15922.PrimeSpectrum.instTopologicalSpace`.
- Remark 2.13: `Papers.arxiv_2211_15922.PrimeSpectrum.isOpen_iff_exists_filter`.
- Theorem 2.14:
  `Papers.arxiv_2211_15922.PrimeSpectrum.isTopologicalBasis_range_basicOpen`.
- Proposition 2.15: `Papers.arxiv_2211_15922.PrimeSpectrum.germsFilter`,
  `Papers.arxiv_2211_15922.PrimeSpectrum.germsFilter_isProper`,
  `Papers.arxiv_2211_15922.PrimeSpectrum.germsFilter_le`.
- Lemma 3.8: `Papers.arxiv_2211_15922.PrimeSpectrum.germsOpen`,
  `Papers.arxiv_2211_15922.PrimeSpectrum.isOpen_germsOpen`.
- Lemma 3.15: `Papers.arxiv_2211_15922.ResiduatedFilter.exists_prime_ge_notMem`.
- Proposition 3.16: `Papers.arxiv_2211_15922.PrimeSpectrum.iInter_coe_eq_singleton_one`,
  `Papers.arxiv_2211_15922.PrimeSpectrum.sInter_range_coe_eq_singleton_one`.
- Corollary 3.17:
  `Papers.arxiv_2211_15922.PrimeSpectrum.iInter_germsFilter_eq_singleton_one`,
  `Papers.arxiv_2211_15922.PrimeSpectrum.sInter_range_germsFilter_eq_singleton_one`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2211_15922

open PaperLib
open BoundedCommResiduatedLattice

/-! ### Section 1: Characterization of Topological Bases -/

/-- A collection `B` of subsets of `X` is a topological basis for some topology on `X` if and only
if the members of `B` cover `X` and for every `V₁, V₂ ∈ B` and `x ∈ V₁ ∩ V₂` there exists `V ∈ B`
such that `x ∈ V` and `V ⊆ V₁ ∩ V₂`. -/
theorem exists_topologicalSpace_isTopologicalBasis_iff {X : Type*} (B : Set (Set X)) :
    (∃ t : TopologicalSpace X, @TopologicalSpace.IsTopologicalBasis X t B) ↔
      ⋃₀ B = Set.univ ∧
        ∀ V₁ ∈ B, ∀ V₂ ∈ B, ∀ x ∈ V₁ ∩ V₂, ∃ V ∈ B, x ∈ V ∧ V ⊆ V₁ ∩ V₂ where
  mp := fun ⟨_, ht⟩ ↦ ⟨ht.sUnion_eq, ht.exists_subset_inter⟩
  mpr := fun ⟨hcov, hinter⟩ ↦
    ⟨TopologicalSpace.generateFrom B,
      @TopologicalSpace.IsTopologicalBasis.mk X (TopologicalSpace.generateFrom B) B hinter hcov rfl⟩

/-! ### Section 2: Prime Filters and the Prime Spectrum -/

namespace ResiduatedFilter

section PrimeFilter
variable {L : Type*} [BoundedCommResiduatedLattice L]

/-- A filter `P` of a bounded commutative residuated lattice `L` is prime if `P` is proper and
`x ⊔ y ∈ P` implies `x ∈ P` or `y ∈ P` for all `x, y : L`. -/
def IsPrime (P : ResiduatedFilter L) : Prop :=
  P.IsProper ∧ ∀ ⦃x y : L⦄, x ⊔ y ∈ P → x ∈ P ∨ y ∈ P
/-- Definitional unfolding of `ResiduatedFilter.IsPrime`. -/
theorem isPrime_def (P : ResiduatedFilter L) :
    P.IsPrime = (P.IsProper ∧ ∀ ⦃x y : L⦄, x ⊔ y ∈ P → x ∈ P ∨ y ∈ P) := rfl
/-- Unfolding equivalence for `ResiduatedFilter.IsPrime`. -/
@[grind =] theorem isPrime_iff {P : ResiduatedFilter L} :
    P.IsPrime ↔ P.IsProper ∧ ∀ ⦃x y : L⦄, x ⊔ y ∈ P → x ∈ P ∨ y ∈ P := Iff.rfl
/-- Every prime filter is a proper filter. -/
theorem IsPrime.isProper {P : ResiduatedFilter L} (hP : P.IsPrime) : P.IsProper := hP.1
/-- No prime filter equals the improper filter `⊤`. -/
theorem IsPrime.ne_top {P : ResiduatedFilter L} (hP : P.IsPrime) : P ≠ ⊤ :=
  isProper_iff_ne_top.mp hP.isProper
/-- The bottom element `⊥` never belongs to a prime filter. -/
theorem IsPrime.bot_notMem {P : ResiduatedFilter L} (hP : P.IsPrime) : (⊥ : L) ∉ P :=
  isProper_iff_bot_notMem.mp hP.isProper
/-- Join-primality projection: if `P` is prime and `x ⊔ y ∈ P`, then `x ∈ P` or `y ∈ P`. -/
theorem IsPrime.mem_or_mem {P : ResiduatedFilter L} (hP : P.IsPrime) {x y : L}
    (hxy : x ⊔ y ∈ P) : x ∈ P ∨ y ∈ P := hP.2 hxy
/-- The improper filter `⊤` is not prime. -/
@[simp] theorem not_isPrime_top : ¬ (⊤ : ResiduatedFilter L).IsPrime := fun h ↦ h.ne_top rfl

/-- For a prime filter `P`, a join `x ⊔ y` belongs to `P` if and only if `x ∈ P` or `y ∈ P`. -/
theorem sup_mem_iff_of_isPrime {P : ResiduatedFilter L} {x y : L} (hP : P.IsPrime) :
    x ⊔ y ∈ P ↔ x ∈ P ∨ y ∈ P where
  mp h := hP.mem_or_mem h
  mpr h := h.elim (fun hx ↦ P.mem_of_le hx le_sup_left) (fun hy ↦ P.mem_of_le hy le_sup_right)
/-- Dot-notation alias of `ResiduatedFilter.sup_mem_iff_of_isPrime`. -/
theorem IsPrime.sup_mem_iff {P : ResiduatedFilter L} (hP : P.IsPrime) {x y : L} :
    x ⊔ y ∈ P ↔ x ∈ P ∨ y ∈ P := sup_mem_iff_of_isPrime hP

/-- A proper filter `P` is prime if and only if `F₁ ⊓ F₂ ≤ P` implies `F₁ ≤ P` or `F₂ ≤ P` for all
filters `F₁, F₂ : ResiduatedFilter L`. -/
theorem isPrime_iff_inf_le {P : ResiduatedFilter L} (hP : P.IsProper) :
    P.IsPrime ↔ ∀ F₁ F₂ : ResiduatedFilter L, F₁ ⊓ F₂ ≤ P → F₁ ≤ P ∨ F₂ ≤ P where
  mp hPrime F₁ F₂ hinf := by
    rw [Classical.or_iff_not_imp_left]
    intro hnot₁ y hy
    obtain ⟨x, hx₁, hxP⟩ := Set.not_subset.mp hnot₁
    have hxy : x ⊔ y ∈ F₁ ⊓ F₂ :=
      mem_inf.mpr ⟨F₁.mem_of_le hx₁ le_sup_left, F₂.mem_of_le hy le_sup_right⟩
    exact (hPrime.mem_or_mem (hinf hxy)).resolve_left hxP
  mpr h := by
    refine ⟨hP, fun {x y} hxy ↦ ?_⟩
    have hle : principal x ⊓ principal y ≤ P := by
      rw [principal_inf_principal]
      exact principal_le_iff.mpr hxy
    exact (h (principal x) (principal y) hle).imp principal_le_iff.mp principal_le_iff.mp

/-- Set-inclusion form of `ResiduatedFilter.isPrime_iff_inf_le`: a proper filter `P` is prime if and
only if `(F₁ : Set L) ∩ F₂ ⊆ P` implies `(F₁ : Set L) ⊆ P` or `(F₂ : Set L) ⊆ P` for all filters
`F₁, F₂ : ResiduatedFilter L`. -/
theorem isPrime_iff_inter_subset {P : ResiduatedFilter L} (hP : P.IsProper) :
    P.IsPrime ↔
      ∀ F₁ F₂ : ResiduatedFilter L,
        (F₁ : Set L) ∩ F₂ ⊆ P → (F₁ : Set L) ⊆ P ∨ (F₂ : Set L) ⊆ P :=
  isPrime_iff_inf_le hP
/-- If `P` is a prime filter and `F₁ ⊓ F₂ ≤ P`, then `F₁ ≤ P` or `F₂ ≤ P`. -/
theorem IsPrime.inf_le {P : ResiduatedFilter L} (hP : P.IsPrime)
    {F₁ F₂ : ResiduatedFilter L} (h : F₁ ⊓ F₂ ≤ P) : F₁ ≤ P ∨ F₂ ≤ P :=
  (isPrime_iff_inf_le hP.isProper).mp hP F₁ F₂ h
end PrimeFilter

section Comap
variable {L L' : Type*} [BoundedCommResiduatedLattice L] [BoundedCommResiduatedLattice L']

/-- Pullback of a filter `F : ResiduatedFilter L'` along a residuated lattice morphism
`f : ResiduatedLatticeHom L L'`. -/
def comap (f : ResiduatedLatticeHom L L') (F : ResiduatedFilter L') : ResiduatedFilter L where
  carrier := f ⁻¹' (F : Set L')
  one_mem' := by change f 1 ∈ F; rw [f.map_one]; exact F.one_mem
  mem_of_le' {_ _} hx hxy := F.mem_of_le hx (f.monotone hxy)
  mul_mem' {x y} hx hy := by change f (x * y) ∈ F; rw [f.map_mul]; exact F.mul_mem hx hy
/-- Definitional unfolding of `ResiduatedFilter.comap`. -/
theorem coe_comap (f : ResiduatedLatticeHom L L') (F : ResiduatedFilter L') :
    ((comap f F : ResiduatedFilter L) : Set L) = f ⁻¹' (F : Set L') := rfl
/-- Membership in `ResiduatedFilter.comap f F` holds if and only if `f x ∈ F`. -/
@[simp, grind =] theorem mem_comap {f : ResiduatedLatticeHom L L'} {F : ResiduatedFilter L'}
    {x : L} : x ∈ comap f F ↔ f x ∈ F := Iff.rfl

/-- Pulling back a proper filter along a residuated lattice morphism yields a proper filter. -/
theorem IsProper.comap {F : ResiduatedFilter L'} (hF : F.IsProper)
    (f : ResiduatedLatticeHom L L') : (ResiduatedFilter.comap f F).IsProper := by
  rw [isProper_iff_bot_notMem, mem_comap, f.map_bot]
  exact isProper_iff_bot_notMem.mp hF

/-- Pulling back a prime filter along a residuated lattice morphism yields a prime filter. -/
theorem IsPrime.comap {P : ResiduatedFilter L'} (hP : P.IsPrime)
    (f : ResiduatedLatticeHom L L') : (ResiduatedFilter.comap f P).IsPrime := by
  refine ⟨hP.isProper.comap f, fun {x y} hxy ↦ ?_⟩
  rw [mem_comap, f.map_sup] at hxy
  exact hP.mem_or_mem hxy
end Comap
end ResiduatedFilter

/-- The prime spectrum `Spec(L)` of a bounded commutative residuated lattice `L`, consisting of all
bundled prime filters of `L`. -/
structure PrimeSpectrum (L : Type*) [BoundedCommResiduatedLattice L] where
  /-- The underlying filter of a point of the prime spectrum. -/
  asFilter : ResiduatedFilter L
  /-- Proof that the underlying filter is prime. -/
  isPrime : asFilter.IsPrime

namespace PrimeSpectrum

section Basic
variable {L : Type*} [BoundedCommResiduatedLattice L]

/-- Membership coercion viewing a prime filter `P : PrimeSpectrum L` as a subset of `L`. -/
instance instSetLike : SetLike (PrimeSpectrum L) L where
  coe P := (P.asFilter : Set L)
  coe_injective
    | ⟨_, _⟩, ⟨_, _⟩, h => by
      congr
      exact SetLike.coe_injective h

/-- Two points of `PrimeSpectrum L` are equal if and only if they contain the same elements. -/
@[ext] theorem ext {P Q : PrimeSpectrum L} (h : ∀ x, x ∈ P ↔ x ∈ Q) : P = Q := SetLike.ext h
/-- The projection `asFilter : PrimeSpectrum L → ResiduatedFilter L` is injective. -/
theorem asFilter_injective : Function.Injective (asFilter (L := L))
  | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl
/-- Equality of underlying filters characterizes equality in `PrimeSpectrum L`. -/
@[simp, grind =] theorem asFilter_inj {P Q : PrimeSpectrum L} :
    P.asFilter = Q.asFilter ↔ P = Q := asFilter_injective.eq_iff
/-- Underlying set of `P.asFilter` coincides with `(P : Set L)`. -/
@[simp, grind =] theorem coe_asFilter (P : PrimeSpectrum L) :
    (P.asFilter : Set L) = (P : Set L) := rfl
/-- Membership in `P.asFilter` coincides with membership in `P`. -/
@[simp, grind =] theorem mem_asFilter {P : PrimeSpectrum L} {x : L} :
    x ∈ P.asFilter ↔ x ∈ P := Iff.rfl
/-- Membership in a constructed point of `PrimeSpectrum L` reduces to membership in the filter. -/
@[simp] theorem mem_mk {F : ResiduatedFilter L} {hF : F.IsPrime} {x : L} :
    x ∈ (⟨F, hF⟩ : PrimeSpectrum L) ↔ x ∈ F := Iff.rfl
/-- Every point of `PrimeSpectrum L` has a proper underlying filter. -/
theorem isProper (P : PrimeSpectrum L) : P.asFilter.IsProper := P.isPrime.isProper
/-- Underlying set of a prime filter is never `Set.univ`. -/
theorem coe_ne_univ (P : PrimeSpectrum L) : (P : Set L) ≠ Set.univ := P.isProper
/-- Every prime filter contains the multiplicative unit `1`. -/
@[simp] theorem one_mem (P : PrimeSpectrum L) : (1 : L) ∈ P := P.asFilter.one_mem
/-- Every prime filter contains the greatest element `⊤`. -/
@[simp] theorem top_mem (P : PrimeSpectrum L) : (⊤ : L) ∈ P := P.asFilter.top_mem
/-- No prime filter contains the bottom element `⊥`. -/
@[simp] theorem bot_notMem (P : PrimeSpectrum L) : (⊥ : L) ∉ P := P.isPrime.bot_notMem
/-- Upward closure of a prime filter: `x ∈ P` and `x ≤ y` imply `y ∈ P`. -/
theorem mem_of_le (P : PrimeSpectrum L) {x y : L} (hx : x ∈ P) (hxy : x ≤ y) : y ∈ P :=
  P.asFilter.mem_of_le hx hxy
/-- Multiplicative closure of a prime filter: `x ∈ P` and `y ∈ P` imply `x * y ∈ P`. -/
theorem mul_mem (P : PrimeSpectrum L) {x y : L} (hx : x ∈ P) (hy : y ∈ P) : x * y ∈ P :=
  P.asFilter.mul_mem hx hy
/-- Meet closure of a prime filter: `x ∈ P` and `y ∈ P` imply `x ⊓ y ∈ P`. -/
theorem inf_mem (P : PrimeSpectrum L) {x y : L} (hx : x ∈ P) (hy : y ∈ P) : x ⊓ y ∈ P :=
  P.asFilter.inf_mem hx hy
/-- A binary join `x ⊔ y` belongs to `P : PrimeSpectrum L` iff `x ∈ P` or `y ∈ P`. -/
@[simp, grind =] theorem sup_mem_iff {P : PrimeSpectrum L} {x y : L} :
    x ⊔ y ∈ P ↔ x ∈ P ∨ y ∈ P := P.isPrime.sup_mem_iff
/-- A monoidal product `x * y` belongs to `P : PrimeSpectrum L` iff `x ∈ P` and `y ∈ P`. -/
@[simp, grind =] theorem mul_mem_iff {P : PrimeSpectrum L} {x y : L} :
    x * y ∈ P ↔ x ∈ P ∧ y ∈ P := P.asFilter.mul_mem_iff
/-- A binary meet `x ⊓ y` belongs to `P : PrimeSpectrum L` iff `x ∈ P` and `y ∈ P`. -/
@[simp, grind =] theorem inf_mem_iff {P : PrimeSpectrum L} {x y : L} :
    x ⊓ y ∈ P ↔ x ∈ P ∧ y ∈ P := P.asFilter.inf_mem_iff
/-- On a subsingleton residuated lattice, `PrimeSpectrum L` is empty. -/
instance instIsEmpty [Subsingleton L] : IsEmpty (PrimeSpectrum L) :=
  ⟨fun P ↦ P.bot_notMem (Subsingleton.elim (⊥ : L) 1 ▸ P.one_mem)⟩
end Basic

/-! ### Section 3: Stone Topology on `PrimeSpectrum L` -/

section StoneTopology
variable {L : Type*} [BoundedCommResiduatedLattice L]

/-- The spectral open set `D(X) = {P ∈ Spec(L) | ¬ X ⊆ P}` associated with a subset `X ⊆ L`. -/
def basicOpenSet (X : Set L) : Set (PrimeSpectrum L) :=
  {P : PrimeSpectrum L | ¬ X ⊆ (P : Set L)}
/-- Definitional unfolding of `PrimeSpectrum.basicOpenSet`. -/
theorem basicOpenSet_def (X : Set L) :
    basicOpenSet X = {P : PrimeSpectrum L | ¬ X ⊆ (P : Set L)} := rfl
/-- A prime filter `P` belongs to `basicOpenSet X` if and only if `¬ X ⊆ P`. -/
theorem mem_basicOpenSet_iff_not_subset {P : PrimeSpectrum L} {X : Set L} :
    P ∈ basicOpenSet X ↔ ¬ X ⊆ (P : Set L) := Iff.rfl
/-- A prime filter `P` belongs to `basicOpenSet X` if and only if some `x ∈ X` satisfies
`x ∉ P`. -/
@[simp, grind =] theorem mem_basicOpenSet_iff {P : PrimeSpectrum L} {X : Set L} :
    P ∈ basicOpenSet X ↔ ∃ x ∈ X, x ∉ P := by
  rw [mem_basicOpenSet_iff_not_subset, Set.not_subset]; rfl
/-- For a bundled filter `F : ResiduatedFilter L`, `P ∈ basicOpenSet (F : Set L)` holds if and
only if `¬ F ≤ P.asFilter`. -/
theorem mem_basicOpenSet_filter_iff {P : PrimeSpectrum L} {F : ResiduatedFilter L} :
    P ∈ basicOpenSet (F : Set L) ↔ ¬ F ≤ P.asFilter := Iff.rfl

/-- The principal basic open set `D(a) = D({a}) = {P ∈ Spec(L) | a ∉ P}` for `a : L`. -/
def basicOpen (a : L) : Set (PrimeSpectrum L) := basicOpenSet {a}
/-- Definitional unfolding of `PrimeSpectrum.basicOpen`. -/
theorem basicOpen_def (a : L) : basicOpen a = basicOpenSet {a} := rfl
/-- A prime filter `P` belongs to `basicOpen a` if and only if `a ∉ P`. -/
@[simp, grind =] theorem mem_basicOpen_iff {P : PrimeSpectrum L} {a : L} :
    P ∈ basicOpen a ↔ a ∉ P := by simp [basicOpen_def]
/-- Inclusion of subsets induces inclusion of spectral open sets: `X ⊆ Y` implies
`D(X) ⊆ D(Y)`. -/
theorem basicOpenSet_mono {X Y : Set L} (hXY : X ⊆ Y) : basicOpenSet X ⊆ basicOpenSet Y :=
  fun _ hP hYP ↦ hP (hXY.trans hYP)
/-- Order-reversing monotonicity of `basicOpen`: `a ≤ b` implies `D(b) ⊆ D(a)`. -/
theorem basicOpen_anti {a b : L} (hab : a ≤ b) : basicOpen b ⊆ basicOpen a :=
  fun P hP ↦ mem_basicOpen_iff.mpr fun ha ↦ (mem_basicOpen_iff.mp hP) (P.mem_of_le ha hab)

/-- Replacing `X` by its generated filter `ResiduatedFilter.span X` leaves `D(X)` unchanged:
`D(⟨X⟩) = D(X)`. -/
@[simp, grind =] theorem basicOpenSet_span (X : Set L) :
    basicOpenSet (ResiduatedFilter.span X : Set L) = basicOpenSet X := by
  refine Set.Subset.antisymm (fun P hP ↦ ?_) (basicOpenSet_mono (ResiduatedFilter.subset_span X))
  rw [mem_basicOpenSet_filter_iff, ResiduatedFilter.span_le] at hP
  exact hP
/-- Symmetric form of `PrimeSpectrum.basicOpenSet_span`: `D(X) = D(⟨X⟩)`. -/
theorem basicOpenSet_eq_basicOpenSet_span (X : Set L) :
    basicOpenSet X = basicOpenSet (ResiduatedFilter.span X : Set L) := (basicOpenSet_span X).symm
/-- For a principal filter `ResiduatedFilter.principal a`, `D(⟨a⟩) = D(a)`. -/
theorem basicOpenSet_principal (a : L) :
    basicOpenSet (ResiduatedFilter.principal a : Set L) = basicOpen a := by
  rw [ResiduatedFilter.principal_def, basicOpenSet_span, basicOpen_def]
/-- The spectral open set of the empty subset is empty. -/
@[simp, grind =] theorem basicOpenSet_empty : basicOpenSet (∅ : Set L) = ∅ := by ext P; simp
/-- The spectral open set of the whole lattice `L` is the whole spectrum `Spec(L)`. -/
@[simp, grind =] theorem basicOpenSet_univ : basicOpenSet (Set.univ : Set L) = Set.univ :=
  Set.eq_univ_of_forall fun P ↦ mem_basicOpenSet_iff.mpr ⟨⊥, trivial, P.bot_notMem⟩
/-- The basic open set `D(1)` is empty. -/
@[simp, grind =] theorem basicOpen_one : basicOpen (1 : L) = ∅ :=
  Set.eq_empty_of_forall_notMem fun P hP ↦ (mem_basicOpen_iff.mp hP) P.one_mem
/-- The spectral open set `D({1})` is empty. -/
@[simp, grind =] theorem basicOpenSet_singleton_one : basicOpenSet ({1} : Set L) = ∅ :=
  basicOpen_one
/-- The basic open set `D(⊥)` is the entire prime spectrum. -/
@[simp, grind =] theorem basicOpen_bot : basicOpen (⊥ : L) = Set.univ :=
  Set.eq_univ_of_forall fun P ↦ mem_basicOpen_iff.mpr P.bot_notMem

/-- Binary intersection of filter-indexed open sets satisfies `D(F) ∩ D(G) = D(F ⊓ G)`. -/
theorem basicOpenSet_filter_inter (F G : ResiduatedFilter L) :
    basicOpenSet (F : Set L) ∩ basicOpenSet (G : Set L) =
      basicOpenSet ((F ⊓ G : ResiduatedFilter L) : Set L) := by
  ext P
  rw [Set.mem_inter_iff, mem_basicOpenSet_filter_iff, mem_basicOpenSet_filter_iff,
    mem_basicOpenSet_filter_iff]
  exact ⟨fun ⟨hF, hG⟩ hFG ↦ (P.isPrime.inf_le hFG).elim hF hG,
    fun hFG ↦ ⟨fun hF ↦ hFG (inf_le_left.trans hF), fun hG ↦ hFG (inf_le_right.trans hG)⟩⟩

/-- Binary intersection of arbitrary spectral open sets satisfies
`D(X) ∩ D(Y) = D(⟨X⟩ ⊓ ⟨Y⟩)`. -/
theorem basicOpenSet_inter (X Y : Set L) :
    basicOpenSet X ∩ basicOpenSet Y =
      basicOpenSet
        ((ResiduatedFilter.span X ⊓ ResiduatedFilter.span Y : ResiduatedFilter L) : Set L) := by
  rw [← basicOpenSet_span X, ← basicOpenSet_span Y, basicOpenSet_filter_inter]

/-- Binary intersection of principal basic open sets satisfies `D(a) ∩ D(b) = D(a ⊔ b)`. -/
theorem basicOpen_inter (a b : L) : basicOpen a ∩ basicOpen b = basicOpen (a ⊔ b) := by
  rw [basicOpen_def a, basicOpen_def b, basicOpenSet_inter, ← ResiduatedFilter.principal_def,
    ← ResiduatedFilter.principal_def, ResiduatedFilter.principal_inf_principal,
    basicOpenSet_principal]
/-- Join formula for principal basic open sets: `D(a ⊔ b) = D(a) ∩ D(b)`. -/
theorem basicOpen_sup (a b : L) : basicOpen (a ⊔ b) = basicOpen a ∩ basicOpen b :=
  (basicOpen_inter a b).symm
/-- Multiplication formula for principal basic open sets: `D(a * b) = D(a) ∪ D(b)`. -/
theorem basicOpen_mul (a b : L) : basicOpen (a * b) = basicOpen a ∪ basicOpen b := by
  ext P; simp only [mem_basicOpen_iff, mul_mem_iff, Set.mem_union]; exact not_and_or
/-- Meet formula for principal basic open sets: `D(a ⊓ b) = D(a) ∪ D(b)`. -/
theorem basicOpen_inf (a b : L) : basicOpen (a ⊓ b) = basicOpen a ∪ basicOpen b := by
  ext P; simp only [mem_basicOpen_iff, inf_mem_iff, Set.mem_union]; exact not_and_or

/-- Indexed union identity `D(⋃ i, X i) = ⋃ i, D(X i)`. -/
theorem basicOpenSet_iUnion {ι : Sort*} (X : ι → Set L) :
    basicOpenSet (⋃ i, X i) = ⋃ i, basicOpenSet (X i) := by
  ext P
  simp only [mem_basicOpenSet_iff, Set.mem_iUnion]
  exact ⟨fun ⟨x, ⟨i, hxi⟩, hxP⟩ ↦ ⟨i, x, hxi, hxP⟩,
    fun ⟨i, x, hxi, hxP⟩ ↦ ⟨x, ⟨i, hxi⟩, hxP⟩⟩

/-- Union of a collection of subsets satisfies `D(⋃₀ S) = ⋃ X ∈ S, D(X)`. -/
theorem basicOpenSet_sUnion (S : Set (Set L)) :
    basicOpenSet (⋃₀ S) = ⋃ X ∈ S, basicOpenSet X := by
  rw [Set.sUnion_eq_biUnion, basicOpenSet_iUnion]
  exact Set.iUnion_congr fun _ ↦ basicOpenSet_iUnion _

/-- Binary union identity `D(X ∪ Y) = D(X) ∪ D(Y)`. -/
theorem basicOpenSet_union (X Y : Set L) :
    basicOpenSet (X ∪ Y) = basicOpenSet X ∪ basicOpenSet Y := by
  ext P
  simp only [mem_basicOpenSet_iff, Set.mem_union]
  exact ⟨fun ⟨x, hx, hxP⟩ ↦ hx.imp (fun h ↦ ⟨x, h, hxP⟩) (fun h ↦ ⟨x, h, hxP⟩),
    fun h ↦ h.elim (fun ⟨x, hx, hxP⟩ ↦ ⟨x, Or.inl hx, hxP⟩)
      (fun ⟨x, hx, hxP⟩ ↦ ⟨x, Or.inr hx, hxP⟩)⟩

/-- Decomposition of `D(X)` into principal basic open sets: `D(X) = ⋃ a ∈ X, D(a)`. -/
theorem basicOpenSet_eq_biUnion_basicOpen (X : Set L) :
    basicOpenSet X = ⋃ a ∈ X, basicOpen a := by
  conv_lhs => rw [← Set.biUnion_of_singleton X]
  rw [basicOpenSet_iUnion]
  exact Set.iUnion_congr fun a ↦ (basicOpenSet_iUnion _).trans rfl

/-- The Stone topology on `PrimeSpectrum L`, whose open sets are `{D(X) | X ⊆ L}`. -/
instance instTopologicalSpace : TopologicalSpace (PrimeSpectrum L) where
  IsOpen U := ∃ X : Set L, U = basicOpenSet X
  isOpen_univ := ⟨Set.univ, basicOpenSet_univ.symm⟩
  isOpen_inter := by
    rintro _ _ ⟨X, rfl⟩ ⟨Y, rfl⟩
    exact ⟨((ResiduatedFilter.span X ⊓ ResiduatedFilter.span Y : ResiduatedFilter L) : Set L),
      basicOpenSet_inter X Y⟩
  isOpen_sUnion S hS := by
    choose f hf using hS
    refine ⟨⋃ U : S, f U.1 U.2, ?_⟩
    rw [basicOpenSet_iUnion, Set.sUnion_eq_iUnion]
    exact Set.iUnion_congr fun U ↦ hf U.1 U.2

/-- A subset `U` of `PrimeSpectrum L` is open in the Stone topology if and only if `U = D(X)` for
some subset `X ⊆ L`. -/
theorem isOpen_iff_exists_set {U : Set (PrimeSpectrum L)} :
    IsOpen U ↔ ∃ X : Set L, U = basicOpenSet X := Iff.rfl
/-- Every set of the form `D(X)` is open in the Stone topology on `PrimeSpectrum L`. -/
theorem isOpen_basicOpenSet (X : Set L) : IsOpen (basicOpenSet X) := ⟨X, rfl⟩
/-- Every principal basic open set `D(a)` is open in the Stone topology on `PrimeSpectrum L`. -/
theorem isOpen_basicOpen (a : L) : IsOpen (basicOpen a) := isOpen_basicOpenSet {a}

/-- Open sets of `PrimeSpectrum L` are precisely the filter-indexed open sets `{D(F) | F}`. -/
theorem isOpen_iff_exists_filter {U : Set (PrimeSpectrum L)} :
    IsOpen U ↔ ∃ F : ResiduatedFilter L, U = basicOpenSet (F : Set L) where
  mp := fun ⟨X, hX⟩ ↦ ⟨ResiduatedFilter.span X, hX.trans (basicOpenSet_span X).symm⟩
  mpr := fun ⟨F, hF⟩ ↦ ⟨(F : Set L), hF⟩

/-- The family `{D(a) | a ∈ L}` of principal basic open sets forms a topological basis for the
Stone topology on `PrimeSpectrum L`. -/
theorem isTopologicalBasis_range_basicOpen :
    TopologicalSpace.IsTopologicalBasis (Set.range (basicOpen : L → Set (PrimeSpectrum L))) := by
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
  · rintro _ ⟨a, rfl⟩; exact isOpen_basicOpen a
  · intro P U hPU hU
    obtain ⟨X, rfl⟩ := isOpen_iff_exists_set.mp hU
    obtain ⟨a, haX, haP⟩ := mem_basicOpenSet_iff.mp hPU
    exact ⟨basicOpen a, ⟨a, rfl⟩, mem_basicOpen_iff.mpr haP,
      basicOpenSet_mono (Set.singleton_subset_iff.mpr haX)⟩
end StoneTopology

section Comap
variable {L L' : Type*} [BoundedCommResiduatedLattice L] [BoundedCommResiduatedLattice L']

/-- Contravariant spectral map `Spec(L') → Spec(L)` induced by a residuated lattice morphism
`f : ResiduatedLatticeHom L L'`. -/
def comap (f : ResiduatedLatticeHom L L') (P : PrimeSpectrum L') : PrimeSpectrum L where
  asFilter := ResiduatedFilter.comap f P.asFilter
  isPrime := P.isPrime.comap f
/-- Underlying filter of `PrimeSpectrum.comap f P` is `ResiduatedFilter.comap f P.asFilter`. -/
@[simp, grind =] theorem asFilter_comap (f : ResiduatedLatticeHom L L') (P : PrimeSpectrum L') :
    (comap f P).asFilter = ResiduatedFilter.comap f P.asFilter := rfl
/-- Membership characterization for `PrimeSpectrum.comap f P`: `x ∈ comap f P ↔ f x ∈ P`. -/
@[simp, grind =] theorem mem_comap {f : ResiduatedLatticeHom L L'} {P : PrimeSpectrum L'}
    {x : L} : x ∈ comap f P ↔ f x ∈ P := Iff.rfl
/-- Preimage of `D(X)` under `PrimeSpectrum.comap f` is `D(f '' X)`. -/
theorem preimage_comap_basicOpenSet (f : ResiduatedLatticeHom L L') (X : Set L) :
    comap f ⁻¹' basicOpenSet X = basicOpenSet (f '' X) := by ext P; simp
/-- Preimage of `D(a)` under `PrimeSpectrum.comap f` is `D(f a)`. -/
@[simp, grind =] theorem preimage_comap_basicOpen (f : ResiduatedLatticeHom L L') (a : L) :
    comap f ⁻¹' basicOpen a = basicOpen (f a) := by ext P; simp

/-- The spectral map `PrimeSpectrum.comap f` is continuous with respect to the Stone topology. -/
theorem continuous_comap (f : ResiduatedLatticeHom L L') : Continuous (comap f) := by
  refine continuous_def.mpr fun U hU ↦ ?_
  obtain ⟨X, rfl⟩ := isOpen_iff_exists_set.mp hU
  rw [preimage_comap_basicOpenSet]
  exact isOpen_basicOpenSet (f '' X)
end Comap

/-! ### Section 4: Stalk Germ Filters `O(P)` and Associated Open Sets `V(a)` -/

section GermsFilterAndOpen
variable {L : Type*} [BoundedCommResiduatedLattice L]

/-- The stalk germ filter `O(P) = {x ∈ L | ∃ a ∉ P, a ⊔ x = 1}` associated with a prime filter
`P : PrimeSpectrum L`. -/
def germsFilter (P : PrimeSpectrum L) : ResiduatedFilter L where
  carrier := {x : L | ∃ a : L, a ∉ P ∧ a ⊔ x = 1}
  one_mem' := ⟨⊥, P.bot_notMem, bot_sup_eq 1⟩
  mem_of_le' := fun {_ _} ⟨a, haP, hax⟩ hxy ↦
    ⟨a, haP, one_le_iff.mp (hax ▸ sup_le_sup_left hxy a)⟩
  mul_mem' := by
    rintro x y ⟨a, haP, hax⟩ ⟨b, hbP, hby⟩
    refine ⟨a ⊔ b, fun hab ↦ (P.sup_mem_iff.mp hab).elim haP hbP, ?_⟩
    have hx1 : (a ⊔ b) ⊔ x = 1 :=
      one_le_iff.mp (hax ▸ sup_le_sup_right (le_sup_left : a ≤ a ⊔ b) x)
    have hy1 : (a ⊔ b) ⊔ y = 1 :=
      one_le_iff.mp (hby ▸ sup_le_sup_right (le_sup_right : b ≤ a ⊔ b) y)
    have hmul : ((a ⊔ b) ⊔ x) * ((a ⊔ b) ⊔ y) ≤ (a ⊔ b) ⊔ x * y :=
      sup_mul_sup_le (a ⊔ b) x y
    rw [hx1, hy1, one_mul] at hmul
    exact one_le_iff.mp hmul

/-- Underlying set of `P.germsFilter` is `{x : L | ∃ a : L, a ∉ P ∧ a ⊔ x = 1}`. -/
theorem coe_germsFilter (P : PrimeSpectrum L) :
    (P.germsFilter : Set L) = {x : L | ∃ a : L, a ∉ P ∧ a ⊔ x = 1} := rfl
/-- Membership characterization for `P.germsFilter`: `x ∈ O(P)` iff `a ⊔ x = 1` for some
`a ∉ P`. -/
@[simp, grind =] theorem mem_germsFilter_iff {P : PrimeSpectrum L} {x : L} :
    x ∈ P.germsFilter ↔ ∃ a : L, a ∉ P ∧ a ⊔ x = 1 := Iff.rfl

/-- For every prime filter `P`, the germ filter `O(P)` is contained in `P`. -/
theorem germsFilter_le (P : PrimeSpectrum L) : P.germsFilter ≤ P.asFilter := by
  intro x hx
  obtain ⟨a, haP, hax⟩ := mem_germsFilter_iff.mp hx
  have hmem : a ⊔ x ∈ P := hax.symm ▸ P.one_mem
  exact (P.sup_mem_iff.mp hmem).resolve_left haP
/-- Set-inclusion form of `PrimeSpectrum.germsFilter_le`: `(P.germsFilter : Set L) ⊆ P`. -/
theorem coe_germsFilter_subset (P : PrimeSpectrum L) : (P.germsFilter : Set L) ⊆ P :=
  P.germsFilter_le
/-- For every prime filter `P`, the germ filter `O(P)` is a proper filter of `L`. -/
theorem germsFilter_isProper (P : PrimeSpectrum L) : P.germsFilter.IsProper :=
  ResiduatedFilter.isProper_iff_bot_notMem.mpr fun hbot ↦ P.bot_notMem (P.germsFilter_le hbot)
/-- Every stalk `L / O(P)` at `P : PrimeSpectrum L` is a nontrivial residuated lattice. -/
instance instNontrivialGermsFilterQuotient (P : PrimeSpectrum L) :
    Nontrivial P.germsFilter.Quotient :=
  ResiduatedFilter.Quotient.nontrivial_iff_isProper.mpr P.germsFilter_isProper

/-- The subset `V(a) = {P ∈ Spec(L) | a ∈ O(P)}` of prime filters whose germ filter contains
`a : L`. -/
def germsOpen (a : L) : Set (PrimeSpectrum L) := {P : PrimeSpectrum L | a ∈ P.germsFilter}
/-- Definitional unfolding of `PrimeSpectrum.germsOpen`. -/
theorem germsOpen_def (a : L) : germsOpen a = {P : PrimeSpectrum L | a ∈ P.germsFilter} := rfl
/-- A prime filter `P` belongs to `germsOpen a` if and only if `a ∈ P.germsFilter`. -/
@[simp, grind =] theorem mem_germsOpen_iff {P : PrimeSpectrum L} {a : L} :
    P ∈ germsOpen a ↔ a ∈ P.germsFilter := Iff.rfl

/-- Expressing `V(a)` as a union of basic open sets `⋃ (b : L) (_ : b ⊔ a = 1), D(b)`. -/
theorem germsOpen_eq_biUnion (a : L) :
    germsOpen a = ⋃ (b : L) (_ : b ⊔ a = 1), basicOpen b := by
  ext P
  simp only [mem_germsOpen_iff, mem_germsFilter_iff, Set.mem_iUnion, mem_basicOpen_iff, exists_prop]
  exact ⟨fun ⟨b, hbP, hba⟩ ↦ ⟨b, hba, hbP⟩, fun ⟨b, hba, hbP⟩ ↦ ⟨b, hbP, hba⟩⟩

/-- For every `a : L`, `V(a)` is open in the Stone topology on `PrimeSpectrum L`. -/
theorem isOpen_germsOpen (a : L) : IsOpen (germsOpen a) := by
  rw [germsOpen_eq_biUnion]
  exact isOpen_iUnion fun b ↦ isOpen_iUnion fun _ ↦ isOpen_basicOpen b
/-- `V(1)` equals the whole prime spectrum `Spec(L)`. -/
@[simp, grind =] theorem germsOpen_one : germsOpen (1 : L) = Set.univ :=
  Set.eq_univ_of_forall fun P ↦ P.germsFilter.one_mem
/-- `V(⊥)` is empty because every `O(P)` is proper. -/
@[simp, grind =] theorem germsOpen_bot : germsOpen (⊥ : L) = ∅ :=
  Set.eq_empty_of_forall_notMem fun P hP ↦
    (ResiduatedFilter.isProper_iff_bot_notMem.mp P.germsFilter_isProper) hP
/-- Monotonicity of `V(a)`: `a ≤ b` implies `V(a) ⊆ V(b)`. -/
theorem germsOpen_mono {a b : L} (hab : a ≤ b) : germsOpen a ⊆ germsOpen b :=
  fun P hP ↦ P.germsFilter.mem_of_le hP hab
/-- Multiplicative intersection identity `V(a * b) = V(a) ∩ V(b)`. -/
theorem germsOpen_mul (a b : L) : germsOpen (a * b) = germsOpen a ∩ germsOpen b := by
  ext P; simp only [mem_germsOpen_iff, ResiduatedFilter.mul_mem_iff, Set.mem_inter_iff]
/-- Meet intersection identity `V(a ⊓ b) = V(a) ∩ V(b)`. -/
theorem germsOpen_inf (a b : L) : germsOpen (a ⊓ b) = germsOpen a ∩ germsOpen b := by
  ext P; simp only [mem_germsOpen_iff, ResiduatedFilter.inf_mem_iff, Set.mem_inter_iff]
end GermsFilterAndOpen

end PrimeSpectrum

/-! ### Section 5: Prime Filter Separation and Intersection Theorems -/

namespace ResiduatedFilter
section Separation
variable {L : Type*} [BoundedCommResiduatedLattice L]

/-- Prime filter separation: for every filter `F : ResiduatedFilter L` and element `a ∉ F`, there
exists a prime filter `P : PrimeSpectrum L` such that `F ≤ P.asFilter` and `a ∉ P`. -/
theorem exists_prime_ge_notMem {F : ResiduatedFilter L} {a : L} (ha : a ∉ F) :
    ∃ P : PrimeSpectrum L, F ≤ P.asFilter ∧ a ∉ P := by
  let S : Set (ResiduatedFilter L) := {G : ResiduatedFilter L | F ≤ G ∧ a ∉ G}
  have hFS : F ∈ S := ⟨le_rfl, ha⟩
  obtain ⟨M, hFM, hMax⟩ := zorn_le_nonempty₀ S
    (fun c hcS hchain y hyc ↦ by
      have hne : c.Nonempty := ⟨y, hyc⟩
      refine ⟨sSup c, ⟨(hcS hyc).1.trans (le_sSup hyc), ?_⟩, fun _ hz ↦ le_sSup hz⟩
      intro haSup
      have haMem : a ∈ ((sSup c : ResiduatedFilter L) : Set L) := haSup
      rw [coe_sSup_of_directedOn hne hchain.directedOn, Set.mem_iUnion₂] at haMem
      obtain ⟨G, hGc, haG⟩ := haMem
      exact (hcS hGc).2 haG) F hFS
  have haM : a ∉ M := hMax.prop.2
  have hMproper : M.IsProper :=
    isProper_iff_ne_top.mpr fun htop ↦ haM (htop ▸ mem_top a)
  have hMprime : M.IsPrime := by
    refine ⟨hMproper, fun {x y} hxy ↦ ?_⟩
    by_contra! hnot
    obtain ⟨hxM, hyM⟩ := hnot
    have h_mem_span : ∀ {u : L}, u ∉ M → a ∈ span (insert u (M : Set L)) := by
      intro u huM
      by_contra haSpan
      have hle : M ≤ span (insert u (M : Set L)) :=
        fun z hz ↦ subset_span _ (Set.mem_insert_of_mem u hz)
      have hge : span (insert u (M : Set L)) ≤ M :=
        hMax.le_of_ge ⟨hFM.trans hle, haSpan⟩ hle
      exact huM (hge (subset_span _ (Set.mem_insert u (M : Set L))))
    obtain ⟨f₁, hf₁, m, hm⟩ := mem_span_insert_iff.mp (h_mem_span hxM)
    obtain ⟨f₂, hf₂, n, hn⟩ := mem_span_insert_iff.mp (h_mem_span hyM)
    have hpow_mem : x ^ m ⊔ y ^ n ∈ M := by
      have hinf : x ^ m ⊔ y ^ n ∈ principal x ⊓ principal y :=
        mem_inf.mpr
          ⟨mem_principal_iff.mpr ⟨m, le_sup_left⟩,
           mem_principal_iff.mpr ⟨n, le_sup_right⟩⟩
      rw [principal_inf_principal] at hinf
      exact principal_le_iff.mpr hxy hinf
    have hprod_mem : (f₁ * f₂) * (x ^ m ⊔ y ^ n) ∈ M :=
      M.mul_mem (M.mul_mem hf₁ hf₂) hpow_mem
    have hprod_le : (f₁ * f₂) * (x ^ m ⊔ y ^ n) ≤ a := by
      rw [ResiduatedLattice.mul_sup]
      exact sup_le
        ((ResiduatedLattice.mul_mono (mul_le_left f₁ f₂) le_rfl).trans hm)
        ((ResiduatedLattice.mul_mono (mul_le_right f₁ f₂) le_rfl).trans hn)
    exact haM (M.mem_of_le hprod_mem hprod_le)
  exact ⟨⟨M, hMprime⟩, hFM, haM⟩

/-- A filter `F` contains `a` if and only if every prime filter above `F` contains `a`. -/
theorem mem_iff_forall_prime {F : ResiduatedFilter L} {a : L} :
    a ∈ F ↔ ∀ P : PrimeSpectrum L, F ≤ P.asFilter → a ∈ P where
  mp ha _ hFP := hFP ha
  mpr h := by
    by_contra ha
    obtain ⟨P, hFP, haP⟩ := exists_prime_ge_notMem ha
    exact haP (h P hFP)
end Separation
end ResiduatedFilter

namespace PrimeSpectrum
section SeparationAndIntersections
variable {L : Type*} [BoundedCommResiduatedLattice L]

/-- Every element `a ≠ 1` is excluded by some prime filter of `L`. -/
theorem exists_notMem {a : L} (ha : a ≠ 1) : ∃ P : PrimeSpectrum L, a ∉ P := by
  have haBot : a ∉ (⊥ : ResiduatedFilter L) := ResiduatedFilter.mem_bot.not.mpr ha
  obtain ⟨P, -, haP⟩ := ResiduatedFilter.exists_prime_ge_notMem haBot
  exact ⟨P, haP⟩

/-- The prime spectrum `PrimeSpectrum L` is nonempty if and only if `L` is nontrivial. -/
theorem nonempty_iff_nontrivial : Nonempty (PrimeSpectrum L) ↔ Nontrivial L where
  mp := fun ⟨P⟩ ↦ ⟨⊥, 1, fun h ↦ P.bot_notMem (h ▸ P.one_mem)⟩
  mpr h := by
    obtain ⟨x, y, hxy⟩ := exists_pair_ne L
    have hbot1 : (⊥ : L) ≠ 1 := fun h01 ↦ hxy <|
      (le_antisymm (le_one x) (h01 ▸ bot_le)).trans (le_antisymm (le_one y) (h01 ▸ bot_le)).symm
    obtain ⟨P, -⟩ := exists_notMem hbot1
    exact ⟨P⟩
/-- On any nontrivial bounded commutative residuated lattice, `PrimeSpectrum L` is nonempty. -/
instance instNonempty [Nontrivial L] : Nonempty (PrimeSpectrum L) :=
  nonempty_iff_nontrivial.mpr ‹Nontrivial L›

/-- A principal basic open set `D(a)` is empty if and only if `a = 1`. -/
@[simp, grind =] theorem basicOpen_eq_empty_iff {a : L} : basicOpen a = ∅ ↔ a = 1 where
  mp h := by
    by_contra ha
    obtain ⟨P, haP⟩ := exists_notMem ha
    exact Set.eq_empty_iff_forall_notMem.mp h P (mem_basicOpen_iff.mpr haP)
  mpr h := h ▸ basicOpen_one

/-- The intersection of all prime filters in `PrimeSpectrum L` equals `{1}`. -/
theorem iInter_coe_eq_singleton_one :
    (⋂ P : PrimeSpectrum L, (P : Set L)) = {(1 : L)} := by
  refine Set.Subset.antisymm (fun a ha ↦ ?_)
    (Set.singleton_subset_iff.mpr (Set.mem_iInter.mpr fun P ↦ P.one_mem))
  rw [Set.mem_singleton_iff]
  by_contra ha1
  obtain ⟨P, haP⟩ := exists_notMem ha1
  exact haP (Set.mem_iInter.mp ha P)
/-- Set-range intersection form of `PrimeSpectrum.iInter_coe_eq_singleton_one`:
`⋂₀ {P | P ∈ Spec(L)} = {1}`. -/
theorem sInter_range_coe_eq_singleton_one :
    ⋂₀ (Set.range fun P : PrimeSpectrum L ↦ (P : Set L)) = {(1 : L)} := by
  rw [Set.sInter_range, iInter_coe_eq_singleton_one]

/-- The intersection of the germ filters `O(P)` over all `P : PrimeSpectrum L` equals `{1}`. -/
theorem iInter_germsFilter_eq_singleton_one :
    (⋂ P : PrimeSpectrum L, (P.germsFilter : Set L)) = {(1 : L)} := by
  refine Set.Subset.antisymm ?_
    (Set.singleton_subset_iff.mpr (Set.mem_iInter.mpr fun P ↦ P.germsFilter.one_mem))
  exact (Set.iInter_mono fun P ↦ P.coe_germsFilter_subset).trans_eq iInter_coe_eq_singleton_one
/-- Set-range intersection form of `PrimeSpectrum.iInter_germsFilter_eq_singleton_one`:
`⋂₀ {O(P) | P ∈ Spec(L)} = {1}`. -/
theorem sInter_range_germsFilter_eq_singleton_one :
    ⋂₀ (Set.range fun P : PrimeSpectrum L ↦ (P.germsFilter : Set L)) = {(1 : L)} := by
  rw [Set.sInter_range, iInter_germsFilter_eq_singleton_one]

/-- Stalk-wise equality across all germ quotients `L / O(P)` implies equality in `L`. -/
theorem eq_of_forall_mk_germsFilter_eq {a b : L}
    (h : ∀ P : PrimeSpectrum L,
      ResiduatedFilter.Quotient.mk P.germsFilter a =
        ResiduatedFilter.Quotient.mk P.germsFilter b) :
    a = b := by
  have hmem : (a ⇨ b) * (b ⇨ a) ∈ ⋂ P : PrimeSpectrum L, (P.germsFilter : Set L) :=
    Set.mem_iInter.mpr fun P ↦ ResiduatedFilter.Quotient.mk_eq_mk_iff.mp (h P)
  rw [iInter_germsFilter_eq_singleton_one, Set.mem_singleton_iff, biresid_eq_one_iff] at hmem
  exact hmem
/-- Two elements of `L` agree in every stalk quotient `L / O(P)` if and only if they are equal. -/
theorem forall_mk_germsFilter_eq_iff {a b : L} :
    (∀ P : PrimeSpectrum L,
      ResiduatedFilter.Quotient.mk P.germsFilter a =
        ResiduatedFilter.Quotient.mk P.germsFilter b) ↔ a = b :=
  ⟨eq_of_forall_mk_germsFilter_eq, fun h _ ↦ h ▸ rfl⟩
end SeparationAndIntersections
end PrimeSpectrum

/-! ### Section 6: Concrete Spectral and Germ Filter Benchmarks -/

section Benchmarks
open scoped MVAlgebra

private def fstHom (L M : Type*)
    [BoundedCommResiduatedLattice L] [BoundedCommResiduatedLattice M] :
    ResiduatedLatticeHom (L × M) L :=
  ⟨Prod.fst, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, rfl, rfl⟩

@[simp] private lemma fstHom_apply {L M : Type*}
    [BoundedCommResiduatedLattice L] [BoundedCommResiduatedLattice M] (p : L × M) :
    fstHom L M p = p.1 := rfl

private lemma mvBot_ne_one :
    (⊥ : MVAlgebra.AsResiduatedLattice (Set.Icc (0 : ℤ) 2)) ≠ 1 := fun h01 ↦ by
  have h02 : ((MVAlgebra.ofAsResiduatedLattice
      (⊥ : MVAlgebra.AsResiduatedLattice (Set.Icc (0 : ℤ) 2)) : Set.Icc (0 : ℤ) 2) : ℤ) =
      ((MVAlgebra.ofAsResiduatedLattice
        (1 : MVAlgebra.AsResiduatedLattice (Set.Icc (0 : ℤ) 2)) : Set.Icc (0 : ℤ) 2) : ℤ) :=
    congrArg (fun u ↦ ((MVAlgebra.ofAsResiduatedLattice u : Set.Icc (0 : ℤ) 2) : ℤ)) h01
  rw [MVAlgebra.ofAsResiduatedLattice_bot, MVAlgebra.ofAsResiduatedLattice_one,
    coe_mvZero_icc, coe_mvOne_icc] at h02
  change (0 : ℤ) = 2 at h02
  omega

/-- Concrete non-idempotent residuated lattice benchmark exhibiting a proper filter that is not
prime alongside an explicit prime filter `P : PrimeSpectrum L` whose germ filter satisfies
`P.germsFilter = P.asFilter`. -/
theorem exists_prime_germsFilter_eq_and_proper_not_isPrime :
    ∃ (L : Type) (_ : BoundedCommResiduatedLattice L),
      (∃ x : L, x * x ≠ x) ∧
      (∃ F : ResiduatedFilter L, F.IsProper ∧ ¬ F.IsPrime) ∧
      ∃ P : PrimeSpectrum L, P.germsFilter = P.asFilter ∧ P.asFilter ≠ ⊥ := by
  let M := MVAlgebra.AsResiduatedLattice (Set.Icc (0 : ℤ) 2)
  refine ⟨Bool × M, inferInstance, ?_, ?_, ?_⟩
  · let m₁ : Set.Icc (0 : ℤ) 2 := ⟨1, by decide, by decide⟩
    refine ⟨(1, MVAlgebra.toAsResiduatedLattice m₁), fun h ↦ ?_⟩
    have hm : ((MVAlgebra.ofAsResiduatedLattice
        ((MVAlgebra.toAsResiduatedLattice m₁ : M) *
          MVAlgebra.toAsResiduatedLattice m₁) : Set.Icc (0 : ℤ) 2) : ℤ) = 1 :=
      congrArg (fun p ↦ ((MVAlgebra.ofAsResiduatedLattice p.2 : Set.Icc (0 : ℤ) 2) : ℤ)) h
    rw [MVAlgebra.ofAsResiduatedLattice_mul, MVAlgebra.ofAsResiduatedLattice_toAsResiduatedLattice,
      coe_mvMul_icc] at hm
    change ((1 : ℤ) + 1 - 2) ⊔ 0 = 1 at hm
    omega
  · refine ⟨⊥, ResiduatedFilter.isProper_iff_bot_notMem.mpr ?_, fun hprime ↦ ?_⟩
    · exact fun hbot ↦ Bool.false_ne_true
        (congrArg Prod.fst (ResiduatedFilter.mem_bot.mp hbot))
    · have hsup : ((1 : Bool), (⊥ : M)) ⊔ ((⊥ : Bool), (1 : M)) ∈
          (⊥ : ResiduatedFilter (Bool × M)) := by
        rw [ResiduatedFilter.mem_bot]; ext <;> simp
      rcases hprime.mem_or_mem hsup with hleft | hright
      · exact mvBot_ne_one (congrArg Prod.snd (ResiduatedFilter.mem_bot.mp hleft))
      · exact Bool.false_ne_true
          (congrArg Prod.fst (ResiduatedFilter.mem_bot.mp hright))
  · have hBoolPrime : (⊥ : ResiduatedFilter Bool).IsPrime := by
      refine ⟨ResiduatedFilter.isProper_iff_bot_notMem.mpr fun h ↦
        Bool.false_ne_true (ResiduatedFilter.mem_bot.mp h), fun {x y} hxy ↦ ?_⟩
      have hxy' : x ⊔ y = true := ResiduatedFilter.mem_bot.mp hxy
      cases x <;> cases y
      · exact absurd hxy' (by decide)
      · exact Or.inr (ResiduatedFilter.mem_bot.mpr rfl)
      · exact Or.inl (ResiduatedFilter.mem_bot.mpr rfl)
      · exact Or.inl (ResiduatedFilter.mem_bot.mpr rfl)
    let P₀ : PrimeSpectrum Bool := ⟨⊥, hBoolPrime⟩
    let P : PrimeSpectrum (Bool × M) := PrimeSpectrum.comap (fstHom Bool M) P₀
    refine ⟨P, le_antisymm P.germsFilter_le (fun p hp ↦ ?_), fun hbot ↦ ?_⟩
    · have hp1 : p.1 = 1 := by simpa [P, P₀] using hp
      refine PrimeSpectrum.mem_germsFilter_iff.mpr ⟨((⊥ : Bool), (1 : M)), ?_, ?_⟩
      · intro ha
        simp only [PrimeSpectrum.mem_comap, fstHom_apply, P, P₀,
          PrimeSpectrum.mem_mk, ResiduatedFilter.mem_bot] at ha
        exact Bool.false_ne_true ha
      · ext <;> simp [hp1]
    · have hmem : ((1 : Bool), (⊥ : M)) ∈ P.asFilter := by simp [P, P₀]
      rw [hbot, ResiduatedFilter.mem_bot] at hmem
      exact mvBot_ne_one (congrArg Prod.snd hmem)

/-- Concrete residuated lattice benchmark exhibiting a prime filter `P : PrimeSpectrum L` whose
stalk germ filter `O(P)` is strictly smaller than `P` (`P.germsFilter < P.asFilter`). -/
theorem exists_prime_germsFilter_lt :
    ∃ (L : Type) (_ : BoundedCommResiduatedLattice L) (P : PrimeSpectrum L),
      P.germsFilter < P.asFilter := by
  let H := HeytingAsRL (Fin 3)
  let c : H := HeytingAsRL.toRL 1
  have hc_mem_iff : ∀ x : H, x ∈ ResiduatedFilter.principal c ↔ c ≤ x := fun x ↦ by
    rw [ResiduatedFilter.mem_principal_iff]
    refine ⟨fun ⟨n, hn⟩ ↦ ?_, fun h ↦ ⟨1, by rwa [pow_one]⟩⟩
    have hc_pow : ∀ k : ℕ, k = 0 ∨ c ^ k = c := by
      intro k
      induction k with
      | zero => exact Or.inl rfl
      | succ k ih =>
        right
        rcases ih with rfl | hk
        · simp
        · rw [pow_succ, hk, HeytingAsRL.mul_eq_inf, inf_idem]
    rcases hc_pow n with rfl | hcn
    · rw [pow_zero] at hn; exact (le_one c).trans hn
    · rwa [hcn] at hn
  have hPrime : (ResiduatedFilter.principal c).IsPrime := by
    refine ⟨ResiduatedFilter.isProper_iff_bot_notMem.mpr ?_, fun {x y} hxy ↦ ?_⟩
    · rw [hc_mem_iff]; change ¬ ((1 : Fin 3) ≤ 0); decide
    · rw [hc_mem_iff, hc_mem_iff]
      rw [hc_mem_iff] at hxy
      rcases le_total (HeytingAsRL.ofRL x) (HeytingAsRL.ofRL y) with hle | hle
      · right
        have hle' : x ≤ y := HeytingAsRL.ofRL_le_iff.mp hle
        rwa [sup_eq_right.mpr hle'] at hxy
      · left
        have hle' : y ≤ x := HeytingAsRL.ofRL_le_iff.mp hle
        rwa [sup_eq_left.mpr hle'] at hxy
  let P : PrimeSpectrum H := ⟨ResiduatedFilter.principal c, hPrime⟩
  refine ⟨H, inferInstance, P, lt_of_le_not_ge P.germsFilter_le fun hle ↦ ?_⟩
  have hc_germs : c ∈ P.germsFilter := hle (ResiduatedFilter.mem_principal_self c)
  obtain ⟨a, haP, hac⟩ := PrimeSpectrum.mem_germsFilter_iff.mp hc_germs
  have ha_not_le : ¬ c ≤ a := fun hca ↦ haP ((hc_mem_iff a).mpr hca)
  have ha0 : HeytingAsRL.ofRL a = 0 := by
    have hlt : HeytingAsRL.ofRL a < 1 := not_le.mp ha_not_le
    omega
  have ha_bot : a = ⊥ := HeytingAsRL.ofRL.injective ha0
  rw [ha_bot, bot_sup_eq] at hac
  have h12 : (1 : Fin 3) = 2 := congrArg HeytingAsRL.ofRL hac
  omega
end Benchmarks
end Papers.arxiv_2211_15922
