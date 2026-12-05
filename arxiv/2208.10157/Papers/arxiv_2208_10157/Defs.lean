module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Shamsaki, P. Niroomand, "Characterizing
   nilpotent Lie algebras that satisfy on converse of the Schur's theorem", arXiv:2208.10157,
   https://arxiv.org/abs/2208.10157, DOI: https://doi.org/10.1007/s13398-023-01448-0. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Algebra.Lie.CentralQuotient
public import PaperLib.Algebra.Lie.StemDecomposition

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Tactic.FinCases

/-!
# Paper Notation, Heisenberg Characterization, and the Schur Converse Deficiency `t(L)`

This module establishes the core definitions, canonical Lie algebra models `A(n)` and `H(m)`, and
structural identities for A. Shamsaki and P. Niroomand, *"Characterizing nilpotent Lie algebras
that satisfy on converse of the Schur's theorem"* (`arXiv:2208.10157v1`):

1. **Canonical abelian and Heisenberg Lie algebras (`AbelianLieAlg`, `HeisenbergLieAlg`,
   `IsHeisenbergLie`)**:
   - `AbelianLieAlg R n` ($A(n)$): the $n$-dimensional abelian Lie algebra
     `LieAlgebra.AbelianLie (Fin n → R)`.
   - `HeisenbergLieAlg R m` ($H(m)$): the $(2m+1)$-dimensional symplectic Heisenberg Lie algebra
     `LieAlgebra.SymplecticHeisenbergLie R m`.
   - `IsHeisenbergLie K L`: the paper's structural predicate
     $\dim_K L^2 = \dim_K Z(L) \land \dim_K L^2 = 1$, together with its equivalence for
     finite-dimensional nilpotent Lie algebras over any field $K$ to
     $\exists m \ge 1,\; L \cong H(m)$ and oddness of $\dim_K L$.
2. **The Schur converse deficiency `schurDeficiency K L` ($t(L)$)**:
   - Defined for any Lie algebra $L$ over a field $K$ by
     $t(L) = d(L / Z(L)) \cdot \dim_K L^2 - \dim_K(L / Z(L))$, satisfying the Arabyani--Saeedi
     identity $\dim_K(L / Z(L)) + t(L) = d(L / Z(L)) \cdot \dim_K L^2$ for finite-dimensional $L$.
   - Invariance under `LieEquiv` and under direct products with abelian Lie algebras
     (`schurDeficiency_congr`, `schurDeficiency_prod_abelian`).
   - Evaluation $t(A(n)) = 0$ and $t(H(m) \times A(k)) = 0$ ($m \ge 1$).
3. **Closed-form universal nilpotent deficiency formula**:
   - For every finite-dimensional non-abelian nilpotent Lie algebra $L$ over an arbitrary field $K$,
     $\dim_K(L^2 \cap Z(L)) \ge 1$, $d(L / Z(L)) \ge 2$,
     $\dim_K(L / Z(L)) + \dim_K(L^2 \cap Z(L)) = d(L / Z(L)) + \dim_K L^2$, and
     $$t(L) = (d(L / Z(L)) - 1)(\dim_K L^2 - 1) + (\dim_K(L^2 \cap Z(L)) - 1),$$
     yielding the universal lower bound $\dim_K L^2 - 1 \le t(L)$.

## Main declarations

* `Papers.arxiv_2208_10157.AbelianLieAlg`,
  `Papers.arxiv_2208_10157.HeisenbergLieAlg`,
  `Papers.arxiv_2208_10157.IsHeisenbergLie`,
  `Papers.arxiv_2208_10157.isHeisenbergLie_iff_exists_equiv`,
  `Papers.arxiv_2208_10157.odd_finrank_of_isHeisenbergLie`.
* `Papers.arxiv_2208_10157.schurDeficiency`,
  `Papers.arxiv_2208_10157.finrank_quotient_center_add_schurDeficiency`,
  `Papers.arxiv_2208_10157.schurDeficiency_congr`,
  `Papers.arxiv_2208_10157.schurDeficiency_prod_abelian`,
  `Papers.arxiv_2208_10157.schurDeficiency_abelianLieAlg`,
  `Papers.arxiv_2208_10157.schurDeficiency_heisenberg_prod_abelian`.
* `Papers.arxiv_2208_10157.schurDeficiency_eq_of_not_isLieAbelian`,
  `Papers.arxiv_2208_10157.finrank_derived_sub_one_le_schurDeficiency`.

## Source correspondence

* `main.tex` (`arXiv:2208.10157v1`), lines 62--63 and 80--94:
  `AbelianLieAlg`, `HeisenbergLieAlg`, `IsHeisenbergLie`, `isHeisenbergLie_iff`,
  `isHeisenbergLie_heisenbergLieAlg`, `isHeisenbergLie_iff_exists_equiv`,
  `odd_finrank_of_isHeisenbergLie`, `schurDeficiency`, `schurDeficiency_def`,
  `finrank_quotient_center_add_schurDeficiency`, `schurDeficiency_eq_iff`.

## Formalization notes

See `README.md#formalization-notes` for statement notes on Lemmas 1.1 and 2.1 and the
characteristic-2 table entry $L^{(2)}_{6,3}(\varepsilon)$.
-/

public section

namespace Papers.arxiv_2208_10157

open LieAlgebra PaperLib.LieAlgebra

private lemma mkQ_eq_zero_iff_mem {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    {I : LieIdeal R L} {x : L} :
    I.mkQ x = 0 ↔ x ∈ I := by
  rw [← LieHom.mem_ker, LieIdeal.mkQ_ker]

private lemma derivedSeries_one_eq_lcs_one {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] :
    derivedSeries R L 1 = LieModule.lowerCentralSeries R L L 1 := by
  rw [derivedSeries_def, derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero,
    LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero]

private lemma derivedSeries_one_eq_bot_of_isLieAbelian {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] [IsLieAbelian L] :
    derivedSeries R L 1 = ⊥ := by
  rw [derivedSeries_one_eq_lcs_one, LieModule.lowerCentralSeries_succ,
    LieModule.lowerCentralSeries_zero, LieSubmodule.lie_eq_bot_iff]
  intro a _ b _
  exact LieModule.IsTrivial.trivial a b

private lemma isLieAbelian_iff_derivedSeries_one_eq_bot {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] :
    IsLieAbelian L ↔ derivedSeries R L 1 = ⊥ := by
  rw [derivedSeries_one_eq_lcs_one, ← LieModule.trivial_iff_lower_central_eq_bot (R := R)]

private lemma isLieAbelian_iff_finrank_derived_eq_zero {K L : Type*} [Field K] [LieRing L]
    [LieAlgebra K L] [FiniteDimensional K L] :
    IsLieAbelian L ↔ Module.finrank K (derivedSeries K L 1) = 0 := by
  rw [isLieAbelian_iff_derivedSeries_one_eq_bot (R := K)]
  constructor
  · intro h
    have hsub : (derivedSeries K L 1).toSubmodule = ⊥ := by rw [h]; rfl
    exact Submodule.finrank_eq_zero.mpr hsub
  · intro h
    have hsub : (derivedSeries K L 1).toSubmodule = ⊥ := Submodule.finrank_eq_zero.mp h
    exact LieSubmodule.toSubmodule_injective hsub

/-! ### 1. Canonical Abelian and Heisenberg Lie Algebras `A(n)` and `H(m)` -/

/-- The `n`-dimensional abelian Lie algebra $A(n)$ over `R`, realized on the canonical
trivial-bracket module wrapper `LieAlgebra.AbelianLie (Fin n → R)`. -/
abbrev AbelianLieAlg (R : Type*) (n : ℕ) : Type _ :=
  LieAlgebra.AbelianLie (Fin n → R)

/-- The `(2m + 1)`-dimensional Heisenberg Lie algebra $H(m)$ over `R`, realized on the canonical
symplectic Heisenberg carrier `LieAlgebra.SymplecticHeisenbergLie R m`. -/
abbrev HeisenbergLieAlg (R : Type*) [CommRing R] (m : ℕ) : Type _ :=
  LieAlgebra.SymplecticHeisenbergLie R m

/-- Module-finiteness of `AbelianLieAlg R n` over any commutative ring `R`. -/
theorem moduleFinite_abelianLieAlg (R : Type*) [CommRing R] (n : ℕ) :
    Module.Finite R (AbelianLieAlg R n) :=
  Module.Finite.equiv (AbelianLie.linearEquiv R (Fin n → R))

/-- Over any field `K`, `AbelianLieAlg K n` has dimension `n`. -/
@[simp]
theorem finrank_abelianLieAlg (K : Type*) [Field K] (n : ℕ) :
    Module.finrank K (AbelianLieAlg K n) = n := by
  rw [← (AbelianLie.linearEquiv K (Fin n → K)).finrank_eq, Module.finrank_pi, Fintype.card_fin]

/-- Over any field `K`, `HeisenbergLieAlg K m` has dimension `2 * m + 1`. -/
@[simp]
theorem finrank_heisenbergLieAlg (K : Type*) [Field K] (m : ℕ) :
    Module.finrank K (HeisenbergLieAlg K m) = 2 * m + 1 :=
  SymplecticHeisenbergLie.finrank_eq K m

/-- Every symplectic Heisenberg Lie algebra `HeisenbergLieAlg R m` is nilpotent (of class at most
`2`). -/
theorem isNilpotent_heisenbergLieAlg (R : Type*) [CommRing R] (m : ℕ) :
    LieRing.IsNilpotent (HeisenbergLieAlg R m) :=
  (LieModule.isNilpotent_iff R (HeisenbergLieAlg R m) (HeisenbergLieAlg R m)).mpr
    ⟨2, SymplecticHeisenbergLie.lowerCentralSeries_two_eq_bot R m⟩

/-- Direct product of two nilpotent `R`-Lie algebras is nilpotent. -/
theorem isNilpotent_prod (R L₁ L₂ : Type*) [CommRing R] [LieRing L₁] [LieAlgebra R L₁]
    [LieRing L₂] [LieAlgebra R L₂] [LieRing.IsNilpotent L₁] [LieRing.IsNilpotent L₂] :
    LieRing.IsNilpotent (L₁ × L₂) := by
  obtain ⟨k₁, hk₁⟩ := (LieModule.isNilpotent_iff R L₁ L₁).mp inferInstance
  obtain ⟨k₂, hk₂⟩ := (LieModule.isNilpotent_iff R L₂ L₂).mp inferInstance
  refine (LieModule.isNilpotent_iff R (L₁ × L₂) (L₁ × L₂)).mpr ⟨max k₁ k₂, ?_⟩
  have hfst : ∀ (k : ℕ) (p : L₁ × L₂),
      p ∈ LieModule.lowerCentralSeries R (L₁ × L₂) (L₁ × L₂) k →
        p.1 ∈ LieModule.lowerCentralSeries R L₁ L₁ k ∧
        p.2 ∈ LieModule.lowerCentralSeries R L₂ L₂ k := by
    intro k
    induction k with
    | zero => intro _ _; exact ⟨trivial, trivial⟩
    | succ k ih =>
      intro p hp
      have hp' : p ∈ (LieModule.lowerCentralSeries R (L₁ × L₂) (L₁ × L₂) (k + 1)).toSubmodule := hp
      clear hp
      rw [LieModule.lowerCentralSeries_succ, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hp'
      induction hp' using Submodule.span_induction with
      | mem _ h =>
        rcases h with ⟨a, -, b, hb, rfl⟩
        obtain ⟨hb1, hb2⟩ := ih b hb
        refine ⟨?_, ?_⟩
        · rw [LieModule.lowerCentralSeries_succ]
          exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top a.1) hb1
        · rw [LieModule.lowerCentralSeries_succ]
          exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top a.2) hb2
      | zero => exact ⟨zero_mem _, zero_mem _⟩
      | add _ _ _ _ ha hb => exact ⟨add_mem ha.1 hb.1, add_mem ha.2 hb.2⟩
      | smul r _ _ ha => exact ⟨Submodule.smul_mem _ r ha.1, Submodule.smul_mem _ r ha.2⟩
  rw [eq_bot_iff]
  intro p hp
  obtain ⟨hp1, hp2⟩ := hfst (max k₁ k₂) p hp
  have h1 : p.1 ∈ (⊥ : LieIdeal R L₁) :=
    hk₁ ▸ LieModule.antitone_lowerCentralSeries R L₁ L₁ (le_max_left k₁ k₂) hp1
  have h2 : p.2 ∈ (⊥ : LieIdeal R L₂) :=
    hk₂ ▸ LieModule.antitone_lowerCentralSeries R L₂ L₂ (le_max_right k₁ k₂) hp2
  exact Prod.ext ((LieSubmodule.mem_bot _).mp h1) ((LieSubmodule.mem_bot _).mp h2)

/-- For `1 ≤ m`, the derived ideal of `HeisenbergLieAlg K m` over a field `K` is `1`-dimensional. -/
theorem finrank_derived_heisenbergLieAlg (K : Type*) [Field K] {m : ℕ} (hm : 1 ≤ m) :
    Module.finrank K (derivedSeries K (HeisenbergLieAlg K m) 1) = 1 := by
  have hm0 : 0 < m := by omega
  let e : K ≃ₗ[K] derivedSeries K (HeisenbergLieAlg K m) 1 :=
    { toFun := fun c ↦
        ⟨⟨0, c⟩, (SymplecticHeisenbergLie.mem_derivedSeries_one_iff K hm0 ⟨0, c⟩).mpr rfl⟩
      invFun := fun d ↦ d.1.centerCoord
      map_add' := fun _ _ ↦ by ext <;> simp
      map_smul' := fun _ _ ↦ by ext <;> simp
      left_inv := fun _ ↦ rfl
      right_inv := fun d ↦ by
        have hv : d.1.vec = 0 :=
          (SymplecticHeisenbergLie.mem_derivedSeries_one_iff K hm0 d.1).mp d.2
        ext
        · simp [hv]
        · rfl }
  rw [← e.finrank_eq, Module.finrank_self]

/-- For `1 ≤ m`, the center of `HeisenbergLieAlg K m` over a field `K` is `1`-dimensional. -/
theorem finrank_center_heisenbergLieAlg (K : Type*) [Field K] {m : ℕ} (hm : 1 ≤ m) :
    Module.finrank K (center K (HeisenbergLieAlg K m)) = 1 := by
  have hm0 : 0 < m := by omega
  rw [SymplecticHeisenbergLie.center_eq_derivedSeries_one K hm0]
  exact finrank_derived_heisenbergLieAlg K hm

private noncomputable def quotEquivOfSurjectiveEqKer {R M N : Type*} [CommRing R]
    [LieRing M] [LieAlgebra R M] [LieRing N] [LieAlgebra R N]
    (I : LieIdeal R M) (π : M →ₗ⁅R⁆ N) (hsurj : Function.Surjective π) (hker : π.ker = I) :
    (M ⧸ I) ≃ₗ⁅R⁆ N := by
  have hle : I.toSubmodule ≤ LinearMap.ker π.toLinearMap := by
    intro x hx
    rw [LinearMap.mem_ker]
    exact LieHom.mem_ker.mp (hker ▸ hx)
  let g : (M ⧸ I) →ₗ[R] N := I.toSubmodule.liftQ π.toLinearMap hle
  have hg_mk : ∀ x : M, g (I.mkQ x) = π x := fun _ ↦ rfl
  have hinj : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro q hq
    obtain ⟨x, rfl⟩ := I.surjective_mkQ q
    have hπx : x ∈ π.ker := LieHom.mem_ker.mpr hq
    rw [hker] at hπx
    exact mkQ_eq_zero_iff_mem.mpr hπx
  have hsurj_g : Function.Surjective g := fun y ↦ by
    obtain ⟨x, rfl⟩ := hsurj y
    exact ⟨I.mkQ x, rfl⟩
  let eLin : (M ⧸ I) ≃ₗ[R] N := LinearEquiv.ofBijective g ⟨hinj, hsurj_g⟩
  exact
    { eLin with
      map_lie' := fun {q₁ q₂} ↦ by
        obtain ⟨x₁, rfl⟩ := I.surjective_mkQ q₁
        obtain ⟨x₂, rfl⟩ := I.surjective_mkQ q₂
        change g ⁅I.mkQ x₁, I.mkQ x₂⁆ = ⁅g (I.mkQ x₁), g (I.mkQ x₂)⁆
        rw [← I.mkQ.map_lie x₁ x₂, hg_mk, hg_mk, hg_mk, π.map_lie] }

/-- For `1 ≤ m`, the central quotient of `HeisenbergLieAlg R m` is isomorphic to
`AbelianLieAlg R (2 * m)`. -/
noncomputable def heisenbergQuotientCenterEquiv (R : Type*) [CommRing R] {m : ℕ} (hm : 1 ≤ m) :
    (HeisenbergLieAlg R m ⧸ center R (HeisenbergLieAlg R m)) ≃ₗ⁅R⁆ AbelianLieAlg R (2 * m) := by
  have hm0 : 0 < m := by omega
  let π : HeisenbergLieAlg R m →ₗ⁅R⁆ AbelianLieAlg R (2 * m) :=
    { toFun := fun x ↦ ⟨x.vec⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      map_lie' := fun {_ _} ↦ rfl }
  have hsurj : Function.Surjective π := fun a ↦ ⟨⟨a.val, 0⟩, rfl⟩
  have hker : π.ker = center R (HeisenbergLieAlg R m) := by
    rw [SymplecticHeisenbergLie.center_eq_derivedSeries_one R hm0]
    ext x
    rw [LieHom.mem_ker, SymplecticHeisenbergLie.mem_derivedSeries_one_iff R hm0]
    exact ⟨congrArg AbelianLie.val, fun h ↦ AbelianLie.ext h⟩
  exact quotEquivOfSurjectiveEqKer (center R (HeisenbergLieAlg R m)) π hsurj hker

/-- **Heisenberg Lie algebra predicate** (`main.tex`, line 89): a Lie algebra `L` over a field `K`
is Heisenberg if `finrank K L² = finrank K Z(L)` and `finrank K L² = 1`. -/
def IsHeisenbergLie (K L : Type*) [Field K] [LieRing L] [LieAlgebra K L] : Prop :=
  Module.finrank K (derivedSeries K L 1) = Module.finrank K (center K L) ∧
    Module.finrank K (derivedSeries K L 1) = 1

/-- Unfolding characterization of `IsHeisenbergLie`. -/
theorem isHeisenbergLie_iff (K L : Type*) [Field K] [LieRing L] [LieAlgebra K L] :
    IsHeisenbergLie K L ↔
      Module.finrank K (derivedSeries K L 1) = Module.finrank K (center K L) ∧
        Module.finrank K (derivedSeries K L 1) = 1 := by
  rfl

/-- For every `1 ≤ m`, `HeisenbergLieAlg K m` satisfies `IsHeisenbergLie`. -/
theorem isHeisenbergLie_heisenbergLieAlg (K : Type*) [Field K] {m : ℕ} (hm : 1 ≤ m) :
    IsHeisenbergLie K (HeisenbergLieAlg K m) := by
  rw [isHeisenbergLie_iff, finrank_derived_heisenbergLieAlg K hm,
    finrank_center_heisenbergLieAlg K hm]
  exact ⟨rfl, rfl⟩

/-! ### 2. Congruence and Direct-Product Lemmas for Centers and Derived Ideals -/

/-- Every Lie algebra homomorphism maps `derivedSeries R L 1` into `derivedSeries R L' 1`. -/
theorem map_mem_derivedSeries_one {R L L' : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    [LieRing L'] [LieAlgebra R L'] (f : L →ₗ⁅R⁆ L') {u : L} (hu : u ∈ derivedSeries R L 1) :
    f u ∈ derivedSeries R L' 1 := by
  rw [derivedSeries_one_eq_lcs_one, ← LieSubmodule.mem_toSubmodule,
    LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero,
    LieSubmodule.lieIdeal_oper_eq_linear_span'] at hu ⊢
  induction hu using Submodule.span_induction with
  | mem _ h =>
    rcases h with ⟨a, -, b, -, rfl⟩
    rw [f.map_lie]
    exact Submodule.subset_span ⟨f a, LieSubmodule.mem_top _, f b, LieSubmodule.mem_top _, rfl⟩
  | zero => simp
  | add _ _ _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul r _ _ ha => rw [map_smul]; exact Submodule.smul_mem _ r ha

/-- A Lie algebra equivalence induces a linear equivalence between first derived ideals. -/
def derivedEquivOfLieEquiv {R L L' : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    [LieRing L'] [LieAlgebra R L'] (e : L ≃ₗ⁅R⁆ L') :
    derivedSeries R L 1 ≃ₗ[R] derivedSeries R L' 1 where
  toFun u := ⟨e u.1, map_mem_derivedSeries_one e.toLieHom u.2⟩
  invFun v := ⟨e.symm v.1, map_mem_derivedSeries_one e.symm.toLieHom v.2⟩
  map_add' u₁ u₂ := Subtype.ext (e.map_add u₁.1 u₂.1)
  map_smul' r u := Subtype.ext (e.map_smul r u.1)
  left_inv u := Subtype.ext (e.left_inv u.1)
  right_inv v := Subtype.ext (e.right_inv v.1)

/-- Dimension of the derived ideal is invariant under Lie algebra equivalences. -/
theorem finrank_derived_congr {K L L' : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [LieRing L'] [LieAlgebra K L'] (e : L ≃ₗ⁅K⁆ L') :
    Module.finrank K (derivedSeries K L 1) = Module.finrank K (derivedSeries K L' 1) :=
  (derivedEquivOfLieEquiv e).finrank_eq

/-- A Lie algebra equivalence induces a linear equivalence between centers. -/
def centerEquivOfLieEquiv {R L L' : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    [LieRing L'] [LieAlgebra R L'] (e : L ≃ₗ⁅R⁆ L') :
    center R L ≃ₗ[R] center R L' where
  toFun z := ⟨e z.1, fun y ↦ by
    apply e.symm.injective
    change e.symm ⁅y, e z.1⁆ = e.symm 0
    rw [map_zero, e.symm.map_lie, e.symm_apply_apply]
    exact z.2 (e.symm y)⟩
  invFun w := ⟨e.symm w.1, fun x ↦ by
    apply e.injective
    change e ⁅x, e.symm w.1⁆ = e 0
    rw [map_zero, e.map_lie, e.apply_symm_apply]
    exact w.2 (e x)⟩
  map_add' z₁ z₂ := Subtype.ext (e.map_add z₁.1 z₂.1)
  map_smul' r z := Subtype.ext (e.map_smul r z.1)
  left_inv z := Subtype.ext (e.left_inv z.1)
  right_inv w := Subtype.ext (e.right_inv w.1)

/-- Dimension of the center is invariant under Lie algebra equivalences. -/
theorem finrank_center_congr {K L L' : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [LieRing L'] [LieAlgebra K L'] (e : L ≃ₗ⁅K⁆ L') :
    Module.finrank K (center K L) = Module.finrank K (center K L') :=
  (centerEquivOfLieEquiv e).finrank_eq

/-- A Lie algebra equivalence induces a Lie algebra equivalence on central quotients. -/
noncomputable def quotientCenterCongr {R L L' : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    [LieRing L'] [LieAlgebra R L'] (e : L ≃ₗ⁅R⁆ L') :
    (L ⧸ center R L) ≃ₗ⁅R⁆ (L' ⧸ center R L') := by
  let f : L →ₗ⁅R⁆ (L' ⧸ center R L') := (center R L').mkQ.comp e.toLieHom
  have hsurj : Function.Surjective f :=
    (center R L').surjective_mkQ.comp e.surjective
  have hker : f.ker = center R L := by
    ext x
    rw [LieHom.mem_ker]
    change (center R L').mkQ (e x) = 0 ↔ x ∈ center R L
    rw [mkQ_eq_zero_iff_mem]
    constructor
    · intro hex y
      apply e.injective
      change e ⁅y, x⁆ = e 0
      rw [map_zero, e.map_lie]
      exact hex (e y)
    · intro hx y'
      obtain ⟨y, rfl⟩ := e.surjective y'
      change ⁅e y, e x⁆ = 0
      rw [← e.map_lie, hx y, map_zero]
  exact quotEquivOfSurjectiveEqKer (center R L) f hsurj hker

/-- For an abelian Lie algebra `A`, the central quotient of `T × A` is canonically isomorphic to
`T ⧸ center R T`. -/
noncomputable def quotientCenterProdAbelianEquiv (R T A : Type*) [CommRing R]
    [LieRing T] [LieAlgebra R T] [LieRing A] [LieAlgebra R A] [IsLieAbelian A] :
    ((T × A) ⧸ center R (T × A)) ≃ₗ⁅R⁆ (T ⧸ center R T) := by
  let f : (T × A) →ₗ⁅R⁆ (T ⧸ center R T) :=
    (center R T).mkQ.comp (LieHom.fst R T A)
  have hsurj : Function.Surjective f := fun q ↦ by
    obtain ⟨t, rfl⟩ := (center R T).surjective_mkQ q
    exact ⟨(t, 0), rfl⟩
  have hker : f.ker = center R (T × A) := by
    ext ⟨t, a⟩
    rw [LieHom.mem_ker]
    change (center R T).mkQ t = 0 ↔ (t, a) ∈ center R (T × A)
    rw [mkQ_eq_zero_iff_mem]
    constructor
    · intro ht ⟨s, b⟩
      exact Prod.ext (ht s) (LieModule.IsTrivial.trivial b a)
    · intro hta s
      exact congrArg Prod.fst (hta (s, 0))
  exact quotEquivOfSurjectiveEqKer (center R (T × A)) f hsurj hker

/-- For an abelian Lie algebra `A`, `derivedSeries R (T × A) 1` is linearly equivalent to
`derivedSeries R T 1`. -/
def derivedProdAbelianEquiv (R T A : Type*) [CommRing R]
    [LieRing T] [LieAlgebra R T] [LieRing A] [LieAlgebra R A] [IsLieAbelian A] :
    derivedSeries R (T × A) 1 ≃ₗ[R] derivedSeries R T 1 where
  toFun u := ⟨u.1.1, map_mem_derivedSeries_one (LieHom.fst R T A) u.2⟩
  invFun v := ⟨(v.1, 0), map_mem_derivedSeries_one (LieHom.inl R T A) v.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv u := by
    have hu2 : u.1.2 = 0 := by
      have hm := map_mem_derivedSeries_one (LieHom.snd R T A) u.2
      rw [derivedSeries_one_eq_bot_of_isLieAbelian, LieSubmodule.mem_bot] at hm
      exact hm
    exact Subtype.ext (Prod.ext rfl hu2.symm)
  right_inv _ := rfl

/-- Adding an abelian direct factor does not change the dimension of the derived ideal. -/
@[simp]
theorem finrank_derived_prod_abelian (K T A : Type*) [Field K]
    [LieRing T] [LieAlgebra K T] [LieRing A] [LieAlgebra K A] [IsLieAbelian A] :
    Module.finrank K (derivedSeries K (T × A) 1) = Module.finrank K (derivedSeries K T 1) :=
  (derivedProdAbelianEquiv K T A).finrank_eq

/-- For an abelian Lie algebra `A`, `center R (T × A)` is linearly equivalent to `center R T × A`.
-/
def centerProdAbelianEquiv (R T A : Type*) [CommRing R]
    [LieRing T] [LieAlgebra R T] [LieRing A] [LieAlgebra R A] [IsLieAbelian A] :
    center R (T × A) ≃ₗ[R] center R T × A where
  toFun z := (⟨z.1.1, fun s ↦ congrArg Prod.fst (z.2 (s, 0))⟩, z.1.2)
  invFun p := ⟨(p.1.1, p.2), fun ⟨s, b⟩ ↦ Prod.ext (p.1.2 s) (LieModule.IsTrivial.trivial b p.2)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- Over a field `K`, a finite-dimensional nilpotent Lie algebra satisfies `IsHeisenbergLie K L`
if and only if it is isomorphic to `HeisenbergLieAlg K m` for some `1 ≤ m` (`main.tex`, lines
89--92). -/
theorem isHeisenbergLie_iff_exists_equiv {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [FiniteDimensional K L] [LieRing.IsNilpotent L] :
    IsHeisenbergLie K L ↔ ∃ m : ℕ, 1 ≤ m ∧ Nonempty (L ≃ₗ⁅K⁆ HeisenbergLieAlg K m) := by
  constructor
  · rintro ⟨hDZ, hD1⟩
    obtain ⟨m, hm, h2m, ⟨e⟩⟩ :=
      exists_heisenberg_prod_abelian_of_finrank_derived_eq_one (K := K) (L := L) rfl hD1
    let k := Module.finrank K L - 2 * m - 1
    have hZ_prod : Module.finrank K (center K (HeisenbergLieAlg K m × AbelianLieAlg K k)) =
        1 + k := by
      have hfdA : FiniteDimensional K (AbelianLieAlg K k) := moduleFinite_abelianLieAlg K k
      have hlin := (centerProdAbelianEquiv K (HeisenbergLieAlg K m) (AbelianLieAlg K k)).finrank_eq
      rw [Module.finrank_prod, finrank_center_heisenbergLieAlg K hm, finrank_abelianLieAlg] at hlin
      exact hlin
    have hZL : Module.finrank K (center K L) = 1 + k :=
      (finrank_center_congr e).trans hZ_prod
    have hk0 : k = 0 := by omega
    refine ⟨m, hm, ⟨e.trans ?_⟩⟩
    exact
      { toFun := fun p ↦ p.1
        invFun := fun h ↦ (h, 0)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        map_lie' := fun {_ _} ↦ rfl
        left_inv := fun ⟨h, a⟩ ↦ by
          refine Prod.ext rfl (AbelianLie.ext ?_)
          ext i
          exact Fin.elim0 (hk0 ▸ i)
        right_inv := fun _ ↦ rfl }
  · rintro ⟨m, hm, ⟨e⟩⟩
    rw [isHeisenbergLie_iff, finrank_derived_congr e, finrank_center_congr e,
      finrank_derived_heisenbergLieAlg K hm, finrank_center_heisenbergLieAlg K hm]
    exact ⟨rfl, rfl⟩

/-- Every finite-dimensional nilpotent Heisenberg Lie algebra over a field `K` is odd-dimensional
(`main.tex`, lines 89--90). -/
theorem odd_finrank_of_isHeisenbergLie {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [FiniteDimensional K L] [LieRing.IsNilpotent L] (h : IsHeisenbergLie K L) :
    Odd (Module.finrank K L) := by
  obtain ⟨m, -, ⟨e⟩⟩ := isHeisenbergLie_iff_exists_equiv.mp h
  rw [e.toLinearEquiv.finrank_eq, finrank_heisenbergLieAlg]
  exact ⟨m, rfl⟩

/-! ### 3. The Schur Converse Deficiency `schurDeficiency K L` ($t(L)$) -/

/-- The **Schur converse deficiency** $t(L)$ (`main.tex`, abstract and Section 1):
`minGen K (L ⧸ center K L) * finrank K (derivedSeries K L 1) - finrank K (L ⧸ center K L)`. -/
noncomputable def schurDeficiency (K L : Type*) [Field K] [LieRing L] [LieAlgebra K L] : ℕ :=
  minGen K (L ⧸ center K L) * Module.finrank K (derivedSeries K L 1) -
    Module.finrank K (L ⧸ center K L)

/-- Unfolding identity for `schurDeficiency`. -/
theorem schurDeficiency_def (K L : Type*) [Field K] [LieRing L] [LieAlgebra K L] :
    schurDeficiency K L =
      minGen K (L ⧸ center K L) * Module.finrank K (derivedSeries K L 1) -
        Module.finrank K (L ⧸ center K L) := by
  rfl

/-- **Arabyani--Saeedi deficiency identity** (`main.tex`, lines 62 and 80): for any
finite-dimensional Lie algebra `L` over a field `K`,
`finrank K (L ⧸ center K L) + schurDeficiency K L =
minGen K (L ⧸ center K L) * finrank K (derivedSeries K L 1)`. -/
theorem finrank_quotient_center_add_schurDeficiency {K L : Type*} [Field K] [LieRing L]
    [LieAlgebra K L] [FiniteDimensional K L] :
    Module.finrank K (L ⧸ center K L) + schurDeficiency K L =
      minGen K (L ⧸ center K L) * Module.finrank K (derivedSeries K L 1) := by
  have hle := finrank_quotient_center_le_minGen_mul_finrank_derived (K := K) (L := L)
  rw [schurDeficiency_def]
  omega

/-- Characterization of `schurDeficiency K L = t` via the additive identity
`finrank K (L ⧸ center K L) + t = minGen K (L ⧸ center K L) * finrank K (derivedSeries K L 1)`. -/
theorem schurDeficiency_eq_iff {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [FiniteDimensional K L] {t : ℕ} :
    schurDeficiency K L = t ↔
      Module.finrank K (L ⧸ center K L) + t =
        minGen K (L ⧸ center K L) * Module.finrank K (derivedSeries K L 1) := by
  have h := finrank_quotient_center_add_schurDeficiency (K := K) (L := L)
  omega

/-- Invariance of `schurDeficiency` under Lie algebra equivalences. -/
theorem schurDeficiency_congr {K L L' : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [LieRing L'] [LieAlgebra K L'] (e : L ≃ₗ⁅K⁆ L') :
    schurDeficiency K L = schurDeficiency K L' := by
  rw [schurDeficiency_def, schurDeficiency_def,
    minGen_congr (quotientCenterCongr e), finrank_derived_congr e,
    (quotientCenterCongr e).toLinearEquiv.finrank_eq]

/-- Adding an abelian direct factor preserves `schurDeficiency`: `t(T × A) = t(T)`. -/
@[simp]
theorem schurDeficiency_prod_abelian (K T A : Type*) [Field K]
    [LieRing T] [LieAlgebra K T] [LieRing A] [LieAlgebra K A] [IsLieAbelian A] :
    schurDeficiency K (T × A) = schurDeficiency K T := by
  rw [schurDeficiency_def, schurDeficiency_def,
    minGen_congr (quotientCenterProdAbelianEquiv K T A), finrank_derived_prod_abelian,
    (quotientCenterProdAbelianEquiv K T A).toLinearEquiv.finrank_eq]

/-- Every abelian Lie algebra has `schurDeficiency K L = 0`. -/
@[simp]
theorem schurDeficiency_of_isLieAbelian {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [IsLieAbelian L] :
    schurDeficiency K L = 0 := by
  have hsubD : Subsingleton (derivedSeries K L 1) := by
    have hbot := derivedSeries_one_eq_bot_of_isLieAbelian (R := K) (L := L)
    refine ⟨fun a b ↦ Subtype.ext ?_⟩
    have ha : a.1 ∈ (⊥ : LieIdeal K L) := hbot ▸ a.2
    have hb : b.1 ∈ (⊥ : LieIdeal K L) := hbot ▸ b.2
    rw [(LieSubmodule.mem_bot _).mp ha, (LieSubmodule.mem_bot _).mp hb]
  have hfrD : Module.finrank K (derivedSeries K L 1) = 0 :=
    @Module.finrank_zero_of_subsingleton K (derivedSeries K L 1) _ _ _ inferInstance hsubD
  have hZ : center K L = ⊤ := by
    rw [eq_top_iff]
    intro x _ y
    exact LieModule.IsTrivial.trivial y x
  have hsub : Subsingleton (L ⧸ center K L) := by
    refine ⟨fun p q ↦ ?_⟩
    obtain ⟨x, rfl⟩ := (center K L).surjective_mkQ p
    obtain ⟨y, rfl⟩ := (center K L).surjective_mkQ q
    rw [← sub_eq_zero, ← map_sub]
    apply mkQ_eq_zero_iff_mem.mpr
    rw [hZ]
    trivial
  have hfrQ : Module.finrank K (L ⧸ center K L) = 0 :=
    @Module.finrank_zero_of_subsingleton K (L ⧸ center K L) _ _ _ inferInstance hsub
  rw [schurDeficiency_def, hfrD, hfrQ]
  simp

/-- `AbelianLieAlg K n` has `schurDeficiency = 0` for all `n`. -/
theorem schurDeficiency_abelianLieAlg (K : Type*) [Field K] (n : ℕ) :
    schurDeficiency K (AbelianLieAlg K n) = 0 :=
  schurDeficiency_of_isLieAbelian

/-- For `1 ≤ m`, `HeisenbergLieAlg K m` has `schurDeficiency = 0`. -/
@[simp]
theorem schurDeficiency_heisenbergLieAlg (K : Type*) [Field K] {m : ℕ} (hm : 1 ≤ m) :
    schurDeficiency K (HeisenbergLieAlg K m) = 0 := by
  have hfdA : FiniteDimensional K (AbelianLieAlg K (2 * m)) :=
    moduleFinite_abelianLieAlg K (2 * m)
  have heq := heisenbergQuotientCenterEquiv K hm
  have hmin : minGen K (HeisenbergLieAlg K m ⧸ center K (HeisenbergLieAlg K m)) = 2 * m := by
    rw [minGen_congr heq]
    exact (@minGen_eq_finrank_of_isLieAbelian K _ (AbelianLieAlg K (2 * m)) _ _ _ hfdA).trans
      (finrank_abelianLieAlg K (2 * m))
  have hfrQ :
      Module.finrank K (HeisenbergLieAlg K m ⧸ center K (HeisenbergLieAlg K m)) = 2 * m :=
    heq.toLinearEquiv.finrank_eq.trans (finrank_abelianLieAlg K (2 * m))
  rw [schurDeficiency_def, hmin, finrank_derived_heisenbergLieAlg K hm, hfrQ]
  omega

/-- For `1 ≤ m` and any `k : ℕ`, `HeisenbergLieAlg K m × AbelianLieAlg K k` has
`schurDeficiency = 0`. -/
theorem schurDeficiency_heisenberg_prod_abelian (K : Type*) [Field K] {m : ℕ} (hm : 1 ≤ m)
    (k : ℕ) :
    schurDeficiency K (HeisenbergLieAlg K m × AbelianLieAlg K k) = 0 := by
  rw [schurDeficiency_prod_abelian, schurDeficiency_heisenbergLieAlg K hm]

/-! ### 4. Closed-Form Universal Nilpotent Deficiency Formula -/

/-- Every finite-dimensional non-abelian nilpotent Lie algebra `L` over a field `K` satisfies
`1 ≤ finrank K ↥(derivedSeries K L 1 ⊓ center K L)`. -/
theorem one_le_finrank_derived_inf_center_of_not_isLieAbelian {K L : Type*} [Field K] [LieRing L]
    [LieAlgebra K L] [FiniteDimensional K L] [LieRing.IsNilpotent L] (h : ¬ IsLieAbelian L) :
    1 ≤ Module.finrank K ↥(derivedSeries K L 1 ⊓ center K L) := by
  have hnotDisj : ¬ Disjoint (derivedSeries K L 1) (center K L) := by
    rw [derivedSeries_one_eq_lcs_one]
    intro hdisj
    exact h ((LieModule.disjoint_lowerCentralSeries_maxTrivSubmodule_iff
      (R := K) (L := L) (M := L)).mp hdisj)
  have hne_bot : (derivedSeries K L 1 ⊓ center K L).toSubmodule ≠ ⊥ := by
    intro hbot
    apply hnotDisj
    rw [disjoint_iff]
    exact LieSubmodule.toSubmodule_injective hbot
  by_contra hlt
  have hz : Module.finrank K ↥(derivedSeries K L 1 ⊓ center K L).toSubmodule = 0 := by
    change Module.finrank K ↥(derivedSeries K L 1 ⊓ center K L) = 0
    omega
  exact hne_bot (Submodule.finrank_eq_zero.mp hz)

/-- Every finite-dimensional non-abelian Lie algebra `L` over a field `K` satisfies
`2 ≤ minGen K (L ⧸ center K L)`. -/
theorem two_le_minGen_quotient_center_of_not_isLieAbelian {K L : Type*} [Field K] [LieRing L]
    [LieAlgebra K L] [FiniteDimensional K L] (h : ¬ IsLieAbelian L) :
    2 ≤ minGen K (L ⧸ center K L) := by
  by_cases hAbQ : IsLieAbelian (L ⧸ center K L)
  · have hmin : minGen K (L ⧸ center K L) = Module.finrank K (L ⧸ center K L) :=
      @minGen_eq_finrank_of_isLieAbelian K _ (L ⧸ center K L) _ _ hAbQ _
    have hDpos : 0 < Module.finrank K (derivedSeries K L 1) := by
      by_contra h0
      have hz : Module.finrank K (derivedSeries K L 1) = 0 := by omega
      exact h (isLieAbelian_iff_finrank_derived_eq_zero.mpr hz)
    have hm := two_mul_finrank_derived_le_finrank_quotient_center (K := K) (L := L)
    by_contra hlt
    have hle1 : Module.finrank K (L ⧸ center K L) ≤ 1 := by omega
    have hmul0 : Module.finrank K (L ⧸ center K L) *
        (Module.finrank K (L ⧸ center K L) - 1) = 0 := by
      interval_cases Module.finrank K (L ⧸ center K L) <;> simp
    omega
  · exact two_le_minGen_of_not_isLieAbelian hAbQ

/-- Rank-nullity decomposition of `derivedSeries K L 1` modulo `center K L`:
`finrank K (derivedSeries K (L ⧸ center K L) 1) + finrank K ↥(derivedSeries K L 1 ⊓ center K L) =
finrank K (derivedSeries K L 1)`. -/
theorem finrank_derived_quotient_center_add_inf {K L : Type*} [Field K] [LieRing L]
    [LieAlgebra K L] [FiniteDimensional K L] :
    Module.finrank K (derivedSeries K (L ⧸ center K L) 1) +
        Module.finrank K ↥(derivedSeries K L 1 ⊓ center K L) =
      Module.finrank K (derivedSeries K L 1) := by
  let f : derivedSeries K L 1 →ₗ[K] derivedSeries K (L ⧸ center K L) 1 :=
    { toFun := fun u ↦ ⟨(center K L).mkQ u.1, map_mem_derivedSeries_one (center K L).mkQ u.2⟩
      map_add' := fun u₁ u₂ ↦ Subtype.ext (map_add _ u₁.1 u₂.1)
      map_smul' := fun r u ↦ Subtype.ext (map_smul _ r u.1) }
  have hsurj : Function.Surjective f := by
    have hle : (derivedSeries K (L ⧸ center K L) 1).toSubmodule ≤
        Submodule.map (center K L).toSubmodule.mkQ (derivedSeries K L 1).toSubmodule := by
      rw [derivedSeries_one_eq_lcs_one (R := K), LieModule.lowerCentralSeries_succ,
        LieModule.lowerCentralSeries_zero, LieSubmodule.lieIdeal_oper_eq_linear_span',
        Submodule.span_le]
      rintro _ ⟨qa, -, qb, -, rfl⟩
      obtain ⟨a, rfl⟩ := (center K L).surjective_mkQ qa
      obtain ⟨b, rfl⟩ := (center K L).surjective_mkQ qb
      refine ⟨⁅a, b⁆, ?_, (center K L).mkQ.map_lie a b⟩
      change ⁅a, b⁆ ∈ derivedSeries K L 1
      rw [derivedSeries_one_eq_lcs_one (R := K), LieModule.lowerCentralSeries_succ]
      exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top a) (LieSubmodule.mem_top b)
    rintro ⟨q, hq⟩
    rcases hle hq with ⟨u, hu, huq⟩
    exact ⟨⟨u, hu⟩, Subtype.ext huq⟩
  have hrange : LinearMap.range f = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hker_equiv : LinearMap.ker f ≃ₗ[K] ↥(derivedSeries K L 1 ⊓ center K L) :=
    { toFun := fun u ↦ ⟨u.1.1, ⟨u.1.2, mkQ_eq_zero_iff_mem.mp (Subtype.ext_iff.mp u.2)⟩⟩
      invFun := fun v ↦ ⟨⟨v.1, v.2.1⟩, Subtype.ext (mkQ_eq_zero_iff_mem.mpr v.2.2)⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange, finrank_top, hker_equiv.finrank_eq] at hrn
  exact hrn

/-- For any finite-dimensional nilpotent Lie algebra `L` over a field `K`,
`finrank K (L ⧸ center K L) + finrank K ↥(derivedSeries K L 1 ⊓ center K L) =
minGen K (L ⧸ center K L) + finrank K (derivedSeries K L 1)`. -/
theorem finrank_quotient_center_add_inf_eq {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [FiniteDimensional K L] [LieRing.IsNilpotent L] :
    Module.finrank K (L ⧸ center K L) +
        Module.finrank K ↥(derivedSeries K L 1 ⊓ center K L) =
      minGen K (L ⧸ center K L) + Module.finrank K (derivedSeries K L 1) := by
  have hnilQ : LieRing.IsNilpotent (L ⧸ center K L) :=
    (center K L).surjective_mkQ.lieAlgebra_isNilpotent
  have hburn := @minGen_eq_finrank_sub_finrank_derived K _ (L ⧸ center K L) _ _ _ hnilQ
  have hrn := finrank_derived_quotient_center_add_inf (K := K) (L := L)
  have hle : Module.finrank K (derivedSeries K (L ⧸ center K L) 1) ≤
      Module.finrank K (L ⧸ center K L) :=
    Submodule.finrank_le (derivedSeries K (L ⧸ center K L) 1).toSubmodule
  omega

/-- **Exact closed-form deficiency formula for non-abelian nilpotent Lie algebras**: for any
finite-dimensional non-abelian nilpotent Lie algebra `L` over an arbitrary field `K`,
`schurDeficiency K L = (minGen K (L ⧸ center K L) - 1) * (finrank K (derivedSeries K L 1) - 1) +
(finrank K ↥(derivedSeries K L 1 ⊓ center K L) - 1)`. -/
theorem schurDeficiency_eq_of_not_isLieAbelian {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [FiniteDimensional K L] [LieRing.IsNilpotent L] (h : ¬ IsLieAbelian L) :
    schurDeficiency K L =
      (minGen K (L ⧸ center K L) - 1) * (Module.finrank K (derivedSeries K L 1) - 1) +
        (Module.finrank K ↥(derivedSeries K L 1 ⊓ center K L) - 1) := by
  set d := minGen K (L ⧸ center K L)
  set m := Module.finrank K (derivedSeries K L 1)
  set k₁ := Module.finrank K ↥(derivedSeries K L 1 ⊓ center K L)
  set q := Module.finrank K (L ⧸ center K L)
  have hd : 2 ≤ d := two_le_minGen_quotient_center_of_not_isLieAbelian h
  have hk₁ : 1 ≤ k₁ := one_le_finrank_derived_inf_center_of_not_isLieAbelian h
  have hm : 1 ≤ m := by
    have hrn := finrank_derived_quotient_center_add_inf (K := K) (L := L)
    omega
  have hq : q + k₁ = d + m := finrank_quotient_center_add_inf_eq (K := K) (L := L)
  have ht : q + schurDeficiency K L = d * m :=
    finrank_quotient_center_add_schurDeficiency (K := K) (L := L)
  have halg : d * m + k₁ = (d + m) + ((d - 1) * (m - 1) + (k₁ - 1)) := by
    have hd' : d = (d - 2) + 2 := by omega
    have hm' : m = (m - 1) + 1 := by omega
    have hk' : k₁ = (k₁ - 1) + 1 := by omega
    set d₀ := d - 2
    set m₀ := m - 1
    set k₀ := k₁ - 1
    have hd1 : d - 1 = d₀ + 1 := by omega
    rw [hd1, hd', hm', hk']
    ring
  omega

/-- **Universal nilpotent deficiency lower bound**: for every finite-dimensional nilpotent Lie
algebra `L` over any field `K`, `finrank K (derivedSeries K L 1) - 1 ≤ schurDeficiency K L`. -/
theorem finrank_derived_sub_one_le_schurDeficiency {K L : Type*} [Field K] [LieRing L]
    [LieAlgebra K L] [FiniteDimensional K L] [LieRing.IsNilpotent L] :
    Module.finrank K (derivedSeries K L 1) - 1 ≤ schurDeficiency K L := by
  by_cases hAb : IsLieAbelian L
  · have hm0 : Module.finrank K (derivedSeries K L 1) = 0 :=
      isLieAbelian_iff_finrank_derived_eq_zero.mp hAb
    rw [hm0]
    simp
  · rw [schurDeficiency_eq_of_not_isLieAbelian hAb]
    have hd : 2 ≤ minGen K (L ⧸ center K L) :=
      two_le_minGen_quotient_center_of_not_isLieAbelian hAb
    have hmul : 1 * (Module.finrank K (derivedSeries K L 1) - 1) ≤
        (minGen K (L ⧸ center K L) - 1) * (Module.finrank K (derivedSeries K L 1) - 1) :=
      Nat.mul_le_mul_right _ (by omega)
    omega

end Papers.arxiv_2208_10157
