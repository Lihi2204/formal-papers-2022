module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Brandenburg, "A simple proof of the
   fundamental theorem of Galois theory", arXiv:2211.07508, https://arxiv.org/abs/2211.07508.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_07508.Separable
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.Normal.Defs

import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# Normal Extensions (`arXiv:2211.07508`, Section 6)

Formalizes Section 6 (*Normal extensions*) of Martin Brandenburg, *A simple proof of the
fundamental theorem of Galois theory* (`arXiv:2211.07508`), defining normality via transitivity
of the natural right action of `L ≃ₐ[K] L` on `L →ₐ[K] AlgebraicClosure K` and proving its
equivalence with both the splitting of irreducible polynomials and Mathlib's canonical `Normal K L`.

## Main declarations

- `Papers.«arxiv-2211.07508».nonempty_algHom_isAlgClosed`,
  `Papers.«arxiv-2211.07508».nonempty_algHom_algebraicClosure`: nonemptiness of `L →ₐ[K] M` for
  algebraic `L / K` and algebraically closed `M / K`.
- `Papers.«arxiv-2211.07508».IsTransitiveNormal`,
  `Papers.«arxiv-2211.07508».isTransitiveNormal_iff`,
  `Papers.«arxiv-2211.07508».existsUnique_algEquiv_of_isTransitiveNormal`,
  `Papers.«arxiv-2211.07508».algEquivEquivAlgHomAlgebraicClosure`,
  `Papers.«arxiv-2211.07508».isTransitiveNormal_iff_bijective_comp`,
  `Papers.«arxiv-2211.07508».isTransitiveNormal_iff_range_subset`: transitivity definition of
  normal algebraic extensions and its equivalent reformulations via bijection with `L ≃ₐ[K] L` and
  range inclusions.
- `Papers.«arxiv-2211.07508».isTransitiveNormal_tower_top`: in an algebraic tower `L / E / K`,
  normality of `L / K` implies normality of `L / E`.
- `Papers.«arxiv-2211.07508».fixedField_top_eq_bot`,
  `Papers.«arxiv-2211.07508».fixedField_fixingSubgroup_eq`,
  `Papers.«arxiv-2211.07508».fixedField_fixingSubgroup_of_normal_separable`: for a normal
  separable extension `L / K` and any intermediate field `E`,
  `IntermediateField.fixedField E.fixingSubgroup = E`.
- `Papers.«arxiv-2211.07508».isTransitiveNormal_iff_minpoly_splits`,
  `Papers.«arxiv-2211.07508».isTransitiveNormal_iff_irreducible_splits`,
  `Papers.«arxiv-2211.07508».isTransitiveNormal_iff_normal`: equivalence between transitivity
  normality, splitting of irreducible polynomials with a root in `L`, and Mathlib's `Normal K L`.

## Source correspondence

- `proof-galois-theorem.tex` (`arXiv:2211.07508v2`):
  - `\label{defnormal}`: `nonempty_algHom_algebraicClosure`, `IsTransitiveNormal`,
    `isTransitiveNormal_iff`, `existsUnique_algEquiv_of_isTransitiveNormal`,
    `algEquivEquivAlgHomAlgebraicClosure`, `isTransitiveNormal_iff_bijective_comp`,
    `isTransitiveNormal_iff_range_subset`.
  - `\label{normsub}`: `isTransitiveNormal_tower_top`.
  - `\label{fix}`: `fixedField_top_eq_bot`, `fixedField_fixingSubgroup_eq`,
    `fixedField_fixingSubgroup_of_normal_separable`.
  - `\label{normalchar}`: `isTransitiveNormal_iff_minpoly_splits`,
    `isTransitiveNormal_iff_irreducible_splits`, `isTransitiveNormal_iff_normal`.
-/

public section

namespace Papers.arxiv_2211_07508

open Polynomial
open scoped IntermediateField

section TransitiveNormal

variable (K L : Type*) [Field K] [Field L] [Algebra K L]

/-- Every algebraic extension `L / K` admits at least one `K`-homomorphism into any algebraically
closed extension `M / K`. -/
theorem nonempty_algHom_isAlgClosed {M : Type*} [Field M] [Algebra K M]
    [Algebra.IsAlgebraic K L] [IsAlgClosed M] : Nonempty (L →ₐ[K] M) := by
  obtain ⟨τ, hτ⟩ := exists_ringHom_extension_of_isAlgClosed (L := L) (algebraMap K M)
  exact ⟨{ toRingHom := τ, commutes' := fun k ↦ RingHom.ext_iff.mp hτ k }⟩

/-- Every algebraic extension `L / K` admits at least one `K`-homomorphism into
`AlgebraicClosure K`. -/
theorem nonempty_algHom_algebraicClosure [Algebra.IsAlgebraic K L] :
    Nonempty (L →ₐ[K] AlgebraicClosure K) :=
  nonempty_algHom_isAlgClosed K L

/-- An algebraic extension `L / K` is normal (in the transitive right-action sense) if
`L →ₐ[K] AlgebraicClosure K` is nonempty and the natural right action of `L ≃ₐ[K] L` by
precomposition on `L →ₐ[K] AlgebraicClosure K` is transitive. -/
def IsTransitiveNormal : Prop :=
  Algebra.IsAlgebraic K L ∧
    Nonempty (L →ₐ[K] AlgebraicClosure K) ∧
    ∀ σ τ : L →ₐ[K] AlgebraicClosure K, ∃ φ : L ≃ₐ[K] L, τ = σ.comp φ.toAlgHom

theorem isTransitiveNormal_def :
    IsTransitiveNormal K L ↔
      Algebra.IsAlgebraic K L ∧
        Nonempty (L →ₐ[K] AlgebraicClosure K) ∧
        ∀ σ τ : L →ₐ[K] AlgebraicClosure K, ∃ φ : L ≃ₐ[K] L, τ = σ.comp φ.toAlgHom := by
  rfl

variable {K L}

/-- For an algebraic extension `L / K`, `L →ₐ[K] AlgebraicClosure K` is automatically nonempty, so
`IsTransitiveNormal K L` is equivalent to every pair `σ, τ` differing by precomposition with an
element of `L ≃ₐ[K] L`. -/
theorem isTransitiveNormal_iff [h : Algebra.IsAlgebraic K L] :
    IsTransitiveNormal K L ↔
      ∀ σ τ : L →ₐ[K] AlgebraicClosure K, ∃ φ : L ≃ₐ[K] L, τ = σ.comp φ.toAlgHom := by
  rw [isTransitiveNormal_def]
  exact ⟨fun hN ↦ hN.2.2, fun htrans ↦ ⟨h, nonempty_algHom_algebraicClosure K L, htrans⟩⟩

/-- In a normal extension `L / K`, the `K`-automorphism `φ` satisfying `τ = σ ∘ φ` is unique
because `σ` is injective. -/
theorem existsUnique_algEquiv_of_isTransitiveNormal (hN : IsTransitiveNormal K L)
    (σ τ : L →ₐ[K] AlgebraicClosure K) :
    ∃! φ : L ≃ₐ[K] L, τ = σ.comp φ.toAlgHom := by
  obtain ⟨φ, hφ⟩ := hN.2.2 σ τ
  refine ⟨φ, hφ, fun ψ hψ ↦ AlgEquiv.ext fun x ↦ σ.injective ?_⟩
  have h1 : τ x = σ (ψ x) := AlgHom.congr_fun hψ x
  have h2 : τ x = σ (φ x) := AlgHom.congr_fun hφ x
  exact h1.symm.trans h2

/-- Fixing a `K`-homomorphism `σ : L →ₐ[K] AlgebraicClosure K`, normality yields a canonical
bijection `(L ≃ₐ[K] L) ≃ (L →ₐ[K] AlgebraicClosure K)` sending `φ ↦ σ.comp φ.toAlgHom`. -/
noncomputable def algEquivEquivAlgHomAlgebraicClosure (hN : IsTransitiveNormal K L)
    (σ : L →ₐ[K] AlgebraicClosure K) :
    (L ≃ₐ[K] L) ≃ (L →ₐ[K] AlgebraicClosure K) :=
  Equiv.ofBijective (fun φ : L ≃ₐ[K] L ↦ σ.comp φ.toAlgHom)
    ⟨fun φ₁ φ₂ h ↦ AlgEquiv.ext fun x ↦ σ.injective (AlgHom.congr_fun h x),
      fun τ ↦ by
        obtain ⟨φ, hφ⟩ := hN.2.2 σ τ
        exact ⟨φ, hφ.symm⟩⟩

@[simp]
theorem algEquivEquivAlgHomAlgebraicClosure_apply (hN : IsTransitiveNormal K L)
    (σ : L →ₐ[K] AlgebraicClosure K) (φ : L ≃ₐ[K] L) :
    algEquivEquivAlgHomAlgebraicClosure hN σ φ = σ.comp φ.toAlgHom := by
  rfl

@[simp]
theorem algEquivEquivAlgHomAlgebraicClosure_comp_symm (hN : IsTransitiveNormal K L)
    (σ τ : L →ₐ[K] AlgebraicClosure K) :
    σ.comp ((algEquivEquivAlgHomAlgebraicClosure hN σ).symm τ).toAlgHom = τ :=
  (algEquivEquivAlgHomAlgebraicClosure hN σ).apply_symm_apply τ

/-- Fixing a `K`-homomorphism `σ : L →ₐ[K] AlgebraicClosure K`, an algebraic extension `L / K` is
normal if and only if `φ ↦ σ.comp φ.toAlgHom` is bijective. -/
theorem isTransitiveNormal_iff_bijective_comp [Algebra.IsAlgebraic K L]
    (σ : L →ₐ[K] AlgebraicClosure K) :
    IsTransitiveNormal K L ↔ Function.Bijective (fun φ : L ≃ₐ[K] L ↦ σ.comp φ.toAlgHom) := by
  constructor
  · intro hN
    exact (algEquivEquivAlgHomAlgebraicClosure hN σ).bijective
  · intro hbij
    rw [isTransitiveNormal_iff]
    intro τ₁ τ₂
    obtain ⟨φ₁, hφ₁⟩ := hbij.2 τ₁
    obtain ⟨φ₂, hφ₂⟩ := hbij.2 τ₂
    refine ⟨φ₂.trans φ₁.symm, AlgHom.ext fun x ↦ ?_⟩
    have h2 : σ (φ₂ x) = τ₂ x := AlgHom.congr_fun hφ₂ x
    have h1 : σ (φ₁ (φ₁.symm (φ₂ x))) = τ₁ (φ₁.symm (φ₂ x)) :=
      AlgHom.congr_fun hφ₁ (φ₁.symm (φ₂ x))
    rw [AlgEquiv.apply_symm_apply] at h1
    change τ₂ x = τ₁ (φ₁.symm (φ₂ x))
    exact h2.symm.trans h1

/-- Helper: given an algebraic extension `L / K` and `σ, τ : L →ₐ[K] AlgebraicClosure K` with
`Set.range τ ⊆ Set.range σ`, there exists `φ : L ≃ₐ[K] L` satisfying `τ = σ.comp φ.toAlgHom`. -/
private lemma exists_algEquiv_of_range_subset [Algebra.IsAlgebraic K L]
    {σ τ : L →ₐ[K] AlgebraicClosure K} (hsub : Set.range τ ⊆ Set.range σ) :
    ∃ φ : L ≃ₐ[K] L, τ = σ.comp φ.toAlgHom := by
  have hσ : Function.Injective σ := σ.injective
  have hmem : ∀ x : L, ∃ y : L, σ y = τ x := fun x ↦ hsub ⟨x, rfl⟩
  choose f hf using hmem
  let φ₀ : L →ₐ[K] L :=
    { toFun := f
      map_one' := hσ (by rw [hf 1, map_one, map_one])
      map_mul' := fun x y ↦ hσ (by rw [hf (x * y), map_mul, map_mul, hf x, hf y])
      map_zero' := hσ (by rw [hf 0, map_zero, map_zero])
      map_add' := fun x y ↦ hσ (by rw [hf (x + y), map_add, map_add, hf x, hf y])
      commutes' := fun c ↦ hσ (by rw [hf, τ.commutes, σ.commutes]) }
  refine ⟨algEquivEquivAlgHom.symm φ₀, AlgHom.ext fun x ↦ ?_⟩
  change τ x = σ ((algEquivEquivAlgHom.symm φ₀) x)
  rw [algEquivEquivAlgHom_symm_apply]
  exact (hf x).symm

/-- For an algebraic extension `L / K`, `IsTransitiveNormal K L` is equivalent to
`Set.range τ ⊆ Set.range σ` for all `σ, τ : L →ₐ[K] AlgebraicClosure K`. -/
theorem isTransitiveNormal_iff_range_subset [Algebra.IsAlgebraic K L] :
    IsTransitiveNormal K L ↔
      ∀ σ τ : L →ₐ[K] AlgebraicClosure K, Set.range τ ⊆ Set.range σ := by
  rw [isTransitiveNormal_iff]
  constructor
  · rintro hN σ τ _ ⟨x, rfl⟩
    obtain ⟨φ, hφ⟩ := hN σ τ
    exact ⟨φ x, (AlgHom.congr_fun hφ x).symm⟩
  · intro hsub σ τ
    exact exists_algEquiv_of_range_subset (hsub σ τ)

/-- Fixing a single `K`-homomorphism `σ : L →ₐ[K] AlgebraicClosure K`, an algebraic extension
`L / K` is normal if and only if every `τ : L →ₐ[K] AlgebraicClosure K` satisfies
`Set.range τ ⊆ Set.range σ`. -/
theorem isTransitiveNormal_iff_forall_range_subset_single [Algebra.IsAlgebraic K L]
    (σ : L →ₐ[K] AlgebraicClosure K) :
    IsTransitiveNormal K L ↔
      ∀ τ : L →ₐ[K] AlgebraicClosure K, Set.range τ ⊆ Set.range σ := by
  rw [isTransitiveNormal_iff_bijective_comp σ]
  constructor
  · rintro hbij τ _ ⟨x, rfl⟩
    obtain ⟨φ, hφ⟩ := hbij.2 τ
    exact ⟨φ x, AlgHom.congr_fun hφ x⟩
  · intro hsub
    refine ⟨fun φ₁ φ₂ h ↦ AlgEquiv.ext fun x ↦ σ.injective (AlgHom.congr_fun h x), fun τ ↦ ?_⟩
    obtain ⟨φ, hφ⟩ := exists_algEquiv_of_range_subset (hsub τ)
    exact ⟨φ, hφ.symm⟩

end TransitiveNormal

section NormSub

/-- In an algebraic tower `L / E / K`, if `L / K` is normal then `L / E` is normal. -/
theorem isTransitiveNormal_tower_top {K E L : Type*} [Field K] [Field E] [Field L]
    [Algebra K E] [Algebra E L] [Algebra K L] [IsScalarTower K E L]
    (hN : IsTransitiveNormal K L) : IsTransitiveNormal E L := by
  have hKL : Algebra.IsAlgebraic K L := hN.1
  have _ : Algebra.IsAlgebraic E L := Algebra.IsAlgebraic.tower_top (K := K) E
  have _ : Algebra.IsAlgebraic K E := by
    refine ⟨fun e ↦ ?_⟩
    have heL : IsIntegral K (algebraMap E L e) := Algebra.IsIntegral.isIntegral (algebraMap E L e)
    exact (isIntegral_algebraMap_iff.mp heL).isAlgebraic
  obtain ⟨j, hj⟩ := exists_ringHom_extension_of_isAlgClosed (L := E)
    (algebraMap K (AlgebraicClosure K))
  obtain ⟨ι, hι⟩ := exists_ringHom_extension_of_isAlgClosed (L := AlgebraicClosure E) j
  have hιK : ∀ k : K, ι (algebraMap E (AlgebraicClosure E) (algebraMap K E k)) =
      algebraMap K (AlgebraicClosure K) k := fun k ↦ by
    have h1 := RingHom.ext_iff.mp hι (algebraMap K E k)
    have h2 := RingHom.ext_iff.mp hj k
    exact h1.trans h2
  rw [isTransitiveNormal_iff_range_subset]
  rintro σ τ _ ⟨x, rfl⟩
  let σ' : L →ₐ[K] AlgebraicClosure K :=
    { toRingHom := ι.comp σ.toRingHom
      commutes' := fun k ↦ by
        change ι (σ (algebraMap K L k)) = algebraMap K (AlgebraicClosure K) k
        rw [IsScalarTower.algebraMap_apply K E L, σ.commutes, hιK] }
  let τ' : L →ₐ[K] AlgebraicClosure K :=
    { toRingHom := ι.comp τ.toRingHom
      commutes' := fun k ↦ by
        change ι (τ (algebraMap K L k)) = algebraMap K (AlgebraicClosure K) k
        rw [IsScalarTower.algebraMap_apply K E L, τ.commutes, hιK] }
  have hsub : Set.range τ' ⊆ Set.range σ' :=
    (isTransitiveNormal_iff_range_subset.mp hN) σ' τ'
  obtain ⟨y, hy⟩ := hsub ⟨x, rfl⟩
  exact ⟨y, ι.injective hy⟩

end NormSub

section Fix

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- For a normal separable extension `L / K`, the fixed field of `Aut_K(L)` is `⊥` (i.e. `K`). -/
theorem fixedField_top_eq_bot (hN : IsTransitiveNormal K L) [Algebra.IsSeparable K L] :
    IntermediateField.fixedField (⊤ : Subgroup (L ≃ₐ[K] L)) = ⊥ := by
  refine le_antisymm (fun a ha ↦ ?_) bot_le
  apply mem_bot_of_forall_algHom_eq
  intro σ τ
  obtain ⟨φ, hφ⟩ := hN.2.2 σ τ
  have hφa : φ a = a := (IntermediateField.mem_fixedField_iff ⊤ a).mp ha φ trivial
  have hτa : τ a = σ (φ a) := AlgHom.congr_fun hφ a
  rw [hτa, hφa]

/-- For a normal separable extension `L / K` and any intermediate field `E` of `L / K`, the fixed
field of `E.fixingSubgroup` equals `E`. -/
theorem fixedField_fixingSubgroup_eq (hN : IsTransitiveNormal K L) [Algebra.IsSeparable K L]
    (E : IntermediateField K L) :
    IntermediateField.fixedField E.fixingSubgroup = E := by
  refine le_antisymm (fun a ha ↦ ?_) (fun a ha ↦ ?_)
  · have hN_E : IsTransitiveNormal E L := isTransitiveNormal_tower_top hN
    have _ : Algebra.IsSeparable E L := algebra_isSeparable_tower_top (K := K)
    have ha_top : a ∈ IntermediateField.fixedField (⊤ : Subgroup (L ≃ₐ[E] L)) := by
      rw [IntermediateField.mem_fixedField_iff]
      intro φ _
      have hmem : φ.restrictScalars K ∈ E.fixingSubgroup := by
        rw [IntermediateField.mem_fixingSubgroup_iff]
        intro x hx
        exact φ.commutes ⟨x, hx⟩
      exact (IntermediateField.mem_fixedField_iff E.fixingSubgroup a).mp ha
        (φ.restrictScalars K) hmem
    rw [fixedField_top_eq_bot hN_E] at ha_top
    obtain ⟨e, he⟩ := IntermediateField.mem_bot.mp ha_top
    exact he ▸ e.2
  · rw [IntermediateField.mem_fixedField_iff]
    intro σ hσ
    exact (IntermediateField.mem_fixingSubgroup_iff E σ).mp hσ a ha

end Fix

section NormalChar

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- An algebraic extension `L / K` satisfies `IsTransitiveNormal K L` if and only if for every
`a : L`, the minimal polynomial `minpoly K a` splits completely over `L`. -/
theorem isTransitiveNormal_iff_minpoly_splits [Algebra.IsAlgebraic K L] :
    IsTransitiveNormal K L ↔ ∀ a : L, ((minpoly K a).map (algebraMap K L)).Splits := by
  obtain ⟨σ⟩ := nonempty_algHom_algebraicClosure K L
  rw [isTransitiveNormal_iff_forall_range_subset_single σ]
  constructor
  · intro hsub a
    have ha_int : IsIntegral K a := Algebra.IsIntegral.isIntegral a
    have ha_alg : IsAlgebraic K a := ha_int.isAlgebraic
    have hsplit_Kbar :
        (((minpoly K a).map (algebraMap K L)).map σ.toRingHom).Splits := by
      rw [Polynomial.map_map]
      have hcomp : σ.toRingHom.comp (algebraMap K L) = algebraMap K (AlgebraicClosure K) :=
        RingHom.ext fun k ↦ σ.commutes k
      rw [hcomp]
      exact IsAlgClosed.splits _
    refine Polynomial.Splits.of_splits_map σ.toRingHom hsplit_Kbar fun r hr ↦ ?_
    have hcomp : σ.toRingHom.comp (algebraMap K L) = algebraMap K (AlgebraicClosure K) :=
      RingHom.ext fun k ↦ σ.commutes k
    rw [Polynomial.map_map, hcomp] at hr
    have hr_eval : aeval r (minpoly K a) = 0 := by
      have hf_ne : (minpoly K a).map (algebraMap K (AlgebraicClosure K)) ≠ 0 :=
        Polynomial.map_ne_zero (minpoly.ne_zero ha_int)
      have hroot := (Polynomial.mem_roots hf_ne).mp hr
      rw [Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def] at hroot
      exact hroot
    let τ₀ : K⟮a⟯ →ₐ[K] AlgebraicClosure K :=
      (simpleAlgHomEquivRootSet (M := AlgebraicClosure K) ha_alg).symm ⟨r, hr_eval⟩
    obtain ⟨τ, hτ⟩ := exists_algHom_extension_of_isAlgClosed τ₀
    have hτa : τ a = r := by
      have h1 : τ a = τ₀ (IntermediateField.AdjoinSimple.gen K a) :=
        AlgHom.congr_fun hτ (IntermediateField.AdjoinSimple.gen K a)
      rw [h1, simpleAlgHomEquivRootSet_symm_apply_gen]
    have hr_range : r ∈ Set.range σ := hsub τ ⟨a, hτa⟩
    obtain ⟨y, hy⟩ := hr_range
    exact ⟨y, hy⟩
  · rintro hsplits τ _ ⟨a, rfl⟩
    have ha_int : IsIntegral K a := Algebra.IsIntegral.isIntegral a
    have hf_ne : minpoly K a ≠ 0 := minpoly.ne_zero ha_int
    have hcomp : σ.toRingHom.comp (algebraMap K L) = algebraMap K (AlgebraicClosure K) :=
      RingHom.ext fun k ↦ σ.commutes k
    have hτa_mem : τ a ∈ ((minpoly K a).map (algebraMap K (AlgebraicClosure K))).roots := by
      refine (Polynomial.mem_roots (Polynomial.map_ne_zero hf_ne)).mpr ?_
      rw [Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def,
        Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
    rw [← hcomp, ← Polynomial.map_map, (hsplits a).roots_map σ.toRingHom] at hτa_mem
    obtain ⟨y, -, hy⟩ := Multiset.mem_map.mp hτa_mem
    exact ⟨y, hy⟩

/-- Equivalence between Brandenburg's transitivity normality `IsTransitiveNormal K L` and Mathlib's
canonical `Normal K L`. -/
@[simp]
theorem isTransitiveNormal_iff_normal : IsTransitiveNormal K L ↔ Normal K L := by
  constructor
  · intro hN
    have _ : Algebra.IsAlgebraic K L := hN.1
    exact normal_iff.mpr fun a ↦
      ⟨Algebra.IsIntegral.isIntegral a, isTransitiveNormal_iff_minpoly_splits.mp hN a⟩
  · intro hN
    have _ : Algebra.IsAlgebraic K L := hN.toIsAlgebraic
    exact isTransitiveNormal_iff_minpoly_splits.mpr fun a ↦ hN.splits a

/-- An algebraic extension `L / K` is normal if and only if every irreducible polynomial `f : K[X]`
having a root in `L` splits completely over `L`. -/
theorem isTransitiveNormal_iff_irreducible_splits [Algebra.IsAlgebraic K L] :
    IsTransitiveNormal K L ↔
      ∀ f : K[X], Irreducible f → (∃ a : L, aeval a f = 0) →
        (f.map (algebraMap K L)).Splits := by
  rw [isTransitiveNormal_iff_minpoly_splits]
  constructor
  · intro hsplits f hf ⟨a, ha⟩
    have ha_int : IsIntegral K a := Algebra.IsIntegral.isIntegral a
    obtain ⟨g, hg⟩ := minpoly.dvd K a ha
    have hg_unit : IsUnit g :=
      (hf.isUnit_or_isUnit hg).resolve_left (minpoly.irreducible ha_int).not_isUnit
    rw [Polynomial.isUnit_iff] at hg_unit
    obtain ⟨c, -, hc_eq⟩ := hg_unit
    rw [hg, ← hc_eq, Polynomial.map_mul, Polynomial.map_C]
    exact (hsplits a).mul (Polynomial.Splits.C _)
  · intro hsplits a
    have ha_int : IsIntegral K a := Algebra.IsIntegral.isIntegral a
    exact hsplits (minpoly K a) (minpoly.irreducible ha_int) ⟨a, minpoly.aeval K a⟩

/-- Canonical-carrier form: for a normal separable extension `L / K` and any intermediate field
`E`, `IntermediateField.fixedField E.fixingSubgroup = E`. -/
theorem fixedField_fixingSubgroup_of_normal_separable [hN : Normal K L]
    [Algebra.IsSeparable K L] (E : IntermediateField K L) :
    IntermediateField.fixedField E.fixingSubgroup = E :=
  fixedField_fixingSubgroup_eq (isTransitiveNormal_iff_normal.mpr hN) E

end NormalChar

end Papers.arxiv_2211_07508
