module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anqi Li, Lisa Sauermann, "Sárközy’s Theorem
   in Various Finite Field Settings", arXiv:2212.12754, https://arxiv.org/abs/2212.12754, DOI:
   https://doi.org/10.1137/23m1563256. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2212_12754.PolyRingSarkozy

import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.Order.Lattice.Nat
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.PowerBasis

/-!
# Sárközy's Theorem in Finite Fields

This module formalizes Section 4 and the finite-field corollary in Section 1 of
"Sárközy's Theorem in Various Finite Field Settings" (`arXiv:2212.12754`) in Lean with standard
axioms.

## Main declarations

* `IsFieldPolyDiffFree`: predicate asserting that a finite subset `A` of a field extension `E`
  of `F` avoids distinct elements `a₁, a₂` with `a₁ - a₂ = f(b)` for `b ∈ E`.
* `finiteFieldSarkozyMax`: maximum cardinality `η_{F,f}(E)` of an `f`-difference-free subset
  of a finite field extension `E` of `F` (modeling `η_{p,k}(n)` when `F = ZMod p` and
  `E = GaloisField p n`).
* `finiteFieldSarkozyMax_le_polyRingSarkozyMax`: reduction of `η_{F,f}(E)` to
  `polyRingSarkozyMax f (Module.finrank F E)` via a primitive-element power basis.
* `fieldExtensionSarkozy_bound_tExp`, `fieldExtensionSarkozy_bound`: uniform power-saving bounds
  over arbitrary finite field extensions `E / F` with base `tExp (Fintype.card F) k`.
* `finiteFieldSarkozy_bound_tExp`, `finiteFieldSarkozy_bound`,
  `finiteFieldSarkozy_bound_of_card_eq`: finite-field Sárközy theorem over `GaloisField p n` and
  arbitrary finite fields of size `p ^ n` for `1 ≤ n`, realizing the base `tExp p k < p`.
* Concrete non-vacuity and separation witnesses over `GaloisField 2 2` and `GaloisField 2 n`.

## Source correspondence

* `cor:Fq` -> `finiteFieldSarkozy_bound`, `finiteFieldSarkozy_bound_of_card_eq`,
  `fieldExtensionSarkozy_bound`
* `eq:t-exp` realization in `cor:Fq` -> `finiteFieldSarkozy_bound_tExp`,
  `fieldExtensionSarkozy_bound_tExp`
-/

@[expose] public section

namespace Papers.arxiv_2212_12754

open Polynomial

/-! ### Polynomial-Difference-Free Subsets in Finite Field Extensions -/

/-- A finite subset `A` of a field `E` is `f`-difference-free over a base commutative ring `F` if
no two distinct elements `a₁, a₂ ∈ A` satisfy `a₁ - a₂ = f(b)` for any `b ∈ E`. -/
def IsFieldPolyDiffFree {F E : Type*} [CommRing F] [Field E] [Algebra F E]
    (f : Polynomial F) (A : Finset E) : Prop :=
  ∀ a₁ ∈ A, ∀ a₂ ∈ A, a₁ ≠ a₂ → ∀ b : E, a₁ - a₂ ≠ Polynomial.aeval b f

/-- Unfolding identity for `IsFieldPolyDiffFree`. -/
theorem isFieldPolyDiffFree_def {F E : Type*} [CommRing F] [Field E] [Algebra F E]
    (f : Polynomial F) (A : Finset E) :
    IsFieldPolyDiffFree f A ↔
      ∀ a₁ ∈ A, ∀ a₂ ∈ A, a₁ ≠ a₂ → ∀ b : E, a₁ - a₂ ≠ Polynomial.aeval b f :=
  Iff.rfl

/-- Characterization of `IsFieldPolyDiffFree` via equality implications. -/
theorem isFieldPolyDiffFree_iff {F E : Type*} [CommRing F] [Field E] [Algebra F E]
    (f : Polynomial F) (A : Finset E) :
    IsFieldPolyDiffFree f A ↔
      ∀ a₁ ∈ A, ∀ a₂ ∈ A, ∀ b : E, a₁ - a₂ = Polynomial.aeval b f → a₁ = a₂ := by
  constructor
  · intro h a₁ ha₁ a₂ ha₂ b hb
    by_contra hne
    exact h a₁ ha₁ a₂ ha₂ hne b hb
  · intro h a₁ ha₁ a₂ ha₂ hne b hb
    exact hne (h a₁ ha₁ a₂ ha₂ b hb)

@[simp]
theorem isFieldPolyDiffFree_empty {F : Type*} (E : Type*) [CommRing F] [Field E] [Algebra F E]
    (f : Polynomial F) : IsFieldPolyDiffFree f (∅ : Finset E) := by
  intro a₁ ha₁
  simp at ha₁

@[simp]
theorem isFieldPolyDiffFree_singleton {F E : Type*} [CommRing F] [Field E] [Algebra F E]
    (f : Polynomial F) (a : E) : IsFieldPolyDiffFree f ({a} : Finset E) := by
  intro a₁ ha₁ a₂ ha₂ hne
  simp only [Finset.mem_singleton] at ha₁ ha₂
  exact absurd (ha₁.trans ha₂.symm) hne

/-- Monotonicity of `IsFieldPolyDiffFree` under subset inclusion. -/
theorem IsFieldPolyDiffFree.mono {F E : Type*} [CommRing F] [Field E] [Algebra F E]
    {f : Polynomial F} {A B : Finset E} (hsub : A ⊆ B) (hB : IsFieldPolyDiffFree f B) :
    IsFieldPolyDiffFree f A :=
  fun a₁ ha₁ a₂ ha₂ hne b ↦ hB a₁ (hsub ha₁) a₂ (hsub ha₂) hne b

/-- Invariance of `IsFieldPolyDiffFree` under `F`-algebra isomorphisms. -/
theorem isFieldPolyDiffFree_image_algEquiv {F E E' : Type*} [CommRing F] [Field E] [Field E']
    [Algebra F E] [Algebra F E'] (e : E ≃ₐ[F] E') (f : Polynomial F) (A : Finset E) :
    IsFieldPolyDiffFree f (A.map e.toEmbedding) ↔ IsFieldPolyDiffFree f A := by
  constructor
  · intro h a₁ ha₁ a₂ ha₂ hne b hb
    have h1 : e a₁ ∈ A.map e.toEmbedding := Finset.mem_map_of_mem e.toEmbedding ha₁
    have h2 : e a₂ ∈ A.map e.toEmbedding := Finset.mem_map_of_mem e.toEmbedding ha₂
    have hne' : e a₁ ≠ e a₂ := fun h_eq ↦ hne (e.injective h_eq)
    apply h (e a₁) h1 (e a₂) h2 hne' (e b)
    rw [← map_sub, hb, Polynomial.aeval_algHom_apply]
  · intro h y₁ hy₁ y₂ hy₂ hne b hb
    rcases Finset.mem_map.mp hy₁ with ⟨a₁, ha₁, rfl⟩
    rcases Finset.mem_map.mp hy₂ with ⟨a₂, ha₂, rfl⟩
    have hne' : a₁ ≠ a₂ := fun h_eq ↦ hne (congrArg e h_eq)
    apply h a₁ ha₁ a₂ ha₂ hne' (e.symm b)
    apply e.injective
    rw [map_sub, Polynomial.aeval_algHom_apply, e.apply_symm_apply]
    exact hb

private def fieldDiffFreeCardSet {F : Type*} (E : Type*) [CommRing F] [Field E] [Algebra F E]
    (f : Polynomial F) : Set ℕ :=
  {r : ℕ | ∃ A : Finset E, IsFieldPolyDiffFree f A ∧ A.card = r}

private theorem fieldDiffFreeCardSet_nonempty {F : Type*} (E : Type*) [CommRing F] [Field E]
    [Algebra F E] (f : Polynomial F) : (fieldDiffFreeCardSet E f).Nonempty :=
  ⟨0, ∅, isFieldPolyDiffFree_empty E f, Finset.card_empty⟩

private theorem fieldDiffFreeCardSet_bddAbove {F : Type*} (E : Type*) [CommRing F] [Field E]
    [Finite E] [Algebra F E] (f : Polynomial F) : BddAbove (fieldDiffFreeCardSet E f) := by
  have := Fintype.ofFinite E
  refine ⟨Fintype.card E, ?_⟩
  rintro r ⟨A, _, rfl⟩
  exact Finset.card_le_univ A

/-- Maximum cardinality `η_{F,f}(E)` of an `f`-difference-free subset of a field extension
`E` of `F`. -/
noncomputable def finiteFieldSarkozyMax {F : Type*} (E : Type*) [CommRing F] [Field E]
    [Algebra F E] (f : Polynomial F) : ℕ :=
  sSup {r : ℕ | ∃ A : Finset E, IsFieldPolyDiffFree f A ∧ A.card = r}

/-- Unfolding identity for `finiteFieldSarkozyMax`. -/
theorem finiteFieldSarkozyMax_def {F : Type*} (E : Type*) [CommRing F] [Field E]
    [Algebra F E] (f : Polynomial F) :
    finiteFieldSarkozyMax E f =
      sSup {r : ℕ | ∃ A : Finset E, IsFieldPolyDiffFree f A ∧ A.card = r} :=
  rfl

/-- Trivial cardinality bound `finiteFieldSarkozyMax E f ≤ Nat.card E`. -/
theorem finiteFieldSarkozyMax_le_natCard {F : Type*} (E : Type*) [CommRing F] [Field E] [Finite E]
    [Algebra F E] (f : Polynomial F) : finiteFieldSarkozyMax E f ≤ Nat.card E := by
  have := Fintype.ofFinite E
  rw [finiteFieldSarkozyMax_def, Nat.card_eq_fintype_card]
  refine csSup_le (fieldDiffFreeCardSet_nonempty E f) ?_
  rintro r ⟨A, _, rfl⟩
  exact Finset.card_le_univ A

/-- Trivial cardinality bound `finiteFieldSarkozyMax E f ≤ Fintype.card E`. -/
theorem finiteFieldSarkozyMax_le_card {F : Type*} (E : Type*) [CommRing F] [Field E] [Fintype E]
    [Algebra F E] (f : Polynomial F) : finiteFieldSarkozyMax E f ≤ Fintype.card E := by
  simpa [Nat.card_eq_fintype_card] using finiteFieldSarkozyMax_le_natCard E f

/-- Trivial dimension-power bound `finiteFieldSarkozyMax E f ≤ q ^ [E : F]`. -/
theorem finiteFieldSarkozyMax_le_pow_finrank {F : Type*} (E : Type*) [Field F] [Fintype F]
    [Field E] [Finite E] [Algebra F E] (f : Polynomial F) :
    finiteFieldSarkozyMax E f ≤ (Fintype.card F) ^ Module.finrank F E := by
  have hcard : Nat.card E = (Fintype.card F) ^ Module.finrank F E := by
    rw [Module.natCard_eq_pow_finrank (K := F), Nat.card_eq_fintype_card]
  exact hcard ▸ finiteFieldSarkozyMax_le_natCard E f

/-- Existence of an `f`-difference-free subset of `E` attaining `finiteFieldSarkozyMax E f`. -/
theorem exists_finiteFieldSarkozyMax_spec {F : Type*} (E : Type*) [CommRing F] [Field E]
    [Finite E] [Algebra F E] (f : Polynomial F) :
    ∃ A : Finset E, IsFieldPolyDiffFree f A ∧ A.card = finiteFieldSarkozyMax E f :=
  Nat.sSup_mem (fieldDiffFreeCardSet_nonempty E f) (fieldDiffFreeCardSet_bddAbove E f)

/-- Every `f`-difference-free subset `A ⊆ E` has size at most `finiteFieldSarkozyMax E f`. -/
theorem card_le_finiteFieldSarkozyMax {F E : Type*} [CommRing F] [Field E] [Finite E]
    [Algebra F E] {f : Polynomial F} {A : Finset E} (hfree : IsFieldPolyDiffFree f A) :
    A.card ≤ finiteFieldSarkozyMax E f :=
  le_csSup (fieldDiffFreeCardSet_bddAbove E f) ⟨A, hfree, rfl⟩

/-- Every finite field extension has `1 ≤ finiteFieldSarkozyMax E f`, witnessed by `{0}`. -/
theorem one_le_finiteFieldSarkozyMax {F : Type*} (E : Type*) [CommRing F] [Field E] [Finite E]
    [Algebra F E] (f : Polynomial F) : 1 ≤ finiteFieldSarkozyMax E f :=
  card_le_finiteFieldSarkozyMax (isFieldPolyDiffFree_singleton f (0 : E))

/-- `finiteFieldSarkozyMax` is invariant under `F`-algebra isomorphisms. -/
theorem finiteFieldSarkozyMax_congr {F E E' : Type*} [CommRing F] [Field E]
    [Field E'] [Algebra F E] [Algebra F E'] (e : E ≃ₐ[F] E') (f : Polynomial F) :
    finiteFieldSarkozyMax E f = finiteFieldSarkozyMax E' f := by
  rw [finiteFieldSarkozyMax_def, finiteFieldSarkozyMax_def]
  congr 1
  ext r
  constructor
  · rintro ⟨A, hfree, rfl⟩
    exact ⟨A.map e.toEmbedding, (isFieldPolyDiffFree_image_algEquiv e f A).mpr hfree,
      Finset.card_map e.toEmbedding⟩
  · rintro ⟨A', hfree', rfl⟩
    exact ⟨A'.map e.symm.toEmbedding, (isFieldPolyDiffFree_image_algEquiv e.symm f A').mpr hfree',
      Finset.card_map e.symm.toEmbedding⟩

/-! ### Reduction to Polynomial Rings via a Primitive-Element Power Basis -/

private noncomputable def powerBasisToDegLTPoly {F E : Type*} [Field F] [Field E]
    [Algebra F E] (pb : PowerBasis F E) (x : E) : Polynomial F :=
  ((Polynomial.degreeLTEquiv F pb.dim).symm (pb.basis.equivFun x)).1

private theorem powerBasisToDegLTPoly_injective {F E : Type*} [Field F] [Field E]
    [Algebra F E] (pb : PowerBasis F E) :
    Function.Injective (powerBasisToDegLTPoly pb) :=
  Subtype.val_injective.comp
    ((Polynomial.degreeLTEquiv F pb.dim).symm.injective.comp pb.basis.equivFun.injective)

private theorem powerBasisToDegLTPoly_degree_lt {F E : Type*} [Field F] [Field E]
    [Algebra F E] (pb : PowerBasis F E) (x : E) :
    (powerBasisToDegLTPoly pb x).degree < (pb.dim : WithBot ℕ) :=
  Polynomial.mem_degreeLT.mp ((Polynomial.degreeLTEquiv F pb.dim).symm (pb.basis.equivFun x)).2

private theorem aeval_powerBasisToDegLTPoly {F E : Type*} [Field F] [Field E]
    [Algebra F E] (pb : PowerBasis F E) (x : E) :
    Polynomial.aeval pb.gen (powerBasisToDegLTPoly pb x) = x := by
  have hpol : powerBasisToDegLTPoly pb x =
      ∑ i : Fin pb.dim, Polynomial.monomial (i : ℕ) (pb.basis.equivFun x i) := rfl
  rw [hpol, map_sum]
  calc
    ∑ i : Fin pb.dim, Polynomial.aeval pb.gen (Polynomial.monomial (i : ℕ) (pb.basis.equivFun x i))
      = ∑ i : Fin pb.dim, algebraMap F E (pb.basis.equivFun x i) * pb.gen ^ (i : ℕ) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Polynomial.aeval_monomial]
    _ = ∑ i : Fin pb.dim, (pb.basis.equivFun x i) • pb.basis i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Algebra.smul_def, pb.basis_eq_pow i]
    _ = x := pb.basis.sum_equivFun x

/-- Any `f`-difference-free subset `A ⊆ E` transfers, via a primitive-element power basis, to
an `f`-difference-free set of polynomials over `F` of degree `< [E : F]` with the same size. -/
theorem exists_isPolyDiffFree_of_isFieldPolyDiffFree {F E : Type*} [Field F] [Field E]
    [Finite E] [Algebra F E] {f : Polynomial F} {A : Finset E}
    (hfree : IsFieldPolyDiffFree f A) :
    ∃ B : Finset (Polynomial F),
      (∀ p ∈ B, p.degree < (Module.finrank F E : WithBot ℕ)) ∧
        IsPolyDiffFree f B ∧ B.card = A.card := by
  classical
  obtain ⟨α, hα⟩ := Field.exists_primitive_element_of_finite_top F E
  let pb : PowerBasis F E :=
    (IntermediateField.adjoin.powerBasis (Algebra.IsIntegral.isIntegral (R := F) α)).map
      ((IntermediateField.equivOfEq hα).trans IntermediateField.topEquiv)
  let B : Finset (Polynomial F) := A.image (powerBasisToDegLTPoly pb)
  refine ⟨B, ?_, ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_image.mp hp with ⟨x, _, rfl⟩
    rw [pb.finrank]
    exact powerBasisToDegLTPoly_degree_lt pb x
  · intro p₁ hp₁ p₂ hp₂ hpne b hb
    rcases Finset.mem_image.mp hp₁ with ⟨a₁, ha₁, rfl⟩
    rcases Finset.mem_image.mp hp₂ with ⟨a₂, ha₂, rfl⟩
    have hane : a₁ ≠ a₂ := fun h_eq ↦ hpne (congrArg (powerBasisToDegLTPoly pb) h_eq)
    apply hfree a₁ ha₁ a₂ ha₂ hane (Polynomial.aeval pb.gen b)
    have heval := congrArg (Polynomial.aeval pb.gen) hb
    rw [map_sub, aeval_powerBasisToDegLTPoly, aeval_powerBasisToDegLTPoly,
      Polynomial.aeval_comp] at heval
    exact heval
  · exact Finset.card_image_of_injective A (powerBasisToDegLTPoly_injective pb)

/-- Reduction of the finite-field Sárközy maximum `finiteFieldSarkozyMax E f` to the
polynomial-ring maximum `polyRingSarkozyMax f (Module.finrank F E)`. -/
theorem finiteFieldSarkozyMax_le_polyRingSarkozyMax {F : Type*} (E : Type*)
    [Field F] [Field E] [Finite E] [Algebra F E] (f : Polynomial F) :
    finiteFieldSarkozyMax E f ≤ polyRingSarkozyMax f (Module.finrank F E) := by
  have hfin : Finite F := Finite.of_injective (algebraMap F E) (RingHom.injective (algebraMap F E))
  obtain ⟨A, hfree, hcardA⟩ := exists_finiteFieldSarkozyMax_spec E f
  obtain ⟨B, hdegB, hfreeB, hcardB⟩ := exists_isPolyDiffFree_of_isFieldPolyDiffFree hfree
  rw [← hcardA, ← hcardB]
  exact @card_le_polyRingSarkozyMax F _ hfin f (Module.finrank F E) B hdegB hfreeB

/-! ### Finite-Field Sárközy Theorems -/

private theorem natDegree_pos_of_coeff_zero {F : Type*} [Field F] {f : Polynomial F} {k : ℕ}
    (hf0 : f.coeff 0 = 0) (hk : f.degree = (k : WithBot ℕ)) : 1 ≤ k := by
  have hf_ne : f ≠ 0 := fun h0 ↦ by simp [h0] at hk
  have hnat : f.natDegree = k := Polynomial.natDegree_eq_of_degree_eq_some hk
  by_contra hk0
  have hk_eq : k = 0 := by omega
  have hfC := Polynomial.eq_C_of_natDegree_eq_zero (hnat.trans hk_eq)
  rw [hf0, Polynomial.C_0] at hfC
  exact hf_ne hfC

/-- Uniform power-saving bound over arbitrary finite extensions `E` of a finite field `F`, with
constant `c > 0` independent of `E` and base `tExp (Fintype.card F) k`. -/
theorem fieldExtensionSarkozy_bound_tExp (F : Type*) [Field F] [Fintype F]
    {f : Polynomial F} {k : ℕ} (hf0 : f.coeff 0 = 0) (hk : f.degree = (k : WithBot ℕ)) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (E : Type*) [Field E] [Finite E] [Algebra F E],
        (finiteFieldSarkozyMax E f : ℝ) ≤
          c * (tExp (Fintype.card F) k) ^ Module.finrank F E := by
  obtain ⟨c, hc, hbound⟩ := polyRingSarkozy_bound_tExp hf0 hk
  refine ⟨c, hc, fun E _ _ _ ↦ ?_⟩
  have hle : (finiteFieldSarkozyMax E f : ℝ) ≤
      (polyRingSarkozyMax f (Module.finrank F E) : ℝ) := by
    exact_mod_cast finiteFieldSarkozyMax_le_polyRingSarkozyMax E f
  exact hle.trans (hbound (Module.finrank F E))

/-- Power-saving bound over arbitrary finite extensions `E` of a finite field `F`, with
constants `0 < t < Fintype.card F` and `c > 0` independent of `E`. -/
theorem fieldExtensionSarkozy_bound (F : Type*) [Field F] [Fintype F]
    {f : Polynomial F} {k : ℕ} (hf0 : f.coeff 0 = 0) (hk : f.degree = (k : WithBot ℕ)) :
    ∃ t : ℝ, 0 < t ∧ t < (Fintype.card F : ℝ) ∧ ∃ c : ℝ, 0 < c ∧
      ∀ (E : Type*) [Field E] [Finite E] [Algebra F E],
        (finiteFieldSarkozyMax E f : ℝ) ≤ c * t ^ Module.finrank F E := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hk_pos : 1 ≤ k := natDegree_pos_of_coeff_zero hf0 hk
  obtain ⟨c, hc, hbound⟩ := fieldExtensionSarkozy_bound_tExp F hf0 hk
  exact ⟨tExp (Fintype.card F) k, tExp_pos hq hk_pos, tExp_lt_card hq hk_pos, c, hc, hbound⟩

/-- Finite-field Sárközy theorem over `GaloisField p n` (`1 ≤ n`) realizing the explicit
exponential base `tExp p k`. -/
theorem finiteFieldSarkozy_bound_tExp (p : ℕ) [Fact p.Prime]
    {f : Polynomial (ZMod p)} {k : ℕ} (hf0 : f.coeff 0 = 0)
    (hk : f.degree = (k : WithBot ℕ)) :
    ∃ c : ℝ, 0 < c ∧
      ∀ n : ℕ, 1 ≤ n →
        (finiteFieldSarkozyMax (GaloisField p n) f : ℝ) ≤ c * (tExp p k) ^ n := by
  obtain ⟨c, hc, hbound⟩ := fieldExtensionSarkozy_bound_tExp (ZMod p) hf0 hk
  refine ⟨c, hc, fun n hn ↦ ?_⟩
  have hfin : Module.finrank (ZMod p) (GaloisField p n) = n :=
    GaloisField.finrank p (Nat.pos_iff_ne_zero.mp hn)
  simpa [ZMod.card p, hfin] using hbound (GaloisField p n)

/-- Finite-field Sárközy theorem: for any prime `p` and polynomial `f ∈ (ZMod p)[X]` of degree
`k` with constant term zero, there exist `0 < t < p` and `c > 0` such that
`η_{p,k}(n) ≤ c · t ^ n` holds for all `1 ≤ n`. -/
theorem finiteFieldSarkozy_bound (p : ℕ) [Fact p.Prime]
    {f : Polynomial (ZMod p)} {k : ℕ} (hf0 : f.coeff 0 = 0)
    (hk : f.degree = (k : WithBot ℕ)) :
    ∃ t : ℝ, 0 < t ∧ t < (p : ℝ) ∧ ∃ c : ℝ, 0 < c ∧
      ∀ n : ℕ, 1 ≤ n →
        (finiteFieldSarkozyMax (GaloisField p n) f : ℝ) ≤ c * t ^ n := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hk_pos : 1 ≤ k := natDegree_pos_of_coeff_zero hf0 hk
  obtain ⟨c, hc, hbound⟩ := finiteFieldSarkozy_bound_tExp p hf0 hk
  exact ⟨tExp p k, tExp_pos hp hk_pos, tExp_lt_card hp hk_pos, c, hc, hbound⟩

/-- Model-independent finite-field Sárközy theorem for any finite field `E` of cardinality
`p ^ n` (`1 ≤ n`) equipped with its canonical `ZMod p`-algebra structure. -/
theorem finiteFieldSarkozy_bound_of_card_eq (p : ℕ) [Fact p.Prime]
    {f : Polynomial (ZMod p)} {k : ℕ} (hf0 : f.coeff 0 = 0)
    (hk : f.degree = (k : WithBot ℕ)) :
    ∃ t : ℝ, 0 < t ∧ t < (p : ℝ) ∧ ∃ c : ℝ, 0 < c ∧
      ∀ n : ℕ, 1 ≤ n →
        ∀ (E : Type*) [Field E] [Finite E] [Algebra (ZMod p) E],
          Nat.card E = p ^ n → (finiteFieldSarkozyMax E f : ℝ) ≤ c * t ^ n := by
  obtain ⟨t, ht0, htp, c, hc, hbound⟩ := fieldExtensionSarkozy_bound (ZMod p) hf0 hk
  rw [ZMod.card p] at htp
  refine ⟨t, ht0, htp, c, hc, fun n _ E _ _ _ hcard ↦ ?_⟩
  have hpow : p ^ Module.finrank (ZMod p) E = p ^ n := by
    rw [FiniteField.pow_finrank_eq_natCard p E, hcard]
  have hfin : Module.finrank (ZMod p) E = n :=
    Nat.pow_right_injective (Fact.out : p.Prime).one_lt hpow
  simpa [hfin] using hbound E

/-! ### Non-Vacuity and Separation Witnesses -/

private theorem zmod2_X_sq_add_X_coeff_zero :
    ((Polynomial.X ^ 2 + Polynomial.X : Polynomial (ZMod 2))).coeff 0 = 0 := by
  simp

private theorem zmod2_X_sq_add_X_degree :
    ((Polynomial.X ^ 2 + Polynomial.X : Polynomial (ZMod 2))).degree = (2 : WithBot ℕ) := by
  have hlt : (Polynomial.X : Polynomial (ZMod 2)).degree <
      (Polynomial.X ^ 2 : Polynomial (ZMod 2)).degree := by
    rw [Polynomial.degree_X, Polynomial.degree_X_pow]
    exact WithBot.coe_lt_coe.mpr (by omega)
  rw [Polynomial.degree_add_eq_left_of_degree_lt hlt, Polynomial.degree_X_pow]
  rfl

/-- Non-vacuity witness: `finiteFieldSarkozy_bound` applies to `X ^ 2 + X` over `ZMod 2`. -/
theorem zmod2_X_sq_add_X_finiteField_bound :
    ∃ t : ℝ, 0 < t ∧ t < (2 : ℝ) ∧ ∃ c : ℝ, 0 < c ∧
      ∀ n : ℕ, 1 ≤ n →
        (finiteFieldSarkozyMax (GaloisField 2 n)
          (Polynomial.X ^ 2 + Polynomial.X : Polynomial (ZMod 2)) : ℝ) ≤ c * t ^ n :=
  finiteFieldSarkozy_bound 2 zmod2_X_sq_add_X_coeff_zero zmod2_X_sq_add_X_degree

private theorem galoisField2_2_exists_not_zero_one :
    ∃ α : GaloisField 2 2, α ≠ 0 ∧ α ≠ 1 := by
  classical
  have hcard : Nat.card (GaloisField 2 2) = 4 := by
    simpa using GaloisField.card 2 2 (by omega)
  let _ := Fintype.ofFinite (GaloisField 2 2)
  have hfin_card : Fintype.card (GaloisField 2 2) = 4 := by
    simpa [Nat.card_eq_fintype_card] using hcard
  have hsub : ({0, 1} : Finset (GaloisField 2 2)).card < Fintype.card (GaloisField 2 2) := by
    have hle : ({0, 1} : Finset (GaloisField 2 2)).card ≤ 2 := Finset.card_le_two
    omega
  obtain ⟨α, _, hnotin⟩ := Finset.exists_mem_notMem_of_card_lt_card hsub
  refine ⟨α, ?_, ?_⟩
  · intro h0
    exact hnotin (by simp [h0])
  · intro h1
    exact hnotin (by simp [h1])

private theorem galoisField2_2_pow_four (x : GaloisField 2 2) : x ^ 4 = x := by
  let _ := Fintype.ofFinite (GaloisField 2 2)
  have hcard : Fintype.card (GaloisField 2 2) = 4 := by
    rw [← Nat.card_eq_fintype_card]
    simpa using GaloisField.card 2 2 (by omega)
  simpa [hcard] using FiniteField.pow_card x

private theorem galoisField2_neg_eq {n : ℕ} (x : GaloisField 2 n) : -x = x := by
  have h2 : (2 : GaloisField 2 n) = 0 := CharP.cast_eq_zero (GaloisField 2 n) 2
  have hadd : x + x = 0 := by
    calc
      x + x = (2 : GaloisField 2 n) * x := by ring
      _ = 0 := by rw [h2, zero_mul]
  exact eq_neg_of_add_eq_zero_left hadd |>.symm

private theorem galoisField2_add_sq {n : ℕ} (x y : GaloisField 2 n) :
    (x + y) ^ 2 = x ^ 2 + y ^ 2 := by
  have h2 : (2 : GaloisField 2 n) = 0 := CharP.cast_eq_zero (GaloisField 2 n) 2
  calc
    (x + y) ^ 2 = x ^ 2 + (2 : GaloisField 2 n) * (x * y) + y ^ 2 := by ring
    _ = x ^ 2 + y ^ 2 := by rw [h2, zero_mul, add_zero]

/-- Concrete non-degenerate positive witness in `GaloisField 2 2`: there exists a two-element
`(X ^ 2 + X)`-difference-free subset `{0, α}` with `α ∉ {0, 1}`. -/
theorem exists_galoisField2_2_isFieldPolyDiffFree_X_sq_add_X :
    ∃ A : Finset (GaloisField 2 2),
      IsFieldPolyDiffFree (Polynomial.X ^ 2 + Polynomial.X : Polynomial (ZMod 2)) A ∧
        A.card = 2 := by
  classical
  obtain ⟨α, hα0, hα1⟩ := galoisField2_2_exists_not_zero_one
  refine ⟨{0, α}, ?_, Finset.card_pair hα0.symm⟩
  intro a₁ ha₁ a₂ ha₂ hne b hb
  have hdiff : a₁ - a₂ = α := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha₁ ha₂
    rcases ha₁ with rfl | rfl <;> rcases ha₂ with rfl | rfl
    · exact absurd rfl hne
    · rw [zero_sub, galoisField2_neg_eq]
    · rw [sub_zero]
    · exact absurd rfl hne
  have haeval : Polynomial.aeval b
      (Polynomial.X ^ 2 + Polynomial.X : Polynomial (ZMod 2)) = b ^ 2 + b := by
    simp
  rw [hdiff, haeval] at hb
  have hsq : α ^ 2 = α := by
    calc
      α ^ 2 = (b ^ 2 + b) ^ 2 := by rw [hb]
      _ = (b ^ 2) ^ 2 + b ^ 2 := galoisField2_add_sq (b ^ 2) b
      _ = b ^ 4 + b ^ 2 := by ring
      _ = b + b ^ 2 := by rw [galoisField2_2_pow_four b]
      _ = α := by rw [hb, add_comm]
  have hprod : α * (α - 1) = 0 := by
    calc
      α * (α - 1) = α ^ 2 - α := by ring
      _ = 0 := by rw [hsq, sub_self]
  rcases mul_eq_zero.mp hprod with h | h
  · exact hα0 h
  · exact hα1 (sub_eq_zero.mp h)

/-- Lower bound `2 ≤ finiteFieldSarkozyMax (GaloisField 2 2) (X ^ 2 + X)` showing nontrivial
difference-free sets exist in proper field extensions. -/
theorem two_le_galoisField2_2_finiteFieldSarkozyMax_X_sq_add_X :
    2 ≤ finiteFieldSarkozyMax (GaloisField 2 2)
      (Polynomial.X ^ 2 + Polynomial.X : Polynomial (ZMod 2)) := by
  obtain ⟨A, hfree, hcard⟩ := exists_galoisField2_2_isFieldPolyDiffFree_X_sq_add_X
  have hle : A.card ≤ finiteFieldSarkozyMax (GaloisField 2 2)
      (Polynomial.X ^ 2 + Polynomial.X : Polynomial (ZMod 2)) :=
    card_le_finiteFieldSarkozyMax hfree
  omega

/-- Concrete negative witness in `GaloisField 2 2`: no `(X ^ 2 + X)`-difference-free subset
contains both `0` and `1`, since an element `α ∉ {0, 1}` satisfies `α ^ 2 + α = 1`. -/
theorem galoisField2_2_not_isFieldPolyDiffFree_X_sq_add_X_of_zero_one_mem
    {A : Finset (GaloisField 2 2)} (h0 : (0 : GaloisField 2 2) ∈ A)
    (h1 : (1 : GaloisField 2 2) ∈ A) :
    ¬ IsFieldPolyDiffFree (Polynomial.X ^ 2 + Polynomial.X : Polynomial (ZMod 2)) A := by
  intro hfree
  obtain ⟨α, hα0, hα1⟩ := galoisField2_2_exists_not_zero_one
  have hprod : α * (α - 1) * (α ^ 2 + α + 1) = 0 := by
    calc
      α * (α - 1) * (α ^ 2 + α + 1) = α ^ 4 - α := by ring
      _ = α - α := by rw [galoisField2_2_pow_four α]
      _ = 0 := sub_self α
  have hfac : α ^ 2 + α + 1 = 0 := by
    rcases mul_eq_zero.mp hprod with h | h
    · rcases mul_eq_zero.mp h with h0' | h1'
      · exact absurd h0' hα0
      · exact absurd (sub_eq_zero.mp h1') hα1
    · exact h
  have h10 : (1 : GaloisField 2 2) - 0 =
      Polynomial.aeval α (Polynomial.X ^ 2 + Polynomial.X : Polynomial (ZMod 2)) := by
    simp only [sub_zero, map_add, map_pow, Polynomial.aeval_X]
    have hneg1 : -(1 : GaloisField 2 2) = 1 := galoisField2_neg_eq 1
    calc
      (1 : GaloisField 2 2) = -(1 : GaloisField 2 2) := hneg1.symm
      _ = α ^ 2 + α := eq_neg_of_add_eq_zero_left (by simpa [add_assoc] using hfac) |>.symm
  exact hfree 1 h1 0 h0 one_ne_zero α h10

/-- Contrast witness over `GaloisField 2 n`: since squaring is surjective in characteristic `2`
over a finite field, every `X ^ 2`-difference-free subset has cardinality `1`. -/
theorem galoisField2_finiteFieldSarkozyMax_X_sq_eq_one (n : ℕ) :
    finiteFieldSarkozyMax (GaloisField 2 n)
      (Polynomial.X ^ 2 : Polynomial (ZMod 2)) = 1 := by
  refine le_antisymm ?_ (one_le_finiteFieldSarkozyMax _ _)
  obtain ⟨A, hfree, hcard⟩ :=
    exists_finiteFieldSarkozyMax_spec (GaloisField 2 n)
      (Polynomial.X ^ 2 : Polynomial (ZMod 2))
  rw [← hcard]
  refine Finset.card_le_one.mpr fun a₁ ha₁ a₂ ha₂ ↦ ?_
  by_contra hne
  have hinj : Function.Injective (fun x : GaloisField 2 n ↦ x ^ 2) := by
    intro x y hxy
    dsimp only at hxy
    have hsub : (x - y) ^ 2 = 0 := by
      have h2 : (2 : GaloisField 2 n) = 0 := CharP.cast_eq_zero (GaloisField 2 n) 2
      calc
        (x - y) ^ 2 = x ^ 2 - (2 : GaloisField 2 n) * (x * y) + y ^ 2 := by ring
        _ = x ^ 2 + y ^ 2 := by rw [h2, zero_mul, sub_zero]
        _ = y ^ 2 + y ^ 2 := by rw [hxy]
        _ = (2 : GaloisField 2 n) * y ^ 2 := by ring
        _ = 0 := by rw [h2, zero_mul]
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsub)
  have hsurj : Function.Surjective (fun x : GaloisField 2 n ↦ x ^ 2) :=
    Finite.injective_iff_surjective.mp hinj
  obtain ⟨b, hb⟩ := hsurj (a₁ - a₂)
  exact hfree a₁ ha₁ a₂ ha₂ hne b (by simpa using hb.symm)

end Papers.arxiv_2212_12754
