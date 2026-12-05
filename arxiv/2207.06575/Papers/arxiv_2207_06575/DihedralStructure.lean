module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chungan Ji, Dasheng Wei, "On the number of
   certain Galois extensions of local fields", arXiv:2207.06575,
   https://arxiv.org/abs/2207.06575. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.RingTheory.RootsOfUnity.Basic
public import Papers.arxiv_2207_06575.Notation
public import TauCeti.FieldTheory.SquareClassGroup.Multiplicative
public import TauCeti.GroupTheory.SpecificGroups.KleinFour
public import TauCeti.NumberTheory.LocalField.QuadraticForm.HilbertSymbolForm

import Mathlib.FieldTheory.IsSepClosed
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Papers.arxiv_2207_06575.AlternatingFourDescent
import Papers.arxiv_2207_06575.GroupSubgroups
import TauCeti.FieldTheory.Galois.Basic
import TauCeti.FieldTheory.Galois.FixedField
import TauCeti.FieldTheory.Galois.Restriction
import TauCeti.FieldTheory.IntermediateField.Lift
import TauCeti.FieldTheory.IntermediateField.Quadratic
import TauCeti.NumberTheory.LocalField.SquareClass
import TauCeti.RingTheory.Norm.Quadratic

/-!
# Dihedral Subfield Structure, Admissible Pairs, and Hilbert-Symbol Descent

This module constructs the structural invariants and Hilbert-symbol admissibility criterion for
`DihedralGroup 4`-Galois extensions of dyadic local fields, supporting Section 4 (Proposition 4.3)
of Chungan Ji and Dasheng Wei, "On the number of certain Galois extensions of local fields"
(`arXiv:2207.06575v1`).

Each `D₈`-Galois extension `K / F` has center fixed field `E = K^{Z(D₈)}`, which is a biquadratic
`V₄`-extension corresponding to a `2`-dimensional `𝔽₂`-subspace `W ⊆ Fˣ / (Fˣ)²`, together with
a canonical quadratic subfield `L = K^{C₄} ⊆ E` corresponding to a nonzero class `c ∈ W`. By
quadratic descent along each other quadratic subfield `M ⊆ E` and Hilbert's Theorem 90, the
associated pair `(c, W)` belongs to `admissiblePairs (hilbertSymbolForm F) (squareClass (-1))`.

## Main declarations

* `Papers.«arxiv-2207.06575».admissiblePairs`, `Papers.«arxiv-2207.06575».mem_admissiblePairs_iff`:
  pairs `(c, W)` in an `𝔽₂`-bilinear space `(V, B, ω)` with `c ≠ 0`, `dim W = 2`, `c ∈ W`, and
  `W` orthogonal to `c + ω`.
* `Papers.«arxiv-2207.06575».quadKummer`, `Papers.«arxiv-2207.06575».submoduleOfField`,
  `Papers.«arxiv-2207.06575».mem_submoduleOfField_iff`: Kummer correspondence between square classes
  of `F` and quadratic / biquadratic subextensions of `SeparableClosure F / F`.
* `Papers.«arxiv-2207.06575».hilbertSymbolForm_self_eq`,
  `Papers.«arxiv-2207.06575».exists_isPrimitiveRoot_four_iff_squareClass_neg_one_eq_zero`:
  local-field Hilbert-symbol diagonal identity and `μ₄ ⊆ F ↔ squareClass (-1) = 0`.
* `Papers.«arxiv-2207.06575».dihedralCyclicSubgroup`,
  `Papers.«arxiv-2207.06575».dihedralCenterSubfield`,
  `Papers.«arxiv-2207.06575».dihedralCyclicFixedField`,
  `Papers.«arxiv-2207.06575».dihedralPair`: canonical subfields and `(c, W)` invariant attached to
  a `DihedralGroup 4`-Galois extension `K / F`.
* `Papers.«arxiv-2207.06575».dihedral_tower_norm_eq`: quadratic-extension norm equation
  `N_{M/F}(α) = a₀ * c₀ * t²` for a `D₈`-extension containing `L = F(√c₀)` and `M = F(√a₀)`.
* `Papers.«arxiv-2207.06575».dihedralPair_mem_admissiblePairs`: admissibility of
  `dihedralPair h2 K` for `hilbertSymbolForm F`.

## Source correspondence

* `main.tex`, Section 4, proof of Proposition 4.3 (the
  characterization of `D₈`-extensions via biquadratic subfields and Hilbert symbols):
  `admissiblePairs`, `dihedral_tower_norm_eq`, `dihedralPair_mem_admissiblePairs`.
-/

public section
noncomputable section

namespace Papers.arxiv_2207_06575

open ValuativeRel TauCeti IntermediateField

/-! ### 1. Admissible `(c, W)` pairs and `𝔽₂`-submodule helpers -/

section BilinearPairTools

/-- Admissible pairs `(c, W)` in an `𝔽₂`-bilinear space `(V, B)` with distinguished class `ω`:
`c ≠ 0`, `dim W = 2`, `c ∈ W`, and `B x (c + ω) = 0` for all `x ∈ W`. -/
@[expose] def admissiblePairs {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (B : LinearMap.BilinForm (ZMod 2) V) (ω : V) : Set (V × Submodule (ZMod 2) V) :=
  {p | p.1 ≠ 0 ∧ Module.finrank (ZMod 2) p.2 = 2 ∧ p.1 ∈ p.2 ∧ ∀ x ∈ p.2, B x (p.1 + ω) = 0}

@[simp]
theorem mem_admissiblePairs_iff {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {B : LinearMap.BilinForm (ZMod 2) V} {ω : V} {p : V × Submodule (ZMod 2) V} :
    p ∈ admissiblePairs B ω ↔
      p.1 ≠ 0 ∧ Module.finrank (ZMod 2) p.2 = 2 ∧ p.1 ∈ p.2 ∧ ∀ x ∈ p.2, B x (p.1 + ω) = 0 :=
  Iff.rfl

private lemma zmod_two_cases (t : ZMod 2) : t = 0 ∨ t = 1 := by
  rcases eq_or_ne t 0 with rfl | ht
  · exact Or.inl rfl
  · right
    have hlt : t.val < 2 := t.isLt
    have hne : t.val ≠ 0 := fun h ↦ ht (ZMod.val_injective 2 h)
    have h1 : (1 : ZMod 2).val = 1 := by decide
    exact ZMod.val_injective 2 (by omega)

private lemma zmod_two_add_self {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (x : V) :
    x + x = 0 := by
  have h : (2 : ZMod 2) • x = 0 := by rw [show (2 : ZMod 2) = 0 by decide, zero_smul]
  simpa [two_smul] using h

private lemma zmod_two_neg_eq_self {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (x : V) :
    -x = x :=
  neg_eq_iff_add_eq_zero.mpr (zmod_two_add_self x)

private lemma natCard_zmodTwo_submodule_eq_four {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] [Finite V] {W : Submodule (ZMod 2) V}
    (hW : Module.finrank (ZMod 2) W = 2) : Nat.card W = 4 := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2) (V := W), Nat.card_zmod, hW]; decide

end BilinearPairTools

/-! ### 2. Quadratic subfields and square-class submodules -/

section QuadraticSquareClasses

private lemma exists_sq_eq_sep_field (F : Type*) [Field F] (h2 : (2 : F) ≠ 0) (a : F) :
    ∃ y : SeparableClosure F, y ^ 2 = algebraMap F (SeparableClosure F) a := by
  have : NeZero (2 : F) := ⟨h2⟩
  have : NeZero ((2 : ℕ) : SeparableClosure F) :=
    NeZero.nat_of_injective (algebraMap F (SeparableClosure F)).injective
  exact IsSepClosed.exists_pow_nat_eq (algebraMap F (SeparableClosure F) a) 2

/-- The quadratic Kummer subextension `F(√x)` of `SeparableClosure F / F` attached to a square
class `x : SquareClassGroup F`. -/
def quadKummer (F : Type*) [Field F] (h2 : (2 : F) ≠ 0) (x : SquareClassGroup F) :
    IntermediateField F (SeparableClosure F) :=
  let a : Fˣ := Additive.toMul (Quotient.out x)
  F⟮(exists_sq_eq_sep_field F h2 (a : F)).choose⟯

/-- `quadKummer F h2 (squareClass a)` equals `F⟮y⟯` for any square root `y` of `a`. -/
theorem quadKummer_squareClass_eq_adjoin {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    {a : Fˣ} {y : SeparableClosure F} (hy : y ^ 2 = algebraMap F (SeparableClosure F) (a : F)) :
    quadKummer F h2 (squareClass a) = F⟮y⟯ := by
  let b : Fˣ := Additive.toMul (Quotient.out (squareClass a))
  obtain ⟨c, hc⟩ :=
    (squareClass_eq_iff_isSquare_mul b a).mp (squareClass_toMul_out (squareClass a))
  exact TauCeti.IntermediateField.adjoin_simple_eq_of_isSquare_mul
    (exists_sq_eq_sep_field F h2 (b : F)).choose_spec hy b.ne_zero a.ne_zero
    ⟨c, by simpa [sq] using congrArg Units.val hc⟩

/-- The Kummer field of the trivial square class is `⊥`. -/
theorem quadKummer_zero {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) :
    quadKummer F h2 0 = ⊥ := by
  simpa using quadKummer_squareClass_eq_adjoin h2 (a := (1 : Fˣ)) (y := 1) (by simp)

/-- For a nonzero square class `x`, `quadKummer F h2 x` has degree `2` over `F`. -/
theorem finrank_quadKummer_of_ne_zero {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    {x : SquareClassGroup F} (hx : x ≠ 0) : Module.finrank F (quadKummer F h2 x) = 2 := by
  set a : Fˣ := Additive.toMul (Quotient.out x)
  obtain ⟨y, hy⟩ := exists_sq_eq_sep_field F h2 (a : F)
  have ha : ¬ IsSquare (a : F) := fun ⟨c, hc⟩ ↦ hx <| by
    have hc0 : c ≠ 0 := fun h0 ↦ a.ne_zero (by simp [hc, h0])
    rw [← squareClass_toMul_out x, squareClass_eq_zero_iff]
    exact ⟨Units.mk0 c hc0, Units.ext (by simpa [sq] using hc)⟩
  rw [← squareClass_toMul_out x, quadKummer_squareClass_eq_adjoin h2 hy]
  exact TauCeti.IntermediateField.finrank_adjoin_simple_eq_two_of_not_isSquare hy ha

/-- `quadKummer F h2` is injective on `SquareClassGroup F`. -/
theorem quadKummer_injective {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) :
    Function.Injective (quadKummer F h2) := by
  have : NeZero (2 : F) := ⟨h2⟩
  intro x₁ x₂ heq
  set a : Fˣ := Additive.toMul (Quotient.out x₁)
  set b : Fˣ := Additive.toMul (Quotient.out x₂)
  obtain ⟨ya, hya⟩ := exists_sq_eq_sep_field F h2 (a : F)
  obtain ⟨yb, hyb⟩ := exists_sq_eq_sep_field F h2 (b : F)
  rw [← squareClass_toMul_out x₁, ← squareClass_toMul_out x₂,
    quadKummer_squareClass_eq_adjoin h2 hya, quadKummer_squareClass_eq_adjoin h2 hyb] at heq
  obtain ⟨c, hc⟩ := TauCeti.IntermediateField.isSquare_mul_of_adjoin_simple_eq hya hyb heq
  have hc0 : c ≠ 0 := fun h0 ↦ mul_ne_zero a.ne_zero b.ne_zero (by simp [hc, h0])
  rw [← squareClass_toMul_out x₁, ← squareClass_toMul_out x₂, squareClass_eq_iff_isSquare_mul]
  exact ⟨Units.mk0 c hc0, Units.ext (by simpa [sq] using hc)⟩

/-- Every quadratic subextension `L` of `SeparableClosure F / F` arises from a unique nonzero
square class in `SquareClassGroup F`. -/
theorem existsUnique_squareClass_eq_of_finrank_eq_two {F : Type*} [Field F]
    (h2 : (2 : F) ≠ 0) {L : IntermediateField F (SeparableClosure F)}
    (hL : Module.finrank F L = 2) :
    ∃! x : SquareClassGroup F, x ≠ 0 ∧ quadKummer F h2 x = L := by
  have : NeZero (2 : F) := ⟨h2⟩
  obtain ⟨y, -, hybot, ⟨a, hy2⟩, hyL⟩ :=
    TauCeti.IntermediateField.exists_sq_mem_range_adjoin_simple_eq_of_finrank_eq_two hL
  have ha0 : a ≠ 0 := fun h0 ↦ hybot ((pow_eq_zero_iff two_ne_zero).mp (by rw [hy2, h0, map_zero])
    ▸ zero_mem _)
  let u : Fˣ := Units.mk0 a ha0
  have hqu : quadKummer F h2 (squareClass u) = L :=
    (quadKummer_squareClass_eq_adjoin h2 hy2).trans hyL
  have hne0 : squareClass u ≠ 0 := fun h0 ↦ by
    rw [h0, quadKummer_zero] at hqu; rw [← hqu, IntermediateField.finrank_bot] at hL; omega
  refine ⟨squareClass u, ⟨hne0, hqu⟩, fun x ⟨_, hx⟩ ↦ quadKummer_injective h2 (hx.trans hqu.symm)⟩

private lemma notMem_bot_of_sq_eq_not_isSquare {F : Type*} [Field F] {a : Fˣ} (ha : ¬ IsSquare a)
    {y : SeparableClosure F} (hy : y ^ 2 = algebraMap F (SeparableClosure F) (a : F)) :
    y ∉ (⊥ : IntermediateField F (SeparableClosure F)) := by
  rw [IntermediateField.mem_bot]
  rintro ⟨c, hc⟩
  have hc0 : c ≠ 0 := fun h0 ↦ a.ne_zero <| FaithfulSMul.algebraMap_injective F
    (SeparableClosure F) (by simpa [h0, ← hc] using hy.symm)
  exact ha ⟨Units.mk0 c hc0, Units.ext <| FaithfulSMul.algebraMap_injective F
    (SeparableClosure F) (by simpa [sq, ← hc] using hy.symm)⟩

private lemma eq_zero_or_eq_zero_of_add_mul_sq_mem {F B : Type*} [Field F] [Field B] [Algebra F B]
    (h2 : (2 : B) ≠ 0) {A : IntermediateField F B} {r x y : B}
    (hr2 : r ^ 2 ∈ A) (hrA : r ∉ A) (hx : x ∈ A) (hy : y ∈ A) (hsq : (x + y * r) ^ 2 ∈ A) :
    x = 0 ∨ y = 0 := by
  by_contra hnot; push Not at hnot
  have hx0 : x ≠ 0 := hnot.1
  have hy0 : y ≠ 0 := hnot.2
  have hmul : (2 : B) * x * y ≠ 0 := mul_ne_zero (mul_ne_zero h2 hx0) hy0
  have h2xy : (2 : B) * x * y * r = (x + y * r) ^ 2 - x ^ 2 - y ^ 2 * r ^ 2 := by ring
  have hr_eq : r = (2 * x * y)⁻¹ * ((x + y * r) ^ 2 - x ^ 2 - y ^ 2 * r ^ 2) := by
    rw [← h2xy]; field_simp [hmul, hx0, hy0]
  exact hrA <| hr_eq ▸ A.mul_mem (A.inv_mem (A.mul_mem (A.mul_mem (A.natCast_mem 2) hx) hy))
    (A.sub_mem (A.sub_mem hsq (by simpa [sq] using A.mul_mem hx hx))
      (A.mul_mem (by simpa [sq] using A.mul_mem hy hy) hr2))

/-- A unit `u : Fˣ` becomes a square in the biquadratic field `F(r_a, r_c)` if and only if
`squareClass u` lies in the `ZMod 2`-span of `{squareClass a₀, squareClass c₀}`. -/
theorem isSquare_algebraMap_sup_quadKummer_iff {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    {a₀ c₀ : Fˣ} (ha₀ : ¬ IsSquare a₀) (hc₀ : ¬ IsSquare c₀)
    (hac : squareClass a₀ ≠ squareClass c₀)
    {r_a r_c : SeparableClosure F} (hra : r_a ^ 2 = algebraMap F (SeparableClosure F) a₀)
    (hrc : r_c ^ 2 = algebraMap F (SeparableClosure F) c₀) (u : Fˣ) :
    IsSquare (algebraMap F (F⟮r_a⟯ ⊔ F⟮r_c⟯ : IntermediateField F (SeparableClosure F)) (u : F)) ↔
      squareClass u ∈ Submodule.span (ZMod 2) ({squareClass a₀, squareClass c₀} : Set _) := by
  have : NeZero (2 : F) := ⟨h2⟩
  let M : IntermediateField F (SeparableClosure F) := F⟮r_a⟯
  let L : IntermediateField F (SeparableClosure F) := F⟮r_c⟯
  let E : IntermediateField F (SeparableClosure F) := M ⊔ L
  have hM_fin : Module.finrank F M = 2 :=
    TauCeti.IntermediateField.finrank_adjoin_simple_eq_two_of_not_isSquare hra
      (Units.isSquare_coe_iff.not.mpr ha₀)
  have hrcM : r_c ∉ M := fun hmem ↦ hac <| quadKummer_injective h2 <| by
    have hL_fin : Module.finrank F L = 2 :=
      TauCeti.IntermediateField.finrank_adjoin_simple_eq_two_of_not_isSquare hrc
        (Units.isSquare_coe_iff.not.mpr hc₀)
    have hEq := IntermediateField.eq_of_le_of_finrank_eq
      (IntermediateField.adjoin_simple_le_iff.mpr hmem) (by rw [hL_fin, hM_fin])
    exact (quadKummer_squareClass_eq_adjoin h2 hra).trans
      (hEq.symm.trans (quadKummer_squareClass_eq_adjoin h2 hrc).symm)
  have h2ne : (2 : SeparableClosure F) ≠ 0 :=
    (NeZero.nat_of_injective (algebraMap F (SeparableClosure F)).injective).out
  have sq_in_M (v : Fˣ) (hv : ∃ z ∈ M, z ^ 2 = algebraMap F (SeparableClosure F) v) :
      squareClass v = 0 ∨ squareClass v = squareClass a₀ := by
    obtain ⟨z, hzM, hz2⟩ := hv
    have hra2bot : r_a ^ 2 ∈ (⊥ : IntermediateField F (SeparableClosure F)) := by
      rw [hra]; exact IntermediateField.algebraMap_mem _ _
    obtain ⟨p, q, hp, hq, hzp⟩ := TauCeti.IntermediateField.exists_add_mul_of_mem_sup_adjoin_sq
      hra2bot (by simpa [M] using hzM : z ∈ (⊥ : IntermediateField F _) ⊔ F⟮r_a⟯)
    rcases eq_zero_or_eq_zero_of_add_mul_sq_mem h2ne hra2bot
        (notMem_bot_of_sq_eq_not_isSquare ha₀ hra) hp hq (by
          rw [← hzp, hz2]; exact IntermediateField.algebraMap_mem _ _) with rfl | rfl
    · right
      obtain ⟨q₀, hq₀⟩ := IntermediateField.mem_bot.mp hq
      have hv_eq : (v : F) = q₀ ^ 2 * a₀ := FaithfulSMul.algebraMap_injective F
        (SeparableClosure F) (by
          simpa [hzp, ← hq₀, mul_pow, hra, ← map_pow, ← map_mul] using hz2.symm)
      have hq0 : q₀ ≠ 0 := fun h0 ↦ v.ne_zero (by simp [hv_eq, h0])
      rw [squareClass_eq_iff_isSquare_mul]
      exact ⟨Units.mk0 (q₀ * a₀) (mul_ne_zero hq0 a₀.ne_zero),
        Units.ext (by simp [hv_eq]; ring)⟩
    · left
      obtain ⟨p₀, hp₀⟩ := IntermediateField.mem_bot.mp hp
      have hv_eq : (v : F) = p₀ ^ 2 := FaithfulSMul.algebraMap_injective F (SeparableClosure F)
        (by simpa [hzp, ← hp₀, ← map_pow] using hz2.symm)
      have hp0 : p₀ ≠ 0 := fun h0 ↦ v.ne_zero (by simp [hv_eq, h0])
      rw [squareClass_eq_zero_iff]
      exact ⟨Units.mk0 p₀ hp0, Units.ext (by simp [hv_eq, sq])⟩
  constructor
  · rintro ⟨e, he⟩
    have he2 : (e : SeparableClosure F) ^ 2 = algebraMap F (SeparableClosure F) u := by
      simpa [sq] using congrArg Subtype.val he.symm
    have hrc2M : r_c ^ 2 ∈ M := by rw [hrc]; exact M.algebraMap_mem (c₀ : F)
    obtain ⟨x, y, hxM, hyM, hey⟩ :=
      TauCeti.IntermediateField.exists_add_mul_of_mem_sup_adjoin_sq hrc2M e.2
    rw [mem_span_pair_zmod_two_iff]
    rcases eq_zero_or_eq_zero_of_add_mul_sq_mem h2ne hrc2M hrcM hxM hyM
        (by rw [← hey, he2]; exact M.algebraMap_mem _) with rfl | rfl
    · have huc : (algebraMap F (SeparableClosure F) (c₀ : F) * y) ^ 2 =
          algebraMap F (SeparableClosure F) (u * c₀ : Fˣ) := by
        have he2' := he2; rw [hey, zero_add, mul_pow, hrc] at he2'
        rw [mul_pow, Units.val_mul, map_mul, ← he2']; ring
      rcases sq_in_M (u * c₀) ⟨_, M.mul_mem (M.algebraMap_mem c₀) hyM, huc⟩ with h0 | ha
      · rw [squareClass_mul, add_eq_zero_iff_eq_neg, zmod_two_neg_eq_self] at h0
        exact Or.inr (Or.inr (Or.inl h0))
      · have h1 := congrArg (· + squareClass c₀) ha
        rw [squareClass_mul, add_assoc, zmod_two_add_self] at h1
        exact Or.inr (Or.inr (Or.inr (by simpa using h1)))
    · rcases sq_in_M u ⟨x, hxM, by simpa [hey] using he2⟩ with h0 | ha
      · exact Or.inl h0
      · exact Or.inr (Or.inl ha)
  · intro hu
    rw [mem_span_pair_zmod_two_iff] at hu
    have hr_aE : r_a ∈ E := (le_sup_left : M ≤ E) (IntermediateField.mem_adjoin_simple_self F r_a)
    have hr_cE : r_c ∈ E := (le_sup_right : L ≤ E) (IntermediateField.mem_adjoin_simple_self F r_c)
    have mk_sq (b : Fˣ) {z : E} (hz : (z : SeparableClosure F) ^ 2 = algebraMap F _ (b : F))
        (hb : squareClass u = squareClass b) : IsSquare (algebraMap F E (u : F)) := by
      obtain ⟨w, hw⟩ := (squareClass_eq_iff_isSquare_mul u b).mp hb
      refine ⟨algebraMap F E (w * (b⁻¹ : Fˣ)) * z, Subtype.ext ?_⟩
      have hwu : (u : F) = (w : F) ^ 2 * (b : F)⁻¹ := by
        have := congrArg Units.val hw
        simp only [Units.val_mul, Units.val_pow_eq_pow_val, ← sq] at this
        have hb0 : (b : F) ≠ 0 := b.ne_zero
        field_simp [hb0]; linear_combination this
      simp only [IntermediateField.coe_mul]
      rw [← sq, mul_pow, hz]
      change algebraMap F (SeparableClosure F) (u : F) =
        (algebraMap F (SeparableClosure F) ((w : F) * (b⁻¹ : Fˣ))) ^ 2 *
          algebraMap F (SeparableClosure F) (b : F)
      rw [← map_pow, ← map_mul, hwu]; congr 1
      have hb0 : (b : F) ≠ 0 := b.ne_zero
      simp only [Units.val_inv_eq_inv_val]; field_simp [hb0]
    rcases hu with h0 | ha | hc | hac'
    · obtain ⟨w, hw⟩ := (squareClass_eq_zero_iff u).mp h0
      exact ⟨algebraMap F E w, Subtype.ext (by
        have hw' := congrArg Units.val hw
        simp only [Units.val_mul] at hw'
        change (algebraMap F (SeparableClosure F) (u : F)) =
          algebraMap F (SeparableClosure F) (w : F) * algebraMap F (SeparableClosure F) (w : F)
        rw [← map_mul, hw'])⟩
    · exact mk_sq a₀ (z := ⟨r_a, hr_aE⟩) hra ha
    · exact mk_sq c₀ (z := ⟨r_c, hr_cE⟩) hrc hc
    · exact mk_sq (a₀ * c₀) (z := ⟨r_a, hr_aE⟩ * ⟨r_c, hr_cE⟩)
        (by simp [mul_pow, hra, hrc]) (by simpa [squareClass_mul] using hac')

/-- The `ZMod 2`-submodule of `SquareClassGroup F` consisting of classes `x` whose quadratic
Kummer field `quadKummer F h2 x` is contained in `E`. -/
def submoduleOfField (F : Type*) [Field F] (h2 : (2 : F) ≠ 0)
    (E : IntermediateField F (SeparableClosure F)) : Submodule (ZMod 2) (SquareClassGroup F) where
  carrier := {x | quadKummer F h2 x ≤ E}
  zero_mem' := by rw [Set.mem_ofPred_eq, quadKummer_zero]; exact bot_le
  add_mem' {x y} hx hy := by
    rw [Set.mem_ofPred_eq] at hx hy ⊢
    set a : Fˣ := Additive.toMul (Quotient.out x)
    set b : Fˣ := Additive.toMul (Quotient.out y)
    obtain ⟨ra, hra⟩ := exists_sq_eq_sep_field F h2 (a : F)
    obtain ⟨rb, hrb⟩ := exists_sq_eq_sep_field F h2 (b : F)
    have hqa : quadKummer F h2 x = F⟮ra⟯ := by
      rw [← squareClass_toMul_out x, quadKummer_squareClass_eq_adjoin h2 hra]
    have hqb : quadKummer F h2 y = F⟮rb⟯ := by
      rw [← squareClass_toMul_out y, quadKummer_squareClass_eq_adjoin h2 hrb]
    have hxy : x + y = squareClass (a * b) := by
      rw [squareClass_mul, squareClass_toMul_out, squareClass_toMul_out]
    rw [hxy, quadKummer_squareClass_eq_adjoin h2
      (by rw [mul_pow, hra, hrb, Units.val_mul, map_mul] : (ra * rb) ^ 2 = _),
      IntermediateField.adjoin_simple_le_iff]
    exact E.mul_mem ((hqa ▸ hx) (IntermediateField.mem_adjoin_simple_self F ra))
      ((hqb ▸ hy) (IntermediateField.mem_adjoin_simple_self F rb))
  smul_mem' r x hx := by
    rcases zmod_two_cases r with rfl | rfl
    · rw [zero_smul, Set.mem_ofPred_eq, quadKummer_zero]; exact bot_le
    · simpa using hx

@[simp]
theorem mem_submoduleOfField_iff {F : Type*} [Field F] {h2 : (2 : F) ≠ 0}
    {E : IntermediateField F (SeparableClosure F)} {x : SquareClassGroup F} :
    x ∈ submoduleOfField F h2 E ↔ quadKummer F h2 x ≤ E :=
  Iff.rfl

/-- The square-class submodule attached to the biquadratic field `F(r_a, r_c)` is the
`ZMod 2`-span of `{squareClass a₀, squareClass c₀}`. -/
theorem submoduleOfField_sup_quadKummer {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    {a₀ c₀ : Fˣ} (ha₀ : ¬ IsSquare a₀) (hc₀ : ¬ IsSquare c₀)
    (hac : squareClass a₀ ≠ squareClass c₀)
    {r_a r_c : SeparableClosure F} (hra : r_a ^ 2 = algebraMap F (SeparableClosure F) a₀)
    (hrc : r_c ^ 2 = algebraMap F (SeparableClosure F) c₀) :
    submoduleOfField F h2 (F⟮r_a⟯ ⊔ F⟮r_c⟯ : IntermediateField F (SeparableClosure F)) =
      Submodule.span (ZMod 2) ({squareClass a₀, squareClass c₀} : Set _) := by
  ext z
  let E : IntermediateField F (SeparableClosure F) := F⟮r_a⟯ ⊔ F⟮r_c⟯
  set u : Fˣ := Additive.toMul (Quotient.out z)
  obtain ⟨y, hy⟩ := exists_sq_eq_sep_field F h2 (u : F)
  have hqz : quadKummer F h2 z = F⟮y⟯ := by
    rw [← squareClass_toMul_out z, quadKummer_squareClass_eq_adjoin h2 hy]
  rw [mem_submoduleOfField_iff, hqz, IntermediateField.adjoin_simple_le_iff]
  constructor
  · intro hyE
    rw [← squareClass_toMul_out z]
    exact (isSquare_algebraMap_sup_quadKummer_iff h2 ha₀ hc₀ hac hra hrc u).mp
      ⟨⟨y, hyE⟩, Subtype.ext (by simpa [sq] using hy.symm)⟩
  · intro hz
    rw [← squareClass_toMul_out z] at hz
    obtain ⟨⟨e, heE⟩, he⟩ :=
      (isSquare_algebraMap_sup_quadKummer_iff h2 ha₀ hc₀ hac hra hrc u).mpr hz
    have heq : F⟮y⟯ = F⟮e⟯ := TauCeti.IntermediateField.adjoin_simple_eq_of_isSquare_mul
      hy (by simpa [sq] using congrArg Subtype.val he.symm) u.ne_zero u.ne_zero ⟨u, rfl⟩
    exact IntermediateField.adjoin_simple_le_iff.mp
      (heq.trans_le (IntermediateField.adjoin_simple_le_iff.mpr heE))

end QuadraticSquareClasses

/-! ### 3. Local-field Hilbert symbol identity and fourth roots of unity -/

section LocalFieldBridge

/-- Diagonal identity for the bilinear Hilbert-symbol form: `(x, x)_F = (x, -1)_F`. -/
theorem hilbertSymbolForm_self_eq {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Invertible (2 : F)] (x : SquareClassGroup F) :
    hilbertSymbolForm F x x = hilbertSymbolForm F x (squareClass (-1 : Fˣ)) := by
  rw [← squareClass_toMul_out x]
  set a : Fˣ := Additive.toMul (Quotient.out x)
  have h1 : hilbertSymbolForm F (squareClass a) (squareClass a + squareClass (-1 : Fˣ)) = 0 := by
    rw [← squareClass_mul, hilbertSymbolForm_eq_zero_iff, hilbertSymbolOnSquareClasses_squareClass,
      show a * (-1 : Fˣ) = -a by simp, hilbertSymbol_neg_self]
  rw [map_add] at h1
  have h2 := congrArg
    (fun z : ZMod 2 ↦ z + hilbertSymbolForm F (squareClass a) (squareClass (-1))) h1
  simpa [add_assoc, zmod_two_add_self] using h2

/-- When `2 ≠ 0`, `F` contains a primitive `4`-th root of unity if and only if `-1` is a square
in `F`. -/
theorem exists_isPrimitiveRoot_four_iff_squareClass_neg_one_eq_zero {F : Type*} [Field F]
    (h2 : (2 : F) ≠ 0) : (∃ ζ : F, IsPrimitiveRoot ζ 4) ↔ squareClass (-1 : Fˣ) = 0 := by
  rw [squareClass_eq_zero_iff]
  constructor
  · rintro ⟨ζ, hζ⟩
    have hsq : (ζ ^ 2) ^ 2 = 1 := by simpa [← pow_mul] using hζ.pow_eq_one
    have hneg : ζ ^ 2 = -1 :=
      (sq_eq_one_iff.mp hsq).resolve_left (hζ.pow_ne_one_of_pos_of_lt two_ne_zero (by decide))
    exact ⟨Units.mk0 ζ (hζ.ne_zero (by decide)), Units.ext (by simpa [sq] using hneg.symm)⟩
  · rintro ⟨u, hu⟩
    have hu2 : (u : F) ^ 2 = -1 := by
      have := congrArg Units.val hu.symm; simpa [sq] using this
    refine ⟨u, IsPrimitiveRoot.iff_orderOf.mpr ?_⟩
    have hu4 : (u : F) ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, hu2]; norm_num
    have hne1 : (u : F) ^ 1 ≠ 1 := fun h1 ↦ by
      rw [pow_one] at h1; rw [h1, one_pow] at hu2
      have : (2 : F) = 0 := by linear_combination hu2
      exact h2 this
    have hne2 : (u : F) ^ 2 ≠ 1 := fun hcontr ↦ by
      rw [hu2] at hcontr; have : (2 : F) = 0 := by linear_combination -hcontr
      exact h2 this
    have hdvd : orderOf (u : F) ∣ 4 := orderOf_dvd_of_pow_eq_one hu4
    have hle4 : orderOf (u : F) ≤ 4 := Nat.le_of_dvd (by decide) hdvd
    have hpos : 0 < orderOf (u : F) :=
      orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨4, by decide, hu4⟩)
    interval_cases hord : orderOf (u : F)
    · exact absurd (by rw [← hord, pow_orderOf_eq_one]) hne1
    · exact absurd (by rw [← hord, pow_orderOf_eq_one]) hne2
    · exact absurd hdvd (by decide)
    · rfl

end LocalFieldBridge

/-! ### 4. Canonical subfields of `D₈`-extensions and the forward map to admissible pairs -/

section ForwardMap

private lemma map_center_mulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    (Subgroup.center G).map e.toMonoidHom = Subgroup.center H := by
  ext y; rw [Subgroup.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [Subgroup.mem_center_iff] at hx ⊢
    intro h; obtain ⟨g, rfl⟩ := e.surjective h; simpa [map_mul] using congrArg e (hx g)
  · intro hy
    refine ⟨e.symm y, Subgroup.mem_center_iff.mpr fun g ↦ e.injective ?_, e.apply_symm_apply y⟩
    simpa [map_mul] using (Subgroup.mem_center_iff.mp hy) (e g)

/-- A group isomorphic to `DihedralGroup 4` has a unique normal subgroup of order `2`, namely its
center. -/
theorem existsUnique_normal_card_eq_two_of_mulEquiv {G : Type*} [Group G]
    (e : G ≃* DihedralGroup 4) :
    (Subgroup.center G).Normal ∧ Nat.card (Subgroup.center G) = 2 ∧
      ∀ N : Subgroup G, N.Normal → Nat.card N = 2 → N = Subgroup.center G := by
  have hcard : Nat.card (Subgroup.center G) = 2 := by
    rw [Nat.card_congr ((Subgroup.center G).equivMapOfInjective e.toMonoidHom e.injective).toEquiv,
      map_center_mulEquiv e, card_center_dihedralFour]
  refine ⟨inferInstance, hcard, fun N hN hNcard ↦ ?_⟩
  obtain ⟨_, _, huniq⟩ := existsUnique_normal_card_eq_two_dihedralFour
  have h1 := huniq (N.map e.toMonoidHom) ⟨hN.map e.toMonoidHom e.surjective,
    by rw [Subgroup.card_map_of_injective e.injective, hNcard]⟩
  have h2 := huniq (Subgroup.center (DihedralGroup 4)) ⟨inferInstance, card_center_dihedralFour⟩
  exact Subgroup.map_injective e.injective (by rw [map_center_mulEquiv e, h1, h2])

private lemma existsUnique_isCyclic_card_eq_four_of_mulEquiv {G : Type*} [Group G]
    (e : G ≃* DihedralGroup 4) : ∃! C : Subgroup G, IsCyclic C ∧ Nat.card C = 4 := by
  obtain ⟨H₀, ⟨hH₀cyc, hH₀card⟩, huniq⟩ := existsUnique_isCyclic_card_eq_four_dihedralFour
  let C₀ := H₀.comap e.toMonoidHom
  have heC : C₀ ≃* H₀ := (C₀.equivMapOfInjective e.toMonoidHom e.injective).trans
    (MulEquiv.subgroupCongr (Subgroup.map_comap_eq_self_of_surjective e.surjective H₀))
  refine ⟨C₀, ⟨isCyclic_of_surjective heC.symm heC.symm.surjective,
    (Nat.card_congr heC.toEquiv).trans hH₀card⟩, fun C ⟨hCcyc, hCcard⟩ ↦ ?_⟩
  have heC' := C.equivMapOfInjective e.toMonoidHom e.injective
  have hmap_eq : C.map e.toMonoidHom = H₀ := huniq _ ⟨isCyclic_of_surjective heC' heC'.surjective,
    by rw [Subgroup.card_map_of_injective e.injective, hCcard]⟩
  exact Subgroup.comap_map_eq_self_of_injective (f := e.toMonoidHom) e.injective C ▸
    congrArg (Subgroup.comap e.toMonoidHom) hmap_eq

/-- The unique cyclic subgroup of order `4` in a group isomorphic to `DihedralGroup 4`. -/
def dihedralCyclicSubgroup (G : Type*) [Group G]
    (he : Nonempty (G ≃* DihedralGroup 4)) : Subgroup G :=
  (existsUnique_isCyclic_card_eq_four_of_mulEquiv he.some).choose

private lemma isCyclic_and_card_dihedralCyclicSubgroup {G : Type*} [Group G]
    (he : Nonempty (G ≃* DihedralGroup 4)) :
    IsCyclic (dihedralCyclicSubgroup G he) ∧ Nat.card (dihedralCyclicSubgroup G he) = 4 :=
  (existsUnique_isCyclic_card_eq_four_of_mulEquiv he.some).choose_spec.1

/-- Characterization of `dihedralCyclicSubgroup`: any cyclic subgroup of `G` of order `4` equals
`dihedralCyclicSubgroup G he`. -/
theorem dihedralCyclicSubgroup_eq_of_isCyclic_card_eq_four {G : Type*} [Group G]
    (he : Nonempty (G ≃* DihedralGroup 4)) {C : Subgroup G} (hcyc : IsCyclic C)
    (hcard : Nat.card C = 4) : C = dihedralCyclicSubgroup G he :=
  (existsUnique_isCyclic_card_eq_four_of_mulEquiv he.some).choose_spec.2 C ⟨hcyc, hcard⟩

private lemma map_dihedralCyclicSubgroup {G : Type*} [Group G] (e : G ≃* DihedralGroup 4) :
    (dihedralCyclicSubgroup G ⟨e⟩).map e.toMonoidHom =
      Subgroup.zpowers (DihedralGroup.r (1 : ZMod 4)) := by
  obtain ⟨_, hcard⟩ := isCyclic_and_card_dihedralCyclicSubgroup ⟨e⟩
  have he' := (dihedralCyclicSubgroup G ⟨e⟩).equivMapOfInjective e.toMonoidHom e.injective
  obtain ⟨_, _, huniq⟩ := existsUnique_isCyclic_card_eq_four_dihedralFour
  have h1 := huniq ((dihedralCyclicSubgroup G ⟨e⟩).map e.toMonoidHom)
    ⟨isCyclic_of_surjective he' he'.surjective,
      by rw [Subgroup.card_map_of_injective e.injective, hcard]⟩
  have h2 := huniq (Subgroup.zpowers (DihedralGroup.r (1 : ZMod 4)))
    ⟨inferInstance, by rw [Nat.card_zpowers, DihedralGroup.orderOf_r_one]⟩
  exact h1.trans h2.symm

private lemma center_le_dihedralCyclicSubgroup {G : Type*} [Group G]
    (he : Nonempty (G ≃* DihedralGroup 4)) : Subgroup.center G ≤ dihedralCyclicSubgroup G he := by
  have e : G ≃* DihedralGroup 4 := he.some
  intro g hg
  have hge : e g ∈ Subgroup.center (DihedralGroup 4) := by
    rw [← map_center_mulEquiv e]; exact Subgroup.mem_map_of_mem _ hg
  rw [center_dihedralFour_eq_zpowers, Subgroup.mem_zpowers_iff] at hge
  obtain ⟨k, hk⟩ := hge
  have hmem : e g ∈ (dihedralCyclicSubgroup G ⟨e⟩).map e.toMonoidHom := by
    rw [map_dihedralCyclicSubgroup e, Subgroup.mem_zpowers_iff]
    refine ⟨2 * k, ?_⟩
    rw [← hk, show (2 * k : ℤ) = (2 : ℤ) * k by rfl, zpow_mul]
    congr 1
  obtain ⟨g', hg', hgg'⟩ := Subgroup.mem_map.mp hmem
  have h1 : dihedralCyclicSubgroup G ⟨e⟩ = dihedralCyclicSubgroup G he := by
    obtain ⟨hc, hd⟩ := isCyclic_and_card_dihedralCyclicSubgroup (⟨e⟩ : Nonempty _)
    exact dihedralCyclicSubgroup_eq_of_isCyclic_card_eq_four he hc hd
  rw [← h1]; exact (e.injective hgg') ▸ hg'

private lemma index_dihedralCyclicSubgroup {G : Type*} [Group G]
    (he : Nonempty (G ≃* DihedralGroup 4)) : (dihedralCyclicSubgroup G he).index = 2 := by
  have e : G ≃* DihedralGroup 4 := he.some
  have hmul := (dihedralCyclicSubgroup G he).index_mul_card
  have hcardG : Nat.card G = 8 := by rw [Nat.card_congr e.toEquiv, DihedralGroup.nat_card]
  rw [(isCyclic_and_card_dihedralCyclicSubgroup he).2, hcardG] at hmul; omega

private lemma subgroup_fix_element_le {G K : Type*} [Group G] [MulAction G K]
    (w : K) : ∃ S : Subgroup G, ∀ σ : G, σ ∈ S ↔ σ • w = w :=
  ⟨{ carrier := {σ | σ • w = w}
     one_mem' := one_smul G w
     mul_mem' := fun ha hb ↦ by change (_ * _) • w = w; rw [mul_smul, hb, ha]
     inv_mem' := fun ha ↦ by change _ • w = w; exact inv_smul_eq_iff.mpr ha.symm },
    fun _ ↦ Iff.rfl⟩

private lemma exists_dihedral_gens_of_index_two {G : Type*} [Group G]
    (e : G ≃* DihedralGroup 4) {H_M : Subgroup G} (hidx : H_M.index = 2)
    (hneC : H_M ≠ dihedralCyclicSubgroup G ⟨e⟩) :
    ∃ s τ : G, s ∈ H_M ∧ τ ∈ dihedralCyclicSubgroup G ⟨e⟩ ∧ s ^ 2 = 1 ∧ s ≠ 1 ∧
      s ∉ dihedralCyclicSubgroup G ⟨e⟩ ∧ τ ^ 2 ≠ 1 ∧ τ ^ 2 ∈ Subgroup.center G ∧
      orderOf (τ ^ 2) = 2 ∧ Subgroup.zpowers (τ ^ 2) = Subgroup.center G ∧
      s * τ = τ * τ ^ 2 * s := by
  classical
  have hcardG : Nat.card G = 8 := by rw [Nat.card_congr e.toEquiv, DihedralGroup.nat_card]
  have _ : Finite G := Nat.finite_of_card_ne_zero (by rw [hcardG]; decide)
  let C := dihedralCyclicSubgroup G ⟨e⟩
  let H_d := H_M.map e.toMonoidHom
  have heH_M_cases : H_d = dihedralFourKleinA ∨ H_d = dihedralFourKleinB := by
    have hH_d_card : Nat.card H_d = 4 := by
      rw [Nat.card_congr (H_M.equivMapOfInjective e.toMonoidHom e.injective).symm.toEquiv]
      have hmul := H_M.index_mul_card; rw [hidx, hcardG] at hmul; omega
    have hH_d_idx : H_d.index = 2 := by
      have hmul := H_d.index_mul_card
      rw [hH_d_card, DihedralGroup.nat_card] at hmul; omega
    have hmem : H_d ∈ {H : Subgroup (DihedralGroup 4) | H.index = 2} := hH_d_idx
    rw [index_eq_two_subgroups_dihedralFour] at hmem
    rcases hmem with hC | hA | hB
    · exact absurd (Subgroup.map_injective e.injective
        (hC.trans (map_dihedralCyclicSubgroup e).symm)) hneC
    · exact Or.inl hA
    · exact Or.inr hB
  let s_d : DihedralGroup 4 :=
    if H_d = dihedralFourKleinA then DihedralGroup.sr 0 else DihedralGroup.sr 1
  have hs_d_mem : s_d ∈ H_d := by
    dsimp [s_d]; split_ifs with hA
    · rw [hA, ← SetLike.mem_coe, coe_dihedralFourKleinA]; simp
    · rw [heH_M_cases.resolve_left hA, ← SetLike.mem_coe, coe_dihedralFourKleinB]; simp
  have hs_d_props : s_d ^ 2 = 1 ∧ s_d ≠ 1 ∧
      s_d ∉ Subgroup.zpowers (DihedralGroup.r (1 : ZMod 4)) ∧
      s_d * DihedralGroup.r (1 : ZMod 4) =
        DihedralGroup.r (1 : ZMod 4) * DihedralGroup.r (1 : ZMod 4) ^ 2 * s_d := by
    dsimp [s_d]; split_ifs
    · refine ⟨by decide, by decide, ?_, by decide⟩
      intro hmem
      have : DihedralGroup.sr (0 : ZMod 4) ∈ (dihedralRotations 4 : Set (DihedralGroup 4)) := by
        rwa [dihedralRotations_four_eq_zpowers]
      exact TauCeti.sr_notMem_dihedralRotations 0 this
    · refine ⟨by decide, by decide, ?_, by decide⟩
      intro hmem
      have : DihedralGroup.sr (1 : ZMod 4) ∈ (dihedralRotations 4 : Set (DihedralGroup 4)) := by
        rwa [dihedralRotations_four_eq_zpowers]
      exact TauCeti.sr_notMem_dihedralRotations 1 this
  let τ : G := e.symm (DihedralGroup.r (1 : ZMod 4))
  let s : G := e.symm s_d
  have hτC : τ ∈ C := by
    have hmem : e τ ∈ C.map e.toMonoidHom := by
      rw [map_dihedralCyclicSubgroup e]; simp [τ, Subgroup.mem_zpowers]
    obtain ⟨g, hg, hge⟩ := Subgroup.mem_map.mp hmem
    exact (e.injective hge) ▸ hg
  have hsH : s ∈ H_M := by
    obtain ⟨g, hg, hge⟩ := Subgroup.mem_map.mp hs_d_mem
    exact (e.injective (by simpa [s] using hge) : g = s) ▸ hg
  have hs_sq : s ^ 2 = 1 := e.injective (by simp [s, hs_d_props.1])
  have hs_ne1 : s ≠ 1 := fun h ↦ hs_d_props.2.1 (by simpa [s] using congrArg e h)
  have hs_notC : s ∉ C := fun hmem ↦ hs_d_props.2.2.1 <| by
    have h1 : e s ∈ C.map e.toMonoidHom := Subgroup.mem_map_of_mem _ hmem
    rw [map_dihedralCyclicSubgroup e] at h1; simpa [s] using h1
  have hτ2_ne1 : τ ^ 2 ≠ 1 := fun h ↦ by
    have h1 : DihedralGroup.r (1 : ZMod 4) ^ 2 = 1 := by simpa [τ] using congrArg e h
    revert h1; decide
  have hτ2_Z : τ ^ 2 ∈ Subgroup.center G := by
    have hmem : e (τ ^ 2) ∈ Subgroup.center (DihedralGroup 4) := by
      rw [map_pow, show e τ = DihedralGroup.r 1 by simp [τ], center_dihedralFour_eq_zpowers]
      exact ⟨1, by decide⟩
    rw [← map_center_mulEquiv e] at hmem
    obtain ⟨g, hg, hge⟩ := Subgroup.mem_map.mp hmem
    exact (e.injective hge) ▸ hg
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hτ2_ord : orderOf (τ ^ 2) = 2 :=
    orderOf_eq_prime (p := 2) (e.injective (by
      simp only [τ, map_pow, map_one, MulEquiv.apply_symm_apply]; decide)) hτ2_ne1
  have hZ_eq : Subgroup.zpowers (τ ^ 2) = Subgroup.center G := Subgroup.eq_of_le_of_card_ge
    (Subgroup.zpowers_le.mpr hτ2_Z)
    (by rw [Nat.card_zpowers, hτ2_ord, (existsUnique_normal_card_eq_two_of_mulEquiv e).2.1])
  have hsτ : s * τ = τ * τ ^ 2 * s := e.injective (by
    simp only [map_mul, map_pow, MulEquiv.apply_symm_apply, s, τ]; exact hs_d_props.2.2.2)
  exact ⟨s, τ, hsH, hτC, hs_sq, hs_ne1, hs_notC, hτ2_ne1, hτ2_Z, hτ2_ord, hZ_eq, hsτ⟩

private lemma exists_sq_mem_of_le_finrank_four {F L : Type*} [Field F] [Field L] [Algebra F L]
    (h2 : (2 : F) ≠ 0) {M K₁ : IntermediateField F L} (hMK : M ≤ K₁)
    (hM : Module.finrank F M = 2) (hK : Module.finrank F K₁ = 4) :
    ∃ (u : K₁) (a : Mˣ), (u : L) ∉ M ∧ (u : L) ^ 2 = (a.1 : L) := by
  have _ : FiniteDimensional F K₁ := Module.finite_of_finrank_pos (by omega)
  let M_in : IntermediateField F K₁ := IntermediateField.restrict hMK
  have hM_in : Module.finrank F M_in = 2 := by
    rw [← (IntermediateField.restrictAlgEquiv hMK).toLinearEquiv.finrank_eq]; exact hM
  have hKM : Module.finrank M_in K₁ = 2 := by
    have hmul := Module.finrank_mul_finrank F M_in K₁; rw [hM_in, hK] at hmul; omega
  have : NeZero (2 : F) := ⟨h2⟩
  have : NeZero (2 : M_in) := NeZero.nat_of_injective (algebraMap F M_in).injective
  obtain ⟨u, a_in, hu_not, hu_sq⟩ :=
    TauCeti.exists_sq_eq_algebraMap_units_of_finrank_eq_two (K := M_in) (L := K₁) hKM
  let a_M : M := ⟨(a_in.1.1 : L), (IntermediateField.mem_restrict hMK a_in.1.1).mp a_in.1.2⟩
  let a : Mˣ := Units.mk0 a_M fun h0 ↦ a_in.ne_zero (Subtype.ext (Subtype.ext (by
    simpa [a_M] using congrArg (Subtype.val : M → L) h0)))
  refine ⟨u, a, fun hm ↦ hu_not ⟨⟨⟨(u : L), hMK hm⟩, by
      rw [IntermediateField.mem_restrict]; exact hm⟩, rfl⟩, ?_⟩
  have h1 := congrArg (Subtype.val : K₁ → L) hu_sq
  simpa [sq, a, a_M] using h1

private lemma dihedral_tower_quad_element {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (K : IntermediateField F (SeparableClosure F)) [FiniteDimensional F K] [IsGalois F K]
    (e : Gal(K/F) ≃* DihedralGroup 4) {M : IntermediateField F (SeparableClosure F)}
    (hMK : M ≤ K)
    (hME : M ≤ IntermediateField.lift (IntermediateField.fixedField (Subgroup.center Gal(K/F))))
    (hM_fin : Module.finrank F M = 2) {s τ : Gal(K/F)}
    (hsH : s ∈ (IntermediateField.restrict hMK).fixingSubgroup)
    (hs_sq : s ^ 2 = 1) (hs_ne1 : s ≠ 1)
    (hs_notC : s ∉ dihedralCyclicSubgroup Gal(K/F) ⟨e⟩)
    (hτ2_Z : τ ^ 2 ∈ Subgroup.center Gal(K/F))
    (hτ2_ord : orderOf (τ ^ 2) = 2)
    (hZ_eq : Subgroup.zpowers (τ ^ 2) = Subgroup.center Gal(K/F)) :
    ∃ (u : K) (a_M : (IntermediateField.restrict hMK)ˣ),
      u ∉ IntermediateField.fixedField (Subgroup.center Gal(K/F)) ∧
      u ^ 2 = ((a_M : IntermediateField.restrict hMK) : K) ∧
      (τ ^ 2) u = -u ∧ s u = u ∧
      Subgroup.center Gal(K/F) ⊔ Subgroup.zpowers s =
        (IntermediateField.restrict hMK).fixingSubgroup := by
  let Z : Subgroup Gal(K/F) := Subgroup.center Gal(K/F)
  let hZC : Z ≤ dihedralCyclicSubgroup Gal(K/F) ⟨e⟩ := center_le_dihedralCyclicSubgroup ⟨e⟩
  let E_K : IntermediateField F K := IntermediateField.fixedField Z
  let M_K : IntermediateField F K := IntermediateField.restrict hMK
  let H_M : Subgroup Gal(K/F) := M_K.fixingSubgroup
  have hcardG : Nat.card Gal(K/F) = 8 := by rw [Nat.card_congr e.toEquiv, DihedralGroup.nat_card]
  have hMK_fin : Module.finrank F M_K = 2 := by
    rw [← (IntermediateField.restrictAlgEquiv hMK).toLinearEquiv.finrank_eq]; exact hM_fin
  have hH_M_idx : H_M.index = 2 := by
    rw [← IntermediateField.finrank_eq_fixingSubgroup_index K M_K, hMK_fin]
  have hH_M_card : Nat.card H_M = 4 := by
    have hmul := H_M.index_mul_card; rw [hH_M_idx, hcardG] at hmul; omega
  have hME_K : M_K ≤ E_K := by
    rw [← IntermediateField.lift_le_lift_iff, IntermediateField.lift_restrict]; exact hME
  have hZ_le_HM : Z ≤ H_M := by
    rw [← IntermediateField.fixingSubgroup_fixedField Z]
    exact IntermediateField.fixingSubgroup_antitone hME_K
  have hZs_eq_HM : Z ⊔ Subgroup.zpowers s = H_M := by
    have hle : (Z ⊔ Subgroup.zpowers s : Subgroup Gal(K/F)) ≤ H_M :=
      sup_le hZ_le_HM (Subgroup.zpowers_le.mpr hsH)
    have hlt : Z < (Z ⊔ Subgroup.zpowers s : Subgroup Gal(K/F)) := lt_of_le_of_ne le_sup_left
      fun heq ↦ hs_notC (hZC (heq ▸ Subgroup.mem_sup_right (Subgroup.mem_zpowers s)))
    have hcard_Z : Nat.card Z = 2 := (existsUnique_normal_card_eq_two_of_mulEquiv e).2.1
    have hdvd1 : (2 : ℕ) ∣ Nat.card ↥(Z ⊔ Subgroup.zpowers s) :=
      hcard_Z ▸ Subgroup.card_dvd_of_le (le_sup_left : Z ≤ Z ⊔ Subgroup.zpowers s)
    have hdvd2 : Nat.card ↥(Z ⊔ Subgroup.zpowers s) ∣ 4 :=
      hH_M_card ▸ Subgroup.card_dvd_of_le hle
    have hgt2 : 2 < Nat.card ↥(Z ⊔ Subgroup.zpowers s) := by
      by_contra hle2
      have hcard_pos : 0 < Nat.card ↥(Z ⊔ Subgroup.zpowers s) := Nat.card_pos
      exact hlt.ne (Subgroup.eq_of_le_of_card_ge (H := Z) (K := Z ⊔ Subgroup.zpowers s)
        le_sup_left (by rw [hcard_Z]; omega))
    have hcard_sup : Nat.card ↥(Z ⊔ Subgroup.zpowers s) = 4 := by
      rcases hdvd1 with ⟨k, hk⟩; rw [hk] at hdvd2 hgt2
      have hk1 : k ≤ 2 := Nat.le_of_mul_le_mul_left (Nat.le_of_dvd (by decide) hdvd2) two_pos
      omega
    exact Subgroup.eq_of_le_of_card_ge hle (by rw [hH_M_card, hcard_sup])
  let K₁ : IntermediateField F K := IntermediateField.fixedField (Subgroup.zpowers s)
  have hK₁_fin : Module.finrank F K₁ = 4 := by
    have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hidx : (Subgroup.zpowers s).index = 4 := by
      have hmul := (Subgroup.zpowers s).index_mul_card
      rw [Nat.card_zpowers, orderOf_eq_prime hs_sq hs_ne1, hcardG] at hmul; omega
    rw [IntermediateField.finrank_eq_fixingSubgroup_index,
      IntermediateField.fixingSubgroup_fixedField, hidx]
  have hMK₁ : M_K ≤ K₁ := by
    rw [← IsGalois.fixedField_fixingSubgroup M_K]
    exact IntermediateField.fixedField_antitone (Subgroup.zpowers_le.mpr hsH)
  obtain ⟨u₁, a_M, hu_not_MK, hu_sq⟩ := exists_sq_mem_of_le_finrank_four h2 hMK₁ hMK_fin hK₁_fin
  let u : K := u₁.1
  have huK₁ : u ∈ K₁ := u₁.2
  have hu_notE : u ∉ E_K := fun huE ↦ by
    have hmap : M_K ⊔ F⟮u⟯ = K₁ := IntermediateField.eq_of_le_of_finrank_eq
      (sup_le hMK₁ (IntermediateField.adjoin_simple_le_iff.mpr huK₁))
      (by rw [IntermediateField.finrank_sup_adjoin_simple_eq_mul_two M_K
            (by rw [hu_sq]; exact a_M.1.2) hu_not_MK, hMK_fin, hK₁_fin])
    have hK₁_le_E : K₁ ≤ E_K := by
      rw [← hmap]; exact sup_le hME_K (IntermediateField.adjoin_simple_le_iff.mpr huE)
    have hE_fin : Module.finrank F E_K = 4 := by
      rw [IntermediateField.finrank_eq_fixingSubgroup_index,
        IntermediateField.fixingSubgroup_fixedField]
      have hmul := Z.index_mul_card
      rw [(existsUnique_normal_card_eq_two_of_mulEquiv e).2.1, hcardG] at hmul; omega
    have hKEq : K₁ = E_K :=
      IntermediateField.eq_of_le_of_finrank_eq hK₁_le_E (by rw [hK₁_fin, hE_fin])
    have hfix_eq : Subgroup.zpowers s = Z := by
      calc Subgroup.zpowers s = K₁.fixingSubgroup :=
            (IntermediateField.fixingSubgroup_fixedField _).symm
        _ = E_K.fixingSubgroup := congrArg IntermediateField.fixingSubgroup hKEq
        _ = Z := IntermediateField.fixingSubgroup_fixedField Z
    exact hs_notC (hZC (hfix_eq ▸ Subgroup.mem_zpowers s))
  have hτ2_u : (τ ^ 2) u = -u := by
    have ha_fix : (τ ^ 2) ((a_M : M_K) : K) = ((a_M : M_K) : K) := (hZ_le_HM hτ2_Z) a_M.1
    refine (sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [← map_pow, hu_sq, ha_fix])).resolve_left
      fun hfix ↦ hu_notE ?_
    change u ∈ IntermediateField.fixedField Z
    dsimp only [Z]
    rw [← hZ_eq]
    rintro ⟨g, hg⟩
    rcases (Subgroup.mem_zpowers_iff_of_orderOf_eq_two hτ2_ord).mp hg with rfl | rfl
    · simp
    · exact hfix
  exact ⟨u, a_M, hu_notE, hu_sq, hτ2_u, huK₁ ⟨s, Subgroup.mem_zpowers s⟩, hZs_eq_HM⟩

private lemma mem_fixingSubgroup_adjoin_simple_of_apply_eq {F K : Type*} [Field F] [Field K]
    [Algebra F K] {τ : K ≃ₐ[F] K} {x : K} (hx : τ x = x) : τ ∈ F⟮x⟯.fixingSubgroup := by
  rw [IntermediateField.fixingSubgroup_adjoin_simple]
  exact hx

private lemma dihedral_tower_r_c_not_mem_M {F : Type*} [Field F]
    (K : IntermediateField F (SeparableClosure F)) [FiniteDimensional F K] [IsGalois F K]
    (e : Gal(K/F) ≃* DihedralGroup 4) {M : IntermediateField F (SeparableClosure F)}
    (hMK : M ≤ K) (hM_fin : Module.finrank F M = 2)
    (hML_ne : M ≠ IntermediateField.lift
      (IntermediateField.fixedField (dihedralCyclicSubgroup Gal(K/F) ⟨e⟩)))
    {c₀ : Fˣ} {r_c : SeparableClosure F}
    (hrc : r_c ^ 2 = algebraMap F (SeparableClosure F) c₀)
    (hL_eq : IntermediateField.lift
      (IntermediateField.fixedField (dihedralCyclicSubgroup Gal(K/F) ⟨e⟩)) = F⟮r_c⟯)
    (hrcK : r_c ∈ K) :
    (⟨r_c, hrcK⟩ : K) ∉ IntermediateField.restrict hMK := by
  let C : Subgroup Gal(K/F) := dihedralCyclicSubgroup Gal(K/F) ⟨e⟩
  let L_K : IntermediateField F K := IntermediateField.fixedField C
  let M_K : IntermediateField F K := IntermediateField.restrict hMK
  have hMK_fin : Module.finrank F M_K = 2 := by
    rw [← (IntermediateField.restrictAlgEquiv hMK).toLinearEquiv.finrank_eq]; exact hM_fin
  have hL_fin : Module.finrank F L_K = 2 := by
    rw [IntermediateField.finrank_eq_fixingSubgroup_index,
      IntermediateField.fixingSubgroup_fixedField]; exact index_dihedralCyclicSubgroup ⟨e⟩
  have hrcK_mem_LK : (⟨r_c, hrcK⟩ : K) ∈ L_K := by
    have hLK : IntermediateField.lift L_K ≤ K := IntermediateField.lift_le L_K
    have hL_K_eq : IntermediateField.restrict hLK = L_K :=
      IntermediateField.lift_injective K (IntermediateField.lift_restrict hLK)
    rw [← hL_K_eq, IntermediateField.mem_restrict, hL_eq]
    exact IntermediateField.mem_adjoin_simple_self F r_c
  intro hmem
  apply hML_ne
  have hrc_nsq : ¬ IsSquare (c₀ : F) := fun ⟨b, hb⟩ ↦ by
    have hL_sep_fin :
        Module.finrank F (F⟮r_c⟯ : IntermediateField F (SeparableClosure F)) = 2 := by
      rw [← hL_eq, ← (IntermediateField.liftAlgEquiv L_K).toLinearEquiv.finrank_eq]; exact hL_fin
    have hbot : (F⟮r_c⟯ : IntermediateField F (SeparableClosure F)) = ⊥ := by
      rw [IntermediateField.adjoin_simple_eq_bot_iff, IntermediateField.mem_bot]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [hrc, hb, map_mul, sq] :
          r_c ^ 2 = (algebraMap F (SeparableClosure F) b) ^ 2) with h | h
      · exact ⟨b, h.symm⟩
      · exact ⟨-b, by rw [map_neg, h]⟩
    rw [hbot, IntermediateField.finrank_bot] at hL_sep_fin; omega
  let r_cK : K := ⟨r_c, hrcK⟩
  have hrcK_sq : r_cK ^ 2 = algebraMap F K c₀ := Subtype.ext hrc
  have hfin_rc : Module.finrank F F⟮r_cK⟯ = 2 :=
    TauCeti.IntermediateField.finrank_adjoin_simple_eq_two_of_not_isSquare hrcK_sq hrc_nsq
  have _ : FiniteDimensional F F⟮r_cK⟯ := Module.finite_of_finrank_pos (by omega)
  have hL_adj : F⟮r_cK⟯ = L_K := IntermediateField.eq_of_le_of_finrank_eq
    (IntermediateField.adjoin_simple_le_iff.mpr hrcK_mem_LK) (by rw [hfin_rc, hL_fin])
  have hM_adj : F⟮r_cK⟯ = M_K := IntermediateField.eq_of_le_of_finrank_eq
    (IntermediateField.adjoin_simple_le_iff.mpr hmem) (by rw [hfin_rc, hMK_fin])
  have hLift := congrArg (IntermediateField.lift (F := K)) (hM_adj.symm.trans hL_adj)
  rwa [IntermediateField.lift_restrict] at hLift

private lemma dihedral_tower_generator_signs {F : Type*} [Field F]
    (K : IntermediateField F (SeparableClosure F)) [FiniteDimensional F K] [IsGalois F K]
    (e : Gal(K/F) ≃* DihedralGroup 4) {M : IntermediateField F (SeparableClosure F)}
    (hMK : M ≤ K)
    (hME : M ≤ IntermediateField.lift (IntermediateField.fixedField (Subgroup.center Gal(K/F))))
    (hM_fin : Module.finrank F M = 2)
    (hML_ne : M ≠ IntermediateField.lift
      (IntermediateField.fixedField (dihedralCyclicSubgroup Gal(K/F) ⟨e⟩)))
    {a₀ c₀ : Fˣ} {r_a r_c : SeparableClosure F}
    (hra : r_a ^ 2 = algebraMap F (SeparableClosure F) a₀)
    (hrc : r_c ^ 2 = algebraMap F (SeparableClosure F) c₀)
    (hM_eq : M = F⟮r_a⟯)
    (hL_eq : IntermediateField.lift
      (IntermediateField.fixedField (dihedralCyclicSubgroup Gal(K/F) ⟨e⟩)) = F⟮r_c⟯)
    {s τ : Gal(K/F)} (hsH : s ∈ (IntermediateField.restrict hMK).fixingSubgroup)
    (hτC : τ ∈ dihedralCyclicSubgroup Gal(K/F) ⟨e⟩)
    (hs_notC : s ∉ dihedralCyclicSubgroup Gal(K/F) ⟨e⟩) (hτ2_ne1 : τ ^ 2 ≠ 1)
    (hrcK : r_c ∈ K) (hraK : r_a ∈ K) :
    let r_cK : K := ⟨r_c, hrcK⟩
    let r_aK : K := ⟨r_a, hraK⟩
    s r_cK = -r_cK ∧ τ r_cK = r_cK ∧ τ r_aK = -r_aK := by
  let Z : Subgroup Gal(K/F) := Subgroup.center Gal(K/F)
  let C : Subgroup Gal(K/F) := dihedralCyclicSubgroup Gal(K/F) ⟨e⟩
  have hZC : Z ≤ C := center_le_dihedralCyclicSubgroup ⟨e⟩
  let E_K : IntermediateField F K := IntermediateField.fixedField Z
  let L_K : IntermediateField F K := IntermediateField.fixedField C
  let M_K : IntermediateField F K := IntermediateField.restrict hMK
  have hcardG : Nat.card Gal(K/F) = 8 := by rw [Nat.card_congr e.toEquiv, DihedralGroup.nat_card]
  have hMK_fin : Module.finrank F M_K = 2 := by
    rw [← (IntermediateField.restrictAlgEquiv hMK).toLinearEquiv.finrank_eq]; exact hM_fin
  have hE_fin : Module.finrank F E_K = 4 := by
    rw [IntermediateField.finrank_eq_fixingSubgroup_index,
      IntermediateField.fixingSubgroup_fixedField]
    have hmul := Z.index_mul_card
    rw [(existsUnique_normal_card_eq_two_of_mulEquiv e).2.1, hcardG] at hmul; omega
  have _ : FiniteDimensional F M_K := Module.finite_of_finrank_pos (by omega)
  have hME_K : M_K ≤ E_K := by
    rw [← IntermediateField.lift_le_lift_iff, IntermediateField.lift_restrict]; exact hME
  have hrc_L : r_c ∈ IntermediateField.lift L_K := by
    rw [hL_eq]; exact IntermediateField.mem_adjoin_simple_self F r_c
  have hra_M : r_a ∈ M := by rw [hM_eq]; exact IntermediateField.mem_adjoin_simple_self F r_a
  let r_cK : K := ⟨r_c, hrcK⟩
  let r_aK : K := ⟨r_a, hraK⟩
  have hrcK_sq : r_cK ^ 2 = algebraMap F K c₀ := Subtype.ext hrc
  have hraK_sq : r_aK ^ 2 = algebraMap F K a₀ := Subtype.ext hra
  have hrcK_mem_LK : r_cK ∈ L_K := by
    have hLK : IntermediateField.lift L_K ≤ K := IntermediateField.lift_le L_K
    have hL_K_eq : IntermediateField.restrict hLK = L_K :=
      IntermediateField.lift_injective K (IntermediateField.lift_restrict hLK)
    rw [← hL_K_eq, IntermediateField.mem_restrict]; exact hrc_L
  have hraK_mem_MK : r_aK ∈ M_K := by rw [IntermediateField.mem_restrict]; exact hra_M
  have hrcK_notM : r_cK ∉ M_K :=
    dihedral_tower_r_c_not_mem_M K e hMK hM_fin hML_ne hrc hL_eq hrcK
  have hMK_sup_rc_eq_EK : M_K ⊔ F⟮r_cK⟯ = E_K := IntermediateField.eq_of_le_of_finrank_eq
    (sup_le hME_K (IntermediateField.adjoin_simple_le_iff.mpr
      ((IntermediateField.fixedField_antitone hZC) hrcK_mem_LK)))
    (by rw [IntermediateField.finrank_sup_adjoin_simple_eq_mul_two M_K
          (by rw [hrcK_sq]; exact M_K.algebraMap_mem (c₀ : F)) hrcK_notM, hMK_fin, hE_fin])
  have hs_rc : s r_cK = -r_cK := (sq_eq_sq_iff_eq_or_eq_neg.mp
      (by rw [← map_pow, hrcK_sq, AlgEquiv.commutes])).resolve_left fun hfix ↦
    hs_notC (hZC <| (IntermediateField.fixingSubgroup_fixedField Z) ▸ fun ⟨x, hx⟩ ↦ by
        have hmem : s ∈ (M_K ⊔ F⟮r_cK⟯).fixingSubgroup := by
          rw [IntermediateField.fixingSubgroup_sup]
          exact ⟨hsH, mem_fixingSubgroup_adjoin_simple_of_apply_eq hfix⟩
        exact hmem ⟨x, hMK_sup_rc_eq_EK.symm ▸ hx⟩)
  have hτ_rc : τ r_cK = r_cK := hrcK_mem_LK ⟨τ, hτC⟩
  have hτ_ra : τ r_aK = -r_aK := (sq_eq_sq_iff_eq_or_eq_neg.mp
      (by rw [← map_pow, hraK_sq, AlgEquiv.commutes])).resolve_left fun hfix ↦ by
    have hra_notF : ¬ IsSquare (a₀ : F) := fun ⟨b, hb⟩ ↦ by
      have hbot : M = ⊥ := by
        rw [hM_eq, IntermediateField.adjoin_simple_eq_bot_iff, IntermediateField.mem_bot]
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [hra, hb, map_mul, sq] :
            r_a ^ 2 = (algebraMap F (SeparableClosure F) b) ^ 2) with h | h
        · exact ⟨b, h.symm⟩
        · exact ⟨-b, by rw [map_neg, h]⟩
      rw [hbot, IntermediateField.finrank_bot] at hM_fin; omega
    have hMK_eq : M_K = F⟮r_aK⟯ := (IntermediateField.eq_of_le_of_finrank_eq
      (IntermediateField.adjoin_simple_le_iff.mpr hraK_mem_MK) <| by
        rw [TauCeti.IntermediateField.finrank_adjoin_simple_eq_two_of_not_isSquare hraK_sq hra_notF,
          hMK_fin]).symm
    have hτ_EK : τ ∈ E_K.fixingSubgroup := by
      rw [← hMK_sup_rc_eq_EK, IntermediateField.fixingSubgroup_sup]
      exact ⟨hMK_eq ▸ mem_fixingSubgroup_adjoin_simple_of_apply_eq hfix,
        mem_fixingSubgroup_adjoin_simple_of_apply_eq hτ_rc⟩
    have hτ_Z : τ ∈ Z := by
      rwa [show E_K.fixingSubgroup = Z from IntermediateField.fixingSubgroup_fixedField Z] at hτ_EK
    have hsq1 : τ ^ 2 = 1 := by
      have := pow_card_eq_one' (G := Z) (x := (⟨τ, hτ_Z⟩ : Z))
      rw [(existsUnique_normal_card_eq_two_of_mulEquiv e).2.1] at this
      exact congrArg Subtype.val this
    exact hτ2_ne1 hsq1
  exact ⟨hs_rc, hτ_rc, hτ_ra⟩

private lemma dihedral_tower_hilbert_v {F : Type*} [Field F]
    (K : IntermediateField F (SeparableClosure F)) [FiniteDimensional F K] [IsGalois F K]
    (e : Gal(K/F) ≃* DihedralGroup 4) {M : IntermediateField F (SeparableClosure F)}
    (hMK : M ≤ K) {c₀ : Fˣ} {r_c : SeparableClosure F}
    (hrc : r_c ^ 2 = algebraMap F (SeparableClosure F) c₀)
    (hL_eq : IntermediateField.lift
      (IntermediateField.fixedField (dihedralCyclicSubgroup Gal(K/F) ⟨e⟩)) = F⟮r_c⟯)
    {s τ : Gal(K/F)}
    (hτ2_Z : τ ^ 2 ∈ Subgroup.center Gal(K/F)) (hτ2_ord : orderOf (τ ^ 2) = 2)
    (hZ_eq : Subgroup.zpowers (τ ^ 2) = Subgroup.center Gal(K/F)) (hsτ : s * τ = τ * τ ^ 2 * s)
    {u : K} {a_M : (IntermediateField.restrict hMK)ˣ}
    (hu_sq : u ^ 2 = ((a_M : IntermediateField.restrict hMK) : K))
    (hτ2_u : (τ ^ 2) u = -u) (hs_u : s u = u)
    (hZs_eq_HM : Subgroup.center Gal(K/F) ⊔ Subgroup.zpowers s =
      (IntermediateField.restrict hMK).fixingSubgroup)
    (hrcK : r_c ∈ K)
    (hs_rc : s ⟨r_c, hrcK⟩ = -⟨r_c, hrcK⟩) (hτ_rc : τ ⟨r_c, hrcK⟩ = ⟨r_c, hrcK⟩) :
    ∃ v : K, v ∈ IntermediateField.restrict hMK ∧ v ≠ 0 ∧ τ v = -v ∧
      ((a_M : IntermediateField.restrict hMK) : K) *
        τ ((a_M : IntermediateField.restrict hMK) : K) =
        v ^ 2 * algebraMap F K c₀ := by
  let Z : Subgroup Gal(K/F) := Subgroup.center Gal(K/F)
  let C : Subgroup Gal(K/F) := dihedralCyclicSubgroup Gal(K/F) ⟨e⟩
  let E_K : IntermediateField F K := IntermediateField.fixedField Z
  let L_K : IntermediateField F K := IntermediateField.fixedField C
  let M_K : IntermediateField F K := IntermediateField.restrict hMK
  let H_M : Subgroup Gal(K/F) := M_K.fixingSubgroup
  have hZC : Z ≤ C := center_le_dihedralCyclicSubgroup ⟨e⟩
  have hτ_comm : τ ^ 2 * τ = τ * τ ^ 2 := by group
  have hu_ne0 : u ≠ 0 := fun h0 ↦ a_M.ne_zero (Subtype.ext <| by
    have h1 := hu_sq; rw [h0, zero_pow two_ne_zero] at h1; exact h1.symm)
  let r_cK : K := ⟨r_c, hrcK⟩
  have hrcK_sq : r_cK ^ 2 = algebraMap F K c₀ := Subtype.ext hrc
  have hrcK_mem_LK : r_cK ∈ L_K := by
    have hLK : IntermediateField.lift L_K ≤ K := IntermediateField.lift_le L_K
    have hL_K_eq : IntermediateField.restrict hLK = L_K :=
      IntermediateField.lift_injective K (IntermediateField.lift_restrict hLK)
    rw [← hL_K_eq, IntermediateField.mem_restrict, hL_eq]
    exact IntermediateField.mem_adjoin_simple_self F r_c
  let γ : K := τ u / u
  have hγ_ne0 : γ ≠ 0 := div_ne_zero (τ.map_ne_zero_iff.mpr hu_ne0) hu_ne0
  have hτ2_τu : (τ ^ 2) (τ u) = -τ u := by
    rw [← AlgEquiv.mul_apply, hτ_comm, AlgEquiv.mul_apply, hτ2_u, map_neg]
  have hτ2_γ : (τ ^ 2) γ = γ := by
    change (τ ^ 2) (τ u / u) = τ u / u; rw [map_div₀, hτ2_τu, hτ2_u, neg_div_neg_eq]
  have hγ_EK : γ ∈ E_K := by
    change γ ∈ IntermediateField.fixedField Z
    dsimp only [Z]; rw [← hZ_eq]
    rintro ⟨g, hg⟩
    rcases (Subgroup.mem_zpowers_iff_of_orderOf_eq_two hτ2_ord).mp hg with rfl | rfl
    · simp
    · exact hτ2_γ
  have hs_γ : s γ = -γ := by
    have h1 : s (τ u) = -τ u := by
      rw [← AlgEquiv.mul_apply, hsτ, AlgEquiv.mul_apply, AlgEquiv.mul_apply, hs_u, hτ2_u, map_neg]
    change s (τ u / u) = -(τ u / u); rw [map_div₀, h1, hs_u, neg_div]
  let w : K := γ / r_cK
  have hrcK_ne0 : r_cK ≠ 0 := fun h0 ↦ c₀.ne_zero <| FaithfulSMul.algebraMap_injective F K
    (by simpa [h0] using hrcK_sq.symm)
  have hw_MK : w ∈ M_K := by
    obtain ⟨Sfix, hSfix⟩ := subgroup_fix_element_le (G := Gal(K/F)) w
    have hle : H_M ≤ Sfix := by
      dsimp only [H_M, M_K]; rw [← hZs_eq_HM]
      refine sup_le ?_ (Subgroup.zpowers_le.mpr <| (hSfix s).mpr <| by
        change s (γ / r_cK) = γ / r_cK; rw [map_div₀, hs_γ, hs_rc, neg_div_neg_eq])
      rw [← hZ_eq, Subgroup.zpowers_le, hSfix]
      exact (E_K.div_mem hγ_EK ((IntermediateField.fixedField_antitone hZC) hrcK_mem_LK))
        ⟨τ ^ 2, hτ2_Z⟩
    rw [← IsGalois.fixedField_fixingSubgroup M_K]
    exact fun ⟨g, hg⟩ ↦ (hSfix g).mp (hle hg)
  have hτ_γ_mul_γ : τ γ * γ = -1 := by
    have hτu_ne0 : τ u ≠ 0 := τ.map_ne_zero_iff.mpr hu_ne0
    have hττu : τ (τ u) = -u := by rw [← AlgEquiv.mul_apply, ← sq, hτ2_u]
    dsimp only [γ]; rw [map_div₀, hττu]; field_simp [hτu_ne0, hu_ne0]
  have hτw_mul_w : τ w * w = -(algebraMap F K c₀)⁻¹ := by
    calc τ w * w = (τ γ * γ) / (r_cK ^ 2) := by dsimp only [w]; rw [map_div₀, hτ_rc]; ring
      _ = -(algebraMap F K c₀)⁻¹ := by rw [hτ_γ_mul_γ, hrcK_sq, neg_div, one_div]
  have ha_MK_ne0 : ((a_M : M_K) : K) ≠ 0 := fun h0 ↦ a_M.ne_zero (Subtype.ext h0)
  have hτ_aM : τ ((a_M : M_K) : K) = ((a_M : M_K) : K) * w ^ 2 * algebraMap F K c₀ := by
    have hγ_sq : γ ^ 2 = τ ((a_M : M_K) : K) / ((a_M : M_K) : K) := by
      dsimp only [γ]; rw [div_pow, ← map_pow, hu_sq]
    have hw_sq : γ ^ 2 = w ^ 2 * algebraMap F K c₀ := by
      calc γ ^ 2 = (w * r_cK) ^ 2 := by dsimp only [w]; rw [div_mul_cancel₀ _ hrcK_ne0]
        _ = w ^ 2 * algebraMap F K c₀ := by rw [mul_pow, hrcK_sq]
    rw [hw_sq, eq_div_iff ha_MK_ne0] at hγ_sq; linear_combination -hγ_sq
  let v : K := w * ((a_M : M_K) : K)
  have hv_ne0 : v ≠ 0 := mul_ne_zero (div_ne_zero hγ_ne0 hrcK_ne0) ha_MK_ne0
  have hτ_v : τ v = -v := mul_right_cancel₀ hv_ne0 <| by
    have hc₀_ne0 : algebraMap F K (c₀ : F) ≠ 0 := (map_ne_zero _).mpr c₀.ne_zero
    calc τ v * v = (τ w * w) * (τ ((a_M : M_K) : K) * ((a_M : M_K) : K)) := by
          dsimp only [v]; rw [map_mul]; ring
      _ = -v ^ 2 := by rw [hτw_mul_w, hτ_aM]; dsimp only [v]; field_simp [hc₀_ne0]
      _ = (-v) * v := by ring
  refine ⟨v, M_K.mul_mem hw_MK a_M.1.2, hv_ne0, hτ_v, ?_⟩
  rw [hτ_aM]; dsimp only [v]; ring

private lemma dihedral_tower_hilbert_relation {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (K : IntermediateField F (SeparableClosure F)) [FiniteDimensional F K] [IsGalois F K]
    (e : Gal(K/F) ≃* DihedralGroup 4) {M : IntermediateField F (SeparableClosure F)}
    (hMK : M ≤ K) (hM_fin : Module.finrank F M = 2)
    {a₀ c₀ : Fˣ} {r_a r_c : SeparableClosure F}
    (hra : r_a ^ 2 = algebraMap F (SeparableClosure F) a₀)
    (hrc : r_c ^ 2 = algebraMap F (SeparableClosure F) c₀)
    (hM_eq : M = F⟮r_a⟯)
    (hL_eq : IntermediateField.lift
      (IntermediateField.fixedField (dihedralCyclicSubgroup Gal(K/F) ⟨e⟩)) = F⟮r_c⟯)
    {s τ : Gal(K/F)}
    (hτ2_Z : τ ^ 2 ∈ Subgroup.center Gal(K/F)) (hτ2_ord : orderOf (τ ^ 2) = 2)
    (hZ_eq : Subgroup.zpowers (τ ^ 2) = Subgroup.center Gal(K/F)) (hsτ : s * τ = τ * τ ^ 2 * s)
    {u : K} {a_M : (IntermediateField.restrict hMK)ˣ}
    (hu_sq : u ^ 2 = ((a_M : IntermediateField.restrict hMK) : K))
    (hτ2_u : (τ ^ 2) u = -u) (hs_u : s u = u)
    (hZs_eq_HM : Subgroup.center Gal(K/F) ⊔ Subgroup.zpowers s =
      (IntermediateField.restrict hMK).fixingSubgroup)
    (hrcK : r_c ∈ K) (hraK : r_a ∈ K)
    (hs_rc : s ⟨r_c, hrcK⟩ = -⟨r_c, hrcK⟩) (hτ_rc : τ ⟨r_c, hrcK⟩ = ⟨r_c, hrcK⟩)
    (hτ_ra : τ ⟨r_a, hraK⟩ = -⟨r_a, hraK⟩) :
    ∃ (α : Mˣ) (t : Fˣ),
      u ^ 2 = IntermediateField.inclusion hMK (α : M) ∧
      Algebra.norm F (α : M) = (a₀ : F) * c₀ * t ^ 2 := by
  let M_K : IntermediateField F K := IntermediateField.restrict hMK
  let H_M : Subgroup Gal(K/F) := M_K.fixingSubgroup
  have hMK_fin : Module.finrank F M_K = 2 := by
    rw [← (IntermediateField.restrictAlgEquiv hMK).toLinearEquiv.finrank_eq]; exact hM_fin
  have hH_M_idx : H_M.index = 2 := by
    rw [← IntermediateField.finrank_eq_fixingSubgroup_index K M_K, hMK_fin]
  obtain ⟨v, hv_MK, hv_ne0, hτ_v, hprod_aM_v⟩ :=
    dihedral_tower_hilbert_v K e hMK hrc hL_eq hτ2_Z hτ2_ord hZ_eq hsτ hu_sq hτ2_u hs_u
      hZs_eq_HM hrcK hs_rc hτ_rc
  let r_aK : K := ⟨r_a, hraK⟩
  have hraK_sq : r_aK ^ 2 = algebraMap F K a₀ := Subtype.ext hra
  have hra_M : r_a ∈ M := by rw [hM_eq]; exact IntermediateField.mem_adjoin_simple_self F r_a
  have hraK_mem_MK : r_aK ∈ M_K := by rw [IntermediateField.mem_restrict]; exact hra_M
  let t_K : K := v / r_aK
  have hraK_ne0 : r_aK ≠ 0 := fun h0 ↦ a₀.ne_zero <| FaithfulSMul.algebraMap_injective F K
    (by simpa [h0] using hraK_sq.symm)
  have h2K : (2 : K) ≠ 0 := fun h ↦ h2 ((algebraMap F K).injective (by
    rw [map_ofNat, map_zero]; exact h))
  have ht_bot : t_K ∈ (⊥ : IntermediateField F K) := by
    obtain ⟨Sfix, hSfix⟩ := subgroup_fix_element_le (G := Gal(K/F)) t_K
    have hτ_not_HM : τ ∉ H_M := fun hmem ↦ by
      have hfix_a : τ r_aK = r_aK := hmem ⟨r_aK, hraK_mem_MK⟩
      rw [hτ_ra] at hfix_a
      have h2ra : (2 : K) * r_aK = 0 := by linear_combination -hfix_a
      exact hraK_ne0 ((mul_eq_zero.mp h2ra).resolve_left h2K)
    have hsup_top : H_M ⊔ Subgroup.zpowers τ = ⊤ := by
      have hdvd : (H_M ⊔ Subgroup.zpowers τ).index ∣ H_M.index :=
        Subgroup.index_dvd_of_le le_sup_left
      rw [hH_M_idx] at hdvd
      refine Subgroup.index_eq_one.mp <| (Nat.dvd_prime Nat.prime_two).mp hdvd |>.resolve_right
        fun h2' ↦ ?_
      have hmul := Subgroup.relIndex_mul_index (le_sup_left : H_M ≤ H_M ⊔ Subgroup.zpowers τ)
      rw [hH_M_idx, h2'] at hmul
      have hrel1 : H_M.relIndex (H_M ⊔ Subgroup.zpowers τ) = 1 := by omega
      have hlt := lt_of_le_of_ne (le_sup_left : H_M ≤ H_M ⊔ Subgroup.zpowers τ) fun heq ↦
        hτ_not_HM (heq ▸ Subgroup.mem_sup_right (Subgroup.mem_zpowers τ))
      exact hlt.ne' (le_antisymm (Subgroup.relIndex_eq_one.mp hrel1) le_sup_left)
    have hle_Sfix : (⊤ : Subgroup Gal(K/F)) ≤ Sfix := by
      rw [← hsup_top]
      exact sup_le (fun σ hσ ↦ (hSfix σ).mpr (hσ ⟨t_K, M_K.div_mem hv_MK hraK_mem_MK⟩))
        (Subgroup.zpowers_le.mpr <| (hSfix τ).mpr <| by
          change τ (v / r_aK) = v / r_aK; rw [map_div₀, hτ_v, hτ_ra, neg_div_neg_eq])
    rw [← IsGalois.fixedField_top (F := F) (E := K)]
    exact fun ⟨g, _⟩ ↦ (hSfix g).mp (hle_Sfix (Subgroup.mem_top g))
  rw [IntermediateField.mem_bot] at ht_bot
  obtain ⟨t₀, ht₀⟩ := ht_bot
  let t : Fˣ := Units.mk0 t₀ fun h0 ↦
    (div_ne_zero hv_ne0 hraK_ne0) (by change t_K = 0; rw [← ht₀, h0, map_zero])
  have hv_sq : v ^ 2 = algebraMap F K (t ^ 2 * a₀ : Fˣ) := by
    have hv_eq : v = algebraMap F K t₀ * r_aK := by rw [ht₀]; simp [t_K, div_mul_cancel₀ _ hraK_ne0]
    rw [hv_eq, mul_pow, hraK_sq, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_mk0,
      map_mul, map_pow]
  have hprod_aM : ((a_M : M_K) : K) * τ ((a_M : M_K) : K) =
      algebraMap F K ((a₀ : F) * c₀ * t ^ 2) := by
    calc ((a_M : M_K) : K) * τ ((a_M : M_K) : K)
        = v ^ 2 * algebraMap F K c₀ := hprod_aM_v
      _ = algebraMap F K ((a₀ : F) * c₀ * t ^ 2) := by
          rw [hv_sq]; simp only [Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow]; ring
  let α_M : M := ⟨((a_M : M_K) : K).1, (IntermediateField.mem_restrict hMK a_M.1.1).mp a_M.1.2⟩
  let α : Mˣ := Units.mk0 α_M fun h0 ↦
    a_M.ne_zero (Subtype.ext (Subtype.ext (congrArg (Subtype.val : M → SeparableClosure F) h0)))
  have hα_coe : ((α : M) : SeparableClosure F) = ((a_M : M_K) : K) := rfl
  have _ : Algebra.IsQuadraticExtension F M := ⟨hM_fin⟩
  have _ : Normal F M := Algebra.IsQuadraticExtension.normal F M
  let σ_M : Gal(M/F) := (IntermediateField.inclusion hMK).restrictNormalHom τ
  have hσ_M_ne1 : σ_M ≠ 1 := fun h1 ↦ by
    have hra_eq := ((IntermediateField.inclusion hMK).restrictNormalHom_commutes τ
      ⟨r_a, hra_M⟩).symm
    dsimp only [σ_M] at h1
    rw [h1, AlgEquiv.one_apply] at hra_eq
    change τ r_aK = r_aK at hra_eq; rw [hτ_ra] at hra_eq
    have h2ra : (2 : K) * r_aK = 0 := by linear_combination -hra_eq
    exact hraK_ne0 ((mul_eq_zero.mp h2ra).resolve_left h2K)
  have hα_incl : IntermediateField.inclusion hMK (α : M) = ((a_M : M_K) : K) :=
    Subtype.ext hα_coe
  have hnorm_K :
      algebraMap F K (Algebra.norm F (α : M)) = algebraMap F K ((a₀ : F) * c₀ * t ^ 2) := by
    have hincl : IntermediateField.inclusion hMK (algebraMap F M (Algebra.norm F (α : M))) =
        algebraMap F K (Algebra.norm F (α : M)) := AlgHom.commutes _ _
    rw [← hincl, Algebra.IsQuadraticExtension.algebraMap_norm_eq_mul F M hσ_M_ne1 (α : M),
      map_mul, hα_incl, AlgHom.restrictNormalHom_commutes, hα_incl, hprod_aM]
  exact ⟨α, t, hu_sq.trans hα_incl.symm, FaithfulSMul.algebraMap_injective F K hnorm_K⟩

/-- Given a `D₈`-Galois extension `K / F` containing `L = F(√c₀)` (the cyclic fixed field) and
`M = F(√a₀) ⊆ E = K^{Z(D₈)}` with `M ≠ L`, there exist `u ∈ K \ E`, `α ∈ Mˣ`, and `t ∈ Fˣ`
satisfying `u² = α` and `N_{M/F}(α) = a₀ * c₀ * t²`. -/
theorem dihedral_tower_norm_eq {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (K : IntermediateField F (SeparableClosure F)) [FiniteDimensional F K] [IsGalois F K]
    (e : Gal(K/F) ≃* DihedralGroup 4) {M : IntermediateField F (SeparableClosure F)}
    (hMK : M ≤ K)
    (hME : M ≤ IntermediateField.lift (IntermediateField.fixedField (Subgroup.center Gal(K/F))))
    (hM_fin : Module.finrank F M = 2)
    (hML_ne : M ≠ IntermediateField.lift
      (IntermediateField.fixedField (dihedralCyclicSubgroup Gal(K/F) ⟨e⟩)))
    {a₀ c₀ : Fˣ} {r_a r_c : SeparableClosure F}
    (hra : r_a ^ 2 = algebraMap F (SeparableClosure F) a₀)
    (hrc : r_c ^ 2 = algebraMap F (SeparableClosure F) c₀)
    (hM_eq : M = F⟮r_a⟯)
    (hL_eq : IntermediateField.lift
      (IntermediateField.fixedField (dihedralCyclicSubgroup Gal(K/F) ⟨e⟩)) = F⟮r_c⟯) :
    ∃ (u : K) (α : Mˣ) (t : Fˣ),
      (u : SeparableClosure F) ∉
        IntermediateField.lift (IntermediateField.fixedField (Subgroup.center Gal(K/F))) ∧
      (u : SeparableClosure F) ^ 2 = ((α : M) : SeparableClosure F) ∧
      Algebra.norm F (α : M) = (a₀ : F) * c₀ * t ^ 2 := by
  classical
  let Z : Subgroup Gal(K/F) := Subgroup.center Gal(K/F)
  let C : Subgroup Gal(K/F) := dihedralCyclicSubgroup Gal(K/F) ⟨e⟩
  let E_K : IntermediateField F K := IntermediateField.fixedField Z
  let L_K : IntermediateField F K := IntermediateField.fixedField C
  let M_K : IntermediateField F K := IntermediateField.restrict hMK
  have hMK_fin : Module.finrank F M_K = 2 := by
    rw [← (IntermediateField.restrictAlgEquiv hMK).toLinearEquiv.finrank_eq]; exact hM_fin
  have hH_M_idx : M_K.fixingSubgroup.index = 2 := by
    rw [← IntermediateField.finrank_eq_fixingSubgroup_index K M_K, hMK_fin]
  have hH_M_ne_C : M_K.fixingSubgroup ≠ C := fun heq ↦ hML_ne <| by
    have hfix : M_K = L_K := by
      rw [← IsGalois.fixedField_fixingSubgroup M_K, heq]
    simpa only [M_K, IntermediateField.lift_restrict] using
      congrArg (IntermediateField.lift (F := K)) hfix
  obtain ⟨s, τ, hsH, hτC, hs_sq, hs_ne1, hs_notC, hτ2_ne1, hτ2_Z, hτ2_ord, hZ_eq, hsτ⟩ :=
    exists_dihedral_gens_of_index_two e hH_M_idx hH_M_ne_C
  obtain ⟨u, a_M, hu_notE, hu_sq, hτ2_u, hs_u, hZs_eq_HM⟩ := dihedral_tower_quad_element h2 K e
    hMK hME hM_fin hsH hs_sq hs_ne1 hs_notC hτ2_Z hτ2_ord hZ_eq
  have hLE : IntermediateField.lift L_K ≤ IntermediateField.lift E_K :=
    IntermediateField.lift_le_lift_iff.mpr
      (IntermediateField.fixedField_antitone (center_le_dihedralCyclicSubgroup ⟨e⟩))
  have hrcK : r_c ∈ K := (hLE.trans (IntermediateField.lift_le E_K))
    (hL_eq ▸ IntermediateField.mem_adjoin_simple_self F r_c)
  have hraK : r_a ∈ K := hMK (hM_eq ▸ IntermediateField.mem_adjoin_simple_self F r_a)
  obtain ⟨hs_rc, hτ_rc, hτ_ra⟩ := dihedral_tower_generator_signs K e hMK hME hM_fin hML_ne hra hrc
    hM_eq hL_eq hsH hτC hs_notC hτ2_ne1 hrcK hraK
  obtain ⟨α, t, hu2, hnorm⟩ := dihedral_tower_hilbert_relation h2 K e hMK hM_fin hra hrc hM_eq
    hL_eq hτ2_Z hτ2_ord hZ_eq hsτ hu_sq hτ2_u hs_u hZs_eq_HM hrcK hraK hs_rc hτ_rc hτ_ra
  refine ⟨u, α, t, fun hm ↦ hu_notE ((IntermediateField.mem_lift u).mp hm), ?_, hnorm⟩
  simpa using congrArg (Subtype.val : K → SeparableClosure F) hu2

/-- The fixed field of the center of `Gal(K / F)` for a `DihedralGroup 4`-Galois extension `K / F`
(and `⊥` otherwise). -/
def dihedralCenterSubfield {F : Type*} [Field F]
    (K : IntermediateField F (SeparableClosure F)) :
    IntermediateField F (SeparableClosure F) :=
  let _ := Classical.propDecidable (K ∈ galoisExtensionSet F (DihedralGroup 4))
  if hK : K ∈ galoisExtensionSet F (DihedralGroup 4) then
    let _ : IsGalois F K := hK.1
    IntermediateField.lift (IntermediateField.fixedField (Subgroup.center Gal(K/F)))
  else ⊥

/-- The fixed field of the canonical cyclic subgroup of order `4` in `Gal(K / F)` for a
`DihedralGroup 4`-Galois extension `K / F` (and `⊥` otherwise). -/
def dihedralCyclicFixedField {F : Type*} [Field F]
    (K : IntermediateField F (SeparableClosure F)) :
    IntermediateField F (SeparableClosure F) :=
  let _ := Classical.propDecidable (K ∈ galoisExtensionSet F (DihedralGroup 4))
  if hK : K ∈ galoisExtensionSet F (DihedralGroup 4) then
    let _ : IsGalois F K := hK.1
    IntermediateField.lift (IntermediateField.fixedField (dihedralCyclicSubgroup Gal(K/F) hK.2))
  else ⊥

/-- Explicit formula for `dihedralCenterSubfield K` when
`K ∈ galoisExtensionSet F (DihedralGroup 4)`. -/
theorem dihedralCenterSubfield_eq {F : Type*} [Field F]
    {K : IntermediateField F (SeparableClosure F)}
    (hK : K ∈ galoisExtensionSet F (DihedralGroup 4)) :
    let _ : IsGalois F K := hK.1
    dihedralCenterSubfield K =
      IntermediateField.lift (IntermediateField.fixedField (Subgroup.center Gal(K/F))) := by
  classical
  dsimp [dihedralCenterSubfield]; split_ifs with h'
  · rfl
  · exact absurd hK h'

/-- Explicit formula for `dihedralCyclicFixedField K` when
`K ∈ galoisExtensionSet F (DihedralGroup 4)`. -/
theorem dihedralCyclicFixedField_eq {F : Type*} [Field F]
    {K : IntermediateField F (SeparableClosure F)}
    (hK : K ∈ galoisExtensionSet F (DihedralGroup 4)) :
    let _ : IsGalois F K := hK.1
    dihedralCyclicFixedField K = IntermediateField.lift
      (IntermediateField.fixedField (dihedralCyclicSubgroup Gal(K/F) hK.2)) := by
  classical
  dsimp [dihedralCyclicFixedField]; split_ifs with h'
  · rfl
  · exact absurd hK h'

/-- Structural invariants of `E = dihedralCenterSubfield K` and
`L = dihedralCyclicFixedField K` for a `DihedralGroup 4`-Galois extension `K / F`. -/
theorem dihedralCenterSubfield_props {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    {K : IntermediateField F (SeparableClosure F)}
    (hK : K ∈ galoisExtensionSet F (DihedralGroup 4)) :
    let E := dihedralCenterSubfield K
    let L := dihedralCyclicFixedField K
    E ≤ K ∧ L ≤ E ∧ IsGalois F E ∧ IsKleinFour Gal(E/F) ∧
      Module.finrank F E = 4 ∧ Module.finrank F L = 2 ∧
      Module.finrank (ZMod 2) (submoduleOfField F h2 E) = 2 := by
  classical
  have _ : FiniteDimensional F K := finiteDimensional_of_mem_galoisExtensionSet hK
  have _ : IsGalois F K := hK.1
  obtain ⟨e⟩ := hK.2
  let Z : Subgroup Gal(K/F) := Subgroup.center Gal(K/F)
  let C : Subgroup Gal(K/F) := dihedralCyclicSubgroup Gal(K/F) hK.2
  rw [dihedralCenterSubfield_eq hK, dihedralCyclicFixedField_eq hK]
  let E_K := IntermediateField.fixedField Z
  let L_K := IntermediateField.fixedField C
  let E := IntermediateField.lift E_K
  let L := IntermediateField.lift L_K
  have hEK : E ≤ K := IntermediateField.lift_le E_K
  have hLE : L ≤ E := IntermediateField.lift_le_lift_iff.mpr
    (IntermediateField.fixedField_antitone (center_le_dihedralCyclicSubgroup hK.2))
  have _ : Z.Normal := inferInstance
  have hgal_EK : IsGalois F E_K := IsGalois.of_fixedField_normal_subgroup Z
  have hgal_E : IsGalois F E := IsGalois.of_algEquiv (IntermediateField.liftAlgEquiv E_K)
  have heGal : Gal(E/F) ≃* DihedralGroup 4 ⧸ Subgroup.center (DihedralGroup 4) :=
    (AlgEquiv.autCongr (IntermediateField.liftAlgEquiv E_K).symm).trans
      ((IsGalois.normalAutEquivQuotient Z).symm.trans
        (QuotientGroup.congr Z (Subgroup.center (DihedralGroup 4)) e (map_center_mulEquiv e)))
  have hklein : IsKleinFour Gal(E/F) := by
    have _ := isKleinFour_dihedralFour_quotient_center
    exact MulEquiv.isKleinFour heGal.symm
  have _ : FiniteDimensional F E :=
    Module.Finite.equiv (IntermediateField.liftAlgEquiv E_K).toLinearEquiv
  have hE_fin : Module.finrank F E = 4 := by
    rw [← IsGalois.card_aut_eq_finrank, hklein.card_four]
  have hL_fin : Module.finrank F L = 2 := by
    rw [← (IntermediateField.liftAlgEquiv L_K).toLinearEquiv.finrank_eq,
      IntermediateField.finrank_eq_fixingSubgroup_index,
      IntermediateField.fixingSubgroup_fixedField]
    exact index_dihedralCyclicSubgroup hK.2
  let _ : IsKleinFour Gal(E/F) := hklein
  let L_E := IntermediateField.restrict hLE
  have hLE_fin : Module.finrank F L_E = 2 := by
    rw [← (IntermediateField.restrictAlgEquiv hLE).toLinearEquiv.finrank_eq]; exact hL_fin
  have hfix_card : Nat.card L_E.fixingSubgroup = 2 := by
    have hmul := L_E.fixingSubgroup.index_mul_card
    rw [← IntermediateField.finrank_eq_fixingSubgroup_index, hLE_fin, hklein.card_four] at hmul
    omega
  obtain ⟨g, hg⟩ : ∃ g : Gal(E/F), g ∉ L_E.fixingSubgroup := by
    by_contra! hall
    have htop : L_E.fixingSubgroup = ⊤ := eq_top_iff.mpr fun x _ ↦ hall x
    have hcard := congrArg (fun S : Subgroup Gal(E/F) ↦ Nat.card S) htop
    rw [hfix_card, Subgroup.card_top, hklein.card_four] at hcard; omega
  have hg_ord : orderOf g = 2 := orderOf_eq_prime
    (by have h1 := Monoid.pow_exponent_eq_one g; rwa [hklein.exponent_two] at h1)
    (fun h1 ↦ hg (h1 ▸ Subgroup.one_mem _))
  let M_E := IntermediateField.fixedField (Subgroup.zpowers g)
  let M := IntermediateField.lift M_E
  have hME : M ≤ E := IntermediateField.lift_le M_E
  have hM_fin : Module.finrank F M = 2 := by
    have hidx : (Subgroup.zpowers g).index = 2 := by
      have hmul := (Subgroup.zpowers g).index_mul_card
      rw [Nat.card_zpowers, hg_ord, hklein.card_four] at hmul; omega
    rw [← (IntermediateField.liftAlgEquiv M_E).toLinearEquiv.finrank_eq,
      IntermediateField.finrank_eq_fixingSubgroup_index,
      IntermediateField.fixingSubgroup_fixedField, hidx]
  have hML_ne : M ≠ L := fun hEq ↦ by
    have hEq' : M_E = L_E := IntermediateField.lift_injective E (by
      simpa only [M, L, L_E, IntermediateField.lift_restrict] using hEq)
    have hfix_eq : Subgroup.zpowers g = L_E.fixingSubgroup := by
      rw [← hEq', IntermediateField.fixingSubgroup_fixedField]
    exact hg (hfix_eq ▸ Subgroup.mem_zpowers g)
  obtain ⟨c, ⟨hc0, hqc⟩, -⟩ := existsUnique_squareClass_eq_of_finrank_eq_two h2 hL_fin
  obtain ⟨x₀, ⟨hx₀, hqx₀⟩, -⟩ := existsUnique_squareClass_eq_of_finrank_eq_two h2 hM_fin
  have hx₀c : x₀ ≠ c := fun hEq ↦ hML_ne (hqx₀.symm.trans (hEq ▸ hqc))
  let c₀ : Fˣ := Additive.toMul (Quotient.out c)
  let a₀ : Fˣ := Additive.toMul (Quotient.out x₀)
  obtain ⟨r_c, hrc⟩ := exists_sq_eq_sep_field F h2 (c₀ : F)
  obtain ⟨r_a, hra⟩ := exists_sq_eq_sep_field F h2 (a₀ : F)
  have hL_rc : L = F⟮r_c⟯ := by
    rw [← hqc, ← squareClass_toMul_out c, quadKummer_squareClass_eq_adjoin h2 hrc]
  have hM_ra : M = F⟮r_a⟯ := by
    rw [← hqx₀, ← squareClass_toMul_out x₀, quadKummer_squareClass_eq_adjoin h2 hra]
  have hc₀_nsq : ¬ IsSquare c₀ := fun hsq ↦ hc0 (by
    rw [← squareClass_toMul_out c, squareClass_eq_zero_iff]; exact hsq)
  have ha₀_nsq : ¬ IsSquare a₀ := fun hsq ↦ hx₀ (by
    rw [← squareClass_toMul_out x₀, squareClass_eq_zero_iff]; exact hsq)
  have hac : squareClass a₀ ≠ squareClass c₀ := by
    rwa [squareClass_toMul_out, squareClass_toMul_out]
  have hsup_eq_E : F⟮r_a⟯ ⊔ F⟮r_c⟯ = E := by
    have hrcM : r_c ∉ F⟮r_a⟯ := fun hmem ↦ hML_ne <| by
      have _ : FiniteDimensional F M := Module.finite_of_finrank_pos (by rw [hM_fin]; decide)
      exact (IntermediateField.eq_of_le_of_finrank_eq
        (by rw [hL_rc, hM_ra, IntermediateField.adjoin_simple_le_iff]; exact hmem)
        (by rw [hL_fin, hM_fin])).symm
    have hfin_sup : Module.finrank F ↥(F⟮r_a⟯ ⊔ F⟮r_c⟯) = 4 := by
      rw [IntermediateField.finrank_sup_adjoin_simple_eq_mul_two F⟮r_a⟯
        (by rw [hrc]; exact F⟮r_a⟯.algebraMap_mem (c₀ : F)) hrcM, ← hM_ra, hM_fin]
    exact IntermediateField.eq_of_le_of_finrank_eq (sup_le (hM_ra ▸ hME) (hL_rc ▸ hLE))
      (by rw [hfin_sup, hE_fin])
  have hdim_sub : Module.finrank (ZMod 2) (submoduleOfField F h2 E) = 2 := by
    rw [← hsup_eq_E, submoduleOfField_sup_quadKummer h2 ha₀_nsq hc₀_nsq hac hra hrc]
    exact finrank_span_pair_zmod_two
      (by rw [squareClass_toMul_out]; exact hx₀)
      (by rw [squareClass_toMul_out]; exact hc0) hac.symm
  exact ⟨hEK, hLE, hgal_E, hklein, hE_fin, hL_fin, hdim_sub⟩

/-- The `(c, W)` pair in `SquareClassGroup F × Submodule (ZMod 2) (SquareClassGroup F)` attached
to a `DihedralGroup 4`-Galois extension `K / F`. -/
def dihedralPair {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (K : IntermediateField F (SeparableClosure F)) :
    SquareClassGroup F × Submodule (ZMod 2) (SquareClassGroup F) :=
  let _ := Classical.propDecidable (K ∈ galoisExtensionSet F (DihedralGroup 4))
  if hK : K ∈ galoisExtensionSet F (DihedralGroup 4) then
    let hL_fin := (dihedralCenterSubfield_props h2 hK).2.2.2.2.2.1
    ((existsUnique_squareClass_eq_of_finrank_eq_two h2 hL_fin).choose,
      submoduleOfField F h2 (dihedralCenterSubfield K))
  else (0, ⊥)

/-- Characterization of `dihedralPair h2 K` when `K ∈ galoisExtensionSet F (DihedralGroup 4)`. -/
theorem dihedralPair_spec {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    {K : IntermediateField F (SeparableClosure F)}
    (hK : K ∈ galoisExtensionSet F (DihedralGroup 4)) :
    (dihedralPair h2 K).1 ≠ 0 ∧
      quadKummer F h2 (dihedralPair h2 K).1 = dihedralCyclicFixedField K ∧
      (dihedralPair h2 K).2 = submoduleOfField F h2 (dihedralCenterSubfield K) := by
  classical
  have hdef : dihedralPair h2 K =
      ((existsUnique_squareClass_eq_of_finrank_eq_two h2
          (dihedralCenterSubfield_props h2 hK).2.2.2.2.2.1).choose,
        submoduleOfField F h2 (dihedralCenterSubfield K)) := by
    dsimp [dihedralPair]; split_ifs with h'
    · rfl
    · exact absurd hK h'
  have hc := (existsUnique_squareClass_eq_of_finrank_eq_two h2
    (dihedralCenterSubfield_props h2 hK).2.2.2.2.2.1).choose_spec.1
  rw [hdef]; exact ⟨hc.1, hc.2, rfl⟩

/-- For any `DihedralGroup 4`-Galois extension `K / F` of a nonarchimedean local field with `2 ≠ 0`,
`dihedralPair h2 K` belongs to `admissiblePairs (hilbertSymbolForm F) (squareClass (-1 : Fˣ))`. -/
theorem dihedralPair_mem_admissiblePairs (F : Type*) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] [Invertible (2 : F)]
    {K : IntermediateField F (SeparableClosure F)}
    (hK : K ∈ galoisExtensionSet F (DihedralGroup 4)) :
    dihedralPair (two_ne_zero : (2 : F) ≠ 0) K ∈
      admissiblePairs (hilbertSymbolForm F) (squareClass (-1 : Fˣ)) := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have _ : FiniteDimensional F K := finiteDimensional_of_mem_galoisExtensionSet hK
  have _ : IsGalois F K := hK.1
  obtain ⟨e⟩ := hK.2
  obtain ⟨hc0, hqc, hW⟩ := dihedralPair_spec h2 hK
  obtain ⟨hEK, hLE, -, -, -, -, hW_dim⟩ := dihedralCenterSubfield_props h2 hK
  set c := (dihedralPair h2 K).1
  have hW_dim' : Module.finrank (ZMod 2) (dihedralPair h2 K).2 = 2 := by rw [hW]; exact hW_dim
  have hcW : c ∈ (dihedralPair h2 K).2 := by
    rw [hW, mem_submoduleOfField_iff, hqc]; exact hLE
  refine mem_admissiblePairs_iff.mpr ⟨hc0, hW_dim', hcW, fun x hxW ↦ ?_⟩
  by_cases hx0 : x = 0
  · subst hx0; simp
  by_cases hxc : x = c
  · subst hxc; dsimp only [c]; rw [map_add, hilbertSymbolForm_self_eq, zmod_two_add_self]
  let E := dihedralCenterSubfield K
  let L := dihedralCyclicFixedField K
  let M := quadKummer F h2 x
  have hE_def : E =
      IntermediateField.lift (IntermediateField.fixedField (Subgroup.center Gal(K/F))) :=
    dihedralCenterSubfield_eq hK
  have hL_def : L = IntermediateField.lift
      (IntermediateField.fixedField (dihedralCyclicSubgroup Gal(K/F) ⟨e⟩)) :=
    dihedralCyclicFixedField_eq hK
  have hME : M ≤ E := by rw [hW, mem_submoduleOfField_iff] at hxW; exact hxW
  have hM_fin : Module.finrank F M = 2 := finrank_quadKummer_of_ne_zero h2 hx0
  have hML_ne : M ≠ IntermediateField.lift
      (IntermediateField.fixedField (dihedralCyclicSubgroup Gal(K/F) ⟨e⟩)) := by
    rw [← hL_def]; dsimp only [L]; rw [← hqc]
    exact fun hEq ↦ hxc (quadKummer_injective h2 hEq)
  let c₀ : Fˣ := Additive.toMul (Quotient.out c)
  let a₀ : Fˣ := Additive.toMul (Quotient.out x)
  obtain ⟨r_c, hrc⟩ := exists_sq_eq_sep_field F h2 (c₀ : F)
  obtain ⟨r_a, hra⟩ := exists_sq_eq_sep_field F h2 (a₀ : F)
  have hM_eq : M = F⟮r_a⟯ := by
    change quadKummer F h2 x = F⟮r_a⟯
    rw [← squareClass_toMul_out x, quadKummer_squareClass_eq_adjoin h2 hra]
  have hL_eq : IntermediateField.lift
      (IntermediateField.fixedField (dihedralCyclicSubgroup Gal(K/F) ⟨e⟩)) = F⟮r_c⟯ := by
    rw [← hL_def]; dsimp only [L]
    rw [← hqc, ← squareClass_toMul_out c, quadKummer_squareClass_eq_adjoin h2 hrc]
  obtain ⟨_, α, t, -, -, hnorm⟩ := dihedral_tower_norm_eq h2 K e (hME.trans hEK) (hE_def ▸ hME)
    hM_fin hML_ne hra hrc hM_eq hL_eq
  have ha₀_nsq : ¬ IsSquare a₀ := fun hsq ↦ hx0 (by
    rw [← squareClass_toMul_out x, squareClass_eq_zero_iff]; exact hsq)
  have hra_M : r_a ∈ M := hM_eq ▸ IntermediateField.mem_adjoin_simple_self F r_a
  let r_aM : M := ⟨r_a, hra_M⟩
  have hraM_sq : r_aM ^ 2 = algebraMap F M (a₀ : F) := Subtype.ext (by simpa [r_aM] using hra)
  have hraM_notF : r_aM ∉ Set.range (algebraMap F M) := fun ⟨b, hb⟩ ↦ ha₀_nsq <| by
    have hb0 : b ≠ 0 := fun h0 ↦ a₀.ne_zero <| FaithfulSMul.algebraMap_injective F M
      (by simpa [h0, ← hb] using hraM_sq.symm)
    exact ⟨Units.mk0 b hb0, Units.ext <| FaithfulSMul.algebraMap_injective F M
      (by simpa [sq, ← hb] using hraM_sq.symm)⟩
  have _ : Algebra.IsQuadraticExtension F M := ⟨hM_fin⟩
  obtain ⟨q, p, hα_eq⟩ :=
    Algebra.IsQuadraticExtension.exists_eq_algebraMap_add_algebraMap_mul F M hraM_notF (α : M)
  have hnorm_pq : Algebra.norm F (α : M) = p ^ 2 - q ^ 2 * a₀ := by
    rw [hα_eq, Algebra.IsQuadraticExtension.norm_algebraMap_add_algebraMap_mul_of_sq_eq
      hraM_notF hraM_sq]
  have hsym : hilbertSymbol a₀ (a₀ * c₀) = 1 :=
    (hilbertSymbol_eq_one_iff _ _).mpr ⟨p / t, q / t, by
      have ht0 : (t : F) ≠ 0 := t.ne_zero
      calc ((a₀ * c₀ : Fˣ) : F) = ((a₀ : F) * c₀ * t ^ 2) / (t : F) ^ 2 := by
            simp only [Units.val_mul]; field_simp [ht0]
        _ = (p ^ 2 - q ^ 2 * a₀) / (t : F) ^ 2 := by rw [← hnorm, hnorm_pq]
        _ = (p / t) ^ 2 - a₀ * (q / t) ^ 2 := by field_simp [ht0]⟩
  rw [hilbertSymbol_self_mul] at hsym
  change hilbertSymbolForm F x (c + squareClass (-1)) = 0
  rw [← squareClass_toMul_out x, ← squareClass_toMul_out c, ← squareClass_mul,
    hilbertSymbolForm_eq_zero_iff, hilbertSymbolOnSquareClasses_squareClass]
  simpa [show c₀ * (-1 : Fˣ) = -c₀ by simp] using hsym

end ForwardMap

end Papers.arxiv_2207_06575

end
