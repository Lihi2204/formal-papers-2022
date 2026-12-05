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

public import PaperLib.Algebra.Field.FiniteUnion
public import Mathlib.Algebra.Polynomial.GroupRingAction
public import Mathlib.FieldTheory.Galois.Basic

import Mathlib.RingTheory.Polynomial.Basic

/-!
# Classification of Subgroups (`arXiv:2211.07508`, Section 4)

Formalizes Section 4 (*Classification of subgroups*) of Martin Brandenburg, *A simple proof of the
fundamental theorem of Galois theory* (`arXiv:2211.07508`) on canonical Mathlib carriers
`IntermediateField.fixedField` and `IntermediateField.fixingSubgroup`.

## Main declarations

- `Papers.«arxiv-2211.07508».coe_fixedField_eq_fixedPoints`,
  `Papers.«arxiv-2211.07508».le_fixingSubgroup_fixedField`: fixed-point characterization
  `(IntermediateField.fixedField H : Set L) = MulAction.fixedPoints H L` and trivial inclusion
  `H ≤ (IntermediateField.fixedField H).fixingSubgroup`.
- `Papers.«arxiv-2211.07508».equalizerSubfield`: the equalizer subfield `{ a : L | σ a = τ a }`
  of two `K`-automorphisms `σ, τ : L ≃ₐ[K] L`.
- `Papers.«arxiv-2211.07508».orbitProdPoly`: the `H`-invariant polynomial
  `∏ σ : H, (X - C (σ a)) ∈ L[X]` for a finite subgroup `H ≤ (L ≃ₐ[K] L)`.
- `Papers.«arxiv-2211.07508».fixingSubgroup_fixedField_of_finite`: for any field extension `L / K`
  (with no finite-dimensionality assumption) and any finite subgroup `H ≤ (L ≃ₐ[K] L)`,
  `(IntermediateField.fixedField H).fixingSubgroup = H`, proved directly via the orbit product
  polynomial and `Subfield.eq_top_of_iUnion_eq_univ`.

## Source correspondence

- `proof-galois-theorem.tex` (`arXiv:2211.07508v2`):
  - Section 4 definition of fixed field: modeled directly on Mathlib's canonical
    `IntermediateField.fixedField` (`IntermediateField.mem_fixedField_iff`) and
    `IntermediateField.fixingSubgroup` (`IntermediateField.mem_fixingSubgroup_iff`), with
    `coe_fixedField_eq_fixedPoints` and `le_fixingSubgroup_fixedField`.
  - `\label{subgroupclass}`: `equalizerSubfield`, `orbitProdPoly`,
    `fixingSubgroup_fixedField_of_finite`.
-/

public section

namespace Papers.arxiv_2211_07508

open Polynomial
open scoped IntermediateField

section FixedField

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- As a subset of `L`, `IntermediateField.fixedField H` coincides with the fixed points
`MulAction.fixedPoints H L` of the natural action of `H ≤ (L ≃ₐ[K] L)` on `L`. -/
theorem coe_fixedField_eq_fixedPoints (H : Subgroup (L ≃ₐ[K] L)) :
    (IntermediateField.fixedField H : Set L) = MulAction.fixedPoints H L := by
  ext a
  simp [IntermediateField.mem_fixedField_iff, MulAction.mem_fixedPoints]

/-- The trivial inclusion `H ≤ (IntermediateField.fixedField H).fixingSubgroup` for any subgroup
`H` of `L ≃ₐ[K] L`. -/
theorem le_fixingSubgroup_fixedField (H : Subgroup (L ≃ₐ[K] L)) :
    H ≤ (IntermediateField.fixedField H).fixingSubgroup := by
  intro σ hσ
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro a ha
  exact (IntermediateField.mem_fixedField_iff H a).mp ha σ hσ

/-- The equalizer subfield `{ a : L | σ a = τ a }` of two `K`-automorphisms `σ, τ : L ≃ₐ[K] L`. -/
def equalizerSubfield (σ τ : L ≃ₐ[K] L) : Subfield L :=
  RingHom.eqLocusField σ.toRingHom τ.toRingHom

theorem equalizerSubfield_def (σ τ : L ≃ₐ[K] L) :
    equalizerSubfield σ τ = RingHom.eqLocusField σ.toRingHom τ.toRingHom := by
  rfl

@[simp]
theorem mem_equalizerSubfield_iff {σ τ : L ≃ₐ[K] L} {a : L} :
    a ∈ equalizerSubfield σ τ ↔ σ a = τ a := by
  rfl

/-- The orbit product polynomial `∏ σ : H, (X - C (σ.1 a))` in `L[X]` for a finite subgroup `H`
of `L ≃ₐ[K] L` and `a : L`. -/
noncomputable def orbitProdPoly (H : Subgroup (L ≃ₐ[K] L)) [Finite H] (a : L) : L[X] :=
  let _ := Fintype.ofFinite H
  ∏ σ : H, (X - C (σ.1 a))

theorem orbitProdPoly_eval (H : Subgroup (L ≃ₐ[K] L)) [Finite H] (a x : L) :
    let _ := Fintype.ofFinite H
    (orbitProdPoly H a).eval x = ∏ σ : H, (x - σ.1 a) := by
  dsimp only [orbitProdPoly]
  rw [Polynomial.eval_prod]
  simp [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]

/-- Every coefficient of `orbitProdPoly H a` lies in `IntermediateField.fixedField H` because
`H` acts by permuting the linear factors `X - C (σ a)`. -/
theorem orbitProdPoly_coeff_mem_fixedField (H : Subgroup (L ≃ₐ[K] L)) [Finite H] (a : L)
    (n : ℕ) : (orbitProdPoly H a).coeff n ∈ IntermediateField.fixedField H := by
  classical
  let _ := Fintype.ofFinite H
  rw [IntermediateField.mem_fixedField_iff]
  intro τ hτ
  let τ' : H := ⟨τ, hτ⟩
  have hmap : (orbitProdPoly H a).map τ.toRingHom = orbitProdPoly H a := by
    unfold orbitProdPoly
    rw [Polynomial.map_prod]
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    refine Fintype.prod_equiv (Equiv.mulLeft τ') _ _ fun σ ↦ ?_
    change X - C (τ (σ.1 a)) = X - C ((τ * σ.1) a)
    rfl
  have hcoeff := congrArg (fun p : L[X] ↦ p.coeff n) hmap
  simpa [Polynomial.coeff_map] using hcoeff

/-- For any field extension `L / K` (not necessarily finite) and any finite subgroup
`H ≤ (L ≃ₐ[K] L)`, the fixing subgroup of `IntermediateField.fixedField H` equals `H`.

Proved directly via the `H`-invariant polynomial `p = ∏ σ : H, (X - C (σ a))`: any
`τ ∈ (IntermediateField.fixedField H).fixingSubgroup` fixes `p`, so `τ a` is a root of `p` and
hence `a ∈ equalizerSubfield σ τ` for some `σ ∈ H`; finite-union avoidance for proper subfields
(`Subfield.eq_top_of_iUnion_eq_univ`) forces `equalizerSubfield σ τ = ⊤`, i.e. `τ = σ ∈ H`. -/
theorem fixingSubgroup_fixedField_of_finite (H : Subgroup (L ≃ₐ[K] L)) [Finite H] :
    (IntermediateField.fixedField H).fixingSubgroup = H := by
  refine le_antisymm (fun τ hτ ↦ ?_) (le_fixingSubgroup_fixedField H)
  let _ := Fintype.ofFinite H
  have hcov : (⋃ σ : H, (equalizerSubfield σ.1 τ : Set L)) = Set.univ := by
    refine Set.eq_univ_iff_forall.mpr fun a ↦ Set.mem_iUnion.mpr ?_
    let p : L[X] := orbitProdPoly H a
    have hp_map : p.map τ.toRingHom = p := by
      ext n
      rw [Polynomial.coeff_map]
      exact (IntermediateField.mem_fixingSubgroup_iff _ τ).mp hτ ((orbitProdPoly H a).coeff n)
        (orbitProdPoly_coeff_mem_fixedField H a n)
    have hpa : p.eval a = 0 := by
      rw [orbitProdPoly_eval]
      exact Finset.prod_eq_zero (Finset.mem_univ (1 : H)) (by simp)
    have hpτa : p.eval (τ a) = 0 := by
      have h1 : (p.map τ.toRingHom).eval (τ a) = τ (p.eval a) := by
        rw [Polynomial.eval_map]
        exact Polynomial.eval₂_hom τ.toRingHom a
      rw [hp_map, hpa, map_zero] at h1
      exact h1
    have hprod : (∏ σ : H, (τ a - σ.1 a)) = 0 := by
      rwa [orbitProdPoly_eval] at hpτa
    obtain ⟨σ, -, hσa⟩ := Finset.prod_eq_zero_iff.mp hprod
    exact ⟨σ, (sub_eq_zero.mp hσa).symm⟩
  obtain ⟨σ, htop⟩ := Subfield.eq_top_of_iUnion_eq_univ hcov
  have heq : τ = σ.1 := AlgEquiv.ext fun a ↦ by
    have ha : a ∈ equalizerSubfield σ.1 τ := htop ▸ Subfield.mem_top a
    exact (mem_equalizerSubfield_iff.mp ha).symm
  exact heq ▸ σ.2

end FixedField

end Papers.arxiv_2211_07508
