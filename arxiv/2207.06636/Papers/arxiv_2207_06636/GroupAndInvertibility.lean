module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre-Olivier Parisé, "Involutions of
   Bicomplex Numbers", arXiv:2207.06636, https://arxiv.org/abs/2207.06636. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_06636.Classification
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.Data.List.TFAE

import Mathlib.SetTheory.Cardinal.Finite

/-!
# Group Structure of Bicomplex $n$-Involutions and Invertibility

Formalizes the group structure of the eight bicomplex conjugates and pseudo-conjugates, its
isomorphism with the dihedral group $D_8$, its subgroup lattice, and the norm-product
characterizations of bicomplex invertibility and multiplicative inverses:

- The subgroup `bicompConjGroup : Subgroup (Bicomplex ≃ₐ[ℝ] Bicomplex)` of order `8`
  (`bicompConjGroup_eq_top`, `card_bicompConjGroup`), with elements `g₀..g₇` (`g₀_eq_one`,
  `gList_nodup`).
- Non-closure of the six involutions under composition (`conj1_comp_conj4_eq_pseudoConj6`,
  `conjugates_not_closed_under_comp`), the complete `8 × 8` Cayley table (`g₀_mul_g₀`..`g₇_mul_g₇`),
  and noncommutativity (`bicompConjGroup_noncommutative`).
- Explicit group isomorphism `rhoEquiv : bicompConjGroup ≃* DihedralGroup 4`
  (`bicompConjGroup_iso_dihedralGroup_four`).
- Complete classification of the `9` proper subgroups (`subKleinFour`, `subConj45`, `subCyclic4`,
  `subOrderTwo₁`..`subOrderTwo₅`, `⊥`), their cardinalities, pairwise distinctness
  (`properSubgroups_nodup`), `proper_subgroup_classification`, and `card_proper_subgroups`.
- Norm-product identities (`prod_all_conj_eq`, `prod_klein_conj_eq`, `prod_cyclic_conj_eq`,
  `prod_conj0345_eq`, `prod_conj0345_mem_hyperbolicSubalgebra`), counterexamples to the literal
  second invertibility criterion (`errata_invertibility_bullet2_counterexample`,
  `errata_prod_conj0345_ne_real_norm`, `errata_not_invertible_iff_prod_conj0345_ne_zero`),
  repaired invertibility equivalences (`invertibility_four_conditions_tfae`,
  `isUnit_tfae_four_conditions`), and the four explicit inverse formulas
  (`ringInverse_eq_klein`, `ringInverse_eq_conj0345`, `ringInverse_eq_cyclic`,
  `ringInverse_eq_all`).

## Source correspondence

Formalizes Section 4 and Appendix Tables 1–3 of Pierre-Olivier Parisé, *Involutions of Bicomplex
Numbers*
(`comm_Alg.tex`).

## Formalization Notes

- Section 4 (line 467 and the second bullet of the invertibility theorem at line 474) claims
  that `s * conj3 s * conj4 s * conj5 s` equals `|z_{e₁}|^2 |z_{e₂}|^2` and that `s` is
  invertible iff `s * conj3 s * conj4 s * conj5 s ≠ 0`. In fact,
  `s * conj3 s * conj4 s * conj5 s = mkIdem |z_{e₁}|^4 |z_{e₂}|^4` (`prod_conj0345_eq`), which
  lies in `𝔻(j₁)` (`prod_conj0345_mem_hyperbolicSubalgebra`), fails the literal display equation
  at `s = e₁` (`errata_prod_conj0345_ne_real_norm`), and equals `e₁ ≠ 0` at the non-invertible
  idempotent `s = e₁` (`errata_invertibility_bullet2_counterexample`,
  `errata_not_invertible_iff_prod_conj0345_ne_zero`). The repaired condition requires
  `IsUnit (s * conj3 s * conj4 s * conj5 s)` (`isUnit_iff_prod_conj0345_isUnit`).
-/

@[expose] public section

namespace Papers.arxiv_2207_06636

section GroupDefinitionAndElements

private lemma algEquiv_isRealLinearMul (φ : Bicomplex ≃ₐ[ℝ] Bicomplex) :
    IsRealLinearMul φ where
  map_add' := φ.map_add
  map_smul' r s := map_smul φ r s
  map_mul' := φ.map_mul

private lemma algEquiv_eq_of_coe_eq {φ : Bicomplex ≃ₐ[ℝ] Bicomplex}
    {f : Bicomplex → Bicomplex} (h : (⇑φ) = f)
    {ψ : Bicomplex ≃ₐ[ℝ] Bicomplex} (hψ : (⇑ψ) = f) : φ = ψ :=
  DFunLike.coe_injective (h.trans hψ.symm)

/-- Every `ℝ`-algebra automorphism of `Bicomplex` is one of the eight conjugates or
pseudo-conjugates. -/
theorem algEquiv_mem_eight (φ : Bicomplex ≃ₐ[ℝ] Bicomplex) :
    φ = conj0Equiv ∨ φ = conj1Equiv ∨ φ = conj2Equiv ∨ φ = conj3Equiv ∨
      φ = conj4Equiv ∨ φ = conj5Equiv ∨ φ = pseudoConj6Equiv ∨ φ = pseudoConj7Equiv := by
  have h8 := (bijective_realLinearMul_iff φ).mp ⟨φ.bijective, algEquiv_isRealLinearMul φ⟩
  rcases h8 with h | h | h | h | h | h | h | h
  · exact Or.inl (algEquiv_eq_of_coe_eq h (funext conj0Equiv_apply))
  · exact Or.inr (Or.inl (algEquiv_eq_of_coe_eq h (funext conj1Equiv_apply)))
  · exact Or.inr (Or.inr (Or.inl (algEquiv_eq_of_coe_eq h (funext conj2Equiv_apply))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (algEquiv_eq_of_coe_eq h (funext conj3Equiv_apply)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (algEquiv_eq_of_coe_eq h (funext conj4Equiv_apply))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (algEquiv_eq_of_coe_eq h (funext conj5Equiv_apply)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (algEquiv_eq_of_coe_eq h (funext pseudoConj6Equiv_apply))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (algEquiv_eq_of_coe_eq h (funext pseudoConj7Equiv_apply))))))))

/-- The identity `ℝ`-algebra automorphism of `Bicomplex` equals `conj0Equiv`. -/
theorem one_algEquiv_eq_conj0Equiv : (1 : Bicomplex ≃ₐ[ℝ] Bicomplex) = conj0Equiv :=
  AlgEquiv.ext fun s ↦ by simp [conj0_apply]

/-- The group of the eight `ℝ`-algebra automorphisms of `Bicomplex` (six conjugates and two
pseudo-conjugates) under composition. -/
def bicompConjGroup : Subgroup (Bicomplex ≃ₐ[ℝ] Bicomplex) where
  carrier := {φ | φ = conj0Equiv ∨ φ = conj1Equiv ∨ φ = conj2Equiv ∨ φ = conj3Equiv ∨
    φ = conj4Equiv ∨ φ = conj5Equiv ∨ φ = pseudoConj6Equiv ∨ φ = pseudoConj7Equiv}
  one_mem' := Or.inl one_algEquiv_eq_conj0Equiv
  mul_mem' {_ _} _ _ := algEquiv_mem_eight _
  inv_mem' {_} _ := algEquiv_mem_eight _

/-- Every `ℝ`-algebra automorphism of `Bicomplex` belongs to `bicompConjGroup`. -/
theorem bicompConjGroup_eq_top : bicompConjGroup = ⊤ :=
  eq_top_iff.mpr fun φ _ ↦ algEquiv_mem_eight φ

/-- Membership characterization for `bicompConjGroup`. -/
@[simp] theorem mem_bicompConjGroup (φ : Bicomplex ≃ₐ[ℝ] Bicomplex) : φ ∈ bicompConjGroup :=
  algEquiv_mem_eight φ

/-- Identity element `†₀` in `bicompConjGroup`. -/
noncomputable def g₀ : bicompConjGroup := ⟨conj0Equiv, Or.inl rfl⟩

/-- First conjugate `†₁` in `bicompConjGroup`. -/
noncomputable def g₁ : bicompConjGroup := ⟨conj1Equiv, Or.inr (Or.inl rfl)⟩

/-- Second conjugate `†₂` in `bicompConjGroup`. -/
noncomputable def g₂ : bicompConjGroup := ⟨conj2Equiv, Or.inr (Or.inr (Or.inl rfl))⟩

/-- Third conjugate `†₃` in `bicompConjGroup`. -/
noncomputable def g₃ : bicompConjGroup := ⟨conj3Equiv, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩

/-- Fourth conjugate `†₄` in `bicompConjGroup`. -/
noncomputable def g₄ : bicompConjGroup :=
  ⟨conj4Equiv, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩

/-- Fifth conjugate `†₅` in `bicompConjGroup`. -/
noncomputable def g₅ : bicompConjGroup :=
  ⟨conj5Equiv, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))⟩

/-- First pseudo-conjugate `‡₆` in `bicompConjGroup`. -/
noncomputable def g₆ : bicompConjGroup :=
  ⟨pseudoConj6Equiv, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))⟩

/-- Second pseudo-conjugate `‡₇` in `bicompConjGroup`. -/
noncomputable def g₇ : bicompConjGroup :=
  ⟨pseudoConj7Equiv, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))⟩

/-- Underlying `ℝ`-algebra automorphism of `g₀`. -/
@[simp] theorem coe_g₀ : (g₀ : Bicomplex ≃ₐ[ℝ] Bicomplex) = conj0Equiv := rfl
/-- Underlying `ℝ`-algebra automorphism of `g₁`. -/
@[simp] theorem coe_g₁ : (g₁ : Bicomplex ≃ₐ[ℝ] Bicomplex) = conj1Equiv := rfl
/-- Underlying `ℝ`-algebra automorphism of `g₂`. -/
@[simp] theorem coe_g₂ : (g₂ : Bicomplex ≃ₐ[ℝ] Bicomplex) = conj2Equiv := rfl
/-- Underlying `ℝ`-algebra automorphism of `g₃`. -/
@[simp] theorem coe_g₃ : (g₃ : Bicomplex ≃ₐ[ℝ] Bicomplex) = conj3Equiv := rfl
/-- Underlying `ℝ`-algebra automorphism of `g₄`. -/
@[simp] theorem coe_g₄ : (g₄ : Bicomplex ≃ₐ[ℝ] Bicomplex) = conj4Equiv := rfl
/-- Underlying `ℝ`-algebra automorphism of `g₅`. -/
@[simp] theorem coe_g₅ : (g₅ : Bicomplex ≃ₐ[ℝ] Bicomplex) = conj5Equiv := rfl
/-- Underlying `ℝ`-algebra automorphism of `g₆`. -/
@[simp] theorem coe_g₆ : (g₆ : Bicomplex ≃ₐ[ℝ] Bicomplex) = pseudoConj6Equiv := rfl
/-- Underlying `ℝ`-algebra automorphism of `g₇`. -/
@[simp] theorem coe_g₇ : (g₇ : Bicomplex ≃ₐ[ℝ] Bicomplex) = pseudoConj7Equiv := rfl

/-- `g₀` is the identity element `1` of `bicompConjGroup`. -/
theorem g₀_eq_one : g₀ = 1 :=
  Subtype.ext one_algEquiv_eq_conj0Equiv.symm

/-- Indexed tuple `(g₀, g₁, g₂, g₃, g₄, g₅, g₆, g₇)` of the eight elements of `bicompConjGroup`. -/
noncomputable def gSeq : Fin 8 → bicompConjGroup :=
  ![g₀, g₁, g₂, g₃, g₄, g₅, g₆, g₇]

private def localImag : Fin 4 → Bicomplex
  | 0 => i₁
  | 1 => -i₁
  | 2 => i₂
  | 3 => -i₂

private lemma localImag_injective : Function.Injective localImag := by
  intro a b hab
  fin_cases a <;> fin_cases b <;>
    first
    | rfl
    | exact absurd hab i₁_ne_neg_i₁
    | exact absurd hab i₁_ne_i₂
    | exact absurd hab i₁_ne_neg_i₂
    | exact absurd hab.symm i₁_ne_neg_i₁
    | exact absurd hab neg_i₁_ne_i₂
    | exact absurd hab neg_i₁_ne_neg_i₂
    | exact absurd hab.symm i₁_ne_i₂
    | exact absurd hab.symm neg_i₁_ne_i₂
    | exact absurd hab i₂_ne_neg_i₂
    | exact absurd hab.symm i₁_ne_neg_i₂
    | exact absurd hab.symm neg_i₁_ne_neg_i₂
    | exact absurd hab.symm i₂_ne_neg_i₂

private def gUnitTags : Fin 8 → Fin 4 × Fin 4 :=
  ![(0, 2), (0, 3), (1, 2), (1, 3), (3, 1), (2, 0), (2, 1), (3, 0)]

private lemma gUnitTags_injective : Function.Injective gUnitTags := by
  intro a b h; revert a b h; decide

private lemma gSeq_apply_units (k : Fin 8) :
    ((gSeq k : Bicomplex ≃ₐ[ℝ] Bicomplex) i₁, (gSeq k : Bicomplex ≃ₐ[ℝ] Bicomplex) i₂) =
      (localImag (gUnitTags k).1, localImag (gUnitTags k).2) := by
  fin_cases k <;> simp [gSeq, gUnitTags, localImag]

/-- The indexed family `gSeq` is injective. -/
theorem gSeq_injective : Function.Injective gSeq := by
  intro a b hab
  have hu :
      ((gSeq a : Bicomplex ≃ₐ[ℝ] Bicomplex) i₁, (gSeq a : Bicomplex ≃ₐ[ℝ] Bicomplex) i₂) =
        ((gSeq b : Bicomplex ≃ₐ[ℝ] Bicomplex) i₁, (gSeq b : Bicomplex ≃ₐ[ℝ] Bicomplex) i₂) := by
    rw [hab]
  rw [gSeq_apply_units a, gSeq_apply_units b] at hu
  obtain ⟨h1, h2⟩ := Prod.mk.inj hu
  exact gUnitTags_injective (Prod.ext (localImag_injective h1) (localImag_injective h2))

/-- Every element of `bicompConjGroup` is equal to `gSeq k` for some `k : Fin 8`. -/
theorem exists_gSeq_eq (x : bicompConjGroup) : ∃ k : Fin 8, gSeq k = x := by
  rcases x with ⟨φ, hφ⟩
  rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | exact ⟨0, rfl⟩
    | exact ⟨1, rfl⟩
    | exact ⟨2, rfl⟩
    | exact ⟨3, rfl⟩
    | exact ⟨4, rfl⟩
    | exact ⟨5, rfl⟩
    | exact ⟨6, rfl⟩
    | exact ⟨7, rfl⟩

/-- The eight elements `[g₀, g₁, g₂, g₃, g₄, g₅, g₆, g₇]` are pairwise distinct. -/
theorem gList_nodup : ([g₀, g₁, g₂, g₃, g₄, g₅, g₆, g₇] : List bicompConjGroup).Nodup := by
  have hlist :
      ([g₀, g₁, g₂, g₃, g₄, g₅, g₆, g₇] : List bicompConjGroup) =
        (List.finRange 8).map gSeq := by
    simp [List.finRange, gSeq]
  rw [hlist]
  exact (List.nodup_finRange 8).map gSeq_injective

/-- Pairwise distinctness of `[g₀, g₁, g₂, g₃, g₄, g₅, g₆, g₇]`. -/
theorem gList_pairwise_ne :
    ([g₀, g₁, g₂, g₃, g₄, g₅, g₆, g₇] : List bicompConjGroup).Pairwise (· ≠ ·) :=
  List.nodup_iff_pairwise_ne.mp gList_nodup

/-- `g₀ ≠ g₁`. -/
@[simp] theorem g₀_ne_g₁ : g₀ ≠ g₁ := gSeq_injective.ne (a₁ := 0) (a₂ := 1) (by decide)
/-- `g₀ ≠ g₂`. -/
@[simp] theorem g₀_ne_g₂ : g₀ ≠ g₂ := gSeq_injective.ne (a₁ := 0) (a₂ := 2) (by decide)
/-- `g₀ ≠ g₃`. -/
@[simp] theorem g₀_ne_g₃ : g₀ ≠ g₃ := gSeq_injective.ne (a₁ := 0) (a₂ := 3) (by decide)
/-- `g₀ ≠ g₄`. -/
@[simp] theorem g₀_ne_g₄ : g₀ ≠ g₄ := gSeq_injective.ne (a₁ := 0) (a₂ := 4) (by decide)
/-- `g₀ ≠ g₅`. -/
@[simp] theorem g₀_ne_g₅ : g₀ ≠ g₅ := gSeq_injective.ne (a₁ := 0) (a₂ := 5) (by decide)
/-- `g₀ ≠ g₆`. -/
@[simp] theorem g₀_ne_g₆ : g₀ ≠ g₆ := gSeq_injective.ne (a₁ := 0) (a₂ := 6) (by decide)
/-- `g₀ ≠ g₇`. -/
@[simp] theorem g₀_ne_g₇ : g₀ ≠ g₇ := gSeq_injective.ne (a₁ := 0) (a₂ := 7) (by decide)
/-- `g₁ ≠ g₂`. -/
@[simp] theorem g₁_ne_g₂ : g₁ ≠ g₂ := gSeq_injective.ne (a₁ := 1) (a₂ := 2) (by decide)
/-- `g₁ ≠ g₃`. -/
@[simp] theorem g₁_ne_g₃ : g₁ ≠ g₃ := gSeq_injective.ne (a₁ := 1) (a₂ := 3) (by decide)
/-- `g₁ ≠ g₄`. -/
@[simp] theorem g₁_ne_g₄ : g₁ ≠ g₄ := gSeq_injective.ne (a₁ := 1) (a₂ := 4) (by decide)
/-- `g₁ ≠ g₅`. -/
@[simp] theorem g₁_ne_g₅ : g₁ ≠ g₅ := gSeq_injective.ne (a₁ := 1) (a₂ := 5) (by decide)
/-- `g₁ ≠ g₆`. -/
@[simp] theorem g₁_ne_g₆ : g₁ ≠ g₆ := gSeq_injective.ne (a₁ := 1) (a₂ := 6) (by decide)
/-- `g₁ ≠ g₇`. -/
@[simp] theorem g₁_ne_g₇ : g₁ ≠ g₇ := gSeq_injective.ne (a₁ := 1) (a₂ := 7) (by decide)
/-- `g₂ ≠ g₃`. -/
@[simp] theorem g₂_ne_g₃ : g₂ ≠ g₃ := gSeq_injective.ne (a₁ := 2) (a₂ := 3) (by decide)
/-- `g₂ ≠ g₄`. -/
@[simp] theorem g₂_ne_g₄ : g₂ ≠ g₄ := gSeq_injective.ne (a₁ := 2) (a₂ := 4) (by decide)
/-- `g₂ ≠ g₅`. -/
@[simp] theorem g₂_ne_g₅ : g₂ ≠ g₅ := gSeq_injective.ne (a₁ := 2) (a₂ := 5) (by decide)
/-- `g₂ ≠ g₆`. -/
@[simp] theorem g₂_ne_g₆ : g₂ ≠ g₆ := gSeq_injective.ne (a₁ := 2) (a₂ := 6) (by decide)
/-- `g₂ ≠ g₇`. -/
@[simp] theorem g₂_ne_g₇ : g₂ ≠ g₇ := gSeq_injective.ne (a₁ := 2) (a₂ := 7) (by decide)
/-- `g₃ ≠ g₄`. -/
@[simp] theorem g₃_ne_g₄ : g₃ ≠ g₄ := gSeq_injective.ne (a₁ := 3) (a₂ := 4) (by decide)
/-- `g₃ ≠ g₅`. -/
@[simp] theorem g₃_ne_g₅ : g₃ ≠ g₅ := gSeq_injective.ne (a₁ := 3) (a₂ := 5) (by decide)
/-- `g₃ ≠ g₆`. -/
@[simp] theorem g₃_ne_g₆ : g₃ ≠ g₆ := gSeq_injective.ne (a₁ := 3) (a₂ := 6) (by decide)
/-- `g₃ ≠ g₇`. -/
@[simp] theorem g₃_ne_g₇ : g₃ ≠ g₇ := gSeq_injective.ne (a₁ := 3) (a₂ := 7) (by decide)
/-- `g₄ ≠ g₅`. -/
@[simp] theorem g₄_ne_g₅ : g₄ ≠ g₅ := gSeq_injective.ne (a₁ := 4) (a₂ := 5) (by decide)
/-- `g₄ ≠ g₆`. -/
@[simp] theorem g₄_ne_g₆ : g₄ ≠ g₆ := gSeq_injective.ne (a₁ := 4) (a₂ := 6) (by decide)
/-- `g₄ ≠ g₇`. -/
@[simp] theorem g₄_ne_g₇ : g₄ ≠ g₇ := gSeq_injective.ne (a₁ := 4) (a₂ := 7) (by decide)
/-- `g₅ ≠ g₆`. -/
@[simp] theorem g₅_ne_g₆ : g₅ ≠ g₆ := gSeq_injective.ne (a₁ := 5) (a₂ := 6) (by decide)
/-- `g₅ ≠ g₇`. -/
@[simp] theorem g₅_ne_g₇ : g₅ ≠ g₇ := gSeq_injective.ne (a₁ := 5) (a₂ := 7) (by decide)
/-- `g₆ ≠ g₇`. -/
@[simp] theorem g₆_ne_g₇ : g₆ ≠ g₇ := gSeq_injective.ne (a₁ := 6) (a₂ := 7) (by decide)

/-- `g₁ ≠ g₀`. -/
@[simp] theorem g₁_ne_g₀ : g₁ ≠ g₀ := g₀_ne_g₁.symm
/-- `g₂ ≠ g₀`. -/
@[simp] theorem g₂_ne_g₀ : g₂ ≠ g₀ := g₀_ne_g₂.symm
/-- `g₃ ≠ g₀`. -/
@[simp] theorem g₃_ne_g₀ : g₃ ≠ g₀ := g₀_ne_g₃.symm
/-- `g₄ ≠ g₀`. -/
@[simp] theorem g₄_ne_g₀ : g₄ ≠ g₀ := g₀_ne_g₄.symm
/-- `g₅ ≠ g₀`. -/
@[simp] theorem g₅_ne_g₀ : g₅ ≠ g₀ := g₀_ne_g₅.symm
/-- `g₆ ≠ g₀`. -/
@[simp] theorem g₆_ne_g₀ : g₆ ≠ g₀ := g₀_ne_g₆.symm
/-- `g₇ ≠ g₀`. -/
@[simp] theorem g₇_ne_g₀ : g₇ ≠ g₀ := g₀_ne_g₇.symm
/-- `g₂ ≠ g₁`. -/
@[simp] theorem g₂_ne_g₁ : g₂ ≠ g₁ := g₁_ne_g₂.symm
/-- `g₃ ≠ g₁`. -/
@[simp] theorem g₃_ne_g₁ : g₃ ≠ g₁ := g₁_ne_g₃.symm
/-- `g₄ ≠ g₁`. -/
@[simp] theorem g₄_ne_g₁ : g₄ ≠ g₁ := g₁_ne_g₄.symm
/-- `g₅ ≠ g₁`. -/
@[simp] theorem g₅_ne_g₁ : g₅ ≠ g₁ := g₁_ne_g₅.symm
/-- `g₆ ≠ g₁`. -/
@[simp] theorem g₆_ne_g₁ : g₆ ≠ g₁ := g₁_ne_g₆.symm
/-- `g₇ ≠ g₁`. -/
@[simp] theorem g₇_ne_g₁ : g₇ ≠ g₁ := g₁_ne_g₇.symm
/-- `g₃ ≠ g₂`. -/
@[simp] theorem g₃_ne_g₂ : g₃ ≠ g₂ := g₂_ne_g₃.symm
/-- `g₄ ≠ g₂`. -/
@[simp] theorem g₄_ne_g₂ : g₄ ≠ g₂ := g₂_ne_g₄.symm
/-- `g₅ ≠ g₂`. -/
@[simp] theorem g₅_ne_g₂ : g₅ ≠ g₂ := g₂_ne_g₅.symm
/-- `g₆ ≠ g₂`. -/
@[simp] theorem g₆_ne_g₂ : g₆ ≠ g₂ := g₂_ne_g₆.symm
/-- `g₇ ≠ g₂`. -/
@[simp] theorem g₇_ne_g₂ : g₇ ≠ g₂ := g₂_ne_g₇.symm
/-- `g₄ ≠ g₃`. -/
@[simp] theorem g₄_ne_g₃ : g₄ ≠ g₃ := g₃_ne_g₄.symm
/-- `g₅ ≠ g₃`. -/
@[simp] theorem g₅_ne_g₃ : g₅ ≠ g₃ := g₃_ne_g₅.symm
/-- `g₆ ≠ g₃`. -/
@[simp] theorem g₆_ne_g₃ : g₆ ≠ g₃ := g₃_ne_g₆.symm
/-- `g₇ ≠ g₃`. -/
@[simp] theorem g₇_ne_g₃ : g₇ ≠ g₃ := g₃_ne_g₇.symm
/-- `g₅ ≠ g₄`. -/
@[simp] theorem g₅_ne_g₄ : g₅ ≠ g₄ := g₄_ne_g₅.symm
/-- `g₆ ≠ g₄`. -/
@[simp] theorem g₆_ne_g₄ : g₆ ≠ g₄ := g₄_ne_g₆.symm
/-- `g₇ ≠ g₄`. -/
@[simp] theorem g₇_ne_g₄ : g₇ ≠ g₄ := g₄_ne_g₇.symm
/-- `g₆ ≠ g₅`. -/
@[simp] theorem g₆_ne_g₅ : g₆ ≠ g₅ := g₅_ne_g₆.symm
/-- `g₇ ≠ g₅`. -/
@[simp] theorem g₇_ne_g₅ : g₇ ≠ g₅ := g₅_ne_g₇.symm
/-- `g₇ ≠ g₆`. -/
@[simp] theorem g₇_ne_g₆ : g₇ ≠ g₆ := g₆_ne_g₇.symm

/-- `g₁ ≠ 1`. -/
@[simp] theorem g₁_ne_one : g₁ ≠ 1 := g₀_eq_one ▸ g₁_ne_g₀
/-- `g₂ ≠ 1`. -/
@[simp] theorem g₂_ne_one : g₂ ≠ 1 := g₀_eq_one ▸ g₂_ne_g₀
/-- `g₃ ≠ 1`. -/
@[simp] theorem g₃_ne_one : g₃ ≠ 1 := g₀_eq_one ▸ g₃_ne_g₀
/-- `g₄ ≠ 1`. -/
@[simp] theorem g₄_ne_one : g₄ ≠ 1 := g₀_eq_one ▸ g₄_ne_g₀
/-- `g₅ ≠ 1`. -/
@[simp] theorem g₅_ne_one : g₅ ≠ 1 := g₀_eq_one ▸ g₅_ne_g₀
/-- `g₆ ≠ 1`. -/
@[simp] theorem g₆_ne_one : g₆ ≠ 1 := g₀_eq_one ▸ g₆_ne_g₀
/-- `g₇ ≠ 1`. -/
@[simp] theorem g₇_ne_one : g₇ ≠ 1 := g₀_eq_one ▸ g₇_ne_g₀

/-- `1 ≠ g₁`. -/
@[simp] theorem one_ne_g₁ : (1 : bicompConjGroup) ≠ g₁ := g₁_ne_one.symm
/-- `1 ≠ g₂`. -/
@[simp] theorem one_ne_g₂ : (1 : bicompConjGroup) ≠ g₂ := g₂_ne_one.symm
/-- `1 ≠ g₃`. -/
@[simp] theorem one_ne_g₃ : (1 : bicompConjGroup) ≠ g₃ := g₃_ne_one.symm
/-- `1 ≠ g₄`. -/
@[simp] theorem one_ne_g₄ : (1 : bicompConjGroup) ≠ g₄ := g₄_ne_one.symm
/-- `1 ≠ g₅`. -/
@[simp] theorem one_ne_g₅ : (1 : bicompConjGroup) ≠ g₅ := g₅_ne_one.symm
/-- `1 ≠ g₆`. -/
@[simp] theorem one_ne_g₆ : (1 : bicompConjGroup) ≠ g₆ := g₆_ne_one.symm
/-- `1 ≠ g₇`. -/
@[simp] theorem one_ne_g₇ : (1 : bicompConjGroup) ≠ g₇ := g₇_ne_one.symm

/-- Canonical bijection between `Fin 8` and `bicompConjGroup`. -/
noncomputable def finEightEquiv : Fin 8 ≃ bicompConjGroup :=
  Equiv.ofBijective gSeq ⟨gSeq_injective, exists_gSeq_eq⟩

/-- Evaluation of `finEightEquiv` at `k : Fin 8`. -/
@[simp] theorem finEightEquiv_apply (k : Fin 8) : finEightEquiv k = gSeq k := rfl

/-- Fintype instance on `bicompConjGroup` via `finEightEquiv`. -/
noncomputable instance instFintypeBicompConjGroup : Fintype bicompConjGroup :=
  Fintype.ofEquiv (Fin 8) finEightEquiv

/-- `bicompConjGroup` has `8` elements (`Fintype.card`). -/
theorem card_bicompConjGroup : Fintype.card bicompConjGroup = 8 :=
  (Fintype.card_congr finEightEquiv).symm.trans (Fintype.card_fin 8)

/-- `bicompConjGroup` has `8` elements (`Nat.card`). -/
theorem natCard_bicompConjGroup : Nat.card bicompConjGroup = 8 :=
  (Nat.card_congr finEightEquiv).symm.trans (Nat.card_fin 8)

end GroupDefinitionAndElements

section NonClosureAndCayleyTable

/-- Composing `conj1` after `conj4` yields the pseudo-conjugate `pseudoConj6`. -/
theorem conj1_comp_conj4_eq_pseudoConj6 (s : Bicomplex) : conj1 (conj4 s) = pseudoConj6 s := by
  rw [conj4_idem, conj1_mkIdem, pseudoConj6_idem]

/-- The set of the six bicomplex involutions is not closed under composition:
`conj1 ∘ conj4 = pseudoConj6` is not an involution. -/
theorem conjugates_not_closed_under_comp : ¬ IsInvolution (conj1 ∘ conj4) := by
  rw [show conj1 ∘ conj4 = pseudoConj6 from funext conj1_comp_conj4_eq_pseudoConj6]
  exact not_isInvolution_pseudoConj6

private lemma bicompConjGroup_eq_of_eq_on_units {x y : bicompConjGroup}
    (h1 : (x : Bicomplex ≃ₐ[ℝ] Bicomplex) i₁ = (y : Bicomplex ≃ₐ[ℝ] Bicomplex) i₁)
    (h2 : (x : Bicomplex ≃ₐ[ℝ] Bicomplex) i₂ = (y : Bicomplex ≃ₐ[ℝ] Bicomplex) i₂) : x = y :=
  Subtype.ext (AlgEquiv.ext fun s ↦ congrFun
    (eq_on_bicomplex_of_eq_on_units (algEquiv_isRealLinearMul x.1) (algEquiv_isRealLinearMul y.1)
      x.1.bijective y.1.bijective h1 h2) s)

private def cayleyIdx : Fin 8 → Fin 8 → Fin 8
  | 0 => ![0, 1, 2, 3, 4, 5, 6, 7]
  | 1 => ![1, 0, 3, 2, 6, 7, 4, 5]
  | 2 => ![2, 3, 0, 1, 7, 6, 5, 4]
  | 3 => ![3, 2, 1, 0, 5, 4, 7, 6]
  | 4 => ![4, 7, 6, 5, 0, 3, 2, 1]
  | 5 => ![5, 6, 7, 4, 3, 0, 1, 2]
  | 6 => ![6, 5, 4, 7, 1, 2, 3, 0]
  | 7 => ![7, 4, 5, 6, 2, 1, 0, 3]

private lemma gSeq_mul (a b : Fin 8) : gSeq a * gSeq b = gSeq (cayleyIdx a b) := by
  fin_cases a <;> fin_cases b <;>
    apply bicompConjGroup_eq_of_eq_on_units <;>
    simp [gSeq, cayleyIdx]

/-- `g₀ * g₀ = g₀`. -/
@[simp] theorem g₀_mul_g₀ : g₀ * g₀ = g₀ := gSeq_mul 0 0
/-- Self-multiplication `g₀ * g₀ = g₀`. -/
theorem g₀_mul_self : g₀ * g₀ = g₀ := g₀_mul_g₀
/-- `g₀ * g₁ = g₁`. -/
@[simp] theorem g₀_mul_g₁ : g₀ * g₁ = g₁ := gSeq_mul 0 1
/-- `g₀ * g₂ = g₂`. -/
@[simp] theorem g₀_mul_g₂ : g₀ * g₂ = g₂ := gSeq_mul 0 2
/-- `g₀ * g₃ = g₃`. -/
@[simp] theorem g₀_mul_g₃ : g₀ * g₃ = g₃ := gSeq_mul 0 3
/-- `g₀ * g₄ = g₄`. -/
@[simp] theorem g₀_mul_g₄ : g₀ * g₄ = g₄ := gSeq_mul 0 4
/-- `g₀ * g₅ = g₅`. -/
@[simp] theorem g₀_mul_g₅ : g₀ * g₅ = g₅ := gSeq_mul 0 5
/-- `g₀ * g₆ = g₆`. -/
@[simp] theorem g₀_mul_g₆ : g₀ * g₆ = g₆ := gSeq_mul 0 6
/-- `g₀ * g₇ = g₇`. -/
@[simp] theorem g₀_mul_g₇ : g₀ * g₇ = g₇ := gSeq_mul 0 7

/-- `g₁ * g₀ = g₁`. -/
@[simp] theorem g₁_mul_g₀ : g₁ * g₀ = g₁ := gSeq_mul 1 0
/-- `g₁ * g₁ = g₀`. -/
@[simp] theorem g₁_mul_g₁ : g₁ * g₁ = g₀ := gSeq_mul 1 1
/-- `g₁ * g₂ = g₃`. -/
@[simp] theorem g₁_mul_g₂ : g₁ * g₂ = g₃ := gSeq_mul 1 2
/-- `g₁ * g₃ = g₂`. -/
@[simp] theorem g₁_mul_g₃ : g₁ * g₃ = g₂ := gSeq_mul 1 3
/-- `g₁ * g₄ = g₆`. -/
@[simp] theorem g₁_mul_g₄ : g₁ * g₄ = g₆ := gSeq_mul 1 4
/-- `g₁ * g₅ = g₇`. -/
@[simp] theorem g₁_mul_g₅ : g₁ * g₅ = g₇ := gSeq_mul 1 5
/-- `g₁ * g₆ = g₄`. -/
@[simp] theorem g₁_mul_g₆ : g₁ * g₆ = g₄ := gSeq_mul 1 6
/-- `g₁ * g₇ = g₅`. -/
@[simp] theorem g₁_mul_g₇ : g₁ * g₇ = g₅ := gSeq_mul 1 7

/-- `g₂ * g₀ = g₂`. -/
@[simp] theorem g₂_mul_g₀ : g₂ * g₀ = g₂ := gSeq_mul 2 0
/-- `g₂ * g₁ = g₃`. -/
@[simp] theorem g₂_mul_g₁ : g₂ * g₁ = g₃ := gSeq_mul 2 1
/-- `g₂ * g₂ = g₀`. -/
@[simp] theorem g₂_mul_g₂ : g₂ * g₂ = g₀ := gSeq_mul 2 2
/-- `g₂ * g₃ = g₁`. -/
@[simp] theorem g₂_mul_g₃ : g₂ * g₃ = g₁ := gSeq_mul 2 3
/-- `g₂ * g₄ = g₇`. -/
@[simp] theorem g₂_mul_g₄ : g₂ * g₄ = g₇ := gSeq_mul 2 4
/-- `g₂ * g₅ = g₆`. -/
@[simp] theorem g₂_mul_g₅ : g₂ * g₅ = g₆ := gSeq_mul 2 5
/-- `g₂ * g₆ = g₅`. -/
@[simp] theorem g₂_mul_g₆ : g₂ * g₆ = g₅ := gSeq_mul 2 6
/-- `g₂ * g₇ = g₄`. -/
@[simp] theorem g₂_mul_g₇ : g₂ * g₇ = g₄ := gSeq_mul 2 7

/-- `g₃ * g₀ = g₃`. -/
@[simp] theorem g₃_mul_g₀ : g₃ * g₀ = g₃ := gSeq_mul 3 0
/-- `g₃ * g₁ = g₂`. -/
@[simp] theorem g₃_mul_g₁ : g₃ * g₁ = g₂ := gSeq_mul 3 1
/-- `g₃ * g₂ = g₁`. -/
@[simp] theorem g₃_mul_g₂ : g₃ * g₂ = g₁ := gSeq_mul 3 2
/-- `g₃ * g₃ = g₀`. -/
@[simp] theorem g₃_mul_g₃ : g₃ * g₃ = g₀ := gSeq_mul 3 3
/-- `g₃ * g₄ = g₅`. -/
@[simp] theorem g₃_mul_g₄ : g₃ * g₄ = g₅ := gSeq_mul 3 4
/-- `g₃ * g₅ = g₄`. -/
@[simp] theorem g₃_mul_g₅ : g₃ * g₅ = g₄ := gSeq_mul 3 5
/-- `g₃ * g₆ = g₇`. -/
@[simp] theorem g₃_mul_g₆ : g₃ * g₆ = g₇ := gSeq_mul 3 6
/-- `g₃ * g₇ = g₆`. -/
@[simp] theorem g₃_mul_g₇ : g₃ * g₇ = g₆ := gSeq_mul 3 7

/-- `g₄ * g₀ = g₄`. -/
@[simp] theorem g₄_mul_g₀ : g₄ * g₀ = g₄ := gSeq_mul 4 0
/-- `g₄ * g₁ = g₇`. -/
@[simp] theorem g₄_mul_g₁ : g₄ * g₁ = g₇ := gSeq_mul 4 1
/-- `g₄ * g₂ = g₆`. -/
@[simp] theorem g₄_mul_g₂ : g₄ * g₂ = g₆ := gSeq_mul 4 2
/-- `g₄ * g₃ = g₅`. -/
@[simp] theorem g₄_mul_g₃ : g₄ * g₃ = g₅ := gSeq_mul 4 3
/-- `g₄ * g₄ = g₀`. -/
@[simp] theorem g₄_mul_g₄ : g₄ * g₄ = g₀ := gSeq_mul 4 4
/-- `g₄ * g₅ = g₃`. -/
@[simp] theorem g₄_mul_g₅ : g₄ * g₅ = g₃ := gSeq_mul 4 5
/-- `g₄ * g₆ = g₂`. -/
@[simp] theorem g₄_mul_g₆ : g₄ * g₆ = g₂ := gSeq_mul 4 6
/-- `g₄ * g₇ = g₁`. -/
@[simp] theorem g₄_mul_g₇ : g₄ * g₇ = g₁ := gSeq_mul 4 7

/-- `g₅ * g₀ = g₅`. -/
@[simp] theorem g₅_mul_g₀ : g₅ * g₀ = g₅ := gSeq_mul 5 0
/-- `g₅ * g₁ = g₆`. -/
@[simp] theorem g₅_mul_g₁ : g₅ * g₁ = g₆ := gSeq_mul 5 1
/-- `g₅ * g₂ = g₇`. -/
@[simp] theorem g₅_mul_g₂ : g₅ * g₂ = g₇ := gSeq_mul 5 2
/-- `g₅ * g₃ = g₄`. -/
@[simp] theorem g₅_mul_g₃ : g₅ * g₃ = g₄ := gSeq_mul 5 3
/-- `g₅ * g₄ = g₃`. -/
@[simp] theorem g₅_mul_g₄ : g₅ * g₄ = g₃ := gSeq_mul 5 4
/-- `g₅ * g₅ = g₀`. -/
@[simp] theorem g₅_mul_g₅ : g₅ * g₅ = g₀ := gSeq_mul 5 5
/-- `g₅ * g₆ = g₁`. -/
@[simp] theorem g₅_mul_g₆ : g₅ * g₆ = g₁ := gSeq_mul 5 6
/-- `g₅ * g₇ = g₂`. -/
@[simp] theorem g₅_mul_g₇ : g₅ * g₇ = g₂ := gSeq_mul 5 7

/-- `g₆ * g₀ = g₆`. -/
@[simp] theorem g₆_mul_g₀ : g₆ * g₀ = g₆ := gSeq_mul 6 0
/-- `g₆ * g₁ = g₅`. -/
@[simp] theorem g₆_mul_g₁ : g₆ * g₁ = g₅ := gSeq_mul 6 1
/-- `g₆ * g₂ = g₄`. -/
@[simp] theorem g₆_mul_g₂ : g₆ * g₂ = g₄ := gSeq_mul 6 2
/-- `g₆ * g₃ = g₇`. -/
@[simp] theorem g₆_mul_g₃ : g₆ * g₃ = g₇ := gSeq_mul 6 3
/-- `g₆ * g₄ = g₁`. -/
@[simp] theorem g₆_mul_g₄ : g₆ * g₄ = g₁ := gSeq_mul 6 4
/-- `g₆ * g₅ = g₂`. -/
@[simp] theorem g₆_mul_g₅ : g₆ * g₅ = g₂ := gSeq_mul 6 5
/-- `g₆ * g₆ = g₃`. -/
@[simp] theorem g₆_mul_g₆ : g₆ * g₆ = g₃ := gSeq_mul 6 6
/-- `g₆ * g₇ = g₀`. -/
@[simp] theorem g₆_mul_g₇ : g₆ * g₇ = g₀ := gSeq_mul 6 7

/-- `g₇ * g₀ = g₇`. -/
@[simp] theorem g₇_mul_g₀ : g₇ * g₀ = g₇ := gSeq_mul 7 0
/-- `g₇ * g₁ = g₄`. -/
@[simp] theorem g₇_mul_g₁ : g₇ * g₁ = g₄ := gSeq_mul 7 1
/-- `g₇ * g₂ = g₅`. -/
@[simp] theorem g₇_mul_g₂ : g₇ * g₂ = g₅ := gSeq_mul 7 2
/-- `g₇ * g₃ = g₆`. -/
@[simp] theorem g₇_mul_g₃ : g₇ * g₃ = g₆ := gSeq_mul 7 3
/-- `g₇ * g₄ = g₂`. -/
@[simp] theorem g₇_mul_g₄ : g₇ * g₄ = g₂ := gSeq_mul 7 4
/-- `g₇ * g₅ = g₁`. -/
@[simp] theorem g₇_mul_g₅ : g₇ * g₅ = g₁ := gSeq_mul 7 5
/-- `g₇ * g₆ = g₀`. -/
@[simp] theorem g₇_mul_g₆ : g₇ * g₆ = g₀ := gSeq_mul 7 6
/-- `g₇ * g₇ = g₃`. -/
@[simp] theorem g₇_mul_g₇ : g₇ * g₇ = g₃ := gSeq_mul 7 7

/-- Inverse of `g₀`. -/
@[simp] theorem g₀_inv : g₀⁻¹ = g₀ := inv_eq_of_mul_eq_one_right (g₀_mul_g₀.trans g₀_eq_one)
/-- Inverse of `g₁`. -/
@[simp] theorem g₁_inv : g₁⁻¹ = g₁ := inv_eq_of_mul_eq_one_right (g₁_mul_g₁.trans g₀_eq_one)
/-- Inverse of `g₂`. -/
@[simp] theorem g₂_inv : g₂⁻¹ = g₂ := inv_eq_of_mul_eq_one_right (g₂_mul_g₂.trans g₀_eq_one)
/-- Inverse of `g₃`. -/
@[simp] theorem g₃_inv : g₃⁻¹ = g₃ := inv_eq_of_mul_eq_one_right (g₃_mul_g₃.trans g₀_eq_one)
/-- Inverse of `g₄`. -/
@[simp] theorem g₄_inv : g₄⁻¹ = g₄ := inv_eq_of_mul_eq_one_right (g₄_mul_g₄.trans g₀_eq_one)
/-- Inverse of `g₅`. -/
@[simp] theorem g₅_inv : g₅⁻¹ = g₅ := inv_eq_of_mul_eq_one_right (g₅_mul_g₅.trans g₀_eq_one)
/-- Inverse of `g₆`. -/
@[simp] theorem g₆_inv : g₆⁻¹ = g₇ := inv_eq_of_mul_eq_one_right (g₆_mul_g₇.trans g₀_eq_one)
/-- Inverse of `g₇`. -/
@[simp] theorem g₇_inv : g₇⁻¹ = g₆ := inv_eq_of_mul_eq_one_right (g₇_mul_g₆.trans g₀_eq_one)

/-- `bicompConjGroup` is noncommutative (`g₁ * g₆ ≠ g₆ * g₁`). -/
theorem bicompConjGroup_noncommutative : g₁ * g₆ ≠ g₆ * g₁ := by
  rw [g₁_mul_g₆, g₆_mul_g₁]
  exact g₄_ne_g₅

end NonClosureAndCayleyTable

section DihedralIsomorphism

/-- Indexed tuple of the eight elements of `DihedralGroup 4` matching `g₀..g₇`. -/
def d8Seq : Fin 8 → DihedralGroup 4 :=
  ![DihedralGroup.r 0, DihedralGroup.sr 0, DihedralGroup.sr 2, DihedralGroup.r 2,
    DihedralGroup.sr 1, DihedralGroup.sr 3, DihedralGroup.r 1, DihedralGroup.r 3]

private lemma d8Seq_mul (a b : Fin 8) : d8Seq (cayleyIdx a b) = d8Seq a * d8Seq b := by
  revert a b; decide

/-- Canonical bijection between `Fin 8` and `DihedralGroup 4`. -/
noncomputable def d8Equiv : Fin 8 ≃ DihedralGroup 4 :=
  Equiv.ofBijective d8Seq
    ((Fintype.bijective_iff_injective_and_card d8Seq).mpr
      ⟨fun a b h ↦ by revert a b h; decide, by simp [DihedralGroup.card]⟩)

/-- Explicit group isomorphism `bicompConjGroup ≃* DihedralGroup 4`. -/
noncomputable def rhoEquiv : bicompConjGroup ≃* DihedralGroup 4 where
  toEquiv := finEightEquiv.symm.trans d8Equiv
  map_mul' x y := by
    obtain ⟨a, rfl⟩ := finEightEquiv.surjective x
    obtain ⟨b, rfl⟩ := finEightEquiv.surjective y
    change d8Equiv (finEightEquiv.symm (finEightEquiv a * finEightEquiv b)) =
      d8Equiv (finEightEquiv.symm (finEightEquiv a)) *
        d8Equiv (finEightEquiv.symm (finEightEquiv b))
    rw [finEightEquiv.symm_apply_apply a, finEightEquiv.symm_apply_apply b]
    have hmul : finEightEquiv a * finEightEquiv b = finEightEquiv (cayleyIdx a b) :=
      gSeq_mul a b
    rw [hmul, finEightEquiv.symm_apply_apply]
    exact d8Seq_mul a b

private lemma rhoEquiv_gSeq (k : Fin 8) : rhoEquiv (gSeq k) = d8Seq k := by
  change d8Equiv (finEightEquiv.symm (finEightEquiv k)) = d8Equiv k
  rw [finEightEquiv.symm_apply_apply k]

/-- `rhoEquiv g₀ = DihedralGroup.r 0`. -/
@[simp] theorem rhoEquiv_g₀ : rhoEquiv g₀ = DihedralGroup.r 0 := rhoEquiv_gSeq 0
/-- `rhoEquiv g₁ = DihedralGroup.sr 0`. -/
@[simp] theorem rhoEquiv_g₁ : rhoEquiv g₁ = DihedralGroup.sr 0 := rhoEquiv_gSeq 1
/-- `rhoEquiv g₂ = DihedralGroup.sr 2`. -/
@[simp] theorem rhoEquiv_g₂ : rhoEquiv g₂ = DihedralGroup.sr 2 := rhoEquiv_gSeq 2
/-- `rhoEquiv g₃ = DihedralGroup.r 2`. -/
@[simp] theorem rhoEquiv_g₃ : rhoEquiv g₃ = DihedralGroup.r 2 := rhoEquiv_gSeq 3
/-- `rhoEquiv g₄ = DihedralGroup.sr 1`. -/
@[simp] theorem rhoEquiv_g₄ : rhoEquiv g₄ = DihedralGroup.sr 1 := rhoEquiv_gSeq 4
/-- `rhoEquiv g₅ = DihedralGroup.sr 3`. -/
@[simp] theorem rhoEquiv_g₅ : rhoEquiv g₅ = DihedralGroup.sr 3 := rhoEquiv_gSeq 5
/-- `rhoEquiv g₆ = DihedralGroup.r 1`. -/
@[simp] theorem rhoEquiv_g₆ : rhoEquiv g₆ = DihedralGroup.r 1 := rhoEquiv_gSeq 6
/-- `rhoEquiv g₇ = DihedralGroup.r 3`. -/
@[simp] theorem rhoEquiv_g₇ : rhoEquiv g₇ = DihedralGroup.r 3 := rhoEquiv_gSeq 7

/-- Explicit generator presentation of `rhoEquiv` in terms of the 90° rotation
`a = DihedralGroup.r 1` and reflection `x = DihedralGroup.sr 0` (`Id, x, a^2 x, a^2, a^3 x, ax,
a, a^3`). -/
theorem rhoEquiv_generators :
    let a : DihedralGroup 4 := DihedralGroup.r 1
    let x : DihedralGroup 4 := DihedralGroup.sr 0
    rhoEquiv g₀ = 1 ∧ rhoEquiv g₁ = x ∧ rhoEquiv g₂ = a ^ 2 * x ∧ rhoEquiv g₃ = a ^ 2 ∧
      rhoEquiv g₄ = a ^ 3 * x ∧ rhoEquiv g₅ = a * x ∧ rhoEquiv g₆ = a ∧ rhoEquiv g₇ = a ^ 3 := by
  simp only [rhoEquiv_g₀, rhoEquiv_g₁, rhoEquiv_g₂, rhoEquiv_g₃, rhoEquiv_g₄, rhoEquiv_g₅,
    rhoEquiv_g₆, rhoEquiv_g₇]
  decide

/-- `bicompConjGroup` is isomorphic to `DihedralGroup 4`. -/
theorem bicompConjGroup_iso_dihedralGroup_four : Nonempty (bicompConjGroup ≃* DihedralGroup 4) :=
  ⟨rhoEquiv⟩

end DihedralIsomorphism

section SubgroupClassification

/-- Klein four-subgroup `{g₀, g₁, g₂, g₃}` of `bicompConjGroup`. -/
def subKleinFour : Subgroup bicompConjGroup where
  carrier := {x | x = g₀ ∨ x = g₁ ∨ x = g₂ ∨ x = g₃}
  one_mem' := Or.inl g₀_eq_one.symm
  mul_mem' {a b} ha hb := by
    rcases ha with rfl | rfl | rfl | rfl <;>
      rcases hb with rfl | rfl | rfl | rfl <;> simp
  inv_mem' {a} ha := by
    rcases ha with rfl | rfl | rfl | rfl <;> simp

/-- Subgroup `{g₀, g₃, g₄, g₅}` of order `4` in `bicompConjGroup`. -/
def subConj45 : Subgroup bicompConjGroup where
  carrier := {x | x = g₀ ∨ x = g₃ ∨ x = g₄ ∨ x = g₅}
  one_mem' := Or.inl g₀_eq_one.symm
  mul_mem' {a b} ha hb := by
    rcases ha with rfl | rfl | rfl | rfl <;>
      rcases hb with rfl | rfl | rfl | rfl <;> simp
  inv_mem' {a} ha := by
    rcases ha with rfl | rfl | rfl | rfl <;> simp

/-- Cyclic subgroup `{g₀, g₃, g₆, g₇}` of order `4` in `bicompConjGroup`. -/
def subCyclic4 : Subgroup bicompConjGroup where
  carrier := {x | x = g₀ ∨ x = g₃ ∨ x = g₆ ∨ x = g₇}
  one_mem' := Or.inl g₀_eq_one.symm
  mul_mem' {a b} ha hb := by
    rcases ha with rfl | rfl | rfl | rfl <;>
      rcases hb with rfl | rfl | rfl | rfl <;> simp
  inv_mem' {a} ha := by
    rcases ha with rfl | rfl | rfl | rfl <;> simp

/-- Subgroup `{g₀, g₁}` of order `2` in `bicompConjGroup`. -/
def subOrderTwo₁ : Subgroup bicompConjGroup where
  carrier := {x | x = g₀ ∨ x = g₁}
  one_mem' := Or.inl g₀_eq_one.symm
  mul_mem' {a b} ha hb := by
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp
  inv_mem' {a} ha := by
    rcases ha with rfl | rfl <;> simp

/-- Subgroup `{g₀, g₂}` of order `2` in `bicompConjGroup`. -/
def subOrderTwo₂ : Subgroup bicompConjGroup where
  carrier := {x | x = g₀ ∨ x = g₂}
  one_mem' := Or.inl g₀_eq_one.symm
  mul_mem' {a b} ha hb := by
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp
  inv_mem' {a} ha := by
    rcases ha with rfl | rfl <;> simp

/-- Subgroup `{g₀, g₃}` of order `2` in `bicompConjGroup`. -/
def subOrderTwo₃ : Subgroup bicompConjGroup where
  carrier := {x | x = g₀ ∨ x = g₃}
  one_mem' := Or.inl g₀_eq_one.symm
  mul_mem' {a b} ha hb := by
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp
  inv_mem' {a} ha := by
    rcases ha with rfl | rfl <;> simp

/-- Subgroup `{g₀, g₄}` of order `2` in `bicompConjGroup`. -/
def subOrderTwo₄ : Subgroup bicompConjGroup where
  carrier := {x | x = g₀ ∨ x = g₄}
  one_mem' := Or.inl g₀_eq_one.symm
  mul_mem' {a b} ha hb := by
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp
  inv_mem' {a} ha := by
    rcases ha with rfl | rfl <;> simp

/-- Subgroup `{g₀, g₅}` of order `2` in `bicompConjGroup`. -/
def subOrderTwo₅ : Subgroup bicompConjGroup where
  carrier := {x | x = g₀ ∨ x = g₅}
  one_mem' := Or.inl g₀_eq_one.symm
  mul_mem' {a b} ha hb := by
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp
  inv_mem' {a} ha := by
    rcases ha with rfl | rfl <;> simp

private lemma natCard_subgroup_four {H : Subgroup bicompConjGroup}
    (v : Fin 4 → bicompConjGroup) (hv : Function.Injective v)
    (hmem : ∀ x, x ∈ H ↔ x = v 0 ∨ x = v 1 ∨ x = v 2 ∨ x = v 3) : Nat.card H = 4 := by
  let f : Fin 4 → H := fun k ↦ ⟨v k, (hmem (v k)).mpr (by fin_cases k <;> simp)⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun a b hab ↦ hv (congrArg Subtype.val hab), ?_⟩
    rintro ⟨x, hx⟩
    rcases (hmem x).mp hx with rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
  exact (Nat.card_congr (Equiv.ofBijective f hbij)).symm.trans (Nat.card_fin 4)

private lemma natCard_subgroup_two {H : Subgroup bicompConjGroup}
    {a b : bicompConjGroup} (hab : a ≠ b) (hmem : ∀ x, x ∈ H ↔ x = a ∨ x = b) :
    Nat.card H = 2 := by
  let f : Fin 2 → H := fun k ↦
    if k = 0 then ⟨a, (hmem a).mpr (Or.inl rfl)⟩ else ⟨b, (hmem b).mpr (Or.inr rfl)⟩
  have hbij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp only [f, Fin.isValue] at hij
      · rfl
      · exact absurd (congrArg Subtype.val hij) hab
      · exact absurd (congrArg Subtype.val hij).symm hab
      · rfl
    · rintro ⟨x, hx⟩
      rcases (hmem x).mp hx with rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  exact (Nat.card_congr (Equiv.ofBijective f hbij)).symm.trans (Nat.card_fin 2)

/-- `subKleinFour` has `4` elements. -/
theorem card_subKleinFour : Nat.card subKleinFour = 4 :=
  natCard_subgroup_four ![g₀, g₁, g₂, g₃]
    (fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp at h ⊢)
    (fun _ ↦ Iff.rfl)

/-- `subConj45` has `4` elements. -/
theorem card_subConj45 : Nat.card subConj45 = 4 :=
  natCard_subgroup_four ![g₀, g₃, g₄, g₅]
    (fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp at h ⊢)
    (fun _ ↦ Iff.rfl)

/-- `subCyclic4` has `4` elements. -/
theorem card_subCyclic4 : Nat.card subCyclic4 = 4 :=
  natCard_subgroup_four ![g₀, g₃, g₆, g₇]
    (fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp at h ⊢)
    (fun _ ↦ Iff.rfl)

/-- `subOrderTwo₁` has `2` elements. -/
theorem card_subOrderTwo₁ : Nat.card subOrderTwo₁ = 2 :=
  natCard_subgroup_two g₀_ne_g₁ (fun _ ↦ Iff.rfl)

/-- `subOrderTwo₂` has `2` elements. -/
theorem card_subOrderTwo₂ : Nat.card subOrderTwo₂ = 2 :=
  natCard_subgroup_two g₀_ne_g₂ (fun _ ↦ Iff.rfl)

/-- `subOrderTwo₃` has `2` elements. -/
theorem card_subOrderTwo₃ : Nat.card subOrderTwo₃ = 2 :=
  natCard_subgroup_two g₀_ne_g₃ (fun _ ↦ Iff.rfl)

/-- `subOrderTwo₄` has `2` elements. -/
theorem card_subOrderTwo₄ : Nat.card subOrderTwo₄ = 2 :=
  natCard_subgroup_two g₀_ne_g₄ (fun _ ↦ Iff.rfl)

/-- `subOrderTwo₅` has `2` elements. -/
theorem card_subOrderTwo₅ : Nat.card subOrderTwo₅ = 2 :=
  natCard_subgroup_two g₀_ne_g₅ (fun _ ↦ Iff.rfl)

/-- The trivial subgroup `⊥` of `bicompConjGroup` has `1` element. -/
theorem card_bot_subgroup : Nat.card (⊥ : Subgroup bicompConjGroup) = 1 :=
  Subgroup.card_bot

private noncomputable def properSubSeq : Fin 9 → Subgroup bicompConjGroup :=
  ![subKleinFour, subConj45, subCyclic4, subOrderTwo₁, subOrderTwo₂, subOrderTwo₃,
    subOrderTwo₄, subOrderTwo₅, ⊥]

private def properSubMemTable : Fin 9 → Fin 8 → Bool
  | 0 => ![true, true, true, true, false, false, false, false]
  | 1 => ![true, false, false, true, true, true, false, false]
  | 2 => ![true, false, false, true, false, false, true, true]
  | 3 => ![true, true, false, false, false, false, false, false]
  | 4 => ![true, false, true, false, false, false, false, false]
  | 5 => ![true, false, false, true, false, false, false, false]
  | 6 => ![true, false, false, false, true, false, false, false]
  | 7 => ![true, false, false, false, false, true, false, false]
  | 8 => ![true, false, false, false, false, false, false, false]

private lemma mem_properSubSeq_iff (i : Fin 9) (j : Fin 8) :
    gSeq j ∈ properSubSeq i ↔ properSubMemTable i j = true := by
  fin_cases i <;> fin_cases j <;>
    simp [properSubSeq, properSubMemTable, gSeq, subKleinFour, subConj45, subCyclic4,
      subOrderTwo₁, subOrderTwo₂, subOrderTwo₃, subOrderTwo₄, subOrderTwo₅, g₀_eq_one]

private lemma properSubSeq_injective : Function.Injective properSubSeq := by
  intro a b hab
  have hmem : ∀ j : Fin 8, properSubMemTable a j = properSubMemTable b j := by
    intro j
    have h1 := mem_properSubSeq_iff a j
    have h2 := mem_properSubSeq_iff b j
    rw [hab] at h1
    cases ha : properSubMemTable a j <;> cases hb : properSubMemTable b j
    · rfl
    · exact absurd (h1.mp (h2.mpr hb)) (by simp [ha])
    · exact absurd (h2.mp (h1.mpr ha)) (by simp [hb])
    · rfl
  have hdec : ∀ a b : Fin 9, (∀ j : Fin 8, properSubMemTable a j = properSubMemTable b j) →
      a = b := by decide
  exact hdec a b hmem

private lemma properSubSeq_ne_top (i : Fin 9) : properSubSeq i ≠ ⊤ := by
  have hex : ∃ j : Fin 8, properSubMemTable i j = false := by
    revert i; decide
  obtain ⟨j, hj⟩ := hex
  intro htop
  have hmem : gSeq j ∈ properSubSeq i := htop.symm ▸ Subgroup.mem_top (gSeq j)
  rw [mem_properSubSeq_iff, hj] at hmem
  exact Bool.false_ne_true hmem

/-- The nine proper subgroups of `bicompConjGroup` are pairwise distinct. -/
theorem properSubgroups_nodup :
    ([subKleinFour, subConj45, subCyclic4, subOrderTwo₁, subOrderTwo₂, subOrderTwo₃,
      subOrderTwo₄, subOrderTwo₅, ⊥] : List (Subgroup bicompConjGroup)).Nodup := by
  have hlist :
      ([subKleinFour, subConj45, subCyclic4, subOrderTwo₁, subOrderTwo₂, subOrderTwo₃,
        subOrderTwo₄, subOrderTwo₅, ⊥] : List (Subgroup bicompConjGroup)) =
        (List.finRange 9).map properSubSeq := by
    simp [List.finRange, properSubSeq]
  rw [hlist]
  exact (List.nodup_finRange 9).map properSubSeq_injective

private lemma subgroup_ext {H K : Subgroup bicompConjGroup}
    (h1 : g₁ ∈ H ↔ g₁ ∈ K) (h2 : g₂ ∈ H ↔ g₂ ∈ K) (h3 : g₃ ∈ H ↔ g₃ ∈ K)
    (h4 : g₄ ∈ H ↔ g₄ ∈ K) (h5 : g₅ ∈ H ↔ g₅ ∈ K) (h6 : g₆ ∈ H ↔ g₆ ∈ K)
    (h7 : g₇ ∈ H ↔ g₇ ∈ K) : H = K := by
  ext x
  obtain ⟨k, rfl⟩ := exists_gSeq_eq x
  fin_cases k
  · simp [gSeq, g₀_eq_one]
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7

private lemma eq_top_of_mem_all {H : Subgroup bicompConjGroup}
    (h1 : g₁ ∈ H) (h2 : g₂ ∈ H) (h3 : g₃ ∈ H) (h4 : g₄ ∈ H)
    (h5 : g₅ ∈ H) (h6 : g₆ ∈ H) (h7 : g₇ ∈ H) : H = ⊤ := by
  rw [eq_top_iff]
  intro x _
  obtain ⟨k, rfl⟩ := exists_gSeq_eq x
  fin_cases k
  · simp [gSeq, g₀_eq_one]
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7

private lemma eq_subCyclic4_of_g₆ {H : Subgroup bicompConjGroup} (hH : H ≠ ⊤)
    (h6 : g₆ ∈ H) : H = subCyclic4 := by
  have h3 : g₃ ∈ H := g₆_mul_g₆ ▸ H.mul_mem h6 h6
  have h7 : g₇ ∈ H := g₃_mul_g₆ ▸ H.mul_mem h3 h6
  have hn1 : g₁ ∉ H := fun h1 ↦ hH (eq_top_of_mem_all h1
    (g₁_mul_g₃ ▸ H.mul_mem h1 h3) h3 (g₁_mul_g₆ ▸ H.mul_mem h1 h6)
    (g₆_mul_g₁ ▸ H.mul_mem h6 h1) h6 h7)
  have hn2 : g₂ ∉ H := fun h2 ↦ hn1 (g₂_mul_g₃ ▸ H.mul_mem h2 h3)
  have hn4 : g₄ ∉ H := fun h4 ↦ hn2 (g₄_mul_g₆ ▸ H.mul_mem h4 h6)
  have hn5 : g₅ ∉ H := fun h5 ↦ hn1 (g₅_mul_g₆ ▸ H.mul_mem h5 h6)
  apply subgroup_ext <;> simp [subCyclic4, h3, h6, h7, hn1, hn2, hn4, hn5]

/-- Complete classification of proper subgroups of `bicompConjGroup`: every proper subgroup is one
of the three order-`4` subgroups (`subKleinFour`, `subConj45`, `subCyclic4`), the five order-`2`
subgroups (`subOrderTwo₁`..`subOrderTwo₅`), or the trivial subgroup `⊥`. -/
theorem proper_subgroup_classification (H : Subgroup bicompConjGroup) (hH : H ≠ ⊤) :
    H = subKleinFour ∨ H = subConj45 ∨ H = subCyclic4 ∨
      H = subOrderTwo₁ ∨ H = subOrderTwo₂ ∨ H = subOrderTwo₃ ∨
      H = subOrderTwo₄ ∨ H = subOrderTwo₅ ∨ H = ⊥ := by
  by_cases h6 : g₆ ∈ H
  · exact Or.inr (Or.inr (Or.inl (eq_subCyclic4_of_g₆ hH h6)))
  by_cases h7 : g₇ ∈ H
  · exact Or.inr (Or.inr (Or.inl (eq_subCyclic4_of_g₆ hH (g₇_inv ▸ H.inv_mem h7))))
  have h14 : g₁ ∈ H → g₄ ∈ H → False := fun h1 h4 ↦ h6 (g₁_mul_g₄ ▸ H.mul_mem h1 h4)
  have h15 : g₁ ∈ H → g₅ ∈ H → False := fun h1 h5 ↦ h7 (g₁_mul_g₅ ▸ H.mul_mem h1 h5)
  have h24 : g₂ ∈ H → g₄ ∈ H → False := fun h2 h4 ↦ h7 (g₂_mul_g₄ ▸ H.mul_mem h2 h4)
  have h25 : g₂ ∈ H → g₅ ∈ H → False := fun h2 h5 ↦ h6 (g₂_mul_g₅ ▸ H.mul_mem h2 h5)
  by_cases h3 : g₃ ∈ H
  · by_cases h1 : g₁ ∈ H
    · have h2 : g₂ ∈ H := g₁_mul_g₃ ▸ H.mul_mem h1 h3
      have hn4 : g₄ ∉ H := fun h4 ↦ h14 h1 h4
      have hn5 : g₅ ∉ H := fun h5 ↦ h15 h1 h5
      exact Or.inl (by apply subgroup_ext <;> simp [subKleinFour, h1, h2, h3, hn4, hn5, h6, h7])
    · have hn2 : g₂ ∉ H := fun h2 ↦ h1 (g₂_mul_g₃ ▸ H.mul_mem h2 h3)
      by_cases h4 : g₄ ∈ H
      · have h5 : g₅ ∈ H := g₃_mul_g₄ ▸ H.mul_mem h3 h4
        exact Or.inr (Or.inl
          (by apply subgroup_ext <;> simp [subConj45, h1, hn2, h3, h4, h5, h6, h7]))
      · have hn5 : g₅ ∉ H := fun h5 ↦ h4 (g₃_mul_g₅ ▸ H.mul_mem h3 h5)
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          (by apply subgroup_ext <;> simp [subOrderTwo₃, h1, hn2, h3, h4, hn5, h6, h7]))))))
  · have h12 : g₁ ∈ H → g₂ ∈ H → False := fun h1 h2 ↦ h3 (g₁_mul_g₂ ▸ H.mul_mem h1 h2)
    have h45 : g₄ ∈ H → g₅ ∈ H → False := fun h4 h5 ↦ h3 (g₄_mul_g₅ ▸ H.mul_mem h4 h5)
    by_cases h1 : g₁ ∈ H
    · have hn2 : g₂ ∉ H := fun h2 ↦ h12 h1 h2
      have hn4 : g₄ ∉ H := fun h4 ↦ h14 h1 h4
      have hn5 : g₅ ∉ H := fun h5 ↦ h15 h1 h5
      exact Or.inr (Or.inr (Or.inr (Or.inl
        (by apply subgroup_ext <;> simp [subOrderTwo₁, h1, hn2, h3, hn4, hn5, h6, h7]))))
    by_cases h2 : g₂ ∈ H
    · have hn4 : g₄ ∉ H := fun h4 ↦ h24 h2 h4
      have hn5 : g₅ ∉ H := fun h5 ↦ h25 h2 h5
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (by apply subgroup_ext <;> simp [subOrderTwo₂, h1, h2, h3, hn4, hn5, h6, h7])))))
    by_cases h4 : g₄ ∈ H
    · have hn5 : g₅ ∉ H := fun h5 ↦ h45 h4 h5
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (by apply subgroup_ext <;> simp [subOrderTwo₄, h1, h2, h3, h4, hn5, h6, h7])))))))
    by_cases h5 : g₅ ∈ H
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (by apply subgroup_ext <;> simp [subOrderTwo₅, h1, h2, h3, h4, h5, h6, h7]))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (by apply subgroup_ext <;> simp [h1, h2, h3, h4, h5, h6, h7]))))))))

/-- There are exactly `9` proper subgroups of `bicompConjGroup`. -/
theorem card_proper_subgroups : Nat.card { H : Subgroup bicompConjGroup // H ≠ ⊤ } = 9 := by
  let f : Fin 9 → { H : Subgroup bicompConjGroup // H ≠ ⊤ } :=
    fun k ↦ ⟨properSubSeq k, properSubSeq_ne_top k⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun a b hab ↦ properSubSeq_injective (congrArg Subtype.val hab), ?_⟩
    rintro ⟨H, hH⟩
    rcases proper_subgroup_classification H hH with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact ⟨0, rfl⟩
      | exact ⟨1, rfl⟩
      | exact ⟨2, rfl⟩
      | exact ⟨3, rfl⟩
      | exact ⟨4, rfl⟩
      | exact ⟨5, rfl⟩
      | exact ⟨6, rfl⟩
      | exact ⟨7, rfl⟩
      | exact ⟨8, rfl⟩
  exact (Nat.card_congr (Equiv.ofBijective f hbij)).symm.trans (Nat.card_fin 9)

end SubgroupClassification

section NormProductsAndInvertibility

private lemma idemComp₁_conj1 (s : Bicomplex) : idemComp₁ (conj1 s) = idemComp₂ s := by
  rw [conj1_idem, idemComp₁_mkIdem]
private lemma idemComp₂_conj1 (s : Bicomplex) : idemComp₂ (conj1 s) = idemComp₁ s := by
  rw [conj1_idem, idemComp₂_mkIdem]
private lemma idemComp₁_conj2 (s : Bicomplex) : idemComp₁ (conj2 s) = star (idemComp₂ s) := by
  rw [conj2_idem, idemComp₁_mkIdem]
private lemma idemComp₂_conj2 (s : Bicomplex) : idemComp₂ (conj2 s) = star (idemComp₁ s) := by
  rw [conj2_idem, idemComp₂_mkIdem]
private lemma idemComp₁_conj3 (s : Bicomplex) : idemComp₁ (conj3 s) = star (idemComp₁ s) := by
  rw [conj3_idem, idemComp₁_mkIdem]
private lemma idemComp₂_conj3 (s : Bicomplex) : idemComp₂ (conj3 s) = star (idemComp₂ s) := by
  rw [conj3_idem, idemComp₂_mkIdem]
private lemma idemComp₁_conj4 (s : Bicomplex) : idemComp₁ (conj4 s) = idemComp₁ s := by
  rw [conj4_idem, idemComp₁_mkIdem]
private lemma idemComp₂_conj4 (s : Bicomplex) : idemComp₂ (conj4 s) = star (idemComp₂ s) := by
  rw [conj4_idem, idemComp₂_mkIdem]
private lemma idemComp₁_conj5 (s : Bicomplex) : idemComp₁ (conj5 s) = star (idemComp₁ s) := by
  rw [conj5_idem, idemComp₁_mkIdem]
private lemma idemComp₂_conj5 (s : Bicomplex) : idemComp₂ (conj5 s) = idemComp₂ s := by
  rw [conj5_idem, idemComp₂_mkIdem]
private lemma idemComp₁_pseudoConj6 (s : Bicomplex) :
    idemComp₁ (pseudoConj6 s) = star (idemComp₂ s) := by
  rw [pseudoConj6_idem, idemComp₁_mkIdem]
private lemma idemComp₂_pseudoConj6 (s : Bicomplex) :
    idemComp₂ (pseudoConj6 s) = idemComp₁ s := by
  rw [pseudoConj6_idem, idemComp₂_mkIdem]
private lemma idemComp₁_pseudoConj7 (s : Bicomplex) :
    idemComp₁ (pseudoConj7 s) = idemComp₂ s := by
  rw [pseudoConj7_idem, idemComp₁_mkIdem]
private lemma idemComp₂_pseudoConj7 (s : Bicomplex) :
    idemComp₂ (pseudoConj7 s) = star (idemComp₁ s) := by
  rw [pseudoConj7_idem, idemComp₂_mkIdem]

private lemma complex_mul_star (z : ℂ) : z * star z = (Complex.normSq z : ℂ) := by
  apply Complex.ext <;> simp [Complex.normSq_apply]
  ring

/-- Product of `s` with all seven nontrivial conjugates and pseudo-conjugates equals the real
scalar `|idemComp₁ s|^4 * |idemComp₂ s|^4`. -/
theorem prod_all_conj_eq (s : Bicomplex) :
    s * conj1 s * conj2 s * conj3 s * conj4 s * conj5 s * pseudoConj6 s * pseudoConj7 s =
      algebraMap ℝ Bicomplex
        (Complex.normSq (idemComp₁ s) ^ 2 * Complex.normSq (idemComp₂ s) ^ 2) := by
  apply ext_idemComp <;>
    simp only [idemComp₁_mul, idemComp₂_mul, idemComp₁_algebraMap_real,
      idemComp₂_algebraMap_real, Complex.ofReal_mul, Complex.ofReal_pow, ← complex_mul_star,
      idemComp₁_conj1, idemComp₂_conj1, idemComp₁_conj2, idemComp₂_conj2,
      idemComp₁_conj3, idemComp₂_conj3, idemComp₁_conj4, idemComp₂_conj4,
      idemComp₁_conj5, idemComp₂_conj5, idemComp₁_pseudoConj6, idemComp₂_pseudoConj6,
      idemComp₁_pseudoConj7, idemComp₂_pseudoConj7] <;>
    ring

/-- Product over the Klein four-subgroup `{†₀, †₁, †₂, †₃}` equals the real scalar
`|idemComp₁ s|^2 * |idemComp₂ s|^2`. -/
theorem prod_klein_conj_eq (s : Bicomplex) :
    s * conj1 s * conj2 s * conj3 s =
      algebraMap ℝ Bicomplex (Complex.normSq (idemComp₁ s) * Complex.normSq (idemComp₂ s)) := by
  apply ext_idemComp <;>
    simp only [idemComp₁_mul, idemComp₂_mul, idemComp₁_algebraMap_real,
      idemComp₂_algebraMap_real, Complex.ofReal_mul, ← complex_mul_star,
      idemComp₁_conj1, idemComp₂_conj1, idemComp₁_conj2, idemComp₂_conj2,
      idemComp₁_conj3, idemComp₂_conj3] <;>
    ring

/-- Product over the cyclic subgroup `{†₀, †₃, ‡₆, ‡₇}` equals the real scalar
`|idemComp₁ s|^2 * |idemComp₂ s|^2`. -/
theorem prod_cyclic_conj_eq (s : Bicomplex) :
    s * conj3 s * pseudoConj6 s * pseudoConj7 s =
      algebraMap ℝ Bicomplex (Complex.normSq (idemComp₁ s) * Complex.normSq (idemComp₂ s)) := by
  apply ext_idemComp <;>
    simp only [idemComp₁_mul, idemComp₂_mul, idemComp₁_algebraMap_real,
      idemComp₂_algebraMap_real, Complex.ofReal_mul, ← complex_mul_star,
      idemComp₁_conj3, idemComp₂_conj3, idemComp₁_pseudoConj6, idemComp₂_pseudoConj6,
      idemComp₁_pseudoConj7, idemComp₂_pseudoConj7] <;>
    ring

/-- Product over the order-`4` subgroup `{†₀, †₃, †₄, †₅}` equals
`mkIdem (|idemComp₁ s|^4) (|idemComp₂ s|^4)`. -/
theorem prod_conj0345_eq (s : Bicomplex) :
    s * conj3 s * conj4 s * conj5 s =
      mkIdem (Complex.normSq (idemComp₁ s) ^ 2) (Complex.normSq (idemComp₂ s) ^ 2) := by
  apply ext_idemComp <;>
    simp only [idemComp₁_mul, idemComp₂_mul, idemComp₁_mkIdem, idemComp₂_mkIdem,
      ← complex_mul_star, idemComp₁_conj3, idemComp₂_conj3, idemComp₁_conj4, idemComp₂_conj4,
      idemComp₁_conj5, idemComp₂_conj5] <;>
    ring

/-- The product `s * conj3 s * conj4 s * conj5 s` always lies in the hyperbolic subalgebra
`𝔻(j₁)`. -/
theorem prod_conj0345_mem_hyperbolicSubalgebra (s : Bicomplex) :
    s * conj3 s * conj4 s * conj5 s ∈ hyperbolicSubalgebra := by
  rw [prod_conj0345_eq, mem_hyperbolicSubalgebra_iff]
  refine ⟨2⁻¹ * (Complex.normSq (idemComp₁ s) ^ 2 + Complex.normSq (idemComp₂ s) ^ 2),
    2⁻¹ * (Complex.normSq (idemComp₁ s) ^ 2 - Complex.normSq (idemComp₂ s) ^ 2), ?_⟩
  apply ext_idemComp <;>
    simp only [idemComp₁_mkIdem, idemComp₂_mkIdem, idemComp₁_add, idemComp₂_add,
      idemComp₁_algebraMap_real, idemComp₂_algebraMap_real, idemComp₁_smul, idemComp₂_smul,
      idemComp₁_j₁, idemComp₂_j₁, Complex.real_smul] <;>
    push_cast <;>
    ring

/-- Counterexample at the idempotent `e₁` disproving the literal second invertibility criterion
`s * conj3 s * conj4 s * conj5 s ≠ 0`: the product equals `e₁ ≠ 0`, yet `e₁` is not a unit. -/
theorem errata_invertibility_bullet2_counterexample :
    e₁ * conj3 e₁ * conj4 e₁ * conj5 e₁ ≠ 0 ∧ ¬ IsUnit e₁ := by
  refine ⟨by simp, ?_⟩
  rw [not_isUnit_iff_idemComp_eq_zero]
  exact Or.inr idemComp₂_e₁

/-- Direct refutation of the literal display equation at `comm_Alg.tex:467`: at `s = e₁`,
`s * conj3 s * conj4 s * conj5 s = e₁` whereas `|z_{e₁}|^2 |z_{e₂}|^2 = 0`. -/
theorem errata_prod_conj0345_ne_real_norm :
    ∃ s : Bicomplex, s * conj3 s * conj4 s * conj5 s ≠
      algebraMap ℝ Bicomplex (Complex.normSq (idemComp₁ s) * Complex.normSq (idemComp₂ s)) := by
  refine ⟨e₁, ?_⟩
  simp

/-- Direct refutation of the literal second bullet of Theorem 15 (`comm_Alg.tex:474`):
invertibility of `s` is not equivalent to `s * conj3 s * conj4 s * conj5 s ≠ 0`. -/
theorem errata_not_invertible_iff_prod_conj0345_ne_zero :
    ¬ (∀ s : Bicomplex, IsUnit s ↔ s * conj3 s * conj4 s * conj5 s ≠ 0) := by
  intro h
  obtain ⟨hne, hnu⟩ := errata_invertibility_bullet2_counterexample
  exact hnu ((h e₁).mpr hne)

private lemma algebraMap_real_ne_zero_iff (r : ℝ) : algebraMap ℝ Bicomplex r ≠ 0 ↔ r ≠ 0 := by
  rw [ne_eq, eq_zero_iff_idemComp, idemComp₁_algebraMap_real, idemComp₂_algebraMap_real,
    and_self, Complex.ofReal_eq_zero]

private lemma normSq_mul_ne_zero_iff (s : Bicomplex) :
    Complex.normSq (idemComp₁ s) * Complex.normSq (idemComp₂ s) ≠ 0 ↔ IsUnit s := by
  rw [mul_ne_zero_iff, ne_eq, Complex.normSq_eq_zero, ne_eq, Complex.normSq_eq_zero,
    isUnit_iff_idemComp_ne_zero]

private lemma normSq_pow_mul_ne_zero_iff (s : Bicomplex) :
    Complex.normSq (idemComp₁ s) ^ 2 * Complex.normSq (idemComp₂ s) ^ 2 ≠ 0 ↔ IsUnit s := by
  simp [isUnit_iff_idemComp_ne_zero]

/-- `s` is invertible iff `s * conj1 s * conj2 s * conj3 s ≠ 0`. -/
theorem isUnit_iff_prod_klein_ne_zero (s : Bicomplex) :
    IsUnit s ↔ s * conj1 s * conj2 s * conj3 s ≠ 0 := by
  rw [prod_klein_conj_eq, algebraMap_real_ne_zero_iff, normSq_mul_ne_zero_iff]

/-- Repaired second invertibility criterion: `s` is invertible iff
`s * conj3 s * conj4 s * conj5 s` is a unit. -/
theorem isUnit_iff_prod_conj0345_isUnit (s : Bicomplex) :
    IsUnit s ↔ IsUnit (s * conj3 s * conj4 s * conj5 s) := by
  rw [prod_conj0345_eq, isUnit_iff_idemComp_ne_zero, isUnit_iff_idemComp_ne_zero,
    idemComp₁_mkIdem, idemComp₂_mkIdem]
  simp

/-- `s` is invertible iff `s * conj3 s * pseudoConj6 s * pseudoConj7 s ≠ 0`. -/
theorem isUnit_iff_prod_cyclic_ne_zero (s : Bicomplex) :
    IsUnit s ↔ s * conj3 s * pseudoConj6 s * pseudoConj7 s ≠ 0 := by
  rw [prod_cyclic_conj_eq, algebraMap_real_ne_zero_iff, normSq_mul_ne_zero_iff]

/-- `s` is invertible iff
`s * conj1 s * conj2 s * conj3 s * conj4 s * conj5 s * pseudoConj6 s * pseudoConj7 s ≠ 0`. -/
theorem isUnit_iff_prod_all_ne_zero (s : Bicomplex) :
    IsUnit s ↔
      s * conj1 s * conj2 s * conj3 s * conj4 s * conj5 s * pseudoConj6 s * pseudoConj7 s ≠ 0 := by
  rw [prod_all_conj_eq, algebraMap_real_ne_zero_iff, normSq_pow_mul_ne_zero_iff]

/-- Equivalence of all four repaired invertibility conditions for a bicomplex number `s`. -/
theorem invertibility_four_conditions_tfae (s : Bicomplex) :
    List.TFAE
      [s * conj1 s * conj2 s * conj3 s ≠ 0,
        IsUnit (s * conj3 s * conj4 s * conj5 s),
        s * conj3 s * pseudoConj6 s * pseudoConj7 s ≠ 0,
        s * conj1 s * conj2 s * conj3 s * conj4 s * conj5 s *
          pseudoConj6 s * pseudoConj7 s ≠ 0] := by
  apply List.tfae_of_forall (b := IsUnit s)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (isUnit_iff_prod_klein_ne_zero s).symm
  · exact (isUnit_iff_prod_conj0345_isUnit s).symm
  · exact (isUnit_iff_prod_cyclic_ne_zero s).symm
  · exact (isUnit_iff_prod_all_ne_zero s).symm

/-- Unified five-way equivalence between `IsUnit s` and all four repaired invertibility
conditions of Theorem 15 (`comm_Alg.tex:470-482`). -/
theorem isUnit_tfae_four_conditions (s : Bicomplex) :
    List.TFAE
      [IsUnit s,
        s * conj1 s * conj2 s * conj3 s ≠ 0,
        IsUnit (s * conj3 s * conj4 s * conj5 s),
        s * conj3 s * pseudoConj6 s * pseudoConj7 s ≠ 0,
        s * conj1 s * conj2 s * conj3 s * conj4 s * conj5 s *
          pseudoConj6 s * pseudoConj7 s ≠ 0] := by
  apply List.tfae_of_forall (b := IsUnit s)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact Iff.rfl
  · exact (isUnit_iff_prod_klein_ne_zero s).symm
  · exact (isUnit_iff_prod_conj0345_isUnit s).symm
  · exact (isUnit_iff_prod_cyclic_ne_zero s).symm
  · exact (isUnit_iff_prod_all_ne_zero s).symm

private lemma ringInverse_eq_mul_ringInverse_mul {s t : Bicomplex}
    (hs : IsUnit s) (hst : IsUnit (s * t)) :
    Ring.inverse s = t * Ring.inverse (s * t) := by
  calc Ring.inverse s
      = Ring.inverse s * ((s * t) * Ring.inverse (s * t)) := by
          rw [Ring.mul_inverse_cancel _ hst, mul_one]
    _ = (Ring.inverse s * s) * (t * Ring.inverse (s * t)) := by ring
    _ = t * Ring.inverse (s * t) := by rw [Ring.inverse_mul_cancel _ hs, one_mul]

/-- Explicit inverse formula via the Klein four-subgroup `{†₀, †₁, †₂, †₃}`. -/
theorem ringInverse_eq_klein {s : Bicomplex} (hs : IsUnit s) :
    Ring.inverse s =
      (conj1 s * conj2 s * conj3 s) * Ring.inverse (s * conj1 s * conj2 s * conj3 s) := by
  have hunit : IsUnit (s * conj1 s * conj2 s * conj3 s) := by
    rw [prod_klein_conj_eq]
    exact IsUnit.map (algebraMap ℝ Bicomplex) (Ne.isUnit ((normSq_mul_ne_zero_iff s).mpr hs))
  have hmul : s * (conj1 s * conj2 s * conj3 s) = s * conj1 s * conj2 s * conj3 s := by ring
  rw [ringInverse_eq_mul_ringInverse_mul hs (hmul.symm ▸ hunit), hmul]

/-- Explicit inverse formula via the order-`4` subgroup `{†₀, †₃, †₄, †₅}`. -/
theorem ringInverse_eq_conj0345 {s : Bicomplex} (hs : IsUnit s) :
    Ring.inverse s =
      (conj3 s * conj4 s * conj5 s) * Ring.inverse (s * conj3 s * conj4 s * conj5 s) := by
  have hunit : IsUnit (s * conj3 s * conj4 s * conj5 s) :=
    (isUnit_iff_prod_conj0345_isUnit s).mp hs
  have hmul : s * (conj3 s * conj4 s * conj5 s) = s * conj3 s * conj4 s * conj5 s := by ring
  rw [ringInverse_eq_mul_ringInverse_mul hs (hmul.symm ▸ hunit), hmul]

/-- Explicit inverse formula via the cyclic subgroup `{†₀, †₃, ‡₆, ‡₇}`. -/
theorem ringInverse_eq_cyclic {s : Bicomplex} (hs : IsUnit s) :
    Ring.inverse s =
      (conj3 s * pseudoConj6 s * pseudoConj7 s) *
        Ring.inverse (s * conj3 s * pseudoConj6 s * pseudoConj7 s) := by
  have hunit : IsUnit (s * conj3 s * pseudoConj6 s * pseudoConj7 s) := by
    rw [prod_cyclic_conj_eq]
    exact IsUnit.map (algebraMap ℝ Bicomplex) (Ne.isUnit ((normSq_mul_ne_zero_iff s).mpr hs))
  have hmul :
      s * (conj3 s * pseudoConj6 s * pseudoConj7 s) =
        s * conj3 s * pseudoConj6 s * pseudoConj7 s := by ring
  rw [ringInverse_eq_mul_ringInverse_mul hs (hmul.symm ▸ hunit), hmul]

/-- Explicit inverse formula via the full group of eight conjugates and pseudo-conjugates. -/
theorem ringInverse_eq_all {s : Bicomplex} (hs : IsUnit s) :
    Ring.inverse s =
      (conj1 s * conj2 s * conj3 s * conj4 s * conj5 s * pseudoConj6 s * pseudoConj7 s) *
        Ring.inverse (s * conj1 s * conj2 s * conj3 s * conj4 s * conj5 s *
          pseudoConj6 s * pseudoConj7 s) := by
  have hunit :
      IsUnit (s * conj1 s * conj2 s * conj3 s * conj4 s * conj5 s *
        pseudoConj6 s * pseudoConj7 s) := by
    rw [prod_all_conj_eq]
    exact IsUnit.map (algebraMap ℝ Bicomplex) (Ne.isUnit ((normSq_pow_mul_ne_zero_iff s).mpr hs))
  have hmul :
      s * (conj1 s * conj2 s * conj3 s * conj4 s * conj5 s * pseudoConj6 s * pseudoConj7 s) =
        s * conj1 s * conj2 s * conj3 s * conj4 s * conj5 s * pseudoConj6 s * pseudoConj7 s := by
    ring
  rw [ringInverse_eq_mul_ringInverse_mul hs (hmul.symm ▸ hunit), hmul]

end NormProductsAndInvertibility

end Papers.arxiv_2207_06636
