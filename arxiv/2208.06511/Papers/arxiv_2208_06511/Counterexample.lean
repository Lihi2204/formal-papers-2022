module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George M. Bergman, "An elementary result on
   infinite and finite direct sums of modules", arXiv:2208.06511,
   https://arxiv.org/abs/2208.06511. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Finiteness.Defs

import Mathlib.LinearAlgebra.DirectSum.Basis
import Mathlib.LinearAlgebra.DirectSum.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Algebra.DirectSum.Internal

/-!
# Parity Counterexample to Eliminating the Direct Summand in Finite Direct-Sum Relations

Let `k` be a field, let `A = Fin a → k` and `B = Fin b → k` with `a % 2 ≠ b % 2`, and let
`C_i = D_j = Fin 2 → k` for all `i, j ∈ ℕ`. Both external direct sums
`A × ⨁ _ : ℕ, (Fin 2 → k)` and `B × ⨁ _ : ℕ, (Fin 2 → k)` have countably infinite `k`-dimension,
hence are `k`-linearly isomorphic. Nevertheless, any finite direct sum combining `A` with finitely
many copies of `Fin 2 → k` has dimension congruent to `a (mod 2)`, whereas any finite direct sum
combining `B` with finitely many copies of `Fin 2 → k` has dimension congruent to `b (mod 2)`.
Consequently, no finite isomorphism or internal equality can hold using only the original summands,
showing that the direct summand `Y` in the finite direct-sum relation cannot be eliminated.

## Main declarations

- `Papers.arxiv_2208_06511.countable_even_odd_linearEquiv`: for any field `k` and `a b : ℕ`,
  `((Fin a → k) × ⨁ _ : ℕ, (Fin 2 → k)) ≃ₗ[k] ((Fin b → k) × ⨁ _ : ℕ, (Fin 2 → k))` is nonempty.
- `Papers.arxiv_2208_06511.not_linearEquiv_finite_original_summands`: when `a % 2 ≠ b % 2`, no
  `k`-linear equivalence exists between
  `(Fin a → k) × (⨁ _ : I₁, (Fin 2 → k)) × (⨁ _ : J₁, (Fin 2 → k))` and
  `(Fin b → k) × (⨁ _ : I₂, (Fin 2 → k)) × (⨁ _ : J₂, (Fin 2 → k))` for any finite index sets
  `I₁ I₂ J₁ J₂ : Finset ℕ`.
- `Papers.arxiv_2208_06511.not_linearEquiv_finite_original_summands_symm`: the symmetric
  specialization without cross-mixing, proving `IsEmpty (((Fin a → k) × ⨁ _ : I₀, (Fin 2 → k))
  ≃ₗ[k] ((Fin b → k) × ⨁ _ : J₀, (Fin 2 → k)))` whenever `a % 2 ≠ b % 2`.
- `Papers.arxiv_2208_06511.exists_internal_directSum_no_finite_original_summand_eq`: inside
  `M := (Fin a → k) × ⨁ _ : ℕ, (Fin 2 → k)` with `a % 2 ≠ b % 2`, constructs two internal
  direct-sum decompositions `A ⊕ (⨁ i : ℕ, C i) = M = B ⊕ (⨁ j : ℕ, D j)` into finitely
  generated submodules of dimensions `a`, `b`, and `2` respectively such that
  `A ⊔ ⨆ i ∈ I₀, C i ≠ B ⊔ ⨆ j ∈ J₀, D j` for all `I₀ J₀ : Finset ℕ`.
- `Papers.arxiv_2208_06511.exists_directSummand_linearEquiv_odd_even`: positive witness showing
  that introducing a direct summand `Y` of `Fin 2 → k` restores a finite linear equivalence
  `((Fin 1 → k) × Y) ≃ₗ[k] ((Fin 0 → k) × ⨁ _ : ({0} : Finset ℕ), (Fin 2 → k))` (and likewise
  for `a = 1`, `b = 2`), together with concrete `ℚ`-witnesses.

## Source correspondence

Corresponds to Section 3 (first two paragraphs) of George M. Bergman, *An elementary result on
infinite and finite direct sums of modules* (`main.tex`,
, lines 326–352), referring back to , ,
, and :

-  & :
  `Papers.arxiv_2208_06511.countable_even_odd_linearEquiv`.
-  & :
  `Papers.arxiv_2208_06511.not_linearEquiv_finite_original_summands`,
  `Papers.arxiv_2208_06511.not_linearEquiv_finite_original_summands_symm`,
  `Papers.arxiv_2208_06511.not_linearEquiv_finite_original_summands_rat`.
- , , & :
  `Papers.arxiv_2208_06511.exists_internal_directSum_no_finite_original_summand_eq`,
  `Papers.arxiv_2208_06511.exists_internal_directSum_no_finite_original_summand_eq_rat`.
-  &  (necessity vs. sufficiency of the direct summand
  `Y`): `Papers.arxiv_2208_06511.exists_directSummand_linearEquiv_odd_even`,
  `Papers.arxiv_2208_06511.exists_directSummand_linearEquiv_one_two`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_06511

open scoped DirectSum

section ParityCounterexample

/-- Explicit bijection between `Fin a ⊕ (ℕ × Fin 2)` and `ℕ`. -/
private def finSumNatProdFinTwoEquivNat (a : ℕ) : Fin a ⊕ (ℕ × Fin 2) ≃ ℕ where
  toFun
    | Sum.inl i => i.val
    | Sum.inr (n, r) => a + (2 * n + r.val)
  invFun m :=
    if h : m < a then Sum.inl ⟨m, h⟩
    else Sum.inr ((m - a) / 2, ⟨(m - a) % 2, Nat.mod_lt _ (by decide)⟩)
  left_inv x := by
    rcases x with ⟨i, hi⟩ | ⟨n, ⟨r, hr⟩⟩
    · simp [hi]
    · have hnot : ¬ (a + (2 * n + r) < a) := by omega
      simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel_left]
      have hdiv : (2 * n + r) / 2 = n := by omega
      have hmod : (2 * n + r) % 2 = r := by omega
      simp [hdiv, hmod]
  right_inv m := by
    by_cases h : m < a
    · simp [h]
    · simp only [h, ↓reduceDIte]
      omega

/-- Explicit bijection between `Fin a ⊕ (ℕ × Fin 2)` and `Fin b ⊕ (ℕ × Fin 2)`. -/
private def finSumNatProdFinTwoEquiv (a b : ℕ) :
    Fin a ⊕ (ℕ × Fin 2) ≃ Fin b ⊕ (ℕ × Fin 2) :=
  (finSumNatProdFinTwoEquivNat a).trans (finSumNatProdFinTwoEquivNat b).symm

/-- Standard basis of `(Fin a → k) × ⨁ _ : ℕ, (Fin 2 → k)` indexed by `Fin a ⊕ (ℕ × Fin 2)`. -/
private noncomputable def prodDirectSumBasis (k : Type*) [Field k] (a : ℕ) :
    Module.Basis (Fin a ⊕ (ℕ × Fin 2)) k ((Fin a → k) × ⨁ _ : ℕ, (Fin 2 → k)) :=
  (Pi.basisFun k (Fin a)).prod
    ((DFinsupp.basis fun _ : ℕ ↦ Pi.basisFun k (Fin 2)).reindex (Equiv.sigmaEquivProd ℕ (Fin 2)))

/-- Evaluation of `DFinsupp.basis` on `Pi.basisFun k (Fin 2)` yields `DirectSum.of`. -/
private theorem dfinsupp_basis_piBasisFun (k : Type*) [Field k] (i : ℕ) (r : Fin 2) :
    (DFinsupp.basis fun _ : ℕ ↦ Pi.basisFun k (Fin 2)) ⟨i, r⟩ =
      DirectSum.of (fun _ : ℕ ↦ Fin 2 → k) i (Pi.basisFun k (Fin 2) r) := by
  refine (DFinsupp.basis fun _ : ℕ ↦ Pi.basisFun k (Fin 2)).repr.injective ?_
  ext ⟨j, s⟩
  rw [Module.Basis.repr_self, Finsupp.single_apply]
  change (if (⟨i, r⟩ : Σ _ : ℕ, Fin 2) = ⟨j, s⟩ then (1 : k) else 0) =
    (Pi.basisFun k (Fin 2)).repr
      (DirectSum.of (fun _ : ℕ ↦ Fin 2 → k) i (Pi.basisFun k (Fin 2) r) j) s
  by_cases hij : i = j
  · subst hij
    simp [DirectSum.of_eq_same, Pi.basisFun_repr, Pi.basisFun_apply, Pi.single_apply, eq_comm]
  · simp [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hij), hij]

/-- Over any field `k` and for any natural numbers `a` and `b`, the external direct sums
`(Fin a → k) × ⨁ _ : ℕ, (Fin 2 → k)` and `(Fin b → k) × ⨁ _ : ℕ, (Fin 2 → k)` are `k`-linearly
isomorphic (both have countably infinite `k`-dimension). -/
theorem countable_even_odd_linearEquiv (k : Type*) [Field k] (a b : ℕ) :
    Nonempty (((Fin a → k) × ⨁ _ : ℕ, (Fin 2 → k)) ≃ₗ[k]
      ((Fin b → k) × ⨁ _ : ℕ, (Fin 2 → k))) :=
  ⟨(prodDirectSumBasis k a).equiv (prodDirectSumBasis k b) (finSumNatProdFinTwoEquiv a b)⟩

/-- Over any field `k`, if `a` and `b` have opposite parities (`a % 2 ≠ b % 2`), then for all
finite index sets `I₁ I₂ J₁ J₂ : Finset ℕ`, no `k`-linear equivalence exists between
`(Fin a → k) × (⨁ _ : I₁, (Fin 2 → k)) × (⨁ _ : J₁, (Fin 2 → k))` and
`(Fin b → k) × (⨁ _ : I₂, (Fin 2 → k)) × (⨁ _ : J₂, (Fin 2 → k))`. -/
theorem not_linearEquiv_finite_original_summands (k : Type*) [Field k]
    {a b : ℕ} (hab : a % 2 ≠ b % 2) (I₁ I₂ J₁ J₂ : Finset ℕ) :
    IsEmpty (((Fin a → k) × (⨁ _ : I₁, (Fin 2 → k)) × (⨁ _ : J₁, (Fin 2 → k))) ≃ₗ[k]
      ((Fin b → k) × (⨁ _ : I₂, (Fin 2 → k)) × (⨁ _ : J₂, (Fin 2 → k)))) := by
  refine ⟨fun e ↦ hab ?_⟩
  have hdim := e.finrank_eq
  simp only [Module.finrank_prod, Module.finrank_directSum, Module.finrank_fin_fun,
    Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul] at hdim
  omega

/-- Symmetric specialization without cross-mixing: if `a % 2 ≠ b % 2`, then for all finite index
sets `I₀ J₀ : Finset ℕ`, no `k`-linear equivalence exists between
`(Fin a → k) × ⨁ _ : I₀, (Fin 2 → k)` and `(Fin b → k) × ⨁ _ : J₀, (Fin 2 → k)`. -/
theorem not_linearEquiv_finite_original_summands_symm (k : Type*) [Field k]
    {a b : ℕ} (hab : a % 2 ≠ b % 2) (I₀ J₀ : Finset ℕ) :
    IsEmpty (((Fin a → k) × ⨁ _ : I₀, (Fin 2 → k)) ≃ₗ[k]
      ((Fin b → k) × ⨁ _ : J₀, (Fin 2 → k))) := by
  refine ⟨fun e ↦ hab ?_⟩
  have hdim := e.finrank_eq
  simp only [Module.finrank_prod, Module.finrank_directSum, Module.finrank_fin_fun,
    Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul] at hdim
  omega

/-- Canonical `Option ℕ`-indexed internal direct-sum family inside
`M = (Fin a → k) × ⨁ _ : ℕ, (Fin 2 → k)`: `none` maps to `(Fin a → k) × {0}` and `some i` maps to
the `i`-th summand `{0} × C_i`. -/
private def prodDirectSumFamily (k : Type*) [Field k] (a : ℕ) :
    Option ℕ → Submodule k ((Fin a → k) × ⨁ _ : ℕ, (Fin 2 → k))
  | none => LinearMap.range (LinearMap.inl k (Fin a → k) (⨁ _ : ℕ, (Fin 2 → k)))
  | some i =>
      LinearMap.range ((LinearMap.inr k (Fin a → k) (⨁ _ : ℕ, (Fin 2 → k))).comp
        (DirectSum.lof k ℕ (fun _ ↦ Fin 2 → k) i))

/-- The canonical family `prodDirectSumFamily k a` is an internal direct-sum decomposition of
`(Fin a → k) × ⨁ _ : ℕ, (Fin 2 → k)`. -/
private theorem isInternal_prodDirectSumFamily (k : Type*) [Field k] (a : ℕ) :
    DirectSum.IsInternal (prodDirectSumFamily k a) := by
  let b := prodDirectSumBasis k a
  let w : Fin a ⊕ (ℕ × Fin 2) → Option ℕ :=
    Sum.elim (fun _ ↦ none) (fun p ↦ some p.1)
  have hfam : prodDirectSumFamily k a = fun c ↦ Submodule.span k (b '' {x | w x = c}) := by
    funext c
    cases c with
    | none =>
      refine le_antisymm ?_ ?_
      · rintro _ ⟨v, rfl⟩
        have hv : v = ∑ j : Fin a, v j • Pi.basisFun k (Fin a) j := by
          simpa using ((Pi.basisFun k (Fin a)).sum_repr v).symm
        rw [hv, map_sum]
        refine Submodule.sum_mem _ fun j _ ↦ ?_
        rw [map_smul]
        refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
        refine ⟨Sum.inl j, rfl, ?_⟩
        simp [b, prodDirectSumBasis]
      · rw [Submodule.span_le]
        rintro _ ⟨x, hx, rfl⟩
        rcases x with j | ⟨i, r⟩
        · exact ⟨Pi.basisFun k (Fin a) j, by simp [b, prodDirectSumBasis]⟩
        · simp [w] at hx
    | some i =>
      refine le_antisymm ?_ ?_
      · rintro _ ⟨v, rfl⟩
        have hv : v = ∑ r : Fin 2, v r • Pi.basisFun k (Fin 2) r := by
          simpa using ((Pi.basisFun k (Fin 2)).sum_repr v).symm
        rw [hv, map_sum]
        refine Submodule.sum_mem _ fun r _ ↦ ?_
        rw [map_smul]
        refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
        refine ⟨Sum.inr (i, r), rfl, ?_⟩
        simp [b, prodDirectSumBasis, DirectSum.lof_eq_of, dfinsupp_basis_piBasisFun]
      · rw [Submodule.span_le]
        rintro _ ⟨x, hx, rfl⟩
        rcases x with j | ⟨i', r⟩
        · simp [w] at hx
        · have hi : i' = i := Option.some.inj hx
          subst hi
          exact ⟨Pi.basisFun k (Fin 2) r,
            by simp [b, prodDirectSumBasis, DirectSum.lof_eq_of, dfinsupp_basis_piBasisFun]⟩
  rw [hfam]
  exact b.isInternal_span_image_fiber w

/-- For any internal direct-sum family `F : Option ℕ → Submodule k M` where each `F x` is
finite-dimensional and any `I₀ : Finset ℕ`, the finite subsum `F none ⊔ ⨆ i ∈ I₀, F (some i)` has
`finrank` equal to `finrank k (F none) + ∑ i ∈ I₀, finrank k (F (some i))`. -/
private theorem finrank_sup_biSup_eq {k M : Type*} [Field k] [AddCommGroup M] [Module k M]
    {F : Option ℕ → Submodule k M} (hF : DirectSum.IsInternal F)
    [∀ x, Module.Finite k (F x)] (I₀ : Finset ℕ) :
    Module.finrank k ↑(F none ⊔ ⨆ i ∈ I₀, F (some i)) =
      Module.finrank k (F none) + ∑ i ∈ I₀, Module.finrank k (F (some i)) := by
  have hind : iSupIndep F := hF.submodule_iSupIndep
  let S : Finset (Option ℕ) := insert none (I₀.image some)
  let p : Submodule k M := ⨆ x ∈ (S : Set (Option ℕ)), F x
  have hsub : (F none ⊔ ⨆ i ∈ I₀, F (some i)) = p := by
    refine le_antisymm ?_ ?_
    · refine sup_le ?_ (iSup₂_le fun i hi ↦ ?_)
      · exact le_biSup F (Finset.mem_coe.mpr (Finset.mem_insert_self none _))
      · exact le_biSup F
          (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_image_of_mem some hi)))
    · refine iSup₂_le fun x hx ↦ ?_
      rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_image] at hx
      rcases hx with rfl | ⟨i, hi, rfl⟩
      · exact le_sup_left
      · exact le_sup_of_le_right (le_biSup (fun j ↦ F (some j)) hi)
  rw [hsub]
  have hindS : iSupIndep fun x : (S : Set (Option ℕ)) ↦ F x :=
    hind.comp Subtype.val_injective
  have hIntS : DirectSum.IsInternal fun x : (S : Set (Option ℕ)) ↦ (F x).comap p.subtype :=
    DirectSum.isInternal_biSup_submodule_of_iSupIndep (S : Set (Option ℕ)) hindS
  have e : (⨁ x : (S : Set (Option ℕ)), ((F x).comap p.subtype)) ≃ₗ[k] p :=
    LinearEquiv.ofBijective (DirectSum.coeLinearMap _) hIntS
  have eComp : ∀ x : (S : Set (Option ℕ)), ((F x).comap p.subtype) ≃ₗ[k] F x := by
    intro x
    have hle : F x ≤ p := le_biSup F x.2
    have hmap : ((F x).comap p.subtype).map p.subtype = F x := by
      rw [Submodule.map_comap_subtype, inf_of_le_right hle]
    exact ((F x).comap p.subtype).equivMapOfInjective p.subtype p.injective_subtype ≪≫ₗ
      LinearEquiv.ofEq _ _ hmap
  have hcomp : ∀ x : (S : Set (Option ℕ)),
      Module.finrank k ((F x).comap p.subtype) = Module.finrank k (F x) :=
    fun x ↦ (eComp x).finrank_eq
  have : ∀ x : (S : Set (Option ℕ)), Module.Finite k ((F x).comap p.subtype) :=
    fun x ↦ Module.Finite.equiv (eComp x).symm
  rw [← e.finrank_eq, Module.finrank_directSum]
  simp_rw [hcomp]
  have hsumS : ∑ x : (S : Set (Option ℕ)), Module.finrank k (F x) =
      ∑ x ∈ S, Module.finrank k (F x) := by
    exact Finset.sum_coe_sort S fun x ↦ Module.finrank k (F x)
  rw [hsumS]
  have hnone : none ∉ I₀.image some := by simp
  rw [Finset.sum_insert hnone, Finset.sum_image (by intro i _ j _ h; exact Option.some.inj h)]

/-- Internal direct-sum counterexample: over any field `k` and for any `a b : ℕ` with
`a % 2 ≠ b % 2`, inside `M = (Fin a → k) × ⨁ _ : ℕ, (Fin 2 → k)` there exist two internal
direct-sum decompositions `A ⊕ (⨁ i : ℕ, C i) = M = B ⊕ (⨁ j : ℕ, D j)` into finitely
generated submodules with `finrank k A = a`, `finrank k B = b`, and
`finrank k (C i) = finrank k (D j) = 2` for all `i, j`, such that no finite subsum
`A ⊔ ⨆ i ∈ I₀, C i` equals any finite subsum `B ⊔ ⨆ j ∈ J₀, D j`. -/
theorem exists_internal_directSum_no_finite_original_summand_eq (k : Type*) [Field k]
    {a b : ℕ} (hab : a % 2 ≠ b % 2) :
    let M := (Fin a → k) × ⨁ _ : ℕ, (Fin 2 → k)
    ∃ (A B : Submodule k M) (C D : ℕ → Submodule k M),
      DirectSum.IsInternal (Option.elim · A C) ∧
      DirectSum.IsInternal (Option.elim · B D) ∧
      A.FG ∧ B.FG ∧ (∀ i, (C i).FG) ∧ (∀ j, (D j).FG) ∧
      Module.finrank k A = a ∧ Module.finrank k B = b ∧
      (∀ i, Module.finrank k (C i) = 2) ∧ (∀ j, Module.finrank k (D j) = 2) ∧
      ∀ I₀ J₀ : Finset ℕ, A ⊔ (⨆ i ∈ I₀, C i) ≠ B ⊔ (⨆ j ∈ J₀, D j) := by
  intro M
  obtain ⟨e⟩ := countable_even_odd_linearEquiv k b a
  let F₁ : Option ℕ → Submodule k M := prodDirectSumFamily k a
  let F₂ : Option ℕ → Submodule k M := fun x ↦ (prodDirectSumFamily k b x).map e.toLinearMap
  have hInt₁ : DirectSum.IsInternal F₁ := isInternal_prodDirectSumFamily k a
  have hInt₂ : DirectSum.IsInternal F₂ := (isInternal_prodDirectSumFamily k b).map_linearEquiv e
  let A : Submodule k M := F₁ none
  let C : ℕ → Submodule k M := fun i ↦ F₁ (some i)
  let B : Submodule k M := F₂ none
  let D : ℕ → Submodule k M := fun j ↦ F₂ (some j)
  have hF₁_eq : (Option.elim · A C) = F₁ := by
    funext x; cases x <;> rfl
  have hF₂_eq : (Option.elim · B D) = F₂ := by
    funext x; cases x <;> rfl
  have eA : (Fin a → k) ≃ₗ[k] A :=
    LinearEquiv.ofInjective (LinearMap.inl k (Fin a → k) (⨁ _ : ℕ, (Fin 2 → k)))
      LinearMap.inl_injective
  have eC : ∀ i, (Fin 2 → k) ≃ₗ[k] C i := fun i ↦
    LinearEquiv.ofInjective
      ((LinearMap.inr k (Fin a → k) (⨁ _ : ℕ, (Fin 2 → k))).comp
        (DirectSum.lof k ℕ (fun _ ↦ Fin 2 → k) i))
      (LinearMap.inr_injective.comp (DirectSum.of_injective i))
  have eB₀ : (Fin b → k) ≃ₗ[k] prodDirectSumFamily k b none :=
    LinearEquiv.ofInjective (LinearMap.inl k (Fin b → k) (⨁ _ : ℕ, (Fin 2 → k)))
      LinearMap.inl_injective
  have eB : (Fin b → k) ≃ₗ[k] B :=
    eB₀.trans ((prodDirectSumFamily k b none).equivMapOfInjective e.toLinearMap e.injective)
  have eD₀ : ∀ j, (Fin 2 → k) ≃ₗ[k] prodDirectSumFamily k b (some j) := fun j ↦
    LinearEquiv.ofInjective
      ((LinearMap.inr k (Fin b → k) (⨁ _ : ℕ, (Fin 2 → k))).comp
        (DirectSum.lof k ℕ (fun _ ↦ Fin 2 → k) j))
      (LinearMap.inr_injective.comp (DirectSum.of_injective j))
  have eD : ∀ j, (Fin 2 → k) ≃ₗ[k] D j := fun j ↦
    (eD₀ j).trans
      ((prodDirectSumFamily k b (some j)).equivMapOfInjective e.toLinearMap e.injective)
  have hFinA : Module.Finite k A := Module.Finite.equiv eA
  have hFinB : Module.Finite k B := Module.Finite.equiv eB
  have hFinC : ∀ i, Module.Finite k (C i) := fun i ↦ Module.Finite.equiv (eC i)
  have hFinD : ∀ j, Module.Finite k (D j) := fun j ↦ Module.Finite.equiv (eD j)
  have hFinF₁ : ∀ x, Module.Finite k (F₁ x) := by
    intro x; cases x with
    | none => exact hFinA
    | some i => exact hFinC i
  have hFinF₂ : ∀ x, Module.Finite k (F₂ x) := by
    intro x; cases x with
    | none => exact hFinB
    | some j => exact hFinD j
  have hdimA : Module.finrank k A = a := by
    rw [← eA.finrank_eq, Module.finrank_fin_fun]
  have hdimB : Module.finrank k B = b := by
    rw [← eB.finrank_eq, Module.finrank_fin_fun]
  have hdimC : ∀ i, Module.finrank k (C i) = 2 := fun i ↦ by
    rw [← (eC i).finrank_eq, Module.finrank_fin_fun]
  have hdimD : ∀ j, Module.finrank k (D j) = 2 := fun j ↦ by
    rw [← (eD j).finrank_eq, Module.finrank_fin_fun]
  refine ⟨A, B, C, D, hF₁_eq ▸ hInt₁, hF₂_eq ▸ hInt₂,
    Module.Finite.iff_fg.mp hFinA, Module.Finite.iff_fg.mp hFinB,
    fun i ↦ Module.Finite.iff_fg.mp (hFinC i), fun j ↦ Module.Finite.iff_fg.mp (hFinD j),
    hdimA, hdimB, hdimC, hdimD, ?_⟩
  intro I₀ J₀ heq
  have h1 := finrank_sup_biSup_eq hInt₁ I₀
  have h2 := finrank_sup_biSup_eq hInt₂ J₀
  have h1' : Module.finrank k ↑(A ⊔ ⨆ i ∈ I₀, C i) = a + 2 * I₀.card := by
    simpa [A, C, hdimA, hdimC, Finset.sum_const, smul_eq_mul, mul_comm] using h1
  have h2' : Module.finrank k ↑(B ⊔ ⨆ j ∈ J₀, D j) = b + 2 * J₀.card := by
    simpa [B, D, hdimB, hdimD, Finset.sum_const, smul_eq_mul, mul_comm] using h2
  have hdim_eq : Module.finrank k ↑(A ⊔ ⨆ i ∈ I₀, C i) =
      Module.finrank k ↑(B ⊔ ⨆ j ∈ J₀, D j) :=
    congrArg (fun S : Submodule k M ↦ Module.finrank k S) heq
  omega

/-- Positive witness showing that allowing a direct summand `Y` of `C 0 = Fin 2 → k` restores a
finite linear equivalence for `a = 1`, `b = 0`: taking the 1-dimensional coordinate line `Y` inside
`Fin 2 → k` (which has a complementary line `Y'`), we obtain
`((Fin 1 → k) × Y) ≃ₗ[k] ((Fin 0 → k) × ⨁ _ : ({0} : Finset ℕ), (Fin 2 → k))`. -/
theorem exists_directSummand_linearEquiv_odd_even (k : Type*) [Field k] :
    ∃ (Y Y' : Submodule k (Fin 2 → k)), IsCompl Y Y' ∧
      Nonempty (((Fin 1 → k) × Y) ≃ₗ[k]
        ((Fin 0 → k) × ⨁ _ : ({0} : Finset ℕ), (Fin 2 → k))) := by
  let Y : Submodule k (Fin 2 → k) := Submodule.span k {Pi.single (0 : Fin 2) (1 : k)}
  let Y' : Submodule k (Fin 2 → k) := Submodule.span k {Pi.single (1 : Fin 2) (1 : k)}
  have hcompl : IsCompl Y Y' := by
    rw [isCompl_iff]
    refine ⟨?_, ?_⟩
    · rw [Submodule.disjoint_def]
      intro v hv hv'
      rw [Submodule.mem_span_singleton] at hv hv'
      rcases hv with ⟨c, rfl⟩
      rcases hv' with ⟨d, hd⟩
      have h0 : c = 0 := by
        have := congrFun hd (0 : Fin 2)
        simpa using this.symm
      simp [h0]
    · rw [codisjoint_iff, eq_top_iff]
      intro v _
      have hv : v = v 0 • Pi.single (0 : Fin 2) (1 : k) +
          v 1 • Pi.single (1 : Fin 2) (1 : k) := by
        ext i
        fin_cases i <;> simp
      rw [hv]
      exact Submodule.add_mem_sup
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)))
  have hdimY : Module.finrank k Y = 1 := by
    refine finrank_span_singleton ?_
    intro h0
    have := congrFun h0 (0 : Fin 2)
    simp at this
  have hfin : Module.finrank k ((Fin 1 → k) × Y) =
      Module.finrank k ((Fin 0 → k) × ⨁ _ : ({0} : Finset ℕ), (Fin 2 → k)) := by
    simp [Module.finrank_prod, Module.finrank_directSum, hdimY]
  exact ⟨Y, Y', hcompl, ⟨LinearEquiv.ofFinrankEq _ _ hfin⟩⟩

/-- Positive witness for `a = 1`, `b = 2`: taking the 1-dimensional coordinate line `Y` inside
`C 0 = Fin 2 → k`, we obtain
`((Fin 1 → k) × Y) ≃ₗ[k] ((Fin 2 → k) × ⨁ _ : (∅ : Finset ℕ), (Fin 2 → k))`. -/
theorem exists_directSummand_linearEquiv_one_two (k : Type*) [Field k] :
    ∃ (Y Y' : Submodule k (Fin 2 → k)), IsCompl Y Y' ∧
      Nonempty (((Fin 1 → k) × Y) ≃ₗ[k]
        ((Fin 2 → k) × ⨁ _ : (∅ : Finset ℕ), (Fin 2 → k))) := by
  obtain ⟨Y, Y', hcompl, ⟨e⟩⟩ := exists_directSummand_linearEquiv_odd_even k
  have hdim : Module.finrank k ((Fin 1 → k) × Y) =
      Module.finrank k ((Fin 2 → k) × ⨁ _ : (∅ : Finset ℕ), (Fin 2 → k)) := by
    rw [e.finrank_eq]
    simp [Module.finrank_prod, Module.finrank_directSum]
  exact ⟨Y, Y', hcompl, ⟨LinearEquiv.ofFinrankEq _ _ hdim⟩⟩

/-- Concrete witness over `ℚ` with `a = 1` and `b = 0`: both infinite direct sums are isomorphic,
yet no finite external sum of original summands is isomorphic across the two sides. -/
theorem not_linearEquiv_finite_original_summands_rat (I₁ I₂ J₁ J₂ : Finset ℕ) :
    Nonempty (((Fin 1 → ℚ) × ⨁ _ : ℕ, (Fin 2 → ℚ)) ≃ₗ[ℚ]
      ((Fin 0 → ℚ) × ⨁ _ : ℕ, (Fin 2 → ℚ))) ∧
    IsEmpty (((Fin 1 → ℚ) × (⨁ _ : I₁, (Fin 2 → ℚ)) × (⨁ _ : J₁, (Fin 2 → ℚ))) ≃ₗ[ℚ]
      ((Fin 0 → ℚ) × (⨁ _ : I₂, (Fin 2 → ℚ)) × (⨁ _ : J₂, (Fin 2 → ℚ)))) :=
  ⟨countable_even_odd_linearEquiv ℚ 1 0,
    not_linearEquiv_finite_original_summands ℚ (by decide) I₁ I₂ J₁ J₂⟩

/-- Concrete internal direct-sum counterexample witness over `ℚ` with `a = 1` and `b = 2`. -/
theorem exists_internal_directSum_no_finite_original_summand_eq_rat :
    let M := (Fin 1 → ℚ) × ⨁ _ : ℕ, (Fin 2 → ℚ)
    ∃ (A B : Submodule ℚ M) (C D : ℕ → Submodule ℚ M),
      DirectSum.IsInternal (Option.elim · A C) ∧
      DirectSum.IsInternal (Option.elim · B D) ∧
      A.FG ∧ B.FG ∧ (∀ i, (C i).FG) ∧ (∀ j, (D j).FG) ∧
      Module.finrank ℚ A = 1 ∧ Module.finrank ℚ B = 2 ∧
      (∀ i, Module.finrank ℚ (C i) = 2) ∧ (∀ j, Module.finrank ℚ (D j) = 2) ∧
      ∀ I₀ J₀ : Finset ℕ, A ⊔ (⨆ i ∈ I₀, C i) ≠ B ⊔ (⨆ j ∈ J₀, D j) :=
  exists_internal_directSum_no_finite_original_summand_eq ℚ (a := 1) (b := 2) (by decide)

end ParityCounterexample

end Papers.arxiv_2208_06511
