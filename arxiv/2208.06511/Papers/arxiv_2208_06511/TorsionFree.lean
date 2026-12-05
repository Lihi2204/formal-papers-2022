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

public import PaperLib.RingTheory.Noetherian.DuallySlender
public import Mathlib.LinearAlgebra.Dimension.Basic

import Mathlib.Algebra.Module.Torsion.Prod
import Mathlib.Data.ZMod.Basic

/-!
# Finite-Rank Torsion-Free Direct Sum Decompositions

This module formalizes the torsion-free, finite-rank generalization of the direct-sum
finiteness theorem over domains (in particular, commutative integral domains) and its
specialization to torsion-free abelian groups, together with separating and sharpness witnesses.

1. **Finite-rank localization in independent sums**
   (`Papers.arxiv_2208_06511.exists_finset_le_biSup_of_rank_lt_aleph0`,
   `Papers.arxiv_2208_06511.exists_finset_le_sup_biSup_of_rank_lt_aleph0`): over a domain `R`,
   any submodule `A` of finite rank (`Module.rank R A < Cardinal.aleph0`) inside an independent
   supremum `⨆ i, C i` of submodules of a torsion-free `R`-module is contained in a finite
   partial sum `⨆ i ∈ s, C i`. The proof is direct and elementary via a recursive greedy
   extraction of an infinite linearly independent sequence if no finite subsum contains `A`,
   requiring neither commutativity nor localization.
2. **Direct-sum finiteness for torsion-free finite-rank modules over domains**
  (`Papers.arxiv_2208_06511.exists_finset_directSummand_of_torsionFree_rank_lt_aleph0` and
  `Papers.arxiv_2208_06511.exists_finset_directSummand_linearEquiv_of_torsionFree_rank_lt_aleph0`
  ): given internal decompositions `A ⊕ (⨁_{i ∈ I} C_i) = M = B ⊕ (⨁_{j ∈ J} D_j)` of a
   torsion-free module `M` over a domain `R`, or an external isomorphism
   `(A × ⨁ i, C i) ≃ₗ[R] (B × ⨁ j, D j)` of torsion-free `R`-modules, where `A`, `B`, and each
   `D j` have finite rank (with no rank assumption on the `C i`), there exist finite subsets
   `I₀ : Finset I` and `J₀ : Finset J` and a direct summand `Y` of the finite partial sum over
   `I₀` such that `A ⊕ Y` equals (respectively is isomorphic to) `B ⊕ ⨁ j ∈ J₀, D j`.
3. **Specialization to torsion-free abelian groups**
  (`Papers.arxiv_2208_06511.exists_finset_directSummand_addSubgroup_of_torsionFree_rank_lt_aleph0`
  and
  `Papers.arxiv_2208_06511.exists_finset_directSummand_addEquiv_of_torsionFree_rank_lt_aleph0`):
   the internal `AddSubgroup` and external `AddEquiv` versions for torsion-free abelian groups of
   finite rank.
4. **Separating and sharpness witnesses** (`Papers.arxiv_2208_06511.rank_int_rat_eq_one`,
   `Papers.arxiv_2208_06511.rank_int_rat_lt_aleph0`,
   `Papers.arxiv_2208_06511.rat_isTorsionFree_rank_lt_aleph0_not_isDuallySlender`,
   `Papers.arxiv_2208_06511.exists_finset_directSummand_rat_witness`,
   `Papers.arxiv_2208_06511.not_exists_finset_le_biSup_directSum_zmod_two`): `ℚ` over `ℤ` is
   torsion-free of rank `1 < ℵ₀` yet neither dually slender nor finitely generated (and jointly
   satisfies all hypotheses of the external direct-sum theorem), while `⨁ _ : ℕ, ZMod 2` over `ℤ`
   has rank `0 < ℵ₀` yet fails finite-subsum containment, demonstrating that torsion-freeness is
   essential.

## Main declarations

- `Papers.arxiv_2208_06511.exists_finset_le_biSup_of_rank_lt_aleph0`,
  `Papers.arxiv_2208_06511.exists_finset_le_sup_biSup_of_rank_lt_aleph0`
- `Papers.arxiv_2208_06511.exists_finset_directSummand_of_torsionFree_rank_lt_aleph0`,
  `Papers.arxiv_2208_06511.exists_finset_directSummand_linearEquiv_of_torsionFree_rank_lt_aleph0`
- `Papers.arxiv_2208_06511.exists_finset_directSummand_addSubgroup_of_torsionFree_rank_lt_aleph0`,
  `Papers.arxiv_2208_06511.exists_finset_directSummand_addEquiv_of_torsionFree_rank_lt_aleph0`
- `Papers.arxiv_2208_06511.rank_int_rat_eq_one`,
  `Papers.arxiv_2208_06511.rank_int_rat_lt_aleph0`,
  `Papers.arxiv_2208_06511.rat_isTorsionFree_rank_lt_aleph0_not_isDuallySlender`,
  `Papers.arxiv_2208_06511.exists_finset_directSummand_rat_witness`,
  `Papers.arxiv_2208_06511.not_exists_finset_le_biSup_directSum_zmod_two`

## Source correspondence

-  (lines 387–405) of `main.tex`,
  generalizing  (with , , ,
  and ):
  - Torsion-free finite-rank modules over a commutative integral domain (lines 393–395, here
    established more generally over any domain):
- `Papers.arxiv_2208_06511.exists_finset_le_biSup_of_rank_lt_aleph0`
- `Papers.arxiv_2208_06511.exists_finset_le_sup_biSup_of_rank_lt_aleph0`
- `Papers.arxiv_2208_06511.exists_finset_directSummand_of_torsionFree_rank_lt_aleph0`
- `Papers.arxiv_2208_06511.exists_finset_directSummand_linearEquiv_of_torsionFree_rank_lt_aleph0`
  - Torsion-free finite-rank abelian groups (lines 387–392):
- `Papers.arxiv_2208_06511.exists_finset_directSummand_addSubgroup_of_torsionFree_rank_lt_aleph0`
- `Papers.arxiv_2208_06511.exists_finset_directSummand_addEquiv_of_torsionFree_rank_lt_aleph0`
  - Separating and sharpness witnesses:
    `Papers.arxiv_2208_06511.rank_int_rat_eq_one`,
    `Papers.arxiv_2208_06511.rank_int_rat_lt_aleph0`,
    `Papers.arxiv_2208_06511.rat_isTorsionFree_rank_lt_aleph0_not_isDuallySlender`,
    `Papers.arxiv_2208_06511.exists_finset_directSummand_rat_witness`,
    `Papers.arxiv_2208_06511.not_exists_finset_le_biSup_directSum_zmod_two`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_06511

open PaperLib
open scoped DirectSum

/-! ### 1. Finite-rank localization in independent sums of torsion-free modules -/

section Localization

universe u v w

variable {R : Type u} {M : Type v} {ι : Type w}
  [Ring R] [IsDomain R] [AddCommGroup M] [Module R M] [Module.IsTorsionFree R M]

/-- Over a domain `R` (in particular, any commutative integral domain), a finite-rank submodule
`A` of a torsion-free `R`-module `M` contained in an independent supremum `⨆ i, C i` is
contained in a finite partial supremum `⨆ i ∈ s, C i`. -/
theorem exists_finset_le_biSup_of_rank_lt_aleph0
    {A : Submodule R M} (hA : Module.rank R A < Cardinal.aleph0)
    {C : ι → Submodule R M} (hC : iSupIndep C) (hAC : A ≤ ⨆ i, C i) :
    ∃ s : Finset ι, A ≤ ⨆ i ∈ s, C i := by
  classical
  by_contra h
  push Not at h
  let φ : (Π₀ i, C i) →ₗ[R] M := DFinsupp.lsum ℕ fun i ↦ (C i).subtype
  have hφ_inj : Function.Injective φ := hC.dfinsupp_lsum_injective
  have hφ_range : LinearMap.range φ = ⨆ i, C i := (Submodule.iSup_eq_range_dfinsupp_lsum C).symm
  have hex : ∀ a : A, ∃ x : Π₀ i, C i, φ x = a.1 := fun a ↦
    LinearMap.mem_range.mp (hφ_range.symm ▸ hAC a.2)
  let g : A → Π₀ i, C i := fun a ↦ Classical.choose (hex a)
  have hg : ∀ a : A, φ (g a) = a.1 := fun a ↦ Classical.choose_spec (hex a)
  have hmem_of_supp : ∀ (a : A) (s : Finset ι),
      (g a).support ⊆ s → (a : M) ∈ ⨆ i ∈ s, C i := by
    intro a s hs
    rw [← hg a]
    change (DFinsupp.lsum ℕ (fun i ↦ (C i).subtype) (g a)) ∈ ⨆ i ∈ s, C i
    rw [DFinsupp.lsum_apply_apply, DFinsupp.sumAddHom_apply]
    refine Submodule.sum_mem (⨆ i ∈ s, C i) fun i hi ↦ ?_
    exact Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem (hs hi) (g a i).2)
  have hpick_ex : ∀ s : Finset ι, ∃ a : A, (a : M) ∉ ⨆ i ∈ s, C i := by
    intro s
    obtain ⟨x, hxA, hxnot⟩ := IsConcreteLE.not_le_iff_exists.mp (h s)
    exact ⟨⟨x, hxA⟩, hxnot⟩
  let pick : Finset ι → A := fun s ↦ Classical.choose (hpick_ex s)
  have hpick : ∀ s : Finset ι, (pick s : M) ∉ ⨆ i ∈ s, C i :=
    fun s ↦ Classical.choose_spec (hpick_ex s)
  let S : ℕ → Finset ι := Nat.rec ∅ fun _ prev ↦ prev ∪ (g (pick prev)).support
  let a : ℕ → A := fun n ↦ pick (S n)
  have hS_mono : Monotone S := monotone_nat_of_le_succ fun n ↦ Finset.subset_union_left
  have hsupp_sub : ∀ n : ℕ, (g (a n)).support ⊆ S (n + 1) := fun n ↦ Finset.subset_union_right
  have hex_idx : ∀ n : ℕ, ∃ i : ι, i ∉ S n ∧ g (a n) i ≠ 0 := by
    intro n
    refine Classical.byContradiction fun hnone ↦ ?_
    push Not at hnone
    have hsub : (g (a n)).support ⊆ S n := by
      intro i hi
      refine Classical.byContradiction fun hiS ↦ ?_
      exact (DFinsupp.mem_support_iff.mp hi) (hnone i hiS)
    exact hpick (S n) (hmem_of_supp (a n) (S n) hsub)
  let idx : ℕ → ι := fun n ↦ Classical.choose (hex_idx n)
  have hidx_notMem : ∀ n : ℕ, idx n ∉ S n := fun n ↦ (Classical.choose_spec (hex_idx n)).1
  have hidx_ne_zero : ∀ n : ℕ, g (a n) (idx n) ≠ 0 := fun n ↦ (Classical.choose_spec (hex_idx n)).2
  have ha_indep : LinearIndependent R a := by
    rw [linearIndependent_iff']
    intro t r hr
    refine Classical.byContradiction fun hne ↦ ?_
    push Not at hne
    let t' : Finset ℕ := t.filter fun k ↦ r k ≠ 0
    have ht' : t'.Nonempty := by
      obtain ⟨k, hkt, hrk⟩ := hne
      exact ⟨k, Finset.mem_filter.mpr ⟨hkt, hrk⟩⟩
    let m : ℕ := t'.max' ht'
    have hm_mem : m ∈ t' := Finset.max'_mem t' ht'
    have hmt : m ∈ t := (Finset.mem_filter.mp hm_mem).1
    have hrm : r m ≠ 0 := (Finset.mem_filter.mp hm_mem).2
    have hsum_g : ∑ k ∈ t, r k • g (a k) = 0 := by
      apply hφ_inj
      rw [map_zero, map_sum]
      have hmap : ∑ k ∈ t, φ (r k • g (a k)) = ∑ k ∈ t, r k • (a k : M) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [map_smul, hg]
      rw [hmap]
      have hcoe := congrArg (Subtype.val : A → M) hr
      simpa using hcoe
    have heval : (∑ k ∈ t, r k • g (a k)) (idx m) = 0 := by
      rw [hsum_g, DFinsupp.zero_apply]
    have heval_sum : ∀ u : Finset ℕ,
        (∑ k ∈ u, r k • g (a k)) (idx m) = ∑ k ∈ u, (r k • g (a k)) (idx m) := fun u ↦
      Finset.induction_on u (by simp) fun k u hku _ ↦ by
        simp [Finset.sum_insert hku]
    rw [heval_sum t] at heval
    have hsingle : ∑ k ∈ t, (r k • g (a k)) (idx m) = (r m • g (a m)) (idx m) := by
      refine Finset.sum_eq_single m (fun k hkt hkm ↦ ?_) (fun hm_abs ↦ (hm_abs hmt).elim)
      by_cases hrk : r k = 0
      · simp [hrk]
      · have hkt' : k ∈ t' := Finset.mem_filter.mpr ⟨hkt, hrk⟩
        have hkm_le : k ≤ m := Finset.le_max' t' k hkt'
        have hk_lt : k + 1 ≤ m := Nat.succ_le_of_lt (lt_of_le_of_ne hkm_le hkm)
        have hidx_not_supp : idx m ∉ (g (a k)).support := fun hmem ↦
          hidx_notMem m (hS_mono hk_lt (hsupp_sub k hmem))
        have hg0 : g (a k) (idx m) = 0 := DFinsupp.notMem_support_iff.mp hidx_not_supp
        rw [DFinsupp.smul_apply, hg0, smul_zero]
    rw [hsingle, DFinsupp.smul_apply] at heval
    rcases smul_eq_zero.mp heval with hrm0 | hgm0
    · exact hrm hrm0
    · exact hidx_ne_zero m hgm0
  exact not_lt_of_ge ha_indep.aleph0_le_rank hA

end Localization

section LocalizationOption

universe u v w

private lemma iSupIndep_option {R : Type u} {M : Type v} {ι : Type w}
    [Ring R] [AddCommGroup M] [Module R M]
    {B : Submodule R M} {D : ι → Submodule R M}
    (hBD : Disjoint B (⨆ j, D j)) (hD : iSupIndep D) :
    iSupIndep (fun x : Option ι ↦ Option.elim' B D x) := by
  rw [iSupIndep_def]
  intro x
  cases x with
  | none =>
    refine hBD.mono_right (iSup₂_le fun y hy ↦ ?_)
    cases y with
    | none => exact (hy rfl).elim
    | some j => exact le_iSup D j
  | some j =>
    rw [Submodule.disjoint_def]
    intro x hxj hrest
    have hrest_le : (⨆ (y : Option ι) (_ : y ≠ some j), Option.elim' B D y) ≤
        B ⊔ ⨆ (k : ι) (_ : k ≠ j), D k := by
      refine iSup₂_le fun y hy ↦ ?_
      cases y with
      | none => exact le_sup_left
      | some k =>
        have hkj : k ≠ j := fun h ↦ hy (congrArg some h)
        exact le_trans (le_iSup₂ (f := fun (k : ι) (_ : k ≠ j) ↦ D k) k hkj) le_sup_right
    obtain ⟨b, hb, y, hy, rfl⟩ := Submodule.mem_sup.mp (hrest_le hrest)
    have hb_in_D : b ∈ ⨆ k, D k := by
      have h1 : b + y ∈ ⨆ k, D k := le_iSup D j hxj
      have h2 : y ∈ ⨆ k, D k := (iSup₂_le fun k _ ↦ le_iSup D k) hy
      have hsub := (⨆ k, D k).sub_mem h1 h2
      simpa using hsub
    have hb0 : b = 0 := Submodule.disjoint_def.mp hBD b hb hb_in_D
    subst hb0
    rw [zero_add] at hxj ⊢
    exact Submodule.disjoint_def.mp (iSupIndep_def.mp hD j) y hxj hy

/-- Over a domain `R`, a finite-rank submodule `A` of a torsion-free `R`-module `M` contained in
`B ⊔ ⨆ j, D j`, where `B` is disjoint from `⨆ j, D j` and `D` is independent, is contained in
`B ⊔ ⨆ j ∈ s, D j` for some finite set `s`. -/
theorem exists_finset_le_sup_biSup_of_rank_lt_aleph0
    {R : Type u} {M : Type v} {ι : Type w}
    [Ring R] [IsDomain R] [AddCommGroup M] [Module R M] [Module.IsTorsionFree R M]
    {A B : Submodule R M} (hA : Module.rank R A < Cardinal.aleph0)
    {D : ι → Submodule R M} (hBD : Disjoint B (⨆ j, D j)) (hD : iSupIndep D)
    (hABD : A ≤ B ⊔ ⨆ j, D j) :
    ∃ s : Finset ι, A ≤ B ⊔ ⨆ j ∈ s, D j := by
  classical
  let f : Option ι → Submodule R M := fun x ↦ Option.elim' B D x
  have hf_indep : iSupIndep f := iSupIndep_option hBD hD
  have hAf : A ≤ ⨆ x, f x := by
    refine le_trans hABD (sup_le (le_iSup f none) ?_)
    exact iSup_le fun j ↦ le_iSup f (some j)
  obtain ⟨t, ht⟩ := exists_finset_le_biSup_of_rank_lt_aleph0 hA hf_indep hAf
  refine ⟨t.biUnion Option.toFinset, le_trans ht (iSup₂_le fun x hx ↦ ?_)⟩
  cases x with
  | none => exact le_sup_left
  | some j =>
    have hj : j ∈ t.biUnion Option.toFinset :=
      Finset.mem_biUnion.mpr ⟨some j, hx, by simp⟩
    exact le_trans (le_iSup₂ (f := fun (j : ι) (_ : j ∈ t.biUnion Option.toFinset) ↦ D j) j hj)
      le_sup_right

end LocalizationOption

/-! ### 2. Direct-sum finiteness for torsion-free finite-rank modules over domains -/

section FourTermAndMain

universe u v w₁ w₂

private lemma four_term_direct_sum
    {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module R M]
    {A B X V : Submodule R M}
    (hAX : Disjoint A X) (hBV : Disjoint B V)
    (hAB : A ≤ B) (hBAX : B ≤ A ⊔ X) (hAXBV : A ⊔ X ≤ B ⊔ V) :
    Disjoint (X ⊓ B) (X ⊓ (A ⊔ V)) ∧ (X ⊓ B) ⊔ (X ⊓ (A ⊔ V)) = X ∧
      Disjoint A (X ⊓ B) ∧ A ⊔ (X ⊓ B) = B := by
  have hAY_disj : Disjoint A (X ⊓ B) := hAX.mono_right inf_le_left
  have hAY_sup : A ⊔ (X ⊓ B) = B := by
    rw [← sup_inf_assoc_of_le X hAB, inf_eq_right.mpr hBAX]
  have hYZ_disj : Disjoint (X ⊓ B) (X ⊓ (A ⊔ V)) := by
    rw [Submodule.disjoint_def]
    intro x ⟨hxX, hxB⟩ ⟨_, hxAV⟩
    obtain ⟨a, ha, v, hv, rfl⟩ := Submodule.mem_sup.mp hxAV
    have hvB : v ∈ B := by
      have hsub := B.sub_mem hxB (hAB ha)
      simpa using hsub
    have hv0 : v = 0 := Submodule.disjoint_def.mp hBV v hvB hv
    subst hv0
    rw [add_zero] at hxX ⊢
    exact Submodule.disjoint_def.mp hAX a ha hxX
  have hYZ_sup : (X ⊓ B) ⊔ (X ⊓ (A ⊔ V)) = X := by
    refine le_antisymm (sup_le inf_le_left inf_le_left) fun x hx ↦ ?_
    have hxBV : x ∈ B ⊔ V := hAXBV (Submodule.mem_sup_right hx)
    obtain ⟨b, hb, v, hv, rfl⟩ := Submodule.mem_sup.mp hxBV
    obtain ⟨a, ha, x₁, hx₁, rfl⟩ := Submodule.mem_sup.mp (hBAX hb)
    have hx₁B : x₁ ∈ B := by
      have hsub := B.sub_mem hb (hAB ha)
      simpa using hsub
    have hx₂X : a + v ∈ X := by
      have hsub := X.sub_mem hx hx₁
      have heq : a + x₁ + v - x₁ = a + v := by abel
      rwa [heq] at hsub
    have hx₂AV : a + v ∈ A ⊔ V := Submodule.add_mem_sup ha hv
    have heq : a + x₁ + v = x₁ + (a + v) := by abel
    rw [heq]
    exact Submodule.add_mem_sup ⟨hx₁, hx₁B⟩ ⟨hx₂X, hx₂AV⟩
  exact ⟨hYZ_disj, hYZ_sup, hAY_disj, hAY_sup⟩

private lemma disjoint_sup_biSup_compl
    {R : Type u} {M : Type v} {J : Type w₂} [Ring R] [AddCommGroup M] [Module R M]
    {B : Submodule R M} {D : J → Submodule R M}
    (hBD : Disjoint B (⨆ j, D j)) (hD : iSupIndep D) (J₀ : Finset J) :
    Disjoint (B ⊔ ⨆ j ∈ J₀, D j) (⨆ (j : J) (_ : j ∉ J₀), D j) := by
  rw [Submodule.disjoint_def]
  intro x hx₁ hx₂
  obtain ⟨b, hb, d, hd, rfl⟩ := Submodule.mem_sup.mp hx₁
  have hd_all : d ∈ ⨆ j, D j := (iSup₂_le fun j _ ↦ le_iSup D j) hd
  have hx₂_all : b + d ∈ ⨆ j, D j := (iSup₂_le fun j _ ↦ le_iSup D j) hx₂
  have hb_all : b ∈ ⨆ j, D j := by
    have hsub := (⨆ j, D j).sub_mem hx₂_all hd_all
    simpa using hsub
  have hb0 : b = 0 := Submodule.disjoint_def.mp hBD b hb hb_all
  subst hb0
  rw [zero_add] at hx₂ ⊢
  have hdisj : Disjoint (⨆ j ∈ (J₀ : Set J), D j) (⨆ j ∈ (J₀ : Set J)ᶜ, D j) :=
    hD.disjoint_biSup_biSup disjoint_compl_right
  exact Submodule.disjoint_def.mp hdisj d hd hx₂

/-- Over a domain `R` (in particular, any commutative integral domain), suppose a torsion-free
`R`-module `M` has two internal direct sum decompositions
`A ⊕ (⨁_{i ∈ I} C_i) = M = B ⊕ (⨁_{j ∈ J} D_j)` in which `A`, `B`, and every `D j` have finite
rank (`Module.rank < ℵ₀`), with no rank assumption on the `C i`. Then there exist finite sets
`I₀ : Finset I` and `J₀ : Finset J` and complementary submodules `Y, Z` of `⨆ i ∈ I₀, C i` such
that `A ⊕ Y = B ⊔ ⨆ j ∈ J₀, D j`. -/
theorem exists_finset_directSummand_of_torsionFree_rank_lt_aleph0
    {R : Type u} {M : Type v} {I : Type w₁} {J : Type w₂}
    [Ring R] [IsDomain R] [AddCommGroup M] [Module R M] [Module.IsTorsionFree R M]
    {A B : Submodule R M} {C : I → Submodule R M} {D : J → Submodule R M}
    (hA : IsCompl A (⨆ i, C i)) (hC : iSupIndep C)
    (hB : IsCompl B (⨆ j, D j)) (hD : iSupIndep D)
    (hAr : Module.rank R A < Cardinal.aleph0)
    (hBr : Module.rank R B < Cardinal.aleph0)
    (hDr : ∀ j, Module.rank R (D j) < Cardinal.aleph0) :
    ∃ (I₀ : Finset I) (J₀ : Finset J) (Y Z : Submodule R M),
      Disjoint Y Z ∧ Y ⊔ Z = (⨆ i ∈ I₀, C i) ∧ Disjoint A Y ∧ A ⊔ Y = B ⊔ ⨆ j ∈ J₀, D j := by
  classical
  have hAB_all : A ≤ B ⊔ ⨆ j, D j := by
    rw [hB.sup_eq_top]
    exact le_top
  obtain ⟨J₀, hAJ₀⟩ :=
    exists_finset_le_sup_biSup_of_rank_lt_aleph0 hAr hB.disjoint hD hAB_all
  have hB_all : B ≤ A ⊔ ⨆ i, C i := by
    rw [hA.sup_eq_top]
    exact le_top
  obtain ⟨IB, hIB⟩ :=
    exists_finset_le_sup_biSup_of_rank_lt_aleph0 hBr hA.disjoint hC hB_all
  have hD_ex : ∀ j : J, ∃ s : Finset I, D j ≤ A ⊔ ⨆ i ∈ s, C i := fun j ↦
    exists_finset_le_sup_biSup_of_rank_lt_aleph0 (hDr j) hA.disjoint hC
      (by rw [hA.sup_eq_top]; exact le_top)
  let ID : J → Finset I := fun j ↦ Classical.choose (hD_ex j)
  have hID : ∀ j : J, D j ≤ A ⊔ ⨆ i ∈ ID j, C i := fun j ↦ Classical.choose_spec (hD_ex j)
  let I₀ : Finset I := IB ∪ J₀.biUnion ID
  have hB'le : B ⊔ ⨆ j ∈ J₀, D j ≤ A ⊔ ⨆ i ∈ I₀, C i := by
    refine sup_le ?_ (iSup₂_le fun j hj ↦ ?_)
    · exact le_trans hIB (sup_le_sup_left (biSup_mono fun i hi ↦ Finset.mem_union_left _ hi) A)
    · refine le_trans (hID j) (sup_le_sup_left (biSup_mono fun i hi ↦ ?_) A)
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, hj, hi⟩)
  let B' : Submodule R M := B ⊔ ⨆ j ∈ J₀, D j
  let X : Submodule R M := ⨆ i ∈ I₀, C i
  let V : Submodule R M := ⨆ (j : J) (_ : j ∉ J₀), D j
  have hAX : Disjoint A X := hA.disjoint.mono_right (iSup₂_le fun i _ ↦ le_iSup C i)
  have hBV : Disjoint B' V := disjoint_sup_biSup_compl hB.disjoint hD J₀
  have hB'V_top : B' ⊔ V = ⊤ := by
    rw [eq_top_iff, ← hB.sup_eq_top]
    refine sup_le (le_trans le_sup_left le_sup_left) (iSup_le fun j ↦ ?_)
    by_cases hj : j ∈ J₀
    · exact le_trans (le_iSup₂ (f := fun (j : J) (_ : j ∈ J₀) ↦ D j) j hj)
        (le_trans le_sup_right le_sup_left)
    · exact le_trans (le_iSup₂ (f := fun (j : J) (_ : j ∉ J₀) ↦ D j) j hj) le_sup_right
  have hAXBV : A ⊔ X ≤ B' ⊔ V := by
    rw [hB'V_top]
    exact le_top
  obtain ⟨hYZ_disj, hYZ_sup, hAY_disj, hAY_sup⟩ :=
    four_term_direct_sum hAX hBV hAJ₀ hB'le hAXBV
  exact ⟨I₀, J₀, X ⊓ B', X ⊓ (A ⊔ V), hYZ_disj, hYZ_sup, hAY_disj, hAY_sup⟩

end FourTermAndMain

/-! ### 3. External direct-sum isomorphism version -/

section External

universe u v₁ v₂ v₃ v₄ w₁ w₂

private lemma isTorsionFree_directSum {R : Type u} {I : Type w₁} {C : I → Type v₃}
    [Semiring R] [∀ i, AddCommMonoid (C i)] [∀ i, Module R (C i)]
    [∀ i, Module.IsTorsionFree R (C i)] :
    Module.IsTorsionFree R (⨁ i, C i) where
  isSMulRegular _r hr x y hxy := by
    ext i
    have hi := congrArg (fun z : ⨁ i, C i ↦ z i) hxy
    simpa only [DirectSum.smul_apply] using hr.isSMulRegular hi

private lemma rank_lt_aleph0_of_linearEquiv {R : Type u} {M : Type v₁} {N : Type v₂}
    [Semiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    (e : M ≃ₗ[R] N) (hM : Module.rank R M < Cardinal.aleph0) :
    Module.rank R N < Cardinal.aleph0 := by
  have hlift : Cardinal.lift.{v₂} (Module.rank R M) = Cardinal.lift.{v₁} (Module.rank R N) :=
    e.lift_rank_eq
  have h1 : Cardinal.lift.{v₁} (Module.rank R N) < Cardinal.lift.{v₂} Cardinal.aleph0 := by
    rw [← hlift]
    exact Cardinal.lift_lt.mpr hM
  rw [Cardinal.lift_aleph0, ← Cardinal.lift_aleph0.{v₁, v₂}] at h1
  exact Cardinal.lift_lt.mp h1

private lemma isCompl_range_inl_range_inr {R : Type u} {A : Type v₁} {B : Type v₂}
    [Semiring R] [AddCommMonoid A] [Module R A] [AddCommMonoid B] [Module R B] :
    IsCompl (LinearMap.range (LinearMap.inl R A B)) (LinearMap.range (LinearMap.inr R A B)) := by
  constructor
  · rw [Submodule.disjoint_def]
    rintro x ⟨a, rfl⟩ ⟨b, hb⟩
    have ha : a = 0 := (Prod.ext_iff.mp hb).1.symm
    simp [ha]
  · rw [codisjoint_iff, eq_top_iff]
    rintro ⟨a, b⟩ _
    have hmem : (a, (0 : B)) + ((0 : A), b) ∈
        LinearMap.range (LinearMap.inl R A B) ⊔ LinearMap.range (LinearMap.inr R A B) :=
      Submodule.add_mem_sup ⟨a, rfl⟩ ⟨b, rfl⟩
    simpa using hmem

private lemma iSup_range_inr_comp_lof {R : Type u} {A : Type v₁} {I : Type w₁} {C : I → Type v₃}
    [Semiring R] [DecidableEq I] [AddCommMonoid A] [Module R A]
    [∀ i, AddCommMonoid (C i)] [∀ i, Module R (C i)] :
    (⨆ i, LinearMap.range ((LinearMap.inr R A (⨁ i, C i)).comp (DirectSum.lof R I C i))) =
      LinearMap.range (LinearMap.inr R A (⨁ i, C i)) := by
  refine le_antisymm (iSup_le fun i ↦ ?_) ?_
  · rintro _ ⟨c, rfl⟩
    exact ⟨DirectSum.lof R I C i c, rfl⟩
  · rintro _ ⟨x, rfl⟩
    refine DirectSum.induction_on x (Submodule.zero_mem _) (fun i c ↦ ?_) (fun _ _ h₁ h₂ ↦ ?_)
    · exact Submodule.mem_iSup_of_mem i ⟨c, rfl⟩
    · rw [map_add]
      exact Submodule.add_mem _ h₁ h₂

private lemma iSupIndep_range_inr_comp_lof {R : Type u} {A : Type v₁} {I : Type w₁}
    {C : I → Type v₃} [Ring R] [DecidableEq I] [AddCommGroup A] [Module R A]
    [∀ i, AddCommGroup (C i)] [∀ i, Module R (C i)] :
    iSupIndep fun i ↦
      LinearMap.range ((LinearMap.inr R A (⨁ i, C i)).comp (DirectSum.lof R I C i)) := by
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro s v hv hsum i hi
  have hfst : ∀ j ∈ s, (v j).1 = 0 := by
    intro j hj
    obtain ⟨c, hc⟩ := hv j hj
    exact (congrArg Prod.fst hc).symm
  have hsnd_mem : ∀ j ∈ s, (v j).2 ∈ DirectSum.summand R C j := by
    intro j hj
    obtain ⟨c, hc⟩ := hv j hj
    rw [DirectSum.summand_def]
    exact ⟨c, congrArg Prod.snd hc⟩
  have hsnd_sum : ∑ j ∈ s, (v j).2 = 0 := by
    simpa [Prod.snd_sum] using congrArg Prod.snd hsum
  have hindep : iSupIndep (DirectSum.summand R C) :=
    (DirectSum.isInternal_summand (R := R) (M := C)).submodule_iSupIndep
  have hsnd0 : (v i).2 = 0 :=
    (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp hindep s (fun j ↦ (v j).2)
      hsnd_mem hsnd_sum i hi
  exact Prod.ext (hfst i hi) hsnd0

private lemma finsetIncl_injective {R : Type u} {A : Type v₁} {I : Type w₁} {C : I → Type v₃}
    [Semiring R] [DecidableEq I] [AddCommMonoid A] [Module R A]
    [∀ i, AddCommMonoid (C i)] [∀ i, Module R (C i)] (I₀ : Finset I) :
    Function.Injective
      ((LinearMap.inr R A (⨁ i, C i)).comp
        (DirectSum.toModule R I₀ (⨁ i, C i) fun i ↦ DirectSum.lof R I C i.1)) := by
  let g : (⨁ i : I₀, C i) →ₗ[R] ⨁ i, C i :=
    DirectSum.toModule R I₀ (⨁ i, C i) fun i ↦ DirectSum.lof R I C i.1
  have hg_apply : ∀ (x : ⨁ i : I₀, C i) (i : I₀), (g x) i.1 = x i := by
    intro x i
    refine DirectSum.induction_on x (by simp) (fun j c ↦ ?_) (fun u v hu hv ↦ ?_)
    · have h1 : g (DirectSum.of (fun i : I₀ ↦ C i.1) j c) = DirectSum.lof R I C j.1 c := by
        dsimp only [g]
        rw [← DirectSum.lof_eq_of R, DirectSum.toModule_lof]
      rw [h1, DirectSum.lof_eq_of]
      by_cases hji : j = i
      · subst hji
        simp
      · have hne : j.1 ≠ i.1 := fun h ↦ hji (Subtype.ext h)
        rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hne),
          DirectSum.of_eq_of_ne _ _ _ (Ne.symm hji)]
    · simp only [map_add, DirectSum.add_apply, hu, hv]
  intro x y hxy
  have hxy' : g x = g y := congrArg Prod.snd hxy
  ext i
  rw [← hg_apply x i, ← hg_apply y i, hxy']

private lemma range_finsetIncl {R : Type u} {A : Type v₁} {I : Type w₁} {C : I → Type v₃}
    [Semiring R] [DecidableEq I] [AddCommMonoid A] [Module R A]
    [∀ i, AddCommMonoid (C i)] [∀ i, Module R (C i)] (I₀ : Finset I) :
    LinearMap.range
      ((LinearMap.inr R A (⨁ i, C i)).comp
        (DirectSum.toModule R I₀ (⨁ i, C i) fun i ↦ DirectSum.lof R I C i.1)) =
      ⨆ i ∈ I₀, LinearMap.range
        ((LinearMap.inr R A (⨁ i, C i)).comp (DirectSum.lof R I C i)) := by
  refine le_antisymm ?_ (iSup₂_le fun i hi ↦ ?_)
  · rintro _ ⟨x, rfl⟩
    refine DirectSum.induction_on x
      (by rw [map_zero]; exact Submodule.zero_mem _)
      (fun j c ↦ ?_) (fun u v hu hv ↦ ?_)
    · rw [← DirectSum.lof_eq_of R, LinearMap.comp_apply, DirectSum.toModule_lof]
      exact Submodule.mem_iSup_of_mem j.1 (Submodule.mem_iSup_of_mem j.2 ⟨c, rfl⟩)
    · rw [map_add]
      exact Submodule.add_mem _ hu hv
  · rintro _ ⟨c, rfl⟩
    refine ⟨DirectSum.lof R I₀ (fun k : I₀ ↦ C k.1) ⟨i, hi⟩ c, ?_⟩
    simp [LinearMap.comp_apply, DirectSum.toModule_lof]

private noncomputable def prodSubmoduleEquivSup {R : Type u} {A : Type v₁} {M : Type v₂}
    {P : Type v₃} [Ring R] [AddCommGroup A] [Module R A] [AddCommGroup M] [Module R M]
    [AddCommGroup P] [Module R P]
    {f : A →ₗ[R] M} (hf : Function.Injective f)
    {g : P →ₗ[R] M} (hg : Function.Injective g)
    {Y : Submodule R M} (hY : Y ≤ LinearMap.range g)
    (hdisj : Disjoint (LinearMap.range f) Y) :
    (A × Y.comap g) ≃ₗ[R] ↥(LinearMap.range f ⊔ Y) := by
  let ψ : (A × Y.comap g) →ₗ[R] ↥(LinearMap.range f ⊔ Y) :=
    LinearMap.codRestrict (LinearMap.range f ⊔ Y)
      (f.coprod (g.comp (Y.comap g).subtype)) fun ⟨a, y⟩ ↦
        Submodule.add_mem_sup ⟨a, rfl⟩ y.2
  refine LinearEquiv.ofBijective ψ ⟨?_, ?_⟩
  · intro ⟨a₁, y₁⟩ ⟨a₂, y₂⟩ h
    have hval : f a₁ + g y₁.1 = f a₂ + g y₂.1 := congrArg Subtype.val h
    have hsub : f (a₁ - a₂) = g (y₂.1 - y₁.1) := by
      rw [map_sub, map_sub]
      exact sub_eq_sub_iff_add_eq_add.mpr (by rw [hval, add_comm])
    have hmem_f : f (a₁ - a₂) ∈ LinearMap.range f := ⟨a₁ - a₂, rfl⟩
    have hmem_Y : f (a₁ - a₂) ∈ Y := by
      rw [hsub]
      exact (Y.comap g).sub_mem y₂.2 y₁.2
    have h0 : f (a₁ - a₂) = 0 := Submodule.disjoint_def.mp hdisj _ hmem_f hmem_Y
    have ha : a₁ = a₂ := sub_eq_zero.mp (hf (h0.trans (map_zero f).symm))
    have hy : y₁.1 = y₂.1 :=
      (sub_eq_zero.mp (hg ((hsub.symm.trans h0).trans (map_zero g).symm))).symm
    exact Prod.ext ha (Subtype.ext hy)
  · rintro ⟨m, hm⟩
    obtain ⟨x, ⟨a, rfl⟩, y, hy, rfl⟩ := Submodule.mem_sup.mp hm
    obtain ⟨p, hp⟩ := hY hy
    refine ⟨(a, ⟨p, by rwa [Submodule.mem_comap, hp]⟩), Subtype.ext ?_⟩
    simp [ψ, hp]

/-- External direct-sum isomorphism version of the torsion-free finite-rank finiteness theorem
over a domain `R` (in particular, any commutative integral domain): given `R`-modules `A`, `B`,
`C i`, and `D j` with `A` and each `C i` torsion-free (which automatically implies `B` and every
`D j` are torsion-free via `e`) and `A`, `B`, and each `D j` of finite rank (with no rank
assumption on `C i`), and an `R`-linear equivalence `(A × ⨁ i, C i) ≃ₗ[R] (B × ⨁ j, D j)`,
there exist finite sets `I₀ : Finset I` and `J₀ : Finset J` and complementary submodules `Y, Z`
of `⨁ i : I₀, C i` such that `A × Y` is `R`-linearly equivalent to `B × ⨁ j : J₀, D j`. -/
theorem exists_finset_directSummand_linearEquiv_of_torsionFree_rank_lt_aleph0
    {R : Type u} {A : Type v₁} {B : Type v₂} {I : Type w₁} {J : Type w₂}
    {C : I → Type v₃} {D : J → Type v₄}
    [Ring R] [IsDomain R]
    [AddCommGroup A] [Module R A] [Module.IsTorsionFree R A]
    [AddCommGroup B] [Module R B]
    [∀ i, AddCommGroup (C i)] [∀ i, Module R (C i)] [∀ i, Module.IsTorsionFree R (C i)]
    [∀ j, AddCommGroup (D j)] [∀ j, Module R (D j)]
    (hAr : Module.rank R A < Cardinal.aleph0)
    (hBr : Module.rank R B < Cardinal.aleph0)
    (hDr : ∀ j, Module.rank R (D j) < Cardinal.aleph0)
    (e : (A × ⨁ i, C i) ≃ₗ[R] (B × ⨁ j, D j)) :
    ∃ (I₀ : Finset I) (J₀ : Finset J) (Y Z : Submodule R (⨁ i : I₀, C i)),
      IsCompl Y Z ∧ Nonempty ((A × Y) ≃ₗ[R] (B × ⨁ j : J₀, D j)) := by
  classical
  have : Module.IsTorsionFree R (⨁ i, C i) := isTorsionFree_directSum
  let M := A × ⨁ i, C i
  let N := B × ⨁ j, D j
  let A' : Submodule R M := LinearMap.range (LinearMap.inl R A (⨁ i, C i))
  let C' : I → Submodule R M := fun i ↦
    LinearMap.range ((LinearMap.inr R A (⨁ i, C i)).comp (DirectSum.lof R I C i))
  let BN : Submodule R N := LinearMap.range (LinearMap.inl R B (⨁ j, D j))
  let DN : J → Submodule R N := fun j ↦
    LinearMap.range ((LinearMap.inr R B (⨁ j, D j)).comp (DirectSum.lof R J D j))
  let B' : Submodule R M := BN.map e.symm.toLinearMap
  let D' : J → Submodule R M := fun j ↦ (DN j).map e.symm.toLinearMap
  have hA_compl : IsCompl A' (⨆ i, C' i) := by
    rw [iSup_range_inr_comp_lof]
    exact isCompl_range_inl_range_inr
  have hC_indep : iSupIndep C' := iSupIndep_range_inr_comp_lof
  have hBN_compl : IsCompl BN (⨆ j, DN j) := by
    rw [iSup_range_inr_comp_lof]
    exact isCompl_range_inl_range_inr
  have hDN_indep : iSupIndep DN := iSupIndep_range_inr_comp_lof
  have hB_compl : IsCompl B' (⨆ j, D' j) := by
    have hsup : (⨆ j, D' j) = (⨆ j, DN j).map e.symm.toLinearMap :=
      (Submodule.map_iSup e.symm.toLinearMap DN).symm
    rw [hsup]
    exact hBN_compl.map (Submodule.orderIsoMapComap e.symm)
  have hD_indep : iSupIndep D' := by
    have hmap := (iSupIndep_map_orderIso_iff (Submodule.orderIsoMapComap e.symm)).mpr hDN_indep
    exact hmap
  have hinlA_inj : Function.Injective (LinearMap.inl R A (⨁ i, C i)) := fun _ _ h ↦
    (Prod.ext_iff.mp h).1
  have hinlB_inj : Function.Injective (LinearMap.inl R B (⨁ j, D j)) := fun _ _ h ↦
    (Prod.ext_iff.mp h).1
  have hAr' : Module.rank R A' < Cardinal.aleph0 :=
    rank_lt_aleph0_of_linearEquiv (LinearEquiv.ofInjective _ hinlA_inj) hAr
  have hBr' : Module.rank R B' < Cardinal.aleph0 := by
    have eB : B ≃ₗ[R] B' :=
      (LinearEquiv.ofInjective _ hinlB_inj).trans (e.symm.submoduleMap BN)
    exact rank_lt_aleph0_of_linearEquiv eB hBr
  have hDr' : ∀ j, Module.rank R (D' j) < Cardinal.aleph0 := fun j ↦ by
    have hinj : Function.Injective
        ((LinearMap.inr R B (⨁ j, D j)).comp (DirectSum.lof R J D j)) :=
      fun _ _ h ↦ DirectSum.of_injective j (congrArg Prod.snd h)
    have eDj : D j ≃ₗ[R] D' j :=
      (LinearEquiv.ofInjective _ hinj).trans (e.symm.submoduleMap (DN j))
    exact rank_lt_aleph0_of_linearEquiv eDj (hDr j)
  obtain ⟨I₀, J₀, Y', Z', hYZ_disj, hYZ_sup, hAY_disj, hAY_sup⟩ :=
    exists_finset_directSummand_of_torsionFree_rank_lt_aleph0
      hA_compl hC_indep hB_compl hD_indep hAr' hBr' hDr'
  let ιI : (⨁ i : I₀, C i) →ₗ[R] M :=
    (LinearMap.inr R A (⨁ i, C i)).comp
      (DirectSum.toModule R I₀ (⨁ i, C i) fun i ↦ DirectSum.lof R I C i.1)
  have hιI_inj : Function.Injective ιI := finsetIncl_injective I₀
  have hιI_range : LinearMap.range ιI = ⨆ i ∈ I₀, C' i := range_finsetIncl I₀
  let Y : Submodule R (⨁ i : I₀, C i) := Y'.comap ιI
  let Z : Submodule R (⨁ i : I₀, C i) := Z'.comap ιI
  have hY'_le : Y' ≤ LinearMap.range ιI := by
    rw [hιI_range, ← hYZ_sup]
    exact le_sup_left
  have hZ'_le : Z' ≤ LinearMap.range ιI := by
    rw [hιI_range, ← hYZ_sup]
    exact le_sup_right
  have hYZ_compl : IsCompl Y Z := by
    constructor
    · rw [Submodule.disjoint_def]
      intro x hxY hxZ
      have h0 : ιI x = 0 := Submodule.disjoint_def.mp hYZ_disj (ιI x) hxY hxZ
      exact hιI_inj (h0.trans (map_zero ιI).symm)
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      have hx_mem : ιI x ∈ Y' ⊔ Z' := by
        rw [hYZ_sup, ← hιI_range]
        exact ⟨x, rfl⟩
      obtain ⟨y', hy', z', hz', hsum⟩ := Submodule.mem_sup.mp hx_mem
      obtain ⟨y, rfl⟩ := hY'_le hy'
      obtain ⟨z, rfl⟩ := hZ'_le hz'
      have hxeq : x = y + z := hιI_inj (by rw [map_add, hsum])
      rw [hxeq]
      exact Submodule.add_mem_sup hy' hz'
  let ιJ : (⨁ j : J₀, D j) →ₗ[R] N :=
    (LinearMap.inr R B (⨁ j, D j)).comp
      (DirectSum.toModule R J₀ (⨁ j, D j) fun j ↦ DirectSum.lof R J D j.1)
  have hιJ_inj : Function.Injective ιJ := finsetIncl_injective J₀
  have hιJ_range : LinearMap.range ιJ = ⨆ j ∈ J₀, DN j := range_finsetIncl J₀
  have hBN_disj : Disjoint BN (LinearMap.range ιJ) := by
    rw [hιJ_range]
    exact hBN_compl.disjoint.mono_right (iSup₂_le fun j _ ↦ le_iSup DN j)
  let eL : (A × Y) ≃ₗ[R] ↥(A' ⊔ Y') :=
    prodSubmoduleEquivSup hinlA_inj hιI_inj hY'_le hAY_disj
  have he_cancel : ∀ S : Submodule R N, (S.map e.symm.toLinearMap).map e.toLinearMap = S := by
    intro S
    rw [← Submodule.map_comp]
    have hcomp : e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id :=
      LinearMap.ext fun x ↦ e.apply_symm_apply x
    rw [hcomp, Submodule.map_id]
  have hmap_eq : (B' ⊔ ⨆ j ∈ J₀, D' j).map e.toLinearMap = BN ⊔ LinearMap.range ιJ := by
    rw [hιJ_range, Submodule.map_sup, Submodule.map_iSup]
    congr 1
    · exact he_cancel BN
    · refine iSup_congr fun j ↦ ?_
      rw [Submodule.map_iSup]
      refine iSup_congr fun _ ↦ ?_
      exact he_cancel (DN j)
  let eMid : ↥(A' ⊔ Y') ≃ₗ[R] ↥(BN ⊔ LinearMap.range ιJ) :=
    (LinearEquiv.ofEq _ _ hAY_sup).trans
      ((e.submoduleMap (B' ⊔ ⨆ j ∈ J₀, D' j)).trans (LinearEquiv.ofEq _ _ hmap_eq))
  have hcomap_top : (LinearMap.range ιJ).comap ιJ = ⊤ :=
    eq_top_iff.mpr fun x _ ↦ ⟨x, rfl⟩
  let eR₀ : (B × ⨁ j : J₀, D j) ≃ₗ[R] (B × (LinearMap.range ιJ).comap ιJ) :=
    LinearEquiv.prodCongr (LinearEquiv.refl R B)
      ((Submodule.topEquiv.symm).trans (LinearEquiv.ofEq _ _ hcomap_top.symm))
  let eR : (B × ⨁ j : J₀, D j) ≃ₗ[R] ↥(BN ⊔ LinearMap.range ιJ) :=
    eR₀.trans (prodSubmoduleEquivSup hinlB_inj hιJ_inj le_rfl hBN_disj)
  exact ⟨I₀, J₀, Y, Z, hYZ_compl, ⟨(eL.trans eMid).trans eR.symm⟩⟩

end External

/-! ### 4. Specialization to torsion-free abelian groups -/

section InternalAbelian

universe v w₁ w₂

private lemma rank_toIntSubmodule_lt_aleph0 {M : Type v} [AddCommGroup M]
    {S : AddSubgroup M} (hS : Module.rank ℤ S < Cardinal.aleph0) :
    Module.rank ℤ S.toIntSubmodule < Cardinal.aleph0 := by
  let e : S ≃ₗ[ℤ] S.toIntSubmodule :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩
      invFun := fun x ↦ ⟨x.1, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  rw [← e.rank_eq]
  exact hS

/-- Internal direct-sum finiteness for torsion-free abelian groups of finite rank: given a
torsion-free abelian group `M` with two internal direct-sum decompositions
`A ⊕ (⨁_{i ∈ I} C_i) = M = B ⊕ (⨁_{j ∈ J} D_j)` into additive subgroups where `A`, `B`, and
every `D j` have finite `ℤ`-rank (with no rank assumption on the `C i`), there exist finite sets
`I₀ : Finset I` and `J₀ : Finset J` and complementary subgroups `Y, Z` of `⨆ i ∈ I₀, C i` such
that `A ⊕ Y = B ⊔ ⨆ j ∈ J₀, D j`. -/
theorem exists_finset_directSummand_addSubgroup_of_torsionFree_rank_lt_aleph0
    {M : Type v} {I : Type w₁} {J : Type w₂}
    [AddCommGroup M] [Module.IsTorsionFree ℤ M]
    {A B : AddSubgroup M} {C : I → AddSubgroup M} {D : J → AddSubgroup M}
    (hA : IsCompl A (⨆ i, C i)) (hC : iSupIndep C)
    (hB : IsCompl B (⨆ j, D j)) (hD : iSupIndep D)
    (hAr : Module.rank ℤ A < Cardinal.aleph0)
    (hBr : Module.rank ℤ B < Cardinal.aleph0)
    (hDr : ∀ j, Module.rank ℤ (D j) < Cardinal.aleph0) :
    ∃ (I₀ : Finset I) (J₀ : Finset J) (Y Z : AddSubgroup M),
      Disjoint Y Z ∧ Y ⊔ Z = (⨆ i ∈ I₀, C i) ∧ Disjoint A Y ∧ A ⊔ Y = B ⊔ ⨆ j ∈ J₀, D j := by
  let e := AddSubgroup.toIntSubmodule (M := M)
  have hA' : IsCompl (e A) (⨆ i, e (C i)) := by
    rw [← map_iSup e]
    exact hA.map e
  have hB' : IsCompl (e B) (⨆ j, e (D j)) := by
    rw [← map_iSup e]
    exact hB.map e
  have hC' : iSupIndep (fun i ↦ e (C i)) := (iSupIndep_map_orderIso_iff e).mpr hC
  have hD' : iSupIndep (fun j ↦ e (D j)) := (iSupIndep_map_orderIso_iff e).mpr hD
  obtain ⟨I₀, J₀, Y, Z, hYZ_disj, hYZ_sup, hAY_disj, hAY_sup⟩ :=
    exists_finset_directSummand_of_torsionFree_rank_lt_aleph0
      hA' hC' hB' hD'
      (rank_toIntSubmodule_lt_aleph0 hAr)
      (rank_toIntSubmodule_lt_aleph0 hBr)
      (fun j ↦ rank_toIntSubmodule_lt_aleph0 (hDr j))
  refine ⟨I₀, J₀, e.symm Y, e.symm Z, ?_, ?_, ?_, ?_⟩
  · exact hYZ_disj.map e.symm
  · have h := congrArg e.symm hYZ_sup
    simpa [map_sup, map_iSup] using h
  · have h := hAY_disj.map e.symm
    simpa using h
  · have h := congrArg e.symm hAY_sup
    simpa [map_sup, map_iSup] using h

end InternalAbelian

section ExternalAbelian

universe v₁ v₂ v₃ v₄ w₁ w₂

/-- External direct-sum isomorphism version for torsion-free abelian groups of finite rank: given
abelian groups `A`, `B`, `C i`, and `D j` with `A` and each `C i` torsion-free (which implies `B`
and each `D j` are torsion-free via `e`) and `A`, `B`, and each `D j` of finite `ℤ`-rank (with no
rank assumption on `C i`), and an additive equivalence `(A × ⨁ i, C i) ≃+ (B × ⨁ j, D j)`,
there exist finite sets `I₀ : Finset I` and `J₀ : Finset J` and complementary subgroups `Y, Z` of
`⨁ i : I₀, C i` such that `A × Y` is additively equivalent to `B × ⨁ j : J₀, D j`. -/
theorem exists_finset_directSummand_addEquiv_of_torsionFree_rank_lt_aleph0
    {A : Type v₁} {B : Type v₂} {I : Type w₁} {J : Type w₂}
    {C : I → Type v₃} {D : J → Type v₄}
    [AddCommGroup A] [Module.IsTorsionFree ℤ A]
    [AddCommGroup B]
    [∀ i, AddCommGroup (C i)] [∀ i, Module.IsTorsionFree ℤ (C i)]
    [∀ j, AddCommGroup (D j)]
    (hAr : Module.rank ℤ A < Cardinal.aleph0)
    (hBr : Module.rank ℤ B < Cardinal.aleph0)
    (hDr : ∀ j, Module.rank ℤ (D j) < Cardinal.aleph0)
    (e : (A × ⨁ i, C i) ≃+ (B × ⨁ j, D j)) :
    ∃ (I₀ : Finset I) (J₀ : Finset J) (Y Z : AddSubgroup (⨁ i : I₀, C i)),
      IsCompl Y Z ∧ Nonempty ((A × Y) ≃+ (B × ⨁ j : J₀, D j)) := by
  obtain ⟨I₀, J₀, Y, Z, hYZ, ⟨φ⟩⟩ :=
    exists_finset_directSummand_linearEquiv_of_torsionFree_rank_lt_aleph0
      hAr hBr hDr e.toIntLinearEquiv
  refine ⟨I₀, J₀, Y.toAddSubgroup, Z.toAddSubgroup, ?_, ?_⟩
  · exact hYZ.map (AddSubgroup.toIntSubmodule.symm)
  · let ψ : (A × Y.toAddSubgroup) ≃+ (A × Y) :=
      { toFun := fun ⟨a, y⟩ ↦ (a, ⟨y.1, y.2⟩)
        invFun := fun ⟨a, y⟩ ↦ (a, ⟨y.1, y.2⟩)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl }
    exact ⟨ψ.trans φ.toAddEquiv⟩

end ExternalAbelian

/-! ### 5. Separating and sharpness witnesses -/

/-- The `ℤ`-rank of `ℚ` equals `1`. -/
theorem rank_int_rat_eq_one : Module.rank ℤ ℚ = 1 := by
  refine le_antisymm ?_ ?_
  · rw [Module.rank_def]
    refine ciSup_le fun ⟨s, hs⟩ ↦ ?_
    have hsub : s.Subsingleton := by
      intro x hx y hy
      by_contra hxy
      have hxz : x ≠ 0 := hs.ne_zero hx
      have hyz : y ≠ 0 := hs.ne_zero hy
      have hy_num : y.num ≠ 0 := Rat.num_ne_zero.mpr hyz
      have hx_den : (x.den : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr x.den_nz
      have hcoeff_ne : y.num * (x.den : ℤ) ≠ 0 := mul_ne_zero hy_num hx_den
      let t : Finset ℚ := {x, y}
      let f : ℚ → ℤ := fun z ↦ if z = x then y.num * (x.den : ℤ) else -(x.num * (y.den : ℤ))
      have hsum : ∑ z ∈ t, f z • z = 0 := by
        rw [Finset.sum_pair hxy]
        simp only [f, ↓reduceIte, Ne.symm hxy, zsmul_eq_mul, Int.cast_neg, Int.cast_mul,
          Int.cast_natCast]
        have hx_eq : (x.den : ℚ) * x = (x.num : ℚ) := Rat.den_mul_eq_num x
        have hy_eq : (y.den : ℚ) * y = (y.num : ℚ) := Rat.den_mul_eq_num y
        calc
          (y.num : ℚ) * (x.den : ℚ) * x + -((x.num : ℚ) * (y.den : ℚ)) * y
              = (y.num : ℚ) * ((x.den : ℚ) * x) - (x.num : ℚ) * ((y.den : ℚ) * y) := by ring
          _ = (y.num : ℚ) * (x.num : ℚ) - (x.num : ℚ) * (y.num : ℚ) := by rw [hx_eq, hy_eq]
          _ = 0 := by ring
      have hts : (t : Set ℚ) ⊆ s := by
        intro z hz
        simp only [t, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl <;> assumption
      have hfx0 : f x = 0 :=
        (linearIndepOn_iff'.mp hs) t f hts hsum x (Finset.mem_insert_self x {y})
      simp only [f, ↓reduceIte] at hfx0
      exact hcoeff_ne hfx0
    exact Cardinal.mk_le_one_iff_set_subsingleton.mpr hsub
  · exact Module.one_le_rank_iff.mpr ⟨(Int.castAddHom ℚ).toIntLinearMap, Int.cast_injective⟩

/-- The `ℤ`-module `ℚ` has finite rank (`Module.rank ℤ ℚ < ℵ₀`). -/
theorem rank_int_rat_lt_aleph0 : Module.rank ℤ ℚ < Cardinal.aleph0 := by
  rw [rank_int_rat_eq_one]
  exact Cardinal.one_lt_aleph0

/-- Separating witness: `ℚ` as a `ℤ`-module is torsion-free and of finite rank (`< ℵ₀`), yet is
neither dually slender nor finitely generated. -/
theorem rat_isTorsionFree_rank_lt_aleph0_not_isDuallySlender :
    Module.IsTorsionFree ℤ ℚ ∧ Module.rank ℤ ℚ < Cardinal.aleph0 ∧
      ¬ Module.IsDuallySlender ℤ ℚ ∧ ¬ Module.Finite ℤ ℚ :=
  ⟨inferInstance, rank_int_rat_lt_aleph0, Module.not_isDuallySlender_int_rat,
    fun h ↦ Module.not_isDuallySlender_int_rat (@Module.Finite.isDuallySlender ℤ ℚ _ _ _ h)⟩

/-- Joint satisfiability witness: all hypotheses of the external torsion-free finite-rank
direct-sum theorem hold on `(ℚ × ⨁ _ : ℕ, ℚ) ≃ₗ[ℤ] (ℚ × ⨁ _ : ℕ, ℚ)`, where the summand `ℚ` is
neither finitely generated nor dually slender. -/
theorem exists_finset_directSummand_rat_witness :
    ∃ (I₀ J₀ : Finset ℕ) (Y Z : Submodule ℤ (⨁ _ : I₀, ℚ)),
      IsCompl Y Z ∧ Nonempty ((ℚ × Y) ≃ₗ[ℤ] (ℚ × ⨁ _ : J₀, ℚ)) :=
  exists_finset_directSummand_linearEquiv_of_torsionFree_rank_lt_aleph0
    rank_int_rat_lt_aleph0
    rank_int_rat_lt_aleph0
    (fun _ ↦ rank_int_rat_lt_aleph0)
    (LinearEquiv.refl ℤ (ℚ × ⨁ _ : ℕ, ℚ))

/-- Sharpness witness: torsion-freeness cannot be dropped from finite-rank localization in
independent sums. The torsion `ℤ`-module `M = ⨁ _ : ℕ, ZMod 2` has `ℤ`-rank `0 < ℵ₀` and is the
independent supremum of its coordinate summands, yet `⊤` is not contained in any finite partial
sum of those summands. -/
theorem not_exists_finset_le_biSup_directSum_zmod_two :
    let M := ⨁ _ : ℕ, ZMod 2
    let C : ℕ → Submodule ℤ M := fun n ↦ LinearMap.range (DirectSum.lof ℤ ℕ (fun _ ↦ ZMod 2) n)
    Module.rank ℤ (⊤ : Submodule ℤ M) < Cardinal.aleph0 ∧
      iSupIndep C ∧
      (⊤ : Submodule ℤ M) ≤ ⨆ n, C n ∧
      ¬ Module.IsTorsionFree ℤ M ∧
      ¬ ∃ s : Finset ℕ, (⊤ : Submodule ℤ M) ≤ ⨆ n ∈ s, C n := by
  intro M C
  have htwo : ∀ x : M, (2 : ℤ) • x = 0 := by
    intro x
    ext n
    rw [DirectSum.smul_apply, DirectSum.zero_apply]
    change (2 : ℤ) • (x n : ZMod 2) = 0
    rw [zsmul_eq_mul]
    have h2 : ((2 : ℤ) : ZMod 2) = 0 := rfl
    rw [h2, zero_mul]
  have hrank0 : Module.rank ℤ (⊤ : Submodule ℤ M) = 0 := by
    refine Module.rank_eq_zero_of_not_faithfulSMul fun hfaith ↦ ?_
    have h20 : (2 : ℤ) = 0 := hfaith.eq_of_smul_eq_smul fun x ↦ by
      ext1
      change (2 : ℤ) • x.1 = (0 : ℤ) • x.1
      rw [htwo x.1, zero_smul]
    omega
  have hrank : Module.rank ℤ (⊤ : Submodule ℤ M) < Cardinal.aleph0 := by
    rw [hrank0]
    exact Cardinal.aleph0_pos
  have hC_eq : C = DirectSum.summand ℤ (fun _ : ℕ ↦ ZMod 2) := by
    ext n x
    simp [C, DirectSum.summand_def]
  have hC_indep : iSupIndep C := by
    rw [hC_eq]
    exact (DirectSum.isInternal_summand (R := ℤ) (M := fun _ : ℕ ↦ ZMod 2)).submodule_iSupIndep
  have htop_le : (⊤ : Submodule ℤ M) ≤ ⨆ n, C n := by
    rw [hC_eq,
      (DirectSum.isInternal_summand (R := ℤ) (M := fun _ : ℕ ↦ ZMod 2)).submodule_iSup_eq_top]
  have hnot_tf : ¬ Module.IsTorsionFree ℤ M := by
    intro htf
    let x : M := DirectSum.lof ℤ ℕ (fun _ ↦ ZMod 2) 0 (1 : ZMod 2)
    have hx_ne : x ≠ 0 := by
      intro hx0
      have h0 : (DirectSum.lof ℤ ℕ (fun _ ↦ ZMod 2) 0 (1 : ZMod 2)) 0 = 0 := by
        change x 0 = 0
        rw [hx0]
        rfl
      rw [DirectSum.lof_eq_of, DirectSum.of_eq_same] at h0
      exact one_ne_zero h0
    have h2x : (2 : ℤ) • x = 0 := htwo x
    rcases smul_eq_zero.mp h2x with h2 | hx0
    · omega
    · exact hx_ne hx0
  have hnot_fin : ¬ ∃ s : Finset ℕ, (⊤ : Submodule ℤ M) ≤ ⨆ n ∈ s, C n := by
    rintro ⟨s, hs⟩
    let N : ℕ := s.sup id + 1
    have hN : N ∉ s := fun hNs ↦ by
      have hle : N ≤ s.sup id := Finset.le_sup (f := id) hNs
      omega
    have hzero_N : ∀ y ∈ ⨆ n ∈ s, C n, y N = 0 := by
      intro y hy
      have hle : (⨆ n ∈ s, C n) ≤ LinearMap.ker (DirectSum.component ℤ ℕ (fun _ ↦ ZMod 2) N) := by
        refine iSup₂_le fun n hn ↦ ?_
        rintro _ ⟨c, rfl⟩
        rw [LinearMap.mem_ker, DirectSum.component.of]
        have hnN : n ≠ N := fun h ↦ hN (h ▸ hn)
        simp [hnN]
      exact hle hy
    have hmem : DirectSum.lof ℤ ℕ (fun _ ↦ ZMod 2) N (1 : ZMod 2) ∈ ⨆ n ∈ s, C n :=
      hs Submodule.mem_top
    have h10 : (DirectSum.lof ℤ ℕ (fun _ ↦ ZMod 2) N (1 : ZMod 2)) N = 0 := hzero_N _ hmem
    rw [DirectSum.lof_eq_of, DirectSum.of_eq_same] at h10
    exact one_ne_zero h10
  exact ⟨hrank, hC_indep, htop_le, hnot_tf, hnot_fin⟩

end Papers.arxiv_2208_06511
