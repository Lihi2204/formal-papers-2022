module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Gao, Hong Liu, Zixiang Xu, "Stability
   Through Non-Shadows", arXiv:2212.07821v2, https://arxiv.org/abs/2212.07821v2, DOI:
   https://doi.org/10.1007/s00493-023-00053-4. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SetFamily.LinearAlgebra
public import PaperLib.Combinatorics.SetFamily.Wilson

import PaperLib.Combinatorics.SetFamily.Snevily
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Stability for Set Families with Bounded Set-Wise Differences and Sperner Consequences

This module formalizes Frankl's restricted set-difference bound and Section 3.2 of Jun Gao,
Hong Liu, and Zixiang Xu, *Stability through non-shadows* (*Combinatorica* 43 (2023), 1125–1137;
`main.tex`, `arXiv:2212.07821`), establishing non-shadow polynomial
stability for set families with bounded set-wise differences and resolving the resulting extremal
problem for Sperner families (including counterexamples and sharp two-layer / rank-oriented
repairs for the equality case).

## Main declarations

- `Papers.«arxiv-2212.07821».card_le_sum_choose_of_forall_card_sdiff_mem`: Frankl's restricted
  set-difference bound.
- `Papers.«arxiv-2212.07821».sdiffForm`, `Papers.«arxiv-2212.07821».sdiffForm_def`,
  `Papers.«arxiv-2212.07821».sdiffForm_apply`,
  `Papers.«arxiv-2212.07821».sdiffForm_mem_multilinearSubmodule`,
  `Papers.«arxiv-2212.07821».linearIndependent_sdiffNonShadowForms`,
  `Papers.«arxiv-2212.07821».card_add_card_nonShadow_le_sum_choose_of_forall_card_sdiff_le`:
  degree-`k` set-difference polynomials, joint `ℚ`-linear independence with non-shadow subset
  monomials, and dimension bound.
- `Papers.«arxiv-2212.07821».card_eq_and_card_sdiff_eq_of_forall_card_sdiff_le`,
  `Papers.«arxiv-2212.07821».inter_eq_of_card_sdiff_eq_of_card_nonShadow_lt`: maximal-cardinality
  symmetry and uniqueness of the `(t - k)`-intersection core `F' ∩ F₁ = F ∩ F₁` under small
  `k`-non-shadow.
- `Papers.«arxiv-2212.07821».isTriviallyTIntersecting_or_card_le_of_forall_card_sdiff_le`,
  `Papers.«arxiv-2212.07821».exists_pos_one_sub_mul_choose_of_not_isTriviallyTIntersecting`,
  `Papers.«arxiv-2212.07821».compls_forall_card_sdiff_le_and_sup_card_le`: set-difference
  stability dichotomy, asymptotic `(1 - c)`-saving in the non-trivial branch, and set-complement
  rank duality.
- `Papers.«arxiv-2212.07821».exists_card_le_choose_of_isAntichain_forall_card_sdiff_le`,
  `Papers.«arxiv-2212.07821».forall_gt_two_mul_exists_counterexample_sdiff_sperner_eq`,
  `Papers.«arxiv-2212.07821».exists_counterexample_sdiff_sperner_eq_compl`,
  `Papers.«arxiv-2212.07821».exists_counterexample_sdiff_sperner_zero`,
  `Papers.«arxiv-2212.07821».exists_card_eq_choose_iff_of_two_mul_sup_card_le`,
  `Papers.«arxiv-2212.07821».exists_card_eq_choose_iff_of_isAntichain_forall_card_sdiff_le`,
  `Papers.«arxiv-2212.07821».card_eq_one_iff_exists_singleton_of_forall_card_sdiff_eq_zero`:
  eventual Sperner upper bound, counterexamples to unique `powersetCard k univ` rigidity, and
  sharp equality repairs.
- `Papers.«arxiv-2212.07821».exists_nontrivial_differenceStability_witnesses`: concrete witnesses
  on `Fin 5`.

## Source correspondence

From `main.tex`:
- Lines 193–195 (Frankl's restricted set-difference bound):
  `Papers.«arxiv-2212.07821».card_le_sum_choose_of_forall_card_sdiff_mem`.
- `\label{claim:S4}` (lines 366–372): `Papers.«arxiv-2212.07821».sdiffForm`,
  `Papers.«arxiv-2212.07821».sdiffForm_def`, `Papers.«arxiv-2212.07821».sdiffForm_apply`,
  `Papers.«arxiv-2212.07821».sdiffForm_mem_multilinearSubmodule`,
  `Papers.«arxiv-2212.07821».linearIndependent_sdiffNonShadowForms`,
  `Papers.«arxiv-2212.07821».card_add_card_nonShadow_le_sum_choose_of_forall_card_sdiff_le`.
- `\label{claim:S5}` (lines 374–380):
  `Papers.«arxiv-2212.07821».card_eq_and_card_sdiff_eq_of_forall_card_sdiff_le`.
- `\label{claim:S6}` (lines 384–389):
  `Papers.«arxiv-2212.07821».inter_eq_of_card_sdiff_eq_of_card_nonShadow_lt`.
- `\label{thm:DifferenceStability}` (lines 197–199, 357–395):
  `Papers.«arxiv-2212.07821».isTriviallyTIntersecting_or_card_le_of_forall_card_sdiff_le`,
  `Papers.«arxiv-2212.07821».exists_pos_one_sub_mul_choose_of_not_isTriviallyTIntersecting`.
- Complement-duality remark (lines 200, 399–400):
  `Papers.«arxiv-2212.07821».compls_forall_card_sdiff_le_and_sup_card_le`.
- `\label{coro:main}` (lines 203–205, 397–416):
  `Papers.«arxiv-2212.07821».exists_card_le_choose_of_isAntichain_forall_card_sdiff_le`,
  `Papers.«arxiv-2212.07821».forall_gt_two_mul_exists_counterexample_sdiff_sperner_eq`,
  `Papers.«arxiv-2212.07821».exists_counterexample_sdiff_sperner_eq_compl`,
  `Papers.«arxiv-2212.07821».exists_counterexample_sdiff_sperner_zero`,
  `Papers.«arxiv-2212.07821».exists_card_eq_choose_iff_of_two_mul_sup_card_le`,
  `Papers.«arxiv-2212.07821».exists_card_eq_choose_iff_of_isAntichain_forall_card_sdiff_le`,
  `Papers.«arxiv-2212.07821».card_eq_one_iff_exists_singleton_of_forall_card_sdiff_eq_zero`.

## Formalization notes

- **Corollary 1.10 (`main.tex`, lines 203–205 and 399–400)**: Corollary 1.10 claims that for any
  `k`, large `n`, and Sperner
  family `ℱ ⊆ 2^{[n]}` with `|A \ B| ≤ k`, equality `|ℱ| = n.choose k` holds iff
  `ℱ = powersetCard k univ`. In fact, for every `k ≥ 1` and every finite type `α` with
  `2 * k < Fintype.card α`, `powersetCard (Fintype.card α - k) univ` attains
  `#ℱ = (Fintype.card α).choose k` while `≠ powersetCard k univ` because lines 399–400 pass to `ℱᶜˢ`
  without pulling equality back
  (`Papers.«arxiv-2212.07821».forall_gt_two_mul_exists_counterexample_sdiff_sperner_eq`,
  `Papers.«arxiv-2212.07821».exists_counterexample_sdiff_sperner_eq_compl`), and at `k = 0`,
  `{univ}` refutes `{∅}` on every nonempty finite type
  (`Papers.«arxiv-2212.07821».exists_counterexample_sdiff_sperner_zero`). Sharp repairs are proved
  in `Papers.«arxiv-2212.07821».exists_card_eq_choose_iff_of_two_mul_sup_card_le`,
  `Papers.«arxiv-2212.07821».exists_card_eq_choose_iff_of_isAntichain_forall_card_sdiff_le`, and
  `Papers.«arxiv-2212.07821».card_eq_one_iff_exists_singleton_of_forall_card_sdiff_eq_zero`.
-/

public section

namespace Papers.arxiv_2212_07821

open Finset
open scoped FinsetFamily

/-! ### Ordering finite set families by non-increasing cardinality and Frankl's difference bound -/

section AntitoneOrder

private lemma exists_equiv_fin_card_antitone {α : Type*} (ℱ : Finset (Finset α)) :
    ∃ e : Fin #ℱ ≃ ↥ℱ, ∀ i j : Fin #ℱ, j ≤ i → #(e i).1 ≤ #(e j).1 := by
  let e₀ : Fin #ℱ ≃ ↥ℱ := ℱ.equivFin.symm
  let σ : Equiv.Perm (Fin #ℱ) := Tuple.sortDesc (fun i : Fin #ℱ ↦ #(e₀ i).1)
  exact ⟨σ.trans e₀, fun _ _ hji ↦ Tuple.antitone_sortDesc (fun k : Fin #ℱ ↦ #(e₀ k).1) hji⟩

end AntitoneOrder

section RestrictedDifferenceBound

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- **Frankl's Restricted Set-Difference Bound**: on a finite ground type `α`, if `L : Finset ℕ`
and `ℱ : Finset (Finset α)` satisfy `#(A \ B) ∈ L` for all distinct `A, B ∈ ℱ`, then
`#ℱ ≤ ∑ i ∈ range (#L + 1), (Fintype.card α).choose i`. -/
theorem card_le_sum_choose_of_forall_card_sdiff_mem {L : Finset ℕ} {ℱ : Finset (Finset α)}
    (hL : ∀ A ∈ ℱ, ∀ B ∈ ℱ, A ≠ B → #(A \ B) ∈ L) :
    #ℱ ≤ ∑ i ∈ range (#L + 1), (Fintype.card α).choose i := by
  obtain ⟨e, he_anti⟩ := exists_equiv_fin_card_antitone ℱ
  let f : Fin #ℱ → Finset α → ℚ := fun i X ↦
    ∏ l ∈ L.erase 0, ((#((e i).1ᶜ ∩ X) : ℚ) - (l : ℚ))
  have hf_mem : ∀ i : Fin #ℱ, f i ∈ multilinearSubmodule ℚ α #L := fun i ↦ by
    have hprod : f i =
        ∏ l ∈ L.erase 0, (fun X : Finset α ↦ (#((e i).1ᶜ ∩ X) : ℚ) - (l : ℚ)) := by
      ext X; simp [f, Finset.prod_apply]
    rw [hprod]
    exact prod_mem_multilinearSubmodule card_erase_le
      fun l _ ↦ affineInterForm_mem_multilinearSubmodule (e i).1ᶜ (l : ℚ)
  have hf_li : LinearIndependent ℚ f := by
    refine Function.linearIndependent_of_triangular_gt (z := fun i ↦ (e i).1)
      (fun i j hji ↦ ?_) (fun i ↦ ?_)
    · have hne : (e j).1 ≠ (e i).1 := fun hEq ↦ hji.ne (e.injective (Subtype.ext hEq))
      have hnsub : ¬ ((e j).1 ⊆ (e i).1) := fun hsub ↦
        hne (eq_of_subset_of_card_le hsub (he_anti i j hji.le))
      have hpos : 0 < #((e j).1 \ (e i).1) := card_pos.mpr (sdiff_nonempty.mpr hnsub)
      have hmemL : #((e j).1 \ (e i).1) ∈ L.erase 0 :=
        mem_erase.mpr ⟨hpos.ne', hL (e j).1 (e j).2 (e i).1 (e i).2 hne⟩
      have hinter_eq : (e i).1ᶜ ∩ (e j).1 = (e j).1 \ (e i).1 := by
        rw [inter_comm, ← sdiff_eq_inter_compl]
      refine Finset.prod_eq_zero hmemL ?_
      rw [hinter_eq, sub_self]
    · have hinter_self : (e i).1ᶜ ∩ (e i).1 = ∅ := by ext x; simp
      dsimp only [f]
      rw [hinter_self, card_empty, Nat.cast_zero]
      refine Finset.prod_ne_zero_iff.mpr fun l hl ↦ ?_
      exact sub_ne_zero.mpr (Nat.cast_ne_zero.mpr (mem_erase.mp hl).1).symm
  simpa using card_le_sum_choose_of_linearIndependent_mem hf_mem hf_li

end RestrictedDifferenceBound

/-! ### Non-shadow polynomial independence and stability for bounded set-wise differences -/

section MaximalSdiffSymmetry

variable {α : Type*} [DecidableEq α]

/-- Maximal-cardinality set-difference symmetry: in a family `ℱ` where `#(A \ B) ≤ k` for all
`A, B ∈ ℱ` and `#G ≤ t` for all `G ∈ ℱ`, if `E, F ∈ ℱ` satisfy `#F = t` and `#(E \ F) = k`, then
`#E = t` and `#(F \ E) = k`. -/
theorem card_eq_and_card_sdiff_eq_of_forall_card_sdiff_le {k t : ℕ} {ℱ : Finset (Finset α)}
    {E F : Finset α} (hk : ∀ A ∈ ℱ, ∀ B ∈ ℱ, #(A \ B) ≤ k) (hmax : ∀ G ∈ ℱ, #G ≤ t)
    (hE : E ∈ ℱ) (hF : F ∈ ℱ) (hF_card : #F = t) (hEF : #(E \ F) = k) :
    #E = t ∧ #(F \ E) = k := by
  have hE_le : #E ≤ t := hmax E hE
  have hFE_le : #(F \ E) ≤ k := hk F hF E hE
  have h₁ : #(E \ F) + #(E ∩ F) = #E := card_sdiff_add_card_inter E F
  have h₂ : #(F \ E) + #(F ∩ E) = #F := card_sdiff_add_card_inter F E
  rw [inter_comm] at h₂
  omega

end MaximalSdiffSymmetry

section DifferenceStability

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The degree-`k` multilinear set-difference polynomial associated with `F : Finset α`, sending
`X : Finset α` to `∏ j ∈ Icc 1 k, ((#(Fᶜ ∩ X) : ℚ) - (j : ℚ))`. -/
@[expose]
def sdiffForm (k : ℕ) (F : Finset α) : Finset α → ℚ :=
  fun X ↦ ∏ j ∈ Icc 1 k, ((#(Fᶜ ∩ X) : ℚ) - (j : ℚ))

/-- Definitional unfolding of `Papers.«arxiv-2212.07821».sdiffForm`. -/
theorem sdiffForm_def (k : ℕ) (F : Finset α) :
    sdiffForm k F = fun X ↦ ∏ j ∈ Icc 1 k, ((#(Fᶜ ∩ X) : ℚ) - (j : ℚ)) :=
  rfl

/-- Pointwise evaluation of `Papers.«arxiv-2212.07821».sdiffForm` in terms of `#(X \ F)`. -/
@[simp, grind =]
theorem sdiffForm_apply (k : ℕ) (F X : Finset α) :
    sdiffForm k F X = ∏ j ∈ Icc 1 k, ((#(X \ F) : ℚ) - (j : ℚ)) := by
  dsimp only [sdiffForm]
  rw [inter_comm, ← sdiff_eq_inter_compl]

/-- For every `k : ℕ` and `F : Finset α`, `sdiffForm k F` belongs to the multilinear subspace
`multilinearSubmodule ℚ α k` of degree at most `k`. -/
theorem sdiffForm_mem_multilinearSubmodule (k : ℕ) (F : Finset α) :
    sdiffForm k F ∈ multilinearSubmodule ℚ α k := by
  have hprod : sdiffForm k F =
      ∏ j ∈ Icc 1 k, (fun X : Finset α ↦ (#(Fᶜ ∩ X) : ℚ) - (j : ℚ)) := by
    ext X; rw [sdiffForm_def, Finset.prod_apply]
  rw [hprod]
  exact prod_mem_multilinearSubmodule (by simp : #(Icc 1 k) ≤ k)
    fun j _ ↦ affineInterForm_mem_multilinearSubmodule Fᶜ (j : ℚ)

/-- Joint `ℚ`-linear independence of the set-difference polynomials `(sdiffForm k F)_{F ∈ ℱ}` and
the `k`-non-shadow subset monomials `(subsetMonomial ℚ T)_{T ∈ 𝒮}` where
`𝒮 = {T ∈ powersetCard k univ | ∀ F ∈ ℱ, ¬ T ⊆ F}`, whenever `#(A \ B) ≤ k` for all `A, B ∈ ℱ`. -/
theorem linearIndependent_sdiffNonShadowForms {k : ℕ} {ℱ : Finset (Finset α)}
    (hk : ∀ A ∈ ℱ, ∀ B ∈ ℱ, #(A \ B) ≤ k) :
    LinearIndependent ℚ (Sum.elim
      (fun F : ↥ℱ ↦ sdiffForm k F.1)
      (fun T : ↥({T ∈ powersetCard k (univ : Finset α) | ∀ F ∈ ℱ, ¬ T ⊆ F}) ↦
        subsetMonomial ℚ T.1)) := by
  let 𝒮 : Finset (Finset α) := {T ∈ powersetCard k (univ : Finset α) | ∀ F ∈ ℱ, ¬ T ⊆ F}
  obtain ⟨e₁, he₁_anti⟩ := exists_equiv_fin_card_antitone ℱ
  let e₂ : Fin #𝒮 ≃ ↥𝒮 := 𝒮.equivFin.symm
  let e : (Fin #ℱ ⊕ₗ Fin #𝒮) ≃ (↥ℱ ⊕ ↥𝒮) := ofLex.trans (Equiv.sumCongr e₁ e₂)
  let g : (↥ℱ ⊕ ↥𝒮) → Finset α → ℚ :=
    Sum.elim (fun F : ↥ℱ ↦ sdiffForm k F.1) (fun T : ↥𝒮 ↦ subsetMonomial ℚ T.1)
  let z : (Fin #ℱ ⊕ₗ Fin #𝒮) → Finset α := fun x ↦
    match ofLex x with
    | Sum.inl i => (e₁ i).1
    | Sum.inr t => (e₂ t).1
  have hli_comp : LinearIndependent ℚ (g ∘ e) := by
    refine Function.linearIndependent_of_triangular_gt (z := z) (fun x y hyx ↦ ?_) (fun x ↦ ?_)
    · dsimp only [Function.comp_apply, e, Equiv.trans_apply, z, g]
      cases hx : ofLex x with
      | inl i =>
        cases hy : ofLex y with
        | inl j =>
          have hji : j < i := by
            rw [← toLex_ofLex y, ← toLex_ofLex x, hy, hx, Sum.Lex.inl_lt_inl_iff] at hyx
            exact hyx
          have hne : (e₁ j).1 ≠ (e₁ i).1 := fun hEq ↦ hji.ne (e₁.injective (Subtype.ext hEq))
          have hnsub : ¬ ((e₁ j).1 ⊆ (e₁ i).1) := fun hsub ↦
            hne (eq_of_subset_of_card_le hsub (he₁_anti i j hji.le))
          have hpos : 1 ≤ #((e₁ j).1 \ (e₁ i).1) := card_pos.mpr (sdiff_nonempty.mpr hnsub)
          have hmem : #((e₁ j).1 \ (e₁ i).1) ∈ Icc 1 k :=
            mem_Icc.mpr ⟨hpos, hk (e₁ j).1 (e₁ j).2 (e₁ i).1 (e₁ i).2⟩
          simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.elim_inl, sdiffForm_apply]
          exact Finset.prod_eq_zero hmem (sub_self _)
        | inr s =>
          rw [← toLex_ofLex y, ← toLex_ofLex x, hy, hx] at hyx
          exact absurd hyx Sum.Lex.not_inr_lt_inl
      | inr t =>
        cases hy : ofLex y with
        | inl j =>
          have hnot_sub : ¬ (e₂ t).1 ⊆ (e₁ j).1 :=
            (mem_filter.mp (e₂ t).2).2 (e₁ j).1 (e₁ j).2
          simp [hnot_sub]
        | inr s =>
          have hst : s < t := by
            rw [← toLex_ofLex y, ← toLex_ofLex x, hy, hx, Sum.Lex.inr_lt_inr_iff] at hyx
            exact hyx
          have hne : (e₂ s).1 ≠ (e₂ t).1 := fun hEq ↦ hst.ne (e₂.injective (Subtype.ext hEq))
          have hcard_s : #(e₂ s).1 = k := mem_powersetCard_univ.mp (mem_filter.mp (e₂ s).2).1
          have hcard_t : #(e₂ t).1 = k := mem_powersetCard_univ.mp (mem_filter.mp (e₂ t).2).1
          have hnot_sub : ¬ (e₂ t).1 ⊆ (e₂ s).1 := fun hsub ↦
            hne (eq_of_subset_of_card_le hsub (hcard_s.trans hcard_t.symm).le).symm
          simp [hnot_sub]
    · dsimp only [Function.comp_apply, e, Equiv.trans_apply, z, g]
      cases hx : ofLex x with
      | inl i =>
        simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.elim_inl, sdiffForm_apply, sdiff_self]
        rw [bot_eq_empty, card_empty, Nat.cast_zero]
        refine Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
        have hj_pos : 1 ≤ j := (mem_Icc.mp hj).1
        exact sub_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega)).symm
      | inr t => simp
  have hg : g = (g ∘ e) ∘ e.symm := by ext u; simp
  rw [show Sum.elim (fun F : ↥ℱ ↦ sdiffForm k F.1)
      (fun T : ↥𝒮 ↦ subsetMonomial ℚ T.1) = g from rfl, hg]
  exact hli_comp.comp e.symm e.symm.injective

/-- Non-shadow dimension bound: if `#(A \ B) ≤ k` for all `A, B ∈ ℱ`, then `#ℱ` plus the number of
`k`-element subsets of `α` outside the `k`-shadow of `ℱ` is at most
`∑ i ∈ range (k + 1), (Fintype.card α).choose i`. -/
theorem card_add_card_nonShadow_le_sum_choose_of_forall_card_sdiff_le {k : ℕ}
    {ℱ : Finset (Finset α)} (hk : ∀ A ∈ ℱ, ∀ B ∈ ℱ, #(A \ B) ≤ k) :
    #ℱ + #({T ∈ powersetCard k (univ : Finset α) | ∀ F ∈ ℱ, ¬ T ⊆ F}) ≤
      ∑ i ∈ range (k + 1), (Fintype.card α).choose i := by
  let 𝒮 : Finset (Finset α) := {T ∈ powersetCard k (univ : Finset α) | ∀ F ∈ ℱ, ¬ T ⊆ F}
  have hf₁ : ∀ F : ↥ℱ, sdiffForm k F.1 ∈ multilinearSubmodule ℚ α k :=
    fun F ↦ sdiffForm_mem_multilinearSubmodule k F.1
  have hf₂ : ∀ T : ↥𝒮, subsetMonomial ℚ T.1 ∈ multilinearSubmodule ℚ α k := fun T ↦
    subsetMonomial_mem_multilinearSubmodule
      (mem_powersetCard_univ.mp (mem_filter.mp T.2).1).le
  have h := card_add_card_le_sum_choose_of_linearIndependent_mem hf₁ hf₂
    (linearIndependent_sdiffNonShadowForms hk)
  rwa [Fintype.card_coe, Fintype.card_coe] at h

private lemma exists_subset_of_card_nonShadow_lt {k m : ℕ} {ℱ : Finset (Finset α)} {U : Finset α}
    (h𝒮 : #({T ∈ powersetCard k (univ : Finset α) | ∀ G ∈ ℱ, ¬ T ⊆ G}) < m.choose k)
    (hU : m ≤ #U) :
    ∃ T : Finset α, T ⊆ U ∧ #T = k ∧ ∃ E ∈ ℱ, T ⊆ E := by
  let 𝒮 : Finset (Finset α) := {T ∈ powersetCard k (univ : Finset α) | ∀ G ∈ ℱ, ¬ T ⊆ G}
  have hpow : #𝒮 < #(powersetCard k U) := by
    rw [card_powersetCard]
    exact lt_of_lt_of_le h𝒮 (Nat.choose_le_choose k hU)
  obtain ⟨T, hTU, hTnot𝒮⟩ :=
    not_subset.mp fun hsub ↦ (not_le_of_gt hpow) (card_le_card hsub)
  obtain ⟨hT_sub_U, hT_card⟩ := mem_powersetCard.mp hTU
  refine ⟨T, hT_sub_U, hT_card, ?_⟩
  by_contra hnone
  push Not at hnone
  exact hTnot𝒮 (mem_filter.mpr ⟨mem_powersetCard_univ.mpr hT_card, hnone⟩)

/-- Uniqueness of the `(t - k)`-intersection core on a maximum-cardinality member: if
`ℱ.sup card = t`, `#(A \ B) ≤ k` for all `A, B ∈ ℱ`, and fewer than
`(Fintype.card α - t - 2 * k).choose k` subsets of size `k` avoid all members of `ℱ`, then any
`F, F' ∈ ℱ` with `#(F \ F₁) = k` and `#(F' \ F₁) = k` on `F₁ ∈ ℱ` (`#F₁ = t`) satisfy
`F' ∩ F₁ = F ∩ F₁`. -/
theorem inter_eq_of_card_sdiff_eq_of_card_nonShadow_lt {k t : ℕ} {ℱ : Finset (Finset α)}
    {F₁ F F' : Finset α} (ht : ℱ.sup card = t) (hk : ∀ A ∈ ℱ, ∀ B ∈ ℱ, #(A \ B) ≤ k)
    (h𝒮 : #({T ∈ powersetCard k (univ : Finset α) | ∀ G ∈ ℱ, ¬ T ⊆ G}) <
      (Fintype.card α - t - 2 * k).choose k)
    (hF₁ : F₁ ∈ ℱ) (hF₁_card : #F₁ = t)
    (hF : F ∈ ℱ) (hF_sdiff : #(F \ F₁) = k)
    (hF' : F' ∈ ℱ) (hF'_sdiff : #(F' \ F₁) = k) :
    F' ∩ F₁ = F ∩ F₁ := by
  have hmax : ∀ G ∈ ℱ, #G ≤ t := fun G hG ↦ ht ▸ Finset.le_sup (f := card) hG
  have hF_eq : #F = t :=
    (card_eq_and_card_sdiff_eq_of_forall_card_sdiff_le hk hmax hF hF₁ hF₁_card hF_sdiff).1
  have hF'_eq : #F' = t :=
    (card_eq_and_card_sdiff_eq_of_forall_card_sdiff_le hk hmax hF' hF₁ hF₁_card hF'_sdiff).1
  have hunion_eq : F₁ ∪ F' ∪ F = F₁ ∪ (F' \ F₁) ∪ (F \ F₁) := by
    ext x; simp only [mem_union, mem_sdiff]; by_cases hx : x ∈ F₁ <;> tauto
  have hunion_card : #(F₁ ∪ F' ∪ F) ≤ t + 2 * k := by
    rw [hunion_eq]
    calc
      #(F₁ ∪ (F' \ F₁) ∪ (F \ F₁))
          ≤ #F₁ + #(F' \ F₁) + #(F \ F₁) :=
            (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
      _ = t + 2 * k := by rw [hF₁_card, hF'_sdiff, hF_sdiff]; omega
  have hU_card : Fintype.card α - t - 2 * k ≤ #(F₁ ∪ F' ∪ F)ᶜ := by rw [card_compl]; omega
  obtain ⟨T, hT_sub_U, hT_card, E, hE, hTE⟩ := exists_subset_of_card_nonShadow_lt h𝒮 hU_card
  have hsdiff_eq_T : ∀ G ∈ ℱ, G ⊆ F₁ ∪ F' ∪ F → E \ G = T := fun G hGℱ hGsub ↦ by
    have hT_sub_EG : T ⊆ E \ G := fun x hx ↦
      mem_sdiff.mpr ⟨hTE hx, fun hxG ↦ (mem_compl.mp (hT_sub_U hx)) (hGsub hxG)⟩
    exact (eq_of_subset_of_card_le hT_sub_EG (hT_card ▸ hk E hE G hGℱ)).symm
  have hEF₁_T : E \ F₁ = T := hsdiff_eq_T F₁ hF₁ (subset_union_left.trans subset_union_left)
  have hEF_T : E \ F = T := hsdiff_eq_T F hF subset_union_right
  have hEF'_T : E \ F' = T := hsdiff_eq_T F' hF' (subset_union_right.trans subset_union_left)
  have hEF₁_card : #(E \ F₁) = k := hEF₁_T ▸ hT_card
  have hE_eq : #E = t :=
    (card_eq_and_card_sdiff_eq_of_forall_card_sdiff_le hk hmax hE hF₁ hF₁_card hEF₁_card).1
  have hcore : ∀ G : Finset α, #G = t → #(G \ F₁) = k → E \ G = T → G ∩ F₁ = E ∩ F₁ := by
    intro G hG_eq hGF₁_card hEG_T
    have hEG_sub_F₁ : E ∩ G ⊆ F₁ := fun x hx ↦ by
      obtain ⟨hxE, hxG⟩ := mem_inter.mp hx
      by_contra hxF₁
      exact (mem_sdiff.mp (hEG_T ▸ hEF₁_T ▸ mem_sdiff.mpr ⟨hxE, hxF₁⟩)).2 hxG
    have hEG_card : #(E ∩ G) = t - k := by
      have hsum := card_sdiff_add_card_inter E G; rw [hEG_T, hT_card, hE_eq] at hsum; omega
    have hEF₁_inter_card : #(E ∩ F₁) = t - k := by
      have hsum := card_sdiff_add_card_inter E F₁; rw [hEF₁_card, hE_eq] at hsum; omega
    have hGF₁_inter_card : #(G ∩ F₁) = t - k := by
      have hsum := card_sdiff_add_card_inter G F₁; rw [hGF₁_card, hG_eq] at hsum; omega
    have heq₁ : E ∩ G = E ∩ F₁ :=
      eq_of_subset_of_card_le (subset_inter inter_subset_left hEG_sub_F₁)
        (by rw [hEF₁_inter_card, hEG_card])
    have heq₂ : E ∩ G = G ∩ F₁ :=
      eq_of_subset_of_card_le (subset_inter inter_subset_right hEG_sub_F₁)
        (by rw [hGF₁_inter_card, hEG_card])
    exact heq₂.symm.trans heq₁
  exact (hcore F' hF'_eq hF'_sdiff hEF'_T).trans (hcore F hF_eq hF_sdiff hEF_T).symm

/-- **Stability Dichotomy for Set Families with Bounded Set-Wise Differences**: for any finite
ground type `α`, integers `k < t`, and family `ℱ : Finset (Finset α)` with `ℱ.sup card = t` and
`#(A \ B) ≤ k` for all `A, B ∈ ℱ`, either:
1. `ℱ` is trivially `(t - k)`-intersecting and
   `#ℱ ≤ ∑ i ∈ range (k + 1), (Fintype.card α - (t - k)).choose i`, or
2. `#ℱ ≤ ∑ i ∈ range (k + 1), (Fintype.card α).choose i - (Fintype.card α - t - 2 * k).choose k`. -/
theorem isTriviallyTIntersecting_or_card_le_of_forall_card_sdiff_le {k t : ℕ}
    {ℱ : Finset (Finset α)} (hkt : k < t) (ht : ℱ.sup card = t)
    (hk : ∀ A ∈ ℱ, ∀ B ∈ ℱ, #(A \ B) ≤ k) :
    ((ℱ : Set (Finset α)).IsTriviallyTIntersecting (t - k) ∧
        #ℱ ≤ ∑ i ∈ range (k + 1), (Fintype.card α - (t - k)).choose i) ∨
      #ℱ ≤ ∑ i ∈ range (k + 1), (Fintype.card α).choose i -
        (Fintype.card α - t - 2 * k).choose k := by
  let 𝒮 : Finset (Finset α) := {T ∈ powersetCard k (univ : Finset α) | ∀ G ∈ ℱ, ¬ T ⊆ G}
  have hdim : #ℱ + #𝒮 ≤ ∑ i ∈ range (k + 1), (Fintype.card α).choose i :=
    card_add_card_nonShadow_le_sum_choose_of_forall_card_sdiff_le hk
  by_cases h𝒮 : (Fintype.card α - t - 2 * k).choose k ≤ #𝒮
  · right; omega
  · left
    push Not at h𝒮
    have hℱ_ne : ℱ.Nonempty := by
      rw [nonempty_iff_ne_empty]
      rintro rfl; simp only [sup_empty, bot_eq_zero] at ht; omega
    obtain ⟨F₁, hF₁, hF₁_sup⟩ := exists_mem_eq_sup ℱ hℱ_ne card
    have hF₁_card : #F₁ = t := hF₁_sup.symm.trans ht
    have hmax : ∀ G ∈ ℱ, #G ≤ t := fun G hG ↦ ht ▸ Finset.le_sup (f := card) hG
    have hF₁c_card : Fintype.card α - t - 2 * k ≤ #F₁ᶜ := by rw [card_compl, hF₁_card]; omega
    obtain ⟨T₀, hT₀_sub, hT₀_card, F, hF, hT₀F⟩ := exists_subset_of_card_nonShadow_lt h𝒮 hF₁c_card
    have hF_sdiff : #(F \ F₁) = k := by
      have hsub : T₀ ⊆ F \ F₁ := fun x hx ↦ mem_sdiff.mpr ⟨hT₀F hx, mem_compl.mp (hT₀_sub hx)⟩
      exact (hT₀_card ▸ card_le_card hsub).antisymm' (hk F hF F₁ hF₁)
    have hF_card : #F = t :=
      (card_eq_and_card_sdiff_eq_of_forall_card_sdiff_le hk hmax hF hF₁ hF₁_card hF_sdiff).1
    let A : Finset α := F ∩ F₁
    have hA_card : #A = t - k := by
      have hsum := card_sdiff_add_card_inter F F₁
      rw [hF_sdiff, hF_card] at hsum
      change #(F ∩ F₁) = t - k; omega
    have hA_sub : ∀ F' ∈ ℱ, A ⊆ F' := by
      intro F' hF'
      by_contra hnot_sub
      have hAF'_pos : 1 ≤ #(A \ F') := card_pos.mpr (sdiff_nonempty.mpr hnot_sub)
      have hunion_eq : F₁ ∪ F' = F₁ ∪ (F' \ F₁) := by
        ext x; simp only [mem_union, mem_sdiff]; by_cases hx : x ∈ F₁ <;> tauto
      have hunion_le : #(F₁ ∪ F') ≤ t + k := by
        rw [hunion_eq]
        exact (card_union_le _ _).trans
          (by rw [hF₁_card]; exact Nat.add_le_add_left (hk F' hF' F₁ hF₁) t)
      have hW_card : Fintype.card α - t - 2 * k ≤ #(F₁ ∪ F')ᶜ := by rw [card_compl]; omega
      obtain ⟨T, hT_sub_W, hT_card, E, hE, hTE⟩ := exists_subset_of_card_nonShadow_lt h𝒮 hW_card
      have hE_sdiff : #(E \ F₁) = k := by
        have hsub : T ⊆ E \ F₁ := fun x hx ↦
          mem_sdiff.mpr ⟨hTE hx, fun hxF₁ ↦ (mem_compl.mp (hT_sub_W hx)) (mem_union_left _ hxF₁)⟩
        exact (hT_card ▸ card_le_card hsub).antisymm' (hk E hE F₁ hF₁)
      have hEF₁_eq_A : E ∩ F₁ = A :=
        inter_eq_of_card_sdiff_eq_of_card_nonShadow_lt ht hk h𝒮 hF₁ hF₁_card hF hF_sdiff hE hE_sdiff
      have hT_sub_EF' : T ⊆ E \ F' := fun x hx ↦
        mem_sdiff.mpr ⟨hTE hx, fun hxF' ↦ (mem_compl.mp (hT_sub_W hx)) (mem_union_right _ hxF')⟩
      have hAF'_sub_EF' : A \ F' ⊆ E \ F' := by
        rw [← hEF₁_eq_A]
        exact fun x hx ↦ mem_sdiff.mpr ⟨(mem_inter.mp (mem_sdiff.mp hx).1).1, (mem_sdiff.mp hx).2⟩
      have hdisj : Disjoint T (A \ F') := by
        rw [disjoint_left]
        intro x hxT hxAF'
        exact (mem_compl.mp (hT_sub_W hxT))
          (mem_union_left _ (mem_inter.mp (mem_sdiff.mp hxAF').1).2)
      have hcard_gt : k + 1 ≤ #(E \ F') := by
        calc
          k + 1 ≤ #T + #(A \ F') := by omega
          _ = #(T ∪ (A \ F')) := (card_union_of_disjoint hdisj).symm
          _ ≤ #(E \ F') := card_le_card (union_subset hT_sub_EF' hAF'_sub_EF')
      exact absurd (hk E hE F' hF') (by omega)
    refine ⟨?_, ?_⟩
    · rw [Set.isTriviallyTIntersecting_iff]
      exact ⟨A, hA_card, fun F' hF' ↦ hA_sub F' hF'⟩
    · have himg_sub : ℱ.image (fun F' ↦ F' \ A) ⊆ powersetCardLe k Aᶜ := by
        intro S hS
        obtain ⟨F', hF', rfl⟩ := mem_image.mp hS
        rw [mem_powersetCardLe]
        refine ⟨fun x hx ↦ mem_compl.mpr (mem_sdiff.mp hx).2, ?_⟩
        rw [card_sdiff_of_subset (hA_sub F' hF'), hA_card]
        have hF'_le : #F' ≤ t := hmax F' hF'
        omega
      have hinj : Set.InjOn (fun F' : Finset α ↦ F' \ A) (ℱ : Set (Finset α)) := by
        intro F₁' hF₁' F₂' hF₂' heq
        dsimp only at heq
        rw [← sdiff_union_of_subset (hA_sub F₁' hF₁'), heq,
          sdiff_union_of_subset (hA_sub F₂' hF₂')]
      calc
        #ℱ = #(ℱ.image fun F' ↦ F' \ A) := (card_image_of_injOn hinj).symm
        _ ≤ #(powersetCardLe k Aᶜ) := card_le_card himg_sub
        _ = ∑ i ∈ range (k + 1), (Fintype.card α - (t - k)).choose i := by
          rw [card_powersetCardLe, card_compl, hA_card]

/-- Set-complement duality for bounded set-wise differences: if `ℱ.sup card = t` and `#(A \ B) ≤ k`
for all `A, B ∈ ℱ`, then `ℱ.compls` also satisfies `#(A \ B) ≤ k` for all `A, B ∈ ℱ.compls` and has
rank `(ℱ.compls).sup card ≤ Fintype.card α - (t - k)` (which satisfies
`2 * (ℱ.compls).sup card ≤ k + Fintype.card α` whenever `k + Fintype.card α ≤ 2 * t`). -/
theorem compls_forall_card_sdiff_le_and_sup_card_le {k t : ℕ} {ℱ : Finset (Finset α)}
    (ht : ℱ.sup card = t) (hk : ∀ A ∈ ℱ, ∀ B ∈ ℱ, #(A \ B) ≤ k) :
    (∀ A ∈ ℱ.compls, ∀ B ∈ ℱ.compls, #(A \ B) ≤ k) ∧
      (ℱ.compls).sup card ≤ Fintype.card α - (t - k) ∧
      (k + Fintype.card α ≤ 2 * t → 2 * (ℱ.compls).sup card ≤ k + Fintype.card α) := by
  have hsdiff : ∀ A ∈ ℱ.compls, ∀ B ∈ ℱ.compls, #(A \ B) ≤ k := by
    intro A hA B hB
    rw [mem_compls] at hA hB
    have heq : A \ B = Bᶜ \ Aᶜ := by ext x; simp [and_comm]
    exact heq ▸ hk Bᶜ hB Aᶜ hA
  have hsup : (ℱ.compls).sup card ≤ Fintype.card α - (t - k) := by
    rcases ℱ.eq_empty_or_nonempty with rfl | hℱ_ne
    · simp
    · obtain ⟨F₁, hF₁, hF₁_sup⟩ := exists_mem_eq_sup ℱ hℱ_ne card
      have hF₁_card : #F₁ = t := hF₁_sup.symm.trans ht
      refine Finset.sup_le fun A hA ↦ ?_
      rw [mem_compls] at hA
      have hsdiff_le : #(F₁ \ Aᶜ) ≤ k := hk F₁ hF₁ Aᶜ hA
      have hsum : #(F₁ \ Aᶜ) + #(F₁ ∩ Aᶜ) = #F₁ := card_sdiff_add_card_inter F₁ Aᶜ
      have hinter_le : #(F₁ ∩ Aᶜ) ≤ #Aᶜ := card_le_card inter_subset_right
      have hAc_compl : #A = Fintype.card α - #Aᶜ := by
        simpa only [compl_compl] using card_compl Aᶜ
      omega
  exact ⟨hsdiff, hsup, fun _ ↦ by omega⟩

end DifferenceStability

/-! ### Elementary binomial degree-separation estimates and asymptotic non-trivial saving -/

section BinomialEstimates

private lemma pow_sub_le_choose_mul_factorial {m r : ℕ} (hrm : r ≤ m) :
    (m - r + 1) ^ r ≤ m.choose r * r.factorial :=
  (by rw [show m - r + 1 = m + 1 - r by omega] : (m - r + 1) ^ r = (m + 1 - r) ^ r) ▸
    ((m.pow_sub_le_descFactorial r).trans_eq
      (by rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]))

private lemma choose_succ_le_choose_sub_add_mul :
    ∀ (d n k' : ℕ), n.choose (k' + 1) ≤ (n - d).choose (k' + 1) + d * n.choose k'
  | 0, _, _ => by simp
  | _ + 1, 0, _ => by simp
  | d + 1, m + 1, k' => by
    rw [Nat.choose_succ_succ m k', Nat.succ_sub_succ m d]
    have ih := choose_succ_le_choose_sub_add_mul d m k'
    have hmono : m.choose k' ≤ (m + 1).choose k' := Nat.choose_le_choose k' (Nat.le_succ m)
    calc
      m.choose k' + m.choose (k' + 1)
          ≤ m.choose k' + ((m - d).choose (k' + 1) + d * m.choose k') := Nat.add_le_add_left ih _
      _ ≤ (m + 1).choose k' + ((m - d).choose (k' + 1) + d * (m + 1).choose k') :=
          Nat.add_le_add hmono (Nat.add_le_add_left (Nat.mul_le_mul_left d hmono) _)
      _ = (m - d).choose (k' + 1) + (d + 1) * (m + 1).choose k' := by ring

private lemma sum_range_choose_le_mul_pow {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (∑ i ∈ range k, n.choose i) ≤ k * n ^ (k - 1) := by
  calc
    (∑ i ∈ range k, n.choose i)
        ≤ ∑ _i ∈ range k, n ^ (k - 1) := sum_le_sum fun i hi ↦
          (Nat.choose_le_pow n i).trans (Nat.pow_le_pow_right hn (by rw [mem_range] at hi; omega))
    _ = k * n ^ (k - 1) := by rw [sum_const, card_range, smul_eq_mul]

/-- **Asymptotic Non-Trivial Saving for Bounded Set-Wise Differences**: for any positive integers
`1 ≤ k < t`, there exist `c > 0` and `n₀ : ℕ` such that for every `n ≥ n₀` and every family
`ℱ : Finset (Finset (Fin n))` of rank `ℱ.sup card = t` with `#(A \ B) ≤ k` for all `A, B ∈ ℱ` that
is not trivially `(t - k)`-intersecting, `(#ℱ : ℝ) ≤ (1 - c) * ((n - (t - k)).choose k : ℝ)`. -/
theorem exists_pos_one_sub_mul_choose_of_not_isTriviallyTIntersecting {k t : ℕ}
    (hk : 1 ≤ k) (hkt : k < t) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ (n : ℕ), n₀ ≤ n →
      ∀ ℱ : Finset (Finset (Fin n)),
        ℱ.sup card = t →
        (∀ A ∈ ℱ, ∀ B ∈ ℱ, #(A \ B) ≤ k) →
        ¬ (ℱ : Set (Finset (Fin n))).IsTriviallyTIntersecting (t - k) →
        (#ℱ : ℝ) ≤ (1 - c) * ((n - (t - k)).choose k : ℝ) := by
  let d : ℕ := t + 2 * k
  let C : ℕ := 2 * (k + d) * 2 ^ (k - 1) * k.factorial + 1
  refine ⟨1 / 2, by norm_num, 2 * t + C, fun n hn ℱ ht hsdiff hnot_triv ↦ ?_⟩
  rcases isTriviallyTIntersecting_or_card_le_of_forall_card_sdiff_le hkt ht hsdiff with
      ⟨htriv, _⟩ | hbound
  · exact absurd htriv hnot_triv
  · rw [Fintype.card_fin, sum_range_succ, show n - t - 2 * k = n - d by omega] at hbound
    have hk_eq : (k - 1) + 1 = k := by omega
    have htelesc : n.choose k ≤ (n - d).choose k + d * n.choose (k - 1) := by
      simpa only [hk_eq] using choose_succ_le_choose_sub_add_mul d n (k - 1)
    have hℱ_le_deg : #ℱ ≤ (k + d) * n ^ (k - 1) := by
      have h₁ := sum_range_choose_le_mul_pow (by omega : 1 ≤ n) hk
      have h₂ := Nat.mul_le_mul_left d (Nat.choose_le_pow n (k - 1))
      have h₃ : #ℱ ≤ (∑ i ∈ range k, n.choose i) + d * n.choose (k - 1) := by omega
      exact h₃.trans ((Nat.add_le_add h₁ h₂).trans_eq (Nat.add_mul k d _).symm)
    let m : ℕ := n - (t - k)
    have hkm : k ≤ m := by omega
    have hn_le_two : n ≤ 2 * (m - k + 1) := by omega
    have hC_le : C ≤ m - k + 1 := by omega
    have htwo_ℱ_mul : 2 * #ℱ * k.factorial ≤ m.choose k * k.factorial := by
      calc
        2 * #ℱ * k.factorial
            ≤ 2 * ((k + d) * n ^ (k - 1)) * k.factorial :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hℱ_le_deg)
        _ ≤ 2 * ((k + d) * (2 * (m - k + 1)) ^ (k - 1)) * k.factorial :=
              Nat.mul_le_mul_right _
                (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn_le_two _)))
        _ = (2 * (k + d) * 2 ^ (k - 1) * k.factorial) * (m - k + 1) ^ (k - 1) := by
              rw [Nat.mul_pow]; ring
        _ ≤ (m - k + 1) * (m - k + 1) ^ (k - 1) :=
              Nat.mul_le_mul_right _ ((Nat.le_succ _).trans hC_le)
        _ = (m - k + 1) ^ k := by rw [← pow_succ', hk_eq]
        _ ≤ m.choose k * k.factorial := pow_sub_le_choose_mul_factorial hkm
    have htwo_ℱ : 2 * #ℱ ≤ m.choose k :=
      Nat.le_of_mul_le_mul_right htwo_ℱ_mul (Nat.factorial_pos k)
    have hcast : (2 : ℝ) * (#ℱ : ℝ) ≤ (m.choose k : ℝ) := by exact_mod_cast htwo_ℱ
    linarith

end BinomialEstimates

/-! ### Sperner families with bounded set-wise differences, counterexamples, and equality
rigidity -/

section SpernerDifference

private lemma choose_lt_choose_left {k m n : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) (hmn : m < n) :
    m.choose k < n.choose k := by
  rcases k with _ | k'
  · omega
  · induction hmn with
    | refl =>
      rw [Nat.choose_succ_succ m k']
      exact Nat.lt_add_of_pos_left (Nat.choose_pos (by omega))
    | @step p _ ih =>
      rw [Nat.choose_succ_succ p k']
      exact lt_of_lt_of_le ih (Nat.le_add_left _ _)

private lemma isAntichain_compls {α : Type*} [Fintype α] [DecidableEq α]
    {ℱ : Finset (Finset α)} (hanti : IsAntichain (· ⊆ ·) (ℱ : Set (Finset α))) :
    IsAntichain (· ⊆ ·) (ℱ.compls : Set (Finset α)) := by
  intro A hA B hB hAB hsub
  rw [mem_coe, mem_compls] at hA hB
  exact hanti hB hA (fun h ↦ hAB (compl_injective h.symm)) (compl_subset_compl.mpr hsub)

private def sdiffSpernerThreshold (k : ℕ) : ℕ :=
  4 * (k * k.factorial * 4 ^ (k - 1) + 1) + 14 * k

private lemma card_lt_choose_of_sup_card_gt_of_two_mul_le {α : Type*} [Fintype α] [DecidableEq α]
    {k : ℕ} {ℱ : Finset (Finset α)} (hk_pos : 1 ≤ k)
    (hn : sdiffSpernerThreshold k ≤ Fintype.card α)
    (hanti : IsAntichain (· ⊆ ·) (ℱ : Set (Finset α)))
    (hsdiff : ∀ A ∈ ℱ, ∀ B ∈ ℱ, #(A \ B) ≤ k)
    (hkt : k < ℱ.sup card) (h2t : 2 * ℱ.sup card ≤ k + Fintype.card α) :
    #ℱ < (Fintype.card α).choose k := by
  have hn_thresh : 4 * (k * k.factorial * 4 ^ (k - 1) + 1) + 14 * k ≤ Fintype.card α := hn
  rcases isTriviallyTIntersecting_or_card_le_of_forall_card_sdiff_le hkt
      (rfl : ℱ.sup card = ℱ.sup card) hsdiff with ⟨htriv, _⟩ | hbound
  · rw [Set.isTriviallyTIntersecting_iff] at htriv
    obtain ⟨A, hA_card, hA_sub⟩ := htriv
    let φ : Finset α → Finset ↥Aᶜ := fun F ↦ F.subtype (· ∈ Aᶜ)
    let ℱ' : Finset (Finset ↥Aᶜ) := ℱ.image φ
    have hsub_of_φ_sub : ∀ F₁ ∈ ℱ, ∀ F₂ ∈ ℱ, φ F₁ ⊆ φ F₂ → F₁ ⊆ F₂ := by
      intro F₁ _ F₂ hF₂ hφ x hx₁
      by_cases hxA : x ∈ A
      · exact hA_sub hF₂ hxA
      · exact mem_subtype.mp (hφ (mem_subtype.mpr hx₁ : (⟨x, mem_compl.mpr hxA⟩ : ↥Aᶜ) ∈ φ F₁))
    have hinj : Set.InjOn φ (ℱ : Set (Finset α)) := fun F₁ hF₁ F₂ hF₂ heq ↦
      Subset.antisymm (hsub_of_φ_sub F₁ hF₁ F₂ hF₂ heq.subset)
        (hsub_of_φ_sub F₂ hF₂ F₁ hF₁ heq.symm.subset)
    have hanti' : IsAntichain (· ⊆ ·) (ℱ' : Set (Finset ↥Aᶜ)) := by
      intro G₁ hG₁ G₂ hG₂ hne hsub
      rw [mem_coe, mem_image] at hG₁ hG₂
      obtain ⟨F₁, hF₁, rfl⟩ := hG₁; obtain ⟨F₂, hF₂, rfl⟩ := hG₂
      exact hanti hF₁ hF₂ (fun hEq ↦ hne (congrArg φ hEq)) (hsub_of_φ_sub F₁ hF₁ F₂ hF₂ hsub)
    have hcard_β : Fintype.card ↥Aᶜ = Fintype.card α - (ℱ.sup card - k) := by
      rw [Fintype.card_coe, card_compl, hA_card]
    have hφ_le_k : ∀ F ∈ ℱ, #(φ F) ≤ k := by
      intro F hF
      have hcard_φ : #(φ F) = #(F \ A) := by
        rw [card_subtype, sdiff_eq_inter_compl, filter_mem_eq_inter]
      rw [hcard_φ, card_sdiff_of_subset (hA_sub hF), hA_card]
      have hF_le : #F ≤ ℱ.sup card := Finset.le_sup (f := card) hF
      omega
    have hk_half_β : k ≤ (Fintype.card ↥Aᶜ) / 2 := by rw [hcard_β]; omega
    have hℱ'_le : #ℱ' ≤ (Fintype.card ↥Aᶜ).choose k :=
      card_le_choose_of_isAntichain_forall_card_le hk_half_β hanti' fun G hG ↦ by
        obtain ⟨F, hF, rfl⟩ := mem_image.mp hG
        exact hφ_le_k F hF
    rw [← card_image_of_injOn hinj]
    refine lt_of_le_of_lt hℱ'_le ?_
    rw [hcard_β]
    exact choose_lt_choose_left hk_pos (by omega) (by omega)
  · set N := Fintype.card α
    set M := N - ℱ.sup card - 2 * k
    have hk_eq : (k - 1) + 1 = k := by omega
    have hsum_mul_lt : (∑ i ∈ range k, N.choose i) * k.factorial < M.choose k * k.factorial := by
      calc
        (∑ i ∈ range k, N.choose i) * k.factorial
            ≤ (k * N ^ (k - 1)) * k.factorial :=
              Nat.mul_le_mul_right _ (sum_range_choose_le_mul_pow (by omega) hk_pos)
        _ ≤ (k * (4 * (M - k + 1)) ^ (k - 1)) * k.factorial :=
              Nat.mul_le_mul_right _
                (Nat.mul_le_mul_left k (Nat.pow_le_pow_left (by omega) (k - 1)))
        _ = (k * k.factorial * 4 ^ (k - 1)) * (M - k + 1) ^ (k - 1) := by rw [Nat.mul_pow]; ring
        _ < (M - k + 1) * (M - k + 1) ^ (k - 1) :=
              Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by omega))
        _ = (M - k + 1) ^ k := by rw [← pow_succ', hk_eq]
        _ ≤ M.choose k * k.factorial := pow_sub_le_choose_mul_factorial (by omega)
    have hsum_lt : (∑ i ∈ range k, N.choose i) < M.choose k :=
      Nat.lt_of_mul_lt_mul_right hsum_mul_lt
    have hm_le_n : M.choose k ≤ N.choose k := Nat.choose_le_choose k (by omega)
    rw [sum_range_succ] at hbound
    omega

private lemma card_le_and_eq_iff_of_two_mul_sup_card_le {α : Type*} [Fintype α] [DecidableEq α]
    {k : ℕ} {ℱ : Finset (Finset α)} (hk_pos : 1 ≤ k)
    (hn : sdiffSpernerThreshold k ≤ Fintype.card α)
    (hanti : IsAntichain (· ⊆ ·) (ℱ : Set (Finset α)))
    (hsdiff : ∀ A ∈ ℱ, ∀ B ∈ ℱ, #(A \ B) ≤ k)
    (h2t : 2 * ℱ.sup card ≤ k + Fintype.card α) :
    #ℱ ≤ (Fintype.card α).choose k ∧
      (#ℱ = (Fintype.card α).choose k ↔ ℱ = powersetCard k univ) := by
  have hn_thresh : 4 * (k * k.factorial * 4 ^ (k - 1) + 1) + 14 * k ≤ Fintype.card α := hn
  have hk_half : k ≤ Fintype.card α / 2 := by omega
  rcases le_or_gt (ℱ.sup card) k with htk | hkt
  · have hF_le_k : ∀ F ∈ ℱ, #F ≤ k := fun F hF ↦ (Finset.le_sup (f := card) hF).trans htk
    exact ⟨card_le_choose_of_isAntichain_forall_card_le hk_half hanti hF_le_k,
      card_eq_choose_iff_of_isAntichain_forall_card_le hk_half hanti hF_le_k⟩
  · have hlt : #ℱ < (Fintype.card α).choose k :=
      card_lt_choose_of_sup_card_gt_of_two_mul_le hk_pos hn hanti hsdiff hkt h2t
    exact ⟨hlt.le, ⟨fun heq ↦ absurd heq hlt.ne,
      fun hEq ↦ by rw [hEq, card_powersetCard, card_univ]⟩⟩

/-- **Unconditional Eventual Upper Bound for Sperner Families with Bounded Differences**: for every
`k : ℕ`, there exists `n₀ : ℕ` such that on every finite ground type `α` with
`n₀ ≤ Fintype.card α`, every antichain `ℱ : Finset (Finset α)` satisfying `#(A \ B) ≤ k` for all
`A, B ∈ ℱ` obeys `#ℱ ≤ (Fintype.card α).choose k`. -/
theorem exists_card_le_choose_of_isAntichain_forall_card_sdiff_le (k : ℕ) :
    ∃ n₀ : ℕ, ∀ (α : Type*) [Fintype α] [DecidableEq α], n₀ ≤ Fintype.card α →
      ∀ ℱ : Finset (Finset α),
        IsAntichain (· ⊆ ·) (ℱ : Set (Finset α)) →
        (∀ A ∈ ℱ, ∀ B ∈ ℱ, #(A \ B) ≤ k) →
        #ℱ ≤ (Fintype.card α).choose k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · refine ⟨0, fun α _ _ _ ℱ hanti hsdiff ↦ ?_⟩
    rw [Nat.choose_zero_right, card_le_one]
    intro A hA B hB
    by_contra hAB
    exact hanti hA hB hAB
      (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (Nat.le_zero.mp (hsdiff A hA B hB))))
  · refine ⟨sdiffSpernerThreshold k, fun α _ _ hn ℱ hanti hsdiff ↦ ?_⟩
    rcases le_or_gt (2 * ℱ.sup card) (k + Fintype.card α) with h2t | h2t_gt
    · exact (card_le_and_eq_iff_of_two_mul_sup_card_le hk_pos hn hanti hsdiff h2t).1
    · obtain ⟨hsdiff_c, _, h2t_c⟩ :=
        compls_forall_card_sdiff_le_and_sup_card_le (rfl : ℱ.sup card = ℱ.sup card) hsdiff
      have hle_c :=
        (card_le_and_eq_iff_of_two_mul_sup_card_le hk_pos hn (isAntichain_compls hanti) hsdiff_c
          (h2t_c h2t_gt.le)).1
      rwa [card_compls] at hle_c

/-- **Infinite-`n` Counterexample to Unique `k`-Layer Rigidity**: on any finite ground type `α` with
`1 ≤ k` and `2 * k < Fintype.card α`, the complementary uniform layer
`ℱ = powersetCard (Fintype.card α - k) univ` is an antichain satisfying `#(A \ B) ≤ k` for all
`A, B ∈ ℱ` and `#ℱ = (Fintype.card α).choose k`, yet `ℱ ≠ powersetCard k univ`. -/
theorem forall_gt_two_mul_exists_counterexample_sdiff_sperner_eq {α : Type*} [Fintype α]
    [DecidableEq α] {k : ℕ} (hk : 1 ≤ k) (hn : 2 * k < Fintype.card α) :
    ∃ ℱ : Finset (Finset α),
      IsAntichain (· ⊆ ·) (ℱ : Set (Finset α)) ∧
      (∀ A ∈ ℱ, ∀ B ∈ ℱ, #(A \ B) ≤ k) ∧
      #ℱ = (Fintype.card α).choose k ∧
      ℱ ≠ powersetCard k univ := by
  let n := Fintype.card α
  let ℱ : Finset (Finset α) := powersetCard (n - k) univ
  refine ⟨ℱ, ?_, fun A _ B hB ↦ ?_, ?_, ?_⟩
  · intro A hA B hB hAB hsub
    exact hAB (eq_of_subset_of_card_le hsub
      ((mem_powersetCard_univ.mp hB).trans (mem_powersetCard_univ.mp hA).symm).le)
  · have hB_card : #B = n - k := mem_powersetCard_univ.mp hB
    have hsub : A \ B ⊆ Bᶜ := sdiff_eq_inter_compl A B ▸ inter_subset_right
    calc
      #(A \ B) ≤ #Bᶜ := card_le_card hsub
      _ = n - (n - k) := by rw [card_compl, hB_card]
      _ = k := by omega
  · rw [card_powersetCard, card_univ, Nat.choose_symm (by omega : k ≤ n)]
  · intro hEq
    obtain ⟨S, _, hSk⟩ := exists_subset_card_eq
      (by rw [card_univ]; omega : k ≤ #(univ : Finset α))
    have hS_mem : S ∈ ℱ := hEq.symm ▸ mem_powersetCard_univ.mpr hSk
    have hSnk : #S = n - k := mem_powersetCard_univ.mp hS_mem
    omega

/-- **Arbitrarily-Large-`n` Counterexample to Unique `k`-Layer Rigidity**: for every `k ≥ 1` and
every candidate threshold `n₀ : ℕ`, there exist `n ≥ n₀` and an antichain `ℱ` on `Fin n` with
pairwise set-differences `#(A \ B) ≤ k` and `#ℱ = n.choose k`, yet `ℱ ≠ powersetCard k univ`. -/
theorem exists_counterexample_sdiff_sperner_eq_compl (k : ℕ) (hk : 1 ≤ k) (n₀ : ℕ) :
    ∃ n : ℕ, n₀ ≤ n ∧ ∃ ℱ : Finset (Finset (Fin n)),
      IsAntichain (· ⊆ ·) (ℱ : Set (Finset (Fin n))) ∧
      (∀ A ∈ ℱ, ∀ B ∈ ℱ, #(A \ B) ≤ k) ∧
      #ℱ = n.choose k ∧
      ℱ ≠ powersetCard k univ :=
  ⟨max n₀ (2 * k + 1), le_max_left _ _, by
    simpa [Fintype.card_fin] using
      forall_gt_two_mul_exists_counterexample_sdiff_sperner_eq (α := Fin (max n₀ (2 * k + 1))) hk
        (by rw [Fintype.card_fin]; omega)⟩

/-- **Zero-Difference Counterexample at `k = 0`**: on every nonempty finite ground type `α`, the
singleton family `ℱ = {univ}` is an antichain satisfying `#(A \ B) ≤ 0` for all `A, B ∈ ℱ` and
`#ℱ = (Fintype.card α).choose 0`, yet `ℱ ≠ powersetCard 0 univ`. -/
theorem exists_counterexample_sdiff_sperner_zero {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] :
    ∃ ℱ : Finset (Finset α),
      IsAntichain (· ⊆ ·) (ℱ : Set (Finset α)) ∧
      (∀ A ∈ ℱ, ∀ B ∈ ℱ, #(A \ B) ≤ 0) ∧
      #ℱ = (Fintype.card α).choose 0 ∧
      ℱ ≠ powersetCard 0 univ := by
  refine ⟨{(univ : Finset α)}, ?_, ?_, by simp, ?_⟩
  · rw [coe_singleton]
    exact Set.subsingleton_singleton.isAntichain _
  · intro A hA B hB; rw [mem_singleton] at hA hB; simp [hA, hB]
  · intro hEq
    have hcard0 : #(univ : Finset α) = 0 :=
      mem_powersetCard_univ.mp (hEq ▸ mem_singleton_self _)
    simp [card_univ] at hcard0

/-- **Rank-Oriented Equality Characterization (`2 * ℱ.sup card ≤ k + Fintype.card α`)**: for every
`k ≥ 1`, there exists `n₀ : ℕ` such that whenever `n₀ ≤ Fintype.card α`, an antichain `ℱ` on `α`
satisfying `#(A \ B) ≤ k` for all `A, B ∈ ℱ` and `2 * ℱ.sup card ≤ k + Fintype.card α` attains
`#ℱ = (Fintype.card α).choose k` if and only if `ℱ = powersetCard k univ`. -/
theorem exists_card_eq_choose_iff_of_two_mul_sup_card_le {k : ℕ} (hk : 1 ≤ k) :
    ∃ n₀ : ℕ, ∀ (α : Type*) [Fintype α] [DecidableEq α], n₀ ≤ Fintype.card α →
      ∀ ℱ : Finset (Finset α),
        2 * ℱ.sup card ≤ k + Fintype.card α →
        IsAntichain (· ⊆ ·) (ℱ : Set (Finset α)) →
        (∀ A ∈ ℱ, ∀ B ∈ ℱ, #(A \ B) ≤ k) →
        (#ℱ = (Fintype.card α).choose k ↔ ℱ = powersetCard k univ) :=
  ⟨sdiffSpernerThreshold k, fun _ _ _ hn _ h2t hanti hsdiff ↦
    (card_le_and_eq_iff_of_two_mul_sup_card_le hk hn hanti hsdiff h2t).2⟩

/-- **Sharp Two-Layer Repaired Equality Characterization**: for every `k ≥ 1`, there exists
`n₀ : ℕ` such that whenever `n₀ ≤ Fintype.card α`, an antichain `ℱ` on `α` satisfying
`#(A \ B) ≤ k` for all `A, B ∈ ℱ` attains `#ℱ = (Fintype.card α).choose k` if and only if
`ℱ = powersetCard k univ ∨ ℱ = powersetCard (Fintype.card α - k) univ`. -/
theorem exists_card_eq_choose_iff_of_isAntichain_forall_card_sdiff_le {k : ℕ} (hk : 1 ≤ k) :
    ∃ n₀ : ℕ, ∀ (α : Type*) [Fintype α] [DecidableEq α], n₀ ≤ Fintype.card α →
      ∀ ℱ : Finset (Finset α),
        IsAntichain (· ⊆ ·) (ℱ : Set (Finset α)) →
        (∀ A ∈ ℱ, ∀ B ∈ ℱ, #(A \ B) ≤ k) →
        (#ℱ = (Fintype.card α).choose k ↔
          ℱ = powersetCard k univ ∨ ℱ = powersetCard (Fintype.card α - k) univ) := by
  refine ⟨sdiffSpernerThreshold k, fun α _ _ hn ℱ hanti hsdiff ↦ ?_⟩
  have hn_thresh : 4 * (k * k.factorial * 4 ^ (k - 1) + 1) + 14 * k ≤ Fintype.card α := hn
  have hk_le_n : k ≤ Fintype.card α := by omega
  refine ⟨fun heq ↦ ?_, ?_⟩
  · rcases le_or_gt (2 * ℱ.sup card) (k + Fintype.card α) with h2t | h2t_gt
    · exact Or.inl
        ((card_le_and_eq_iff_of_two_mul_sup_card_le hk hn hanti hsdiff h2t).2.mp heq)
    · right
      obtain ⟨hsdiff_c, _, h2t_c⟩ :=
        compls_forall_card_sdiff_le_and_sup_card_le (rfl : ℱ.sup card = ℱ.sup card) hsdiff
      have heq_c : #(ℱ.compls) = (Fintype.card α).choose k := by rwa [card_compls]
      have hℱc_eq : ℱ.compls = powersetCard k univ :=
        (card_le_and_eq_iff_of_two_mul_sup_card_le hk hn (isAntichain_compls hanti) hsdiff_c
          (h2t_c h2t_gt.le)).2.mp heq_c
      rw [← compls_compls ℱ, hℱc_eq]
      ext S; simp only [mem_compls, mem_powersetCard_univ, card_compl]
      have hS_le : #S ≤ Fintype.card α := card_le_univ S
      omega
  · rintro (rfl | rfl)
    · rw [card_powersetCard, card_univ]
    · rw [card_powersetCard, card_univ, Nat.choose_symm hk_le_n]

/-- **Singleton Equality Characterization at `k = 0`**: on any finite ground type `α`, a family
`ℱ : Finset (Finset α)` is an antichain with pairwise differences `#(A \ B) ≤ 0` of extremal
cardinality `#ℱ = (Fintype.card α).choose 0` if and only if `ℱ = {S}` for some `S : Finset α`. -/
theorem card_eq_one_iff_exists_singleton_of_forall_card_sdiff_eq_zero {α : Type*} [Fintype α]
    [DecidableEq α] {ℱ : Finset (Finset α)} :
    (IsAntichain (· ⊆ ·) (ℱ : Set (Finset α)) ∧ (∀ A ∈ ℱ, ∀ B ∈ ℱ, #(A \ B) ≤ 0) ∧
        #ℱ = (Fintype.card α).choose 0) ↔ ∃ S : Finset α, ℱ = {S} := by
  refine ⟨fun ⟨_, _, hcard⟩ ↦ card_eq_one.mp (by simpa using hcard), ?_⟩
  rintro ⟨S, rfl⟩
  refine ⟨by rw [coe_singleton]; exact Set.subsingleton_singleton.isAntichain _,
    fun A hA B hB ↦ ?_, by simp⟩
  rw [mem_singleton] at hA hB; simp [hA, hB]

/-! ### Concrete non-vacuity witnesses on `Fin 5` -/

/-- Concrete witnesses on `Fin 5` (`k = 1`, `t = 2`) realizing both branches of the set-difference
stability dichotomy: `ℱ₁ = {{0}, {0, 1}, {0, 2}, {0, 3}, {0, 4}}` attains the trivially
`1`-intersecting bound `5`, and `ℱ₂ = {{0, 1}, {1, 2}, {0, 2}}` realizes the non-trivial branch. -/
theorem exists_nontrivial_differenceStability_witnesses :
    (∃ ℱ₁ : Finset (Finset (Fin 5)), ℱ₁.sup card = 2 ∧ (∀ A ∈ ℱ₁, ∀ B ∈ ℱ₁, #(A \ B) ≤ 1) ∧
      (ℱ₁ : Set (Finset (Fin 5))).IsTriviallyTIntersecting 1 ∧
      #ℱ₁ = ∑ i ∈ range 2, (5 - 1).choose i) ∧
    (∃ ℱ₂ : Finset (Finset (Fin 5)), ℱ₂.sup card = 2 ∧ (∀ A ∈ ℱ₂, ∀ B ∈ ℱ₂, #(A \ B) ≤ 1) ∧
      ¬ (ℱ₂ : Set (Finset (Fin 5))).IsTriviallyTIntersecting 1 ∧
      #ℱ₂ ≤ ∑ i ∈ range 2, (5 : ℕ).choose i - (5 - 2 - 2).choose 1) := by
  refine ⟨⟨{{0}, {0, 1}, {0, 2}, {0, 3}, {0, 4}}, by decide, by decide, ?_, by decide⟩,
    ⟨{{0, 1}, {1, 2}, {0, 2}}, by decide, by decide, ?_, by decide⟩⟩ <;>
    (rw [isTriviallyTIntersecting_coe_iff_le_card_inf]; decide)

end SpernerDifference

end Papers.arxiv_2212_07821
