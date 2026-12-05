module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Pascal Gollin, Attila Joó, "Matching
   variables to equations in infinite linear equation systems", arXiv:2211.12917 (v1),
   https://arxiv.org/abs/2211.12917. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_12917.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Finite Submatrix Rank and Transfinite Rank-Margin Lemma (`arXiv:2211.12917v1`)

Formalization of the finite submatrix rank helpers and Lemma 3.2 from
Section 3 of J. Pascal Gollin and Attila Joó, *Matching variables to equations in infinite linear
equation systems* (`arXiv:2211.12917v1`,
`Infinite_thin_linear_equation_systems.tex`, lines 350–396):

1. **Finite submatrix rank helpers**:
   - `Papers.arxiv_2211_12917.rank_submatrix_cons_row_of_forall_eq_zero`: adjoining a zero row to
     a finite submatrix over a field preserves `rank`.
   - `Papers.arxiv_2211_12917.rank_submatrix_cons_col_of_not_exists_mulVec`: adjoining a column
     outside the `mulVec` column space of a finite submatrix over a field increases `rank` by `1`.
2. **Sharp repaired transfinite rank-margin lemma**:
   - `Papers.arxiv_2211_12917.exists_finset_mu_eq_card_sub_rank` (`Finset` / `rank` form) and
     `Papers.arxiv_2211_12917.exists_finite_subset_mu_eq_ncard_sub_cRank` (`Set.Finite` /
     `Set.ncard` / `cRank` form).
3. **Infinite limit-ordinal witness**:
   - `Papers.arxiv_2211_12917.omegaAlternatingString` and
     `Papers.arxiv_2211_12917.omegaAlternatingString_exists_finset_mu_eq_card_sub_rank`.

## Formalization Notes

In `Infinite_thin_linear_equation_systems.tex`, Lemma 3.2
(`\label{lem: main}`, lines 350–362) omits `BipartiteGraph.mu f ≠ ⊤` at limit ordinals; the
`α = ω` counterexample is formalized in `Papers.arxiv_2211_12917.ErrataWitness` and in
`README.md#formalization-notes`, while Lemma 3.2 is proved here under `BipartiteGraph.mu f ≠ ⊤`.
-/

public section

universe u v w w'

namespace Papers.arxiv_2211_12917

open scoped BigOperators Matrix
open Matrix BipartiteGraph

/-! ### 1. Finite Submatrix Rank Helpers -/

section FiniteRankHelpers

variable {I : Type u} {J : Type v} {F : Type w} [Field F]

/-- Adjoining a row `i₀ ∉ I'` whose entries vanish on `J'` to a finite submatrix `I' × J'` over a
field preserves `rank`. -/
theorem rank_submatrix_cons_row_of_forall_eq_zero (A : Matrix I J F) (I' : Finset I)
    (J' : Finset J) {i₀ : I} (hi₀ : i₀ ∉ I') (hzero : ∀ j ∈ J', A i₀ j = 0) :
    (A.submatrix (Subtype.val : ↥(I'.cons i₀ hi₀) → I) (Subtype.val : J' → J)).rank =
      (A.submatrix (Subtype.val : I' → I) (Subtype.val : J' → J)).rank := by
  let M₁ := A.submatrix (Subtype.val : ↥(I'.cons i₀ hi₀) → I) (Subtype.val : J' → J)
  let M₀ := A.submatrix (Subtype.val : I' → I) (Subtype.val : J' → J)
  rw [M₁.rank_eq_finrank_span_row, M₀.rank_eq_finrank_span_row]
  suffices hspan : Submodule.span F (Set.range M₁.row) = Submodule.span F (Set.range M₀.row) by
    rw [hspan]
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨⟨i, hi⟩, rfl⟩
    rcases Finset.mem_cons.mp hi with rfl | hi'
    · have hrow_zero : M₁.row ⟨i, hi⟩ = 0 := funext fun j ↦ hzero j.1 j.2
      exact hrow_zero ▸ Submodule.zero_mem _
    · exact Submodule.subset_span ⟨⟨i, hi'⟩, rfl⟩
  · rintro _ ⟨⟨i, hi⟩, rfl⟩
    exact Submodule.subset_span ⟨⟨i, Finset.mem_cons.mpr (Or.inr hi)⟩, rfl⟩

/-- Adjoining a column `j₀ ∉ J'` whose restriction to `I'` does not lie in the `mulVec` column
space of `A.submatrix Subtype.val Subtype.val` increases `rank` by `1`. -/
theorem rank_submatrix_cons_col_of_not_exists_mulVec (A : Matrix I J F) (I' : Finset I)
    (J' : Finset J) {j₀ : J} (hj₀ : j₀ ∉ J')
    (hnot : ¬ ∃ x : J' → F,
      (A.submatrix (Subtype.val : I' → I) (Subtype.val : J' → J)).mulVec x =
        fun i : I' ↦ A i.1 j₀) :
    (A.submatrix (Subtype.val : I' → I) (Subtype.val : ↥(J'.cons j₀ hj₀) → J)).rank =
      (A.submatrix (Subtype.val : I' → I) (Subtype.val : J' → J)).rank + 1 := by
  let M₀ := A.submatrix (Subtype.val : I' → I) (Subtype.val : J' → J)
  let M₁ := A.submatrix (Subtype.val : I' → I) (Subtype.val : ↥(J'.cons j₀ hj₀) → J)
  let v₀ : I' → F := fun i ↦ A i.1 j₀
  let W : Submodule F (I' → F) := Submodule.span F (Set.range M₀.col)
  have hv₀_notMem : v₀ ∉ W := by
    change v₀ ∉ Submodule.span F (Set.range M₀.col); rw [← M₀.range_mulVecLin,
      LinearMap.mem_range]; exact hnot
  have hv₀_ne : v₀ ≠ 0 := fun hv₀ ↦ hv₀_notMem (hv₀ ▸ Submodule.zero_mem W)
  have hrange : Set.range M₁.col = insert v₀ (Set.range M₀.col) := by
    ext w
    simp only [Set.mem_range, Set.mem_insert_iff]
    constructor
    · rintro ⟨⟨j, hj⟩, rfl⟩
      rcases Finset.mem_cons.mp hj with rfl | hj'
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨j, hj'⟩, rfl⟩
    · rintro (rfl | ⟨⟨j, hj'⟩, rfl⟩)
      · exact ⟨⟨j₀, Finset.mem_cons_self j₀ J'⟩, rfl⟩
      · exact ⟨⟨j, Finset.mem_cons.mpr (Or.inr hj')⟩, rfl⟩
  have hinf : (F ∙ v₀) ⊓ W = ⊥ := by
    rw [eq_bot_iff]; rintro u ⟨hu₁, hu₂⟩
    rcases Submodule.mem_span_singleton.mp hu₁ with ⟨c, rfl⟩
    by_cases hc : c = 0
    · simp [hc]
    · exact False.elim (hv₀_notMem (by simpa [hc] using W.smul_mem c⁻¹ hu₂))
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq (F ∙ v₀) W
  rw [hinf, finrank_bot, add_zero, finrank_span_singleton hv₀_ne] at hmod
  rw [M₁.rank_eq_finrank_span_cols, M₀.rank_eq_finrank_span_cols, hrange, Submodule.span_insert]
  change Module.finrank F ((F ∙ v₀) ⊔ W : Submodule F (I' → F)) = Module.finrank F W + 1
  omega

end FiniteRankHelpers

/-! ### 2. Sharp Repaired Transfinite Rank-Margin Lemma -/

section MainRankMarginLemma

private lemma exists_lt_subset_botRange_of_limit {I : Type u} {J : Type v} {α : Ordinal.{w'}}
    (hα : Order.IsSuccLimit α) {f : Set.Iio α → J ⊕ I} (I₀ : Finset I)
    (hI₀ : (I₀ : Set I) ⊆ BipartiteGraph.botRange f) :
    ∃ (γ : Ordinal.{w'}) (hγ : γ < α),
      (I₀ : Set I) ⊆ BipartiteGraph.botRange (BipartiteGraph.restrictLe f hγ.le) := by
  classical
  induction I₀ using Finset.induction_on with
  | empty => exact ⟨0, hα.bot_lt, by simp⟩
  | @insert i s _ ih =>
    rw [Finset.coe_insert] at hI₀ ⊢
    obtain ⟨γ₁, hγ₁, hs_sub⟩ := ih ((Set.subset_insert i _).trans hI₀)
    obtain ⟨⟨γ₂, hγ₂⟩, hi_γ₂⟩ := Set.mem_iUnion.mp
      ((BipartiteGraph.botRange_limit_eq_iUnion hα f).subset (hI₀ (Set.mem_insert i _)))
    refine ⟨max γ₁ γ₂, max_lt hγ₁ hγ₂, Set.insert_subset ?_ ?_⟩
    · exact BipartiteGraph.botRange_restrictLe_subset
        (BipartiteGraph.restrictLe f (max_lt hγ₁ hγ₂).le) (le_max_right γ₁ γ₂) hi_γ₂
    · exact hs_sub.trans (BipartiteGraph.botRange_restrictLe_subset
        (BipartiteGraph.restrictLe f (max_lt hγ₁ hγ₂).le) (le_max_left γ₁ γ₂))

private lemma not_exists_thinMulVec_restrict_of_isSaturated {I : Type u} {J : Type v}
    {F : Type w} [Field F] {A : Matrix I J F} (hA : A.IsRowThin)
    (htriv : ∀ x : J → F, A.thinMulVec x = 0 → x = 0)
    {β : Ordinal.{w'}} {f : Set.Iio (β + 1) → J ⊕ I}
    (hf_sat : (supportBipartiteGraph A).IsSaturated f) {j₀ : J}
    (hlast : f ⟨β, lt_add_one β⟩ = Sum.inl j₀)
    (hj₀NotTop : j₀ ∉ BipartiteGraph.topRange (BipartiteGraph.restrictLe f (lt_add_one β).le)) :
    let f' := BipartiteGraph.restrictLe f (lt_add_one β).le
    ¬ ∃ y : BipartiteGraph.topRange f' → F,
      (A.submatrix (Subtype.val : BipartiteGraph.botRange f' → I)
        (Subtype.val : BipartiteGraph.topRange f' → J)).thinMulVec y =
        fun i : BipartiteGraph.botRange f' ↦ A i.1 j₀ := by
  classical
  intro f' ⟨y, hy⟩
  obtain ⟨hf'_sat, _⟩ := (BipartiteGraph.isSaturated_add_one_iff f).mp hf_sat
  let B : Matrix (BipartiteGraph.botRange f') (BipartiteGraph.topRange f') F :=
    A.submatrix Subtype.val Subtype.val
  have hB : B.IsRowThin := hA.submatrix Subtype.val Subtype.val_injective
  let x : J → F := fun j ↦
    if hj : j ∈ BipartiteGraph.topRange f' then y ⟨j, hj⟩ else if j = j₀ then -1 else 0
  have hx_j₀ : x j₀ = -1 := by
    dsimp only [x]; rw [dite_eq_right hj₀NotTop, ite_eq_left rfl]
  have hj₀_top_f := BipartiteGraph.topRange_add_one_inl hlast ▸ Set.mem_insert j₀ _
  have hbot_eq := BipartiteGraph.botRange_add_one_inl hlast
  have hAx : A.thinMulVec x = 0 := by
    ext i
    by_cases hi : i ∈ BipartiteGraph.botRange f'
    · let T : Finset (BipartiteGraph.topRange f') := (hB.rowFinsupp ⟨i, hi⟩).support
      let T_J : Finset J := T.map (Function.Embedding.subtype _)
      have hj₀_not_TJ : j₀ ∉ T_J :=
        fun hmem ↦ let ⟨u, _, hu⟩ := Finset.mem_map.mp hmem; hj₀NotTop (hu ▸ u.2)
      have hB_sum : B.thinMulVec y ⟨i, hi⟩ = ∑ j ∈ T_J, A i j * x j := by
        have hsupp_B : Function.support (B ⟨i, hi⟩) ⊆ T :=
          fun u hu ↦ Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr hu)
        rw [thinMulVec_eq_sum_of_support_subset y hsupp_B, Finset.sum_map]
        refine (Finset.sum_congr rfl fun u _ ↦ ?_).symm
        dsimp only [Function.Embedding.subtype_apply, B, x, submatrix_apply]; rw [dite_eq_left u.2]
      let S : Finset J := insert j₀ (T_J ∪ (hA.rowFinsupp i).support)
      have hsupp_A : Function.support (A i) ⊆ S := fun j hj ↦ Finset.mem_coe.mpr
        (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finsupp.mem_support_iff.mpr hj)))
      rw [thinMulVec_eq_sum_of_support_subset x hsupp_A, Pi.zero_apply]
      have hsub_sum : ∑ j ∈ S, A i j * x j = ∑ j ∈ insert j₀ T_J, A i j * x j := by
        refine (Finset.sum_subset (Finset.insert_subset_insert j₀ Finset.subset_union_left)
          fun j _ hj_not ↦ ?_).symm
        rw [Finset.mem_insert, not_or] at hj_not
        by_cases hj_top : j ∈ BipartiteGraph.topRange f'
        · have hj_not_T : (⟨j, hj_top⟩ : BipartiteGraph.topRange f') ∉ T :=
            fun hmem ↦ hj_not.2 (Finset.mem_map.mpr ⟨⟨j, hj_top⟩, hmem, rfl⟩)
          have hAij : A i j = 0 :=
            by_contra fun hne ↦ hj_not_T (Finsupp.mem_support_iff.mpr hne)
          simp [hAij]
        · dsimp only [x]; rw [dite_eq_right hj_top, ite_eq_right hj_not.1, mul_zero]
      rw [hsub_sum, Finset.sum_insert hj₀_not_TJ, ← hB_sum, congr_fun hy ⟨i, hi⟩, hx_j₀]; ring
    · have hsupp_A : Function.support (A i) ⊆ (hA.rowFinsupp i).support :=
        fun j hj ↦ Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr hj)
      rw [thinMulVec_eq_sum_of_support_subset x hsupp_A, Pi.zero_apply]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hj_top : j ∈ BipartiteGraph.topRange f'
      · rw [apply_eq_zero_of_isSaturated_supportBipartiteGraph hf'_sat hi hj_top, zero_mul]
      · by_cases hjj₀ : j = j₀
        · subst hjj₀
          rw [apply_eq_zero_of_isSaturated_supportBipartiteGraph hf_sat
            (hbot_eq ▸ hi) hj₀_top_f, zero_mul]
        · dsimp only [x]; rw [dite_eq_right hj_top, ite_eq_right hjj₀, mul_zero]
  exact neg_ne_zero.mpr one_ne_zero (hx_j₀.symm.trans (congr_fun (htriv x hAx) j₀))

private lemma not_exists_mulVec_of_not_exists_thinMulVec {I : Type u} {J : Type v}
    {F : Type w} [Field F] {A : Matrix I J F} (hA : A.IsRowThin)
    {S_bot : Set I} {S_top : Set J} {j₀ : J} {F₁ : Finset S_bot}
    (hF₁ : ¬ ∃ y : S_top → F, ∀ u ∈ F₁,
      (A.submatrix (Subtype.val : S_bot → I) (Subtype.val : S_top → J)).thinMulVec y u =
        A u.1 j₀)
    {I' : Finset I} {J' : Finset J}
    (hF₁sub : ∀ u ∈ F₁, u.1 ∈ I') (hJ'_sub : (J' : Set J) ⊆ S_top) :
    ¬ ∃ z : J' → F,
      (A.submatrix (Subtype.val : I' → I) (Subtype.val : J' → J)).mulVec z =
        fun i : I' ↦ A i.1 j₀ := by
  classical
  rintro ⟨z, hz⟩
  refine hF₁ ⟨fun v ↦ if hv : v.1 ∈ J' then z ⟨v.1, hv⟩ else 0, fun u hu ↦ ?_⟩
  let B : Matrix S_bot S_top F := A.submatrix Subtype.val Subtype.val
  have hB : B.IsRowThin := hA.submatrix Subtype.val Subtype.val_injective
  let emb : ↥J' ↪ S_top := ⟨fun j ↦ ⟨j.1, hJ'_sub j.2⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  let J'_top : Finset S_top := J'.attach.map emb
  let T : Finset S_top := J'_top ∪ (hB.rowFinsupp u).support
  have hsupp : Function.support (B u) ⊆ T :=
    fun v hv ↦ Finset.mem_coe.mpr (Finset.mem_union_right _ (Finsupp.mem_support_iff.mpr hv))
  rw [thinMulVec_eq_sum_of_support_subset _ hsupp]
  have hsum_sub :
      (∑ v ∈ T, B u v * (if hv : v.1 ∈ J' then z ⟨v.1, hv⟩ else 0)) =
        ∑ v ∈ J'_top, B u v * (if hv : v.1 ∈ J' then z ⟨v.1, hv⟩ else 0) := by
    refine (Finset.sum_subset Finset.subset_union_left fun v _ hv_not ↦ ?_).symm
    have hv_not_J' : v.1 ∉ J' :=
      fun hvJ' ↦ hv_not (Finset.mem_map.mpr ⟨⟨v.1, hvJ'⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩)
    rw [dite_eq_right hv_not_J', mul_zero]
  rw [hsum_sub, Finset.sum_map]
  have hmul : (∑ j ∈ J'.attach, A u.1 j.1 * z j) =
      (A.submatrix (Subtype.val : I' → I) (Subtype.val : J' → J)).mulVec z
        ⟨u.1, hF₁sub u hu⟩ := by simp [Matrix.mulVec, dotProduct]
  refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans (hmul.trans (congr_fun hz ⟨u.1, hF₁sub u hu⟩))
  have hj_mem : (emb j).1 ∈ J' := j.2
  dsimp only [B, submatrix_apply]; rw [dite_eq_left hj_mem]; rfl

/-- **Transfinite Rank-Margin Formula** (`Finset` form, Lemma 3.2 / `\label{lem: main}`): let
`A : Matrix I J F` be a row-thin matrix over a field `F` whose homogeneous thin system
`A.thinMulVec x = 0` has only the trivial solution `x = 0`. Let `f : Set.Iio α → J ⊕ I` be an
injective `supportBipartiteGraph A`-saturated transfinite string such that `BipartiteGraph.mu`
takes finite non-negative values on all proper initial segments of `f` and
`BipartiteGraph.mu f ≠ ⊤`. Then for every `I₀ : Finset I` with
`(I₀ : Set I) ⊆ BipartiteGraph.botRange f`, there exist `I' : Finset I` and `J' : Finset J` with
`I₀ ⊆ I'`, `(I' : Set I) ⊆ BipartiteGraph.botRange f`, `(J' : Set J) ⊆ BipartiteGraph.topRange f`,
and `BipartiteGraph.mu f = |I'| - rank(A ↾ (I' × J'))` in `EInt`. -/
theorem exists_finset_mu_eq_card_sub_rank {I : Type u} {J : Type v} {F : Type w}
    [Field F] {A : Matrix I J F} (hA : A.IsRowThin)
    (htriv : ∀ x : J → F, A.thinMulVec x = 0 → x = 0)
    {α : Ordinal.{w'}} {f : Set.Iio α → J ⊕ I} (hf_inj : Function.Injective f)
    (hf_sat : (supportBipartiteGraph A).IsSaturated f)
    (hfin : ∀ (β : Ordinal.{w'}) (hβ : β < α),
      0 ≤ BipartiteGraph.mu (BipartiteGraph.restrictLe f hβ.le) ∧
        BipartiteGraph.mu (BipartiteGraph.restrictLe f hβ.le) ≠ ⊤)
    (hmu_ne_top : BipartiteGraph.mu f ≠ ⊤)
    (I₀ : Finset I) (hI₀ : (I₀ : Set I) ⊆ BipartiteGraph.botRange f) :
    ∃ (I' : Finset I) (J' : Finset J),
      I₀ ⊆ I' ∧
        (I' : Set I) ⊆ BipartiteGraph.botRange f ∧
        (J' : Set J) ⊆ BipartiteGraph.topRange f ∧
        BipartiteGraph.mu f =
          ((((I'.card : ℤ) -
            ((A.submatrix (Subtype.val : I' → I) (Subtype.val : J' → J)).rank : ℤ)) : ℤ) :
            EInt) := by
  induction α using Ordinal.limitRecOn generalizing I₀ with
  | zero =>
    refine ⟨∅, ∅, Finset.coe_subset.mp (by simpa using hI₀), by simp, by simp, ?_⟩
    have hrank0 : (A.submatrix (Subtype.val : (∅ : Finset I) → I)
        (Subtype.val : (∅ : Finset J) → J)).rank = 0 :=
      Nat.eq_zero_of_le_zero ((Matrix.rank_le_card_width _).trans (by simp))
    rw [BipartiteGraph.mu_zero, hrank0]; rfl
  | add_one β ih =>
    classical
    let f' := BipartiteGraph.restrictLe f (lt_add_one β).le
    have hf'_inj := BipartiteGraph.injective_restrictLe hf_inj (lt_add_one β).le
    obtain ⟨hf'_sat, _⟩ := (BipartiteGraph.isSaturated_add_one_iff f).mp hf_sat
    have hfin' : ∀ (δ : Ordinal.{w'}) (hδ : δ < β),
        0 ≤ BipartiteGraph.mu (BipartiteGraph.restrictLe f' hδ.le) ∧
          BipartiteGraph.mu (BipartiteGraph.restrictLe f' hδ.le) ≠ ⊤ :=
      fun δ hδ ↦ hfin δ (hδ.trans (lt_add_one β))
    have hmu'_ne_top : BipartiteGraph.mu f' ≠ ⊤ := (hfin β (lt_add_one β)).2
    have hnotMem : f ⟨β, lt_add_one β⟩ ∉ Set.range f' :=
      fun ⟨ξ, hξ⟩ ↦ ξ.2.out.ne (Subtype.mk.inj (hf_inj hξ))
    rcases hlast : f ⟨β, lt_add_one β⟩ with j₀ | i₀
    · have hj₀_not_top : j₀ ∉ BipartiteGraph.topRange f' :=
        fun ⟨ξ, hξ⟩ ↦ hnotMem ⟨ξ, hξ.trans hlast.symm⟩
      have hbot_eq := BipartiteGraph.botRange_add_one_inl hlast
      have htop_eq := BipartiteGraph.topRange_add_one_inl hlast
      have hnsolv := not_exists_thinMulVec_restrict_of_isSaturated hA htriv hf_sat hlast hj₀_not_top
      have hB : (A.submatrix (Subtype.val : BipartiteGraph.botRange f' → I)
          (Subtype.val : BipartiteGraph.topRange f' → J)).IsRowThin :=
        hA.submatrix Subtype.val Subtype.val_injective
      obtain ⟨F₁, hF₁⟩ := hB.exists_finset_not_solvable_of_not_exists hnsolv
      let I₁ : Finset I := F₁.map (Function.Embedding.subtype _)
      have hI₁_bot : (I₁ : Set I) ⊆ BipartiteGraph.botRange f' := fun i hi ↦
        let ⟨u, _, hu⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hi); hu ▸ u.2
      have h_union_bot : ((I₀ ∪ I₁ : Finset I) : Set I) ⊆ BipartiteGraph.botRange f' :=
        Finset.coe_union I₀ I₁ ▸ Set.union_subset (hbot_eq ▸ hI₀) hI₁_bot
      obtain ⟨I_star, J_star, h_union_sub, hI_star_bot, hJ_star_top, hmu'⟩ :=
        ih hf'_inj hf'_sat hfin' hmu'_ne_top (I₀ ∪ I₁) h_union_bot
      have hj₀_not_J : j₀ ∉ J_star := fun hj ↦ hj₀_not_top (hJ_star_top hj)
      have hF₁_in_I : ∀ u ∈ F₁, u.1 ∈ I_star := fun u hu ↦
        h_union_sub (Finset.mem_union_right _ (Finset.mem_map_of_mem _ hu))
      have hnot_mulVec := not_exists_mulVec_of_not_exists_thinMulVec hA hF₁ hF₁_in_I hJ_star_top
      refine ⟨I_star, J_star.cons j₀ hj₀_not_J, Finset.subset_union_left.trans h_union_sub,
        hbot_eq.symm ▸ hI_star_bot, ?_, ?_⟩
      · rw [Finset.coe_cons, htop_eq]; exact Set.insert_subset_insert hJ_star_top
      · rw [BipartiteGraph.mu_add_one_inl hlast, hmu',
          rank_submatrix_cons_col_of_not_exists_mulVec A I_star J_star hj₀_not_J hnot_mulVec]
        let r := (A.submatrix (Subtype.val : I_star → I) (Subtype.val : J_star → J)).rank
        change (((I_star.card : ℤ) - r + -1 : ℤ) : EInt) =
          (((I_star.card : ℤ) - ((r + 1 : ℕ) : ℤ) : ℤ) : EInt)
        congr 1; omega
    · have hi₀_not_bot : i₀ ∉ BipartiteGraph.botRange f' :=
        fun ⟨ξ, hξ⟩ ↦ hnotMem ⟨ξ, hξ.trans hlast.symm⟩
      have hbot_eq := BipartiteGraph.botRange_add_one_inr hlast
      have htop_eq := BipartiteGraph.topRange_add_one_inr hlast
      have herase_bot : ((I₀.erase i₀ : Finset I) : Set I) ⊆ BipartiteGraph.botRange f' :=
        fun i hi ↦ let ⟨hne, hi₀⟩ := Finset.mem_erase.mp (Finset.mem_coe.mp hi)
          ((hbot_eq ▸ hI₀) hi₀).resolve_left hne
      obtain ⟨I_star, J_star, herase_sub, hI_star_bot, hJ_star_top, hmu'⟩ := ih hf'_inj hf'_sat
        hfin' hmu'_ne_top (I₀.erase i₀) herase_bot
      have hi₀_not_I : i₀ ∉ I_star := fun hi ↦ hi₀_not_bot (hI_star_bot hi)
      have hzero_row : ∀ j ∈ J_star, A i₀ j = 0 := fun j hj ↦
        apply_eq_zero_of_isSaturated_supportBipartiteGraph hf'_sat hi₀_not_bot (hJ_star_top hj)
      refine ⟨I_star.cons i₀ hi₀_not_I, J_star, fun i hi ↦ ?_, ?_, htop_eq.symm ▸ hJ_star_top, ?_⟩
      · by_cases hii₀ : i = i₀
        · exact hii₀ ▸ Finset.mem_cons_self i₀ I_star
        · exact Finset.mem_cons.mpr (Or.inr (herase_sub (Finset.mem_erase.mpr ⟨hii₀, hi⟩)))
      · rw [Finset.coe_cons, hbot_eq]; exact Set.insert_subset_insert hI_star_bot
      · rw [BipartiteGraph.mu_add_one_inr hlast, hmu', Finset.card_cons,
          rank_submatrix_cons_row_of_forall_eq_zero A I_star J_star hi₀_not_I hzero_row]
        let r := (A.submatrix (Subtype.val : I_star → I) (Subtype.val : J_star → J)).rank
        change (((I_star.card : ℤ) - r + 1 : ℤ) : EInt) =
          ((((I_star.card + 1 : ℕ) : ℤ) - r : ℤ) : EInt)
        congr 1; omega
  | limit α hα ih =>
    obtain ⟨γ, hγ, hI₀_γ⟩ := exists_lt_subset_botRange_of_limit hα I₀ hI₀
    obtain ⟨_, hcof⟩ :=
      BipartiteGraph.exists_lt_mu_restrictLe_eq_of_limit hα (fun β ↦ hfin β.1 β.2.out) hmu_ne_top
    obtain ⟨β, hβ, hγβ, hmu_β⟩ := hcof γ hγ
    let f' := BipartiteGraph.restrictLe f hβ.le
    obtain ⟨I', J', hsub, hI'_bot, hJ'_top, hEq⟩ := ih β hβ
      (BipartiteGraph.injective_restrictLe hf_inj hβ.le) (hf_sat.restrictLe hβ.le)
      (fun δ hδ ↦ hfin δ (hδ.trans hβ)) (hfin β hβ).2 I₀
      (hI₀_γ.trans (BipartiteGraph.botRange_restrictLe_subset f' hγβ))
    exact ⟨I', J', hsub, hI'_bot.trans (BipartiteGraph.botRange_restrictLe_subset f hβ.le),
      hJ'_top.trans (BipartiteGraph.topRange_restrictLe_subset f hβ.le), hmu_β.symm.trans hEq⟩

/-- **Transfinite Rank-Margin Formula** (`Set.Finite` / `Set.ncard` / `cRank` form): under the
same hypotheses as `Papers.arxiv_2211_12917.exists_finset_mu_eq_card_sub_rank`, for every
finite subset `I₀ ⊆ BipartiteGraph.botRange f`, there exist finite subsets
`I' ⊆ BipartiteGraph.botRange f` and `J' ⊆ BipartiteGraph.topRange f` with `I₀ ⊆ I'` and a natural
number `r : ℕ` equal to `(A.submatrix Subtype.val Subtype.val).cRank` such that
`BipartiteGraph.mu f = I'.ncard - r` in `EInt`. -/
theorem exists_finite_subset_mu_eq_ncard_sub_cRank {I : Type u} {J : Type v}
    {F : Type w} [Field F] {A : Matrix I J F} (hA : A.IsRowThin)
    (htriv : ∀ x : J → F, A.thinMulVec x = 0 → x = 0)
    {α : Ordinal.{w'}} {f : Set.Iio α → J ⊕ I} (hf_inj : Function.Injective f)
    (hf_sat : (supportBipartiteGraph A).IsSaturated f)
    (hfin : ∀ (β : Ordinal.{w'}) (hβ : β < α),
      0 ≤ BipartiteGraph.mu (BipartiteGraph.restrictLe f hβ.le) ∧
        BipartiteGraph.mu (BipartiteGraph.restrictLe f hβ.le) ≠ ⊤)
    (hmu_ne_top : BipartiteGraph.mu f ≠ ⊤)
    {I₀ : Set I} (hI₀fin : I₀.Finite) (hI₀ : I₀ ⊆ BipartiteGraph.botRange f) :
    ∃ (I' : Set I) (J' : Set J) (r : ℕ),
      I'.Finite ∧ J'.Finite ∧ I₀ ⊆ I' ∧
        I' ⊆ BipartiteGraph.botRange f ∧ J' ⊆ BipartiteGraph.topRange f ∧
        (A.submatrix (Subtype.val : I' → I) (Subtype.val : J' → J)).cRank = (r : Cardinal) ∧
        BipartiteGraph.mu f = ((((I'.ncard : ℤ) - (r : ℤ)) : ℤ) : EInt) := by
  obtain ⟨I', J', hI₀_sub, hI'_bot, hJ'_top, hmu⟩ := exists_finset_mu_eq_card_sub_rank hA htriv
    hf_inj hf_sat hfin hmu_ne_top hI₀fin.toFinset (by simpa using hI₀)
  let M := A.submatrix (Subtype.val : I' → I) (Subtype.val : J' → J)
  have hfin_span : Module.Finite F (Submodule.span F (Set.range M.col)) :=
    Module.Finite.span_of_finite F (Set.finite_range M.col)
  have hcRank_eq : M.cRank = (M.rank : Cardinal) := by
    rw [M.rank_eq_finrank_span_cols, Module.finrank_eq_rank F _]; rfl
  refine ⟨(I' : Set I), (J' : Set J), M.rank, I'.finite_toSet, J'.finite_toSet,
    fun i hi ↦ hI₀_sub ((Set.Finite.mem_toFinset hI₀fin).mpr hi), hI'_bot, hJ'_top, hcRank_eq,
    by rwa [Set.ncard_coe_finset]⟩

end MainRankMarginLemma

/-! ### 3. Infinite Limit-Ordinal Witness Satisfying All Repaired Hypotheses -/

section AlternatingLimitWitness

/-- Transfinite alternating string `Set.Iio ω → ℕ ⊕ ℕ` mapping `2 * k` to `Sum.inr k` (equation `k`)
and `2 * k + 1` to `Sum.inl k` (variable `k`). -/
noncomputable def omegaAlternatingString : Set.Iio Ordinal.omega0.{w'} → ℕ ⊕ ℕ :=
  fun ξ ↦
    let n := (Ordinal.lt_omega0.mp ξ.2.out).choose
    if n % 2 = 0 then Sum.inr (n / 2) else Sum.inl (n / 2)

private lemma omegaAlternatingString_natCast (n : ℕ) :
    omegaAlternatingString.{w'} ⟨(n : Ordinal.{w'}), Ordinal.natCast_lt_omega0 n⟩ =
      if n % 2 = 0 then Sum.inr (n / 2) else Sum.inl (n / 2) := by
  dsimp only [omegaAlternatingString]
  rw [(Nat.cast_inj (R := Ordinal.{w'})).mp
    (Ordinal.lt_omega0.mp (Ordinal.natCast_lt_omega0.{w'} n)).choose_spec.symm]

private lemma injective_omegaAlternatingString :
    Function.Injective omegaAlternatingString.{w'} := by
  intro ξ₁ ξ₂ h
  let n₁ := (Ordinal.lt_omega0.mp ξ₁.2.out).choose
  let n₂ := (Ordinal.lt_omega0.mp ξ₂.2.out).choose
  have hEq : (if n₁ % 2 = 0 then (Sum.inr (n₁ / 2) : ℕ ⊕ ℕ) else Sum.inl (n₁ / 2)) =
      (if n₂ % 2 = 0 then Sum.inr (n₂ / 2) else Sum.inl (n₂ / 2)) := h
  have hn : n₁ = n₂ := by
    by_cases h₁ : n₁ % 2 = 0 <;> by_cases h₂ : n₂ % 2 = 0 <;> simp [h₁, h₂] at hEq <;> omega
  exact Subtype.ext ((Ordinal.lt_omega0.mp ξ₁.2.out).choose_spec.trans
    ((congrArg Nat.cast hn).trans (Ordinal.lt_omega0.mp ξ₂.2.out).choose_spec.symm))

private lemma isSaturated_omegaAlternatingString :
    (supportBipartiteGraph (1 : Matrix ℕ ℕ ℚ)).IsSaturated omegaAlternatingString.{w'} := by
  rw [BipartiteGraph.isSaturated_def]
  intro ξ k hk i hi
  let n := (Ordinal.lt_omega0.mp ξ.2.out).choose
  have hξ_eq : ξ = ⟨(n : Ordinal.{w'}), Ordinal.natCast_lt_omega0 n⟩ :=
    Subtype.ext (Ordinal.lt_omega0.mp ξ.2.out).choose_spec
  rw [hξ_eq, omegaAlternatingString_natCast] at hk
  have hodd : n % 2 ≠ 0 := fun heven ↦ by simp [heven] at hk
  simp only [hodd, ↓reduceIte, Sum.inl.injEq] at hk
  subst hk
  have hik : i = n / 2 := by
    rw [topNeighborSet_supportBipartiteGraph, Function.mem_support] at hi
    exact by_contra fun hne ↦ hi (Matrix.one_apply_ne' (Ne.symm hne))
  subst hik
  have h2k_lt : ((2 * (n / 2) : ℕ) : Ordinal.{w'}) < ξ.1 := by
    rw [(Ordinal.lt_omega0.mp ξ.2.out).choose_spec, Nat.cast_lt]; omega
  refine ⟨⟨((2 * (n / 2) : ℕ) : Ordinal.{w'}), h2k_lt⟩, ?_⟩
  rw [BipartiteGraph.restrictLe_apply, omegaAlternatingString_natCast]
  simp [show (2 * (n / 2)) % 2 = 0 by omega, Nat.mul_div_right _ (by omega : 0 < 2)]

private lemma decode_omegaAlternatingString_restrictLe {β : Ordinal.{w'}}
    (hβ : β < Ordinal.omega0.{w'}) {n : ℕ} (hn : β = n) (ξ : Set.Iio β) :
    ∃ m < n, BipartiteGraph.restrictLe omegaAlternatingString.{w'} hβ.le ξ =
      if m % 2 = 0 then Sum.inr (m / 2) else Sum.inl (m / 2) := by
  obtain ⟨m, hm⟩ := Ordinal.lt_omega0.mp (lt_of_lt_of_le ξ.2.out hβ.le)
  refine ⟨m, Nat.cast_lt.mp (hn ▸ hm ▸ ξ.2.out), ?_⟩
  rw [BipartiteGraph.restrictLe_apply,
    show (⟨ξ.1, lt_of_lt_of_le ξ.2.out hβ.le⟩ : Set.Iio Ordinal.omega0.{w'}) =
      ⟨(m : Ordinal.{w'}), Ordinal.natCast_lt_omega0 m⟩ from Subtype.ext hm,
    omegaAlternatingString_natCast]

private lemma mu_restrictLe_omegaAlternatingString {β : Ordinal.{w'}}
    (hβ : β < Ordinal.omega0.{w'}) {n : ℕ} (hn : β = n) :
    BipartiteGraph.mu (BipartiteGraph.restrictLe omegaAlternatingString.{w'} hβ.le) =
      (((n % 2 : ℕ) : ℤ) : EInt) := by
  let f_β := BipartiteGraph.restrictLe omegaAlternatingString.{w'} hβ.le
  have hbot : BipartiteGraph.botRange f_β = (Finset.range ((n + 1) / 2) : Set ℕ) := by
    ext k
    simp only [BipartiteGraph.mem_botRange_iff, Finset.coe_range, Set.mem_Iio, f_β]
    refine ⟨fun ⟨ξ, hξ⟩ ↦ ?_, fun hk ↦ ?_⟩
    · obtain ⟨m, hmn, hval⟩ := decode_omegaAlternatingString_restrictLe hβ hn ξ
      rw [hval] at hξ; split_ifs at hξ with heven; · cases hξ; omega
    · have hlt_β : ((2 * k : ℕ) : Ordinal.{w'}) < β := hn.symm ▸ Nat.cast_lt.mpr (by omega)
      refine ⟨⟨((2 * k : ℕ) : Ordinal.{w'}), hlt_β⟩, ?_⟩
      rw [BipartiteGraph.restrictLe_apply, omegaAlternatingString_natCast]
      simp [show (2 * k) % 2 = 0 by omega, Nat.mul_div_right _ (by omega : 0 < 2)]
  have htop : BipartiteGraph.topRange f_β = (Finset.range (n / 2) : Set ℕ) := by
    ext k
    simp only [BipartiteGraph.mem_topRange_iff, Finset.coe_range, Set.mem_Iio, f_β]
    refine ⟨fun ⟨ξ, hξ⟩ ↦ ?_, fun hk ↦ ?_⟩
    · obtain ⟨m, hmn, hval⟩ := decode_omegaAlternatingString_restrictLe hβ hn ξ
      rw [hval] at hξ; split_ifs at hξ with heven; · cases hξ; omega
    · have hlt_β : ((2 * k + 1 : ℕ) : Ordinal.{w'}) < β := hn.symm ▸ Nat.cast_lt.mpr (by omega)
      refine ⟨⟨((2 * k + 1 : ℕ) : Ordinal.{w'}), hlt_β⟩, ?_⟩
      rw [BipartiteGraph.restrictLe_apply, omegaAlternatingString_natCast]
      simp [show (2 * k + 1) / 2 = k by omega]
  rw [BipartiteGraph.mu_eq_ncard_sub_of_lt_omega0 hβ
    (BipartiteGraph.injective_restrictLe injective_omegaAlternatingString hβ.le)]
  change ((((BipartiteGraph.botRange f_β).ncard : ℤ) -
    ((BipartiteGraph.topRange f_β).ncard : ℤ) : ℤ) : EInt) = (((n % 2 : ℕ) : ℤ) : EInt)
  rw [hbot, htop, Set.ncard_coe_finset, Set.ncard_coe_finset, Finset.card_range, Finset.card_range]
  congr 1; omega

private lemma mu_omegaAlternatingString : BipartiteGraph.mu omegaAlternatingString.{w'} = 0 := by
  rw [BipartiteGraph.mu_limit_eq_iSup_iInf Ordinal.isSuccLimit_omega0 omegaAlternatingString.{w'}]
  refine le_antisymm (iSup_le fun γ ↦ ?_) ?_
  · obtain ⟨m, hm⟩ := Ordinal.lt_omega0.mp γ.2.out
    let β : Set.Iio Ordinal.omega0.{w'} :=
      ⟨((2 * m : ℕ) : Ordinal.{w'}), Ordinal.natCast_lt_omega0 _⟩
    have hγβ : γ ≤ β := by
      change γ.1 ≤ ((2 * m : ℕ) : Ordinal.{w'}); rw [hm]; exact Nat.cast_le.mpr (by omega)
    refine (iInf₂_le β hγβ).trans ?_
    rw [mu_restrictLe_omegaAlternatingString β.2.out rfl, show (2 * m) % 2 = 0 by omega]
    exact le_rfl
  · refine le_iSup_of_le ⟨0, Ordinal.isSuccLimit_omega0.bot_lt⟩ (le_iInf₂ fun β _ ↦ ?_)
    obtain ⟨k, hk⟩ := Ordinal.lt_omega0.mp β.2.out
    rw [mu_restrictLe_omegaAlternatingString β.2.out hk]
    exact WithBotTop.coe_le_coe.mpr (Int.natCast_nonneg _)

private lemma support_one_nat_rat_subset (i : ℕ) :
    Function.support ((1 : Matrix ℕ ℕ ℚ) i) ⊆ ({i} : Finset ℕ) := fun _ hj ↦
  Finset.mem_coe.mpr (Finset.mem_singleton.mpr (by_contra fun hne ↦ hj (Matrix.one_apply_ne' hne)))

private lemma isRowThin_one_nat_rat : (1 : Matrix ℕ ℕ ℚ).IsRowThin :=
  (isRowThin_def _).mpr fun i ↦ ({i} : Finset ℕ).finite_toSet.subset (support_one_nat_rat_subset i)

private lemma eq_zero_of_thinMulVec_one_nat_rat {x : ℕ → ℚ}
    (hx : (1 : Matrix ℕ ℕ ℚ).thinMulVec x = 0) : x = 0 := by
  ext i; have hi := congr_fun hx i
  rwa [thinMulVec_eq_sum_of_support_subset x (support_one_nat_rat_subset i), Finset.sum_singleton,
    Matrix.one_apply_eq, one_mul] at hi

/-- Joint intended-domain non-vacuity witness for
`Papers.arxiv_2211_12917.exists_finset_mu_eq_card_sub_rank` on the infinite matrix
`(1 : Matrix ℕ ℕ ℚ)` and the transfinite limit-ordinal string
`Papers.arxiv_2211_12917.omegaAlternatingString` of length `ω`. -/
theorem omegaAlternatingString_exists_finset_mu_eq_card_sub_rank (I₀ : Finset ℕ) :
    let _ := Ordinal.omega0.{w'}
    ∃ (I' : Finset ℕ) (J' : Finset ℕ),
      I₀ ⊆ I' ∧
        ((1 : Matrix ℕ ℕ ℚ).submatrix (Subtype.val : I' → ℕ) (Subtype.val : J' → ℕ)).rank =
          I'.card := by
  have hbot_univ : BipartiteGraph.botRange omegaAlternatingString.{w'} = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun k ↦
      ⟨⟨((2 * k : ℕ) : Ordinal.{w'}), Ordinal.natCast_lt_omega0 (2 * k)⟩, by
        rw [omegaAlternatingString_natCast]
        simp [show (2 * k) % 2 = 0 by omega, Nat.mul_div_right _ (by omega : 0 < 2)]⟩
  have hfin : ∀ (β : Ordinal.{w'}) (hβ : β < Ordinal.omega0.{w'}),
      0 ≤ BipartiteGraph.mu (BipartiteGraph.restrictLe omegaAlternatingString.{w'} hβ.le) ∧
        BipartiteGraph.mu (BipartiteGraph.restrictLe omegaAlternatingString.{w'} hβ.le) ≠ ⊤ :=
    fun β hβ ↦ let ⟨n, hn⟩ := Ordinal.lt_omega0.mp hβ
    mu_restrictLe_omegaAlternatingString hβ hn ▸
      ⟨WithBotTop.coe_le_coe.mpr (Int.natCast_nonneg _), WithBotTop.coe_ne_top _⟩
  have hne_top : BipartiteGraph.mu omegaAlternatingString.{w'} ≠ ⊤ :=
    mu_omegaAlternatingString ▸ WithBotTop.coe_ne_top (0 : ℤ)
  obtain ⟨I', J', hsub, _, _, hEq⟩ := exists_finset_mu_eq_card_sub_rank isRowThin_one_nat_rat
    (fun _ ↦ eq_zero_of_thinMulVec_one_nat_rat) injective_omegaAlternatingString
    isSaturated_omegaAlternatingString hfin hne_top I₀ (hbot_univ ▸ Set.subset_univ _)
  rw [mu_omegaAlternatingString] at hEq
  have hdiff : (I'.card : ℤ) - (((1 : Matrix ℕ ℕ ℚ).submatrix
      (Subtype.val : I' → ℕ) (Subtype.val : J' → ℕ)).rank : ℤ) = 0 :=
    WithBotTop.coe_injective hEq.symm
  exact ⟨I', J', hsub, by omega⟩

end AlternatingLimitWitness

end Papers.arxiv_2211_12917
