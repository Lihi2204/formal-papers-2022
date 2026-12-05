module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Donagi, "Valid Widgets Contain Legal
   Subwidgets", arXiv:2208.03866 (v1), https://arxiv.org/abs/2208.03866, DOI:
   https://doi.org/10.1016/j.geomphys.2023.104766. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Papers.arxiv_2208_03866.Defs

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Main Theorems: Valid Widgets Contain Legal Subwidgets

Formalization of Rado's linear transversal theorem over arbitrary fields together with Theorem 1,
Corollary 1.1, and Corollary 1.2 from Nathan Donagi, *Valid Widgets Contain Legal Subwidgets*
(`arXiv:2208.03866`, Sections 1 and 3).

## Main declarations

* `Papers.arxiv_2208_03866.exists_linearIndependent_of_forall_finrank_le`: Rado's transversal
  theorem for finite families of finite subsets in a vector space over an arbitrary field `K`.
* `Papers.arxiv_2208_03866.valid_exists_legal_subwidget`,
  `Papers.arxiv_2208_03866.valid_exists_legal_subwidget_fin`,
  `Papers.arxiv_2208_03866.valid_exists_legal_subwidget_of_fintype`: Theorem 1 — every valid
  widget of `n` pairs (or any `Fintype` index set) contains a legal subwidget of strictly fewer
  pairs.
* `Papers.arxiv_2208_03866.isLegal_of_exists_legal_subwidget`,
  `Papers.arxiv_2208_03866.isValid_iff_isFull_and_exists_legal_subwidget`: Corollary 1.1 —
  a widget is valid if and only if it is full and contains a legal subwidget.
* `Papers.arxiv_2208_03866.valid_exists_legal_not_full_subwidget`,
  `Papers.arxiv_2208_03866.valid_exists_legal_not_full_subwidget_fin`,
  `Papers.arxiv_2208_03866.valid_exists_legal_not_full_subwidget_of_finrank_eq`,
  `Papers.arxiv_2208_03866.valid_exists_legal_not_full_subwidget_of_fintype`: Corollary 1.2,
  its ambient-dimension-`n` specialization from Section 1, and its arbitrary-`Fintype`
  generalization — every valid widget contains a subwidget that is legal but not full.

## Source correspondence

* `main.tex`, Section 1 (`\section{Introduction}`, line 18):
  special case of Corollary 1.2 when the ambient dimension is `n`.
* `main.tex`, Section 3 (`\section{Results}`, lines 54–56):
  Theorem 1 (`\begin{theorem}`): every valid widget contains a legal subwidget.
* `main.tex`, Section 3 (`\section{Results}`, lines 58–64):
  Corollary 1.1 (`\begin{corollary}`): a widget is valid iff it is full and contains a legal
  subwidget.
* `main.tex`, Section 3 (`\section{Results}`, lines 66–75):
  Corollary 1.2: every valid widget contains a subwidget which is legal but not full.
-/

@[expose] public section

namespace Papers.arxiv_2208_03866

section RadoTransversal

variable (K : Type*) [Field K] {V : Type*} [AddCommGroup V] [Module K V]

/-- Rado's linear transversal theorem over an arbitrary field `K`: if `S : ι → Finset V` is a
finite family of finite sets of vectors such that every nonempty subfamily `I` spans a subspace of
dimension at least `I.card`, then there exists a linearly independent transversal `f : ι → V` with
`f i ∈ S i` for every `i`. -/
theorem exists_linearIndependent_of_forall_finrank_le {ι : Type*} [Finite ι]
    (S : ι → Finset V)
    (hRado : ∀ I : Finset ι, I.Nonempty →
      I.card ≤ Module.finrank K (Submodule.span K (⋃ i ∈ I, (S i : Set V)))) :
    ∃ f : ι → V, (∀ i, f i ∈ S i) ∧ LinearIndependent K f := by
  classical
  let _ := Fintype.ofFinite ι
  have hind : ∀ (m : ℕ) (S : ι → Finset V),
      (∑ i : ι, (S i).card) = m →
      (∀ I : Finset ι, I.Nonempty →
        I.card ≤ Module.finrank K (Submodule.span K (⋃ i ∈ I, (S i : Set V)))) →
      ∃ f : ι → V, (∀ i, f i ∈ S i) ∧ LinearIndependent K f := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro S hm hRado
      have hne_all : ∀ i : ι, (S i).Nonempty := by
        intro i
        have h1 := hRado {i} (Finset.singleton_nonempty i)
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hunion_empty : (⋃ i_1 ∈ ({i} : Finset ι), (S i_1 : Set V)) = ∅ := by
          ext x
          simp [hemp]
        rw [hunion_empty, Submodule.span_empty, finrank_bot, Finset.card_singleton] at h1
        omega
      by_cases hle1 : ∀ i : ι, (S i).card ≤ 1
      · have hex1 : ∀ i : ι, ∃ v : V, S i = {v} := by
          intro i
          have hcard1 : (S i).card = 1 :=
            le_antisymm (hle1 i) (Finset.card_pos.mpr (hne_all i))
          exact Finset.card_eq_one.mp hcard1
        choose f hf using hex1
        refine ⟨f, fun i ↦ by simp [hf i], ?_⟩
        rw [linearIndependent_iff_card_le_finrank_span]
        rcases isEmpty_or_nonempty ι with hemp | hne
        · simp
        · have huniv : (⋃ i ∈ (Finset.univ : Finset ι), (S i : Set V)) = Set.range f := by
            ext x
            simp [hf]
          have h1 := hRado Finset.univ Finset.univ_nonempty
          rw [huniv] at h1
          exact h1
      · push Not at hle1
        rcases hle1 with ⟨i₀, hi₀_gt⟩
        rcases hne_all i₀ with ⟨a, ha⟩
        let S₁ : ι → Finset V := Function.update S i₀ ((S i₀).erase a)
        let S₂ : ι → Finset V := Function.update S i₀ {a}
        have hS₁_sub : ∀ i, S₁ i ⊆ S i := by
          intro i
          by_cases hii₀ : i = i₀
          · subst hii₀; simp [S₁, Finset.erase_subset]
          · simp [S₁, hii₀]
        have hS₂_sub : ∀ i, S₂ i ⊆ S i := by
          intro i
          by_cases hii₀ : i = i₀
          · subst hii₀; simp [S₂, ha]
          · simp [S₂, hii₀]
        have hS₁_sum : (∑ i : ι, (S₁ i).card) < m := by
          rw [← hm]
          refine Finset.sum_lt_sum (fun i _ ↦ Finset.card_le_card (hS₁_sub i))
            ⟨i₀, Finset.mem_univ i₀, ?_⟩
          simp only [S₁, Function.update_self, Finset.card_erase_of_mem ha]
          omega
        have hS₂_sum : (∑ i : ι, (S₂ i).card) < m := by
          rw [← hm]
          refine Finset.sum_lt_sum (fun i _ ↦ Finset.card_le_card (hS₂_sub i))
            ⟨i₀, Finset.mem_univ i₀, ?_⟩
          simp only [S₂, Function.update_self, Finset.card_singleton]
          omega
        by_cases hR₁ : ∀ I : Finset ι, I.Nonempty →
            I.card ≤ Module.finrank K (Submodule.span K (⋃ i ∈ I, (S₁ i : Set V)))
        · rcases ih _ hS₁_sum S₁ rfl hR₁ with ⟨f, hf_mem, hf_ind⟩
          exact ⟨f, fun i ↦ hS₁_sub i (hf_mem i), hf_ind⟩
        · by_cases hR₂ : ∀ I : Finset ι, I.Nonempty →
              I.card ≤ Module.finrank K (Submodule.span K (⋃ i ∈ I, (S₂ i : Set V)))
          · rcases ih _ hS₂_sum S₂ rfl hR₂ with ⟨f, hf_mem, hf_ind⟩
            exact ⟨f, fun i ↦ hS₂_sub i (hf_mem i), hf_ind⟩
          · push Not at hR₁ hR₂
            rcases hR₁ with ⟨I₁, hI₁_ne, hI₁_lt⟩
            rcases hR₂ with ⟨I₂, hI₂_ne, hI₂_lt⟩
            have hi₀_I₁ : i₀ ∈ I₁ := by
              by_contra hnot
              have heq : (⋃ i ∈ I₁, (S₁ i : Set V)) = (⋃ i ∈ I₁, (S i : Set V)) := by
                refine Set.iUnion₂_congr fun i hi ↦ ?_
                have hii₀ : i ≠ i₀ := fun h ↦ hnot (h ▸ hi)
                simp [S₁, hii₀]
              have hge := hRado I₁ hI₁_ne
              rw [← heq] at hge
              omega
            have hi₀_I₂ : i₀ ∈ I₂ := by
              by_contra hnot
              have heq : (⋃ i ∈ I₂, (S₂ i : Set V)) = (⋃ i ∈ I₂, (S i : Set V)) := by
                refine Set.iUnion₂_congr fun i hi ↦ ?_
                have hii₀ : i ≠ i₀ := fun h ↦ hnot (h ▸ hi)
                simp [S₂, hii₀]
              have hge := hRado I₂ hI₂_ne
              rw [← heq] at hge
              omega
            set A : Submodule K V := Submodule.span K (⋃ i ∈ I₁, (S₁ i : Set V))
            set B : Submodule K V := Submodule.span K (⋃ i ∈ I₂, (S₂ i : Set V))
            have _ : FiniteDimensional K A :=
              FiniteDimensional.span_of_finite K (Set.toFinite _)
            have _ : FiniteDimensional K B :=
              FiniteDimensional.span_of_finite K (Set.toFinite _)
            have hsup_sub :
                (⋃ i ∈ I₁ ∪ I₂, (S i : Set V)) ⊆ SetLike.coe (A ⊔ B) := by
              rintro x hx
              simp only [Set.mem_iUnion, Finset.mem_coe, Finset.mem_union] at hx
              rcases hx with ⟨i, hi | hi, hxi⟩
              · by_cases hii₀ : i = i₀
                · subst hii₀
                  by_cases hxa : x = a
                  · subst hxa
                    refine Submodule.mem_sup_right (Submodule.subset_span ?_)
                    refine Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hi₀_I₂, ?_⟩⟩
                    simp [S₂]
                  · refine Submodule.mem_sup_left (Submodule.subset_span ?_)
                    refine Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hi, ?_⟩⟩
                    simp [S₁, hxi, hxa]
                · refine Submodule.mem_sup_left (Submodule.subset_span ?_)
                  refine Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hi, ?_⟩⟩
                  simp [S₁, hii₀, hxi]
              · by_cases hii₀ : i = i₀
                · subst hii₀
                  by_cases hxa : x = a
                  · subst hxa
                    refine Submodule.mem_sup_right (Submodule.subset_span ?_)
                    refine Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hi, ?_⟩⟩
                    simp [S₂]
                  · refine Submodule.mem_sup_left (Submodule.subset_span ?_)
                    refine Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hi₀_I₁, ?_⟩⟩
                    simp [S₁, hxi, hxa]
                · refine Submodule.mem_sup_right (Submodule.subset_span ?_)
                  refine Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hi, ?_⟩⟩
                  simp [S₂, hii₀, hxi]
            have hsup_ge :
                (I₁ ∪ I₂).card ≤ Module.finrank K (A ⊔ B : Submodule K V) := by
              have hne_u : (I₁ ∪ I₂).Nonempty := ⟨i₀, Finset.mem_union_left _ hi₀_I₁⟩
              have h1 := hRado (I₁ ∪ I₂) hne_u
              have h2 := Submodule.finrank_mono (R := K) (Submodule.span_le.mpr hsup_sub)
              exact le_trans h1 h2
            have hinter_le :
                (I₁ ∩ I₂).card ≤ Module.finrank K (A ⊓ B : Submodule K V) + 1 := by
              let I' := (I₁ ∩ I₂).erase i₀
              have hi₀_int : i₀ ∈ I₁ ∩ I₂ := Finset.mem_inter.mpr ⟨hi₀_I₁, hi₀_I₂⟩
              have hcard_eq : (I₁ ∩ I₂).card = I'.card + 1 := by
                have := Finset.card_erase_add_one hi₀_int
                simpa [I'] using this.symm
              rw [hcard_eq]
              refine Nat.add_le_add_right ?_ 1
              rcases I'.eq_empty_or_nonempty with hemp | hne'
              · simp [hemp]
              · have hsub_ab :
                    (⋃ i ∈ I', (S i : Set V)) ⊆ SetLike.coe (A ⊓ B) := by
                  rintro x hx
                  simp only [Set.mem_iUnion, Finset.mem_coe, I', Finset.mem_erase,
                    Finset.mem_inter] at hx
                  rcases hx with ⟨i, ⟨hii₀, hi1, hi2⟩, hxi⟩
                  refine Submodule.mem_inf.mpr ⟨Submodule.subset_span ?_, Submodule.subset_span ?_⟩
                  · refine Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hi1, ?_⟩⟩
                    simp [S₁, hii₀, hxi]
                  · refine Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hi2, ?_⟩⟩
                    simp [S₂, hii₀, hxi]
                exact le_trans (hRado I' hne')
                  (Submodule.finrank_mono (R := K) (Submodule.span_le.mpr hsub_ab))
            have hdim_sum := Submodule.finrank_sup_add_finrank_inf_eq A B
            have hcard_sum := Finset.card_union_add_card_inter I₁ I₂
            omega
  exact hind _ S rfl hRado

end RadoTransversal

section MainResults

variable (K : Type*) [Field K] {V : Type*} [AddCommGroup V] [Module K V]

/-- **Theorem 1** (`arXiv:2208.03866`, Section 3): every valid widget of `n` pairs contains a
legal subwidget of `k < n` pairs. -/
theorem valid_exists_legal_subwidget {n : ℕ} {w : Fin n → V × V} (hw : IsValid K w) :
    ∃ (s : Finset (Fin n)), s.card < n ∧ IsLegal K (subwidget w s) := by
  classical
  by_contra hno
  push Not at hno
  let S : Fin n → Finset V := fun i ↦ {(w i).1, (w i).2}
  have hRado : ∀ I : Finset (Fin n), I.Nonempty →
      I.card ≤ Module.finrank K (Submodule.span K (⋃ i ∈ I, (S i : Set V))) := by
    intro I _
    by_cases hI : I = Finset.univ
    · subst hI
      have huniv : (⋃ i ∈ (Finset.univ : Finset (Fin n)), (S i : Set V)) = points w := by
        ext x
        simp [S, mem_points_iff]
      have hfull := hw.isFull
      rw [isFull_def, Fintype.card_fin] at hfull
      rw [huniv, Finset.card_univ, Fintype.card_fin]
      exact hfull
    · have hlt : I.card < n := by
        simpa using Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hI)
      have hnot_leg := hno I hlt
      rw [isLegal_iff_forall_fullSection] at hnot_leg
      push Not at hnot_leg
      rcases hnot_leg with ⟨ε, hε⟩
      have hsub : fullSectionSet (subwidget w I) ε ⊆ ⋃ i ∈ I, (S i : Set V) := by
        rintro _ ⟨r, rfl⟩
        simp only [Set.mem_iUnion, Finset.mem_coe, S, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨r.1, r.2, signPoint_mem_pair (w r.1) (ε r)⟩
      have _ : FiniteDimensional K (Submodule.span K (⋃ i ∈ I, (S i : Set V))) :=
        FiniteDimensional.span_of_finite K (Set.toFinite _)
      have hmono := Submodule.finrank_mono (R := K) (Submodule.span_mono hsub)
      simp only [Fintype.card_coe] at hε
      omega
  rcases exists_linearIndependent_of_forall_finrank_le K S hRado with ⟨f, hf_mem, hf_ind⟩
  let ε : Fin n → Bool := fun i ↦ decide (f i = (w i).1)
  have hsec_eq : fullSectionSet w ε = Set.range f := by
    ext x
    simp only [mem_fullSectionSet_iff, Set.mem_range]
    constructor
    · rintro ⟨i, rfl⟩
      have hfi : f i = (w i).1 ∨ f i = (w i).2 := by
        simpa [S] using hf_mem i
      exact ⟨i, (signPoint_decide_eq_of_mem_pair hfi).symm⟩
    · rintro ⟨i, rfl⟩
      have hfi : f i = (w i).1 ∨ f i = (w i).2 := by
        simpa [S] using hf_mem i
      exact ⟨i, signPoint_decide_eq_of_mem_pair hfi⟩
  have hcard_le := (linearIndependent_iff_card_le_finrank_span.mp hf_ind)
  rw [Set.finrank, ← hsec_eq, Fintype.card_fin] at hcard_le
  have hleg := hw.isLegal (fullSectionSet w ε) (isSection_fullSectionSet w ε)
  simp only [Fintype.card_fin] at hleg
  omega

/-- Reindexed form of Theorem 1: every valid widget of `n` pairs contains a legal subwidget
indexed by `Fin k` for some `k < n`. -/
theorem valid_exists_legal_subwidget_fin {n : ℕ} {w : Fin n → V × V} (hw : IsValid K w) :
    ∃ (k : ℕ) (_ : k < n) (s : Finset (Fin n)) (hk : s.card = k),
      IsLegal K (subwidgetFin w s hk) := by
  rcases valid_exists_legal_subwidget K hw with ⟨s, hs_lt, hs_leg⟩
  exact ⟨s.card, hs_lt, s, rfl, (isLegal_subwidgetFin_iff K w s rfl).mpr hs_leg⟩

/-- Sufficiency direction of Corollary 1.1 (`arXiv:2208.03866`, Section 3, line 64): if a widget
contains a legal subwidget, then the widget itself is legal. -/
theorem isLegal_of_exists_legal_subwidget {n : ℕ} {w : Fin n → V × V}
    (hex : ∃ (s : Finset (Fin n)), s.card < n ∧ IsLegal K (subwidget w s)) :
    IsLegal K w := by
  classical
  rcases hex with ⟨s, hs_lt, hs_leg⟩
  rw [isLegal_iff_forall_fullSection] at hs_leg ⊢
  intro ε
  let S_sub : Set V := fullSectionSet (subwidget w s) (fun i ↦ ε i.1)
  let T_ext : Finset V := (Finset.univ \ s).image (fun i ↦ signPoint (w i) (ε i))
  have hspan_le : Submodule.span K (fullSectionSet w ε) ≤
      Submodule.span K S_sub ⊔ Submodule.span K (T_ext : Set V) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    by_cases his : i ∈ s
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨⟨i, his⟩, rfl⟩)
    · refine Submodule.mem_sup_right (Submodule.subset_span ?_)
      simp only [T_ext, Finset.coe_image, Finset.coe_sdiff, Finset.coe_univ, Set.mem_image,
        Set.mem_sdiff, Set.mem_univ, Finset.mem_coe, true_and]
      exact ⟨i, his, rfl⟩
  have _ : FiniteDimensional K (Submodule.span K S_sub) :=
    FiniteDimensional.span_of_finite K (finite_fullSectionSet _ _)
  have _ : FiniteDimensional K (Submodule.span K (T_ext : Set V)) :=
    FiniteDimensional.span_of_finite K (Finset.finite_toSet _)
  have hmono := Submodule.finrank_mono hspan_le
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq
    (Submodule.span K S_sub) (Submodule.span K (T_ext : Set V))
  have hText_le : Module.finrank K (Submodule.span K (T_ext : Set V)) + s.card ≤ n := by
    have h1 : Module.finrank K (Submodule.span K (T_ext : Set V)) ≤ n - s.card := by
      calc Module.finrank K (Submodule.span K (T_ext : Set V))
          ≤ (T_ext : Set V).toFinset.card := finrank_span_le_card _
        _ = T_ext.card := by simp
        _ ≤ (Finset.univ \ s).card := Finset.card_image_le
        _ = n - s.card := by
            rw [Finset.card_sdiff]
            simp
    omega
  have hs_dim : Module.finrank K (Submodule.span K S_sub) + 1 ≤ s.card := by
    simpa [S_sub, Fintype.card_coe] using hs_leg (fun i ↦ ε i.1)
  simp only [Fintype.card_fin]
  linarith [hmono, hdim, hText_le, hs_dim]

/-- **Corollary 1.1** (`arXiv:2208.03866`, Section 3): a widget is valid if and only if it is
full and contains a legal subwidget. -/
theorem isValid_iff_isFull_and_exists_legal_subwidget {n : ℕ} {w : Fin n → V × V} :
    IsValid K w ↔
      IsFull K w ∧ ∃ (s : Finset (Fin n)), s.card < n ∧ IsLegal K (subwidget w s) := by
  constructor
  · intro hw
    exact ⟨hw.isFull, valid_exists_legal_subwidget K hw⟩
  · rintro ⟨hfull, hex⟩
    exact ⟨isLegal_of_exists_legal_subwidget K hex, hfull⟩

/-- **Corollary 1.2** (`arXiv:2208.03866`, Section 3): every valid widget
contains a subwidget which is legal but not full. -/
theorem valid_exists_legal_not_full_subwidget {n : ℕ} {w : Fin n → V × V} (hw : IsValid K w) :
    ∃ (s : Finset (Fin n)),
      s.card < n ∧ IsLegal K (subwidget w s) ∧ ¬ IsFull K (subwidget w s) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases valid_exists_legal_subwidget K hw with ⟨s, hs_lt, hs_leg⟩
    by_cases hs_full : IsFull K (subwidget w s)
    · have hs_valid : IsValid K (subwidgetFin w s rfl) :=
        ⟨(isLegal_subwidgetFin_iff K w s rfl).mpr hs_leg,
          (isFull_subwidgetFin_iff K w s rfl).mpr hs_full⟩
      rcases ih s.card hs_lt hs_valid with ⟨t, ht_lt, ht_leg, ht_nfull⟩
      let emb : Fin s.card ↪ Fin n :=
        ⟨fun i ↦ (s.orderIsoOfFin rfl i).1,
          Subtype.val_injective.comp (s.orderIsoOfFin rfl).injective⟩
      let t' : Finset (Fin n) := t.map emb
      have ht'_card : t'.card = t.card := Finset.card_map emb
      have heq_equiv : ∃ e : t ≃ t',
          subwidget (subwidgetFin w s rfl) t = (subwidget w t') ∘ e := by
        refine ⟨⟨fun i ↦ ⟨emb i.1, Finset.mem_map_of_mem emb i.2⟩,
          fun j ↦ ⟨(Finset.mem_map.mp j.2).choose, (Finset.mem_map.mp j.2).choose_spec.1⟩,
          ?_, ?_⟩, ?_⟩
        · intro i
          apply Subtype.ext
          dsimp only
          exact emb.injective (Finset.mem_map.mp (Finset.mem_map_of_mem emb i.2)).choose_spec.2
        · intro j
          apply Subtype.ext
          dsimp only
          exact (Finset.mem_map.mp j.2).choose_spec.2
        · ext i : 1
          rfl
      rcases heq_equiv with ⟨e, he⟩
      rw [he, isLegal_comp_equiv_iff] at ht_leg
      rw [he, isFull_comp_equiv_iff] at ht_nfull
      exact ⟨t', by omega, ht_leg, ht_nfull⟩
    · exact ⟨s, hs_lt, hs_leg, hs_full⟩

/-- Reindexed form of Corollary 1.2: every valid widget of `n` pairs contains a legal, non-full
subwidget indexed by `Fin k` for some `k < n`. -/
theorem valid_exists_legal_not_full_subwidget_fin {n : ℕ} {w : Fin n → V × V}
    (hw : IsValid K w) :
    ∃ (k : ℕ) (_ : k < n) (s : Finset (Fin n)) (hk : s.card = k),
      IsLegal K (subwidgetFin w s hk) ∧ ¬ IsFull K (subwidgetFin w s hk) := by
  rcases valid_exists_legal_not_full_subwidget K hw with ⟨s, hs_lt, hs_leg, hs_nfull⟩
  exact ⟨s.card, hs_lt, s, rfl,
    (isLegal_subwidgetFin_iff K w s rfl).mpr hs_leg,
    fun h ↦ hs_nfull ((isFull_subwidgetFin_iff K w s rfl).mp h)⟩

/-- Ambient-dimension-`n` specialization of Corollary 1.2 (`arXiv:2208.03866`, Section 1, line 18,
conjectured in `\cite{DO22}`): when `Module.finrank K V = n`, every legal widget whose points
span `V` contains a legal subwidget whose points do not span a subspace of dimension `k`. -/
theorem valid_exists_legal_not_full_subwidget_of_finrank_eq {n : ℕ}
    (hdim : Module.finrank K V = n) {w : Fin n → V × V}
    (hleg : IsLegal K w) (hspan : Submodule.span K (points w) = ⊤) :
    ∃ (s : Finset (Fin n)),
      s.card < n ∧ IsLegal K (subwidget w s) ∧ ¬ IsFull K (subwidget w s) := by
  have hfull : IsFull K w := by
    rw [isFull_def, hspan, finrank_top, hdim, Fintype.card_fin]
  exact valid_exists_legal_not_full_subwidget K ⟨hleg, hfull⟩

omit [AddCommGroup V] in
private lemma exists_equiv_subwidget_map_symm {ι : Type*} [Fintype ι] (w : Widget ι V)
    (e : ι ≃ Fin (Fintype.card ι)) (s : Finset (Fin (Fintype.card ι))) :
    ∃ eSub : s ≃ s.map e.symm.toEmbedding,
      subwidget (w ∘ e.symm) s = (subwidget w (s.map e.symm.toEmbedding)) ∘ eSub := by
  let emb := e.symm.toEmbedding
  refine ⟨⟨fun i ↦ ⟨emb i.1, Finset.mem_map_of_mem emb i.2⟩,
    fun j ↦ ⟨(Finset.mem_map.mp j.2).choose, (Finset.mem_map.mp j.2).choose_spec.1⟩,
    ?_, ?_⟩, ?_⟩
  · intro i
    apply Subtype.ext
    dsimp only
    exact emb.injective (Finset.mem_map.mp (Finset.mem_map_of_mem emb i.2)).choose_spec.2
  · intro j
    apply Subtype.ext
    dsimp only
    exact (Finset.mem_map.mp j.2).choose_spec.2
  · ext i : 1
    rfl

/-- Arbitrary-`Fintype` form of Theorem 1: every valid widget indexed by a finite type `ι`
contains a legal subwidget of strictly fewer than `Fintype.card ι` pairs. -/
theorem valid_exists_legal_subwidget_of_fintype {ι : Type*} [Fintype ι] {w : Widget ι V}
    (hw : IsValid K w) :
    ∃ (s : Finset ι), s.card < Fintype.card ι ∧ IsLegal K (subwidget w s) := by
  let e := Fintype.equivFin ι
  have hw' : IsValid K (w ∘ e.symm) :=
    ⟨(isLegal_comp_equiv_iff K w e.symm).mpr hw.isLegal,
      (isFull_comp_equiv_iff K w e.symm).mpr hw.isFull⟩
  rcases valid_exists_legal_subwidget K hw' with ⟨s, hs_lt, hs_leg⟩
  rcases exists_equiv_subwidget_map_symm w e s with ⟨eSub, he⟩
  rw [he, isLegal_comp_equiv_iff] at hs_leg
  exact ⟨s.map e.symm.toEmbedding, by simpa using hs_lt, hs_leg⟩

/-- Arbitrary-`Fintype` form of Corollary 1.2: every valid widget indexed by a finite type `ι`
contains a subwidget of strictly fewer than `Fintype.card ι` pairs that is legal but not
full. -/
theorem valid_exists_legal_not_full_subwidget_of_fintype {ι : Type*} [Fintype ι]
    {w : Widget ι V} (hw : IsValid K w) :
    ∃ (s : Finset ι),
      s.card < Fintype.card ι ∧ IsLegal K (subwidget w s) ∧ ¬ IsFull K (subwidget w s) := by
  let e := Fintype.equivFin ι
  have hw' : IsValid K (w ∘ e.symm) :=
    ⟨(isLegal_comp_equiv_iff K w e.symm).mpr hw.isLegal,
      (isFull_comp_equiv_iff K w e.symm).mpr hw.isFull⟩
  rcases valid_exists_legal_not_full_subwidget K hw' with ⟨s, hs_lt, hs_leg, hs_nfull⟩
  rcases exists_equiv_subwidget_map_symm w e s with ⟨eSub, he⟩
  rw [he, isLegal_comp_equiv_iff] at hs_leg
  rw [he, isFull_comp_equiv_iff] at hs_nfull
  exact ⟨s.map e.symm.toEmbedding, by simpa using hs_lt, hs_leg, hs_nfull⟩

end MainResults

end Papers.arxiv_2208_03866
