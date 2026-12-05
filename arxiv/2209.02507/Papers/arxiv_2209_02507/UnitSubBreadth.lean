module

public import Papers.arxiv_2209_02507.Defs
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Maximal Abelian Ideals of Unit Relative Breadth in Nilpotent Lie Superalgebras

Formalization of the second half of Section 3 of A. Shamsaki, P. Niroomand, and M. Ladra,
*On the nilpotent Lie superalgebras of small superbreadth* (`arXiv:2209.02507`), analyzing
finite-dimensional nilpotent Lie superalgebras `(L, ℒ)` of superbreadth `2` together with a
maximal abelian graded ideal `A` of relative breadth `1` or `2`.

## Main declarations

- `Papers.«arxiv-2209.02507».pro3_9_i`, `Papers.«arxiv-2209.02507».pro3_9_ii`:
  Proposition 3.9 (`b(L) = (2, 0)`, `b_A(L) = (1, 0)`, `C_L(A)` non-abelian,
  `dim (L / C_L(A)) = 1`).
- `Papers.«arxiv-2209.02507».pro3_99_i`, `Papers.«arxiv-2209.02507».pro3_99_ii`:
  Proposition 3.10 (`b(L) = (1, 1)`, `b_A(L) = (r, s)` with `r + s = 1`, `C_L(A)` non-abelian,
  `dim (L / C_L(A)) = 1`).
- `Papers.«arxiv-2209.02507».lem3_15`:
  Lemma 3.15 (`b(L) = b_A(L) = (r, s)` with `r + s = 2` implies `dim [C_L(A), L] = (r, s)`).
- `Papers.«arxiv-2209.02507».pr3_16`:
  Proposition 3.16 (`b(L) = b_A(L) = (r, s)` with `r + s = 2` implies `dim [L, L] = (r, s)`).

## Source correspondence

- `main.tex` (`arXiv:2209.02507`, lines 489–560, 691–755):
  Propositions `\label{pro3.9}`, `\label{pro3.99}`, Lemma `\label{lem3.15}`, and Proposition
  `\label{pr3.16}`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2209_02507

open LieSuperalgebra hiding Module Subalgebra
open Superalgebra
open scoped LieSuperalgebra

section LinearHelpers

variable {K L : Type*} [Field K] [AddCommGroup L] [Module K L]

private lemma finrank_quotient_eq_add_of_le [Module.Finite K L]
    {I J : Submodule K L} (hIJ : I ≤ J) :
    Module.finrank K (L ⧸ I) =
      Module.finrank K (L ⧸ J) + Module.finrank K (↥J ⧸ I.comap J.subtype) := by
  let f : ↥J →ₗ[K] (L ⧸ I) := I.mkQ.domRestrict J
  have hker : LinearMap.ker f = I.comap J.subtype := by
    ext x
    simp [f, Submodule.Quotient.mk_eq_zero]
  have hrange : LinearMap.range f = J.map I.mkQ := by
    ext q
    simp [f]
  have hdim1 : Module.finrank K (↥J ⧸ I.comap J.subtype) = Module.finrank K ↥(J.map I.mkQ) := by
    rw [← hker, ← hrange]
    exact f.quotKerEquivRange.finrank_eq
  have hdim2 : Module.finrank K (L ⧸ I) =
      Module.finrank K ((L ⧸ I) ⧸ J.map I.mkQ) + Module.finrank K ↥(J.map I.mkQ) :=
    (Submodule.finrank_quotient_add_finrank (J.map I.mkQ)).symm
  have hdim3 : Module.finrank K ((L ⧸ I) ⧸ J.map I.mkQ) = Module.finrank K (L ⧸ J) :=
    (Submodule.quotientQuotientEquivQuotient I J hIJ).finrank_eq
  omega

private lemma span_singleton_eq_top_of_finrank_eq_one {V : Type*} [AddCommGroup V] [Module K V]
    [Module.Finite K V] (hV : Module.finrank K V = 1) {v : V} (hv : v ≠ 0) :
    (K ∙ v) = ⊤ :=
  Submodule.eq_top_of_finrank_eq ((finrank_span_singleton hv).trans hV.symm)

private lemma exists_mem_sdiff_of_finrank_quotient_pos
    {I : Submodule K L} (hpos : 0 < Module.finrank K (L ⧸ I)) :
    ∃ u : L, u ∉ I := by
  by_contra hall
  push Not at hall
  have htop : I = ⊤ := eq_top_iff.mpr fun x _ ↦ hall x
  have hsub : Subsingleton (L ⧸ I) := by
    rw [htop]
    infer_instance
  have hzero : Module.finrank K (L ⧸ I) = 0 := Module.finrank_zero_of_subsingleton
  omega

private lemma inf_span_singleton_eq_bot_of_not_mem (S : Submodule K L) {v : L} (hv : v ∉ S) :
    S ⊓ (K ∙ v) = ⊥ := by
  rw [eq_bot_iff]
  intro w ⟨hwS, hwv⟩
  rcases Submodule.mem_span_singleton.mp hwv with ⟨c, rfl⟩
  by_cases hc : c = 0
  · simp [hc]
  · exfalso
    exact hv (by simpa [hc] using S.smul_mem c⁻¹ hwS)

private lemma finrank_sup_span_singleton_of_not_mem [Module.Finite K L]
    (S : Submodule K L) {v : L} (hv : v ∉ S) :
    Module.finrank K ↥(S ⊔ (K ∙ v)) = Module.finrank K ↥S + 1 := by
  have hv0 : v ≠ 0 := fun h ↦ hv (h ▸ S.zero_mem)
  have h := Submodule.finrank_sup_add_finrank_inf_eq S (K ∙ v)
  rw [inf_span_singleton_eq_bot_of_not_mem S hv, finrank_bot, add_zero,
    finrank_span_singleton hv0] at h
  exact h

private lemma sup_span_singleton_eq_of_mem_of_not_mem (S : Submodule K L) {v w : L}
    (hw_mem : w ∈ S ⊔ (K ∙ v)) (hw_not : w ∉ S) :
    S ⊔ (K ∙ w) = S ⊔ (K ∙ v) := by
  refine le_antisymm (sup_le le_sup_left ((Submodule.span_singleton_le_iff_mem _ _).mpr hw_mem)) ?_
  refine sup_le le_sup_left ((Submodule.span_singleton_le_iff_mem _ _).mpr ?_)
  rcases Submodule.mem_sup.mp hw_mem with ⟨s, hs, y, hy, rfl⟩
  rcases Submodule.mem_span_singleton.mp hy with ⟨c, rfl⟩
  have hc : c ≠ 0 := fun hc0 ↦ hw_not (by simpa [hc0] using hs)
  have hmem : c⁻¹ • ((s + c • v) - s) ∈ S ⊔ (K ∙ (s + c • v)) :=
    (S ⊔ (K ∙ (s + c • v))).smul_mem c⁻¹
      ((S ⊔ (K ∙ (s + c • v))).sub_mem
        (Submodule.mem_sup_right (Submodule.mem_span_singleton_self (s + c • v)))
        (Submodule.mem_sup_left hs))
  have heq : c⁻¹ • ((s + c • v) - s) = v := by
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hc, one_smul]
  rwa [heq] at hmem

private lemma exists_one_or_two_not_mem (S : Submodule K L) {u v : L} (hv : v ∉ S) :
    (u + v ∉ S) ∨ (u + (2 : K) • v ∉ S) := by
  by_contra hboth
  push Not at hboth
  have hsub : (u + (2 : K) • v) - (u + v) ∈ S := S.sub_mem hboth.2 hboth.1
  have heq : (u + (2 : K) • v) - (u + v) = v := by
    rw [two_smul]
    abel
  rw [heq] at hsub
  exact hv hsub

private lemma exists_one_or_neg_one_not_mem [NeZero (2 : K)] (S : Submodule K L) {u v : L}
    (hv : v ∉ S) : (u + v ∉ S) ∨ (u - v ∉ S) := by
  by_contra hboth
  push Not at hboth
  have hsub : (u + v) - (u - v) ∈ S := S.sub_mem hboth.1 hboth.2
  have heq : (u + v) - (u - v) = (2 : K) • v := by
    rw [two_smul]
    abel
  rw [heq] at hsub
  have hv' : v ∈ S := by
    simpa [NeZero.ne (2 : K)] using S.smul_mem (2 : K)⁻¹ hsub
  exact hv hv'

end LinearHelpers

section GradingHelpers

variable {K L : Type*} [Field K] [AddCommGroup L] [Module K L]
variable (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ]

private lemma exists_homogeneous_mem_sdiff {I : Submodule K L} {u : L} (hu : u ∉ I) :
    ∃ (i : ZMod 2) (u' : L), u' ∈ ℒ i ∧ u' ∉ I := by
  by_cases h0 : proj ℒ 0 u ∈ I
  · exact ⟨1, proj ℒ 1 u, proj_mem ℒ 1 u, fun h1 ↦
      hu (by rw [← proj_zero_add_proj_one ℒ u]; exact I.add_mem h0 h1)⟩
  · exact ⟨0, proj ℒ 0 u, proj_mem ℒ 0 u, h0⟩

end GradingHelpers

section BreadthHelpers

variable {K L : Type*} [Field K] [AddCommGroup L] [Module K L]
variable (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ]

private lemma two_le_elemBreadth_of_mem_range [Module.Finite K L] {x u v : L}
    (hu : u ∈ LinearMap.range (ad ℒ x)) (hv : v ∈ LinearMap.range (ad ℒ x))
    (hu0 : u ≠ 0) (hv_not : v ∉ (K ∙ u)) : 2 ≤ elemBreadth ℒ x := by
  have hle : (K ∙ u) ⊔ (K ∙ v) ≤ LinearMap.range (ad ℒ x) :=
    sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hu)
      ((Submodule.span_singleton_le_iff_mem _ _).mpr hv)
  have hdim := finrank_sup_span_singleton_of_not_mem (K ∙ u) hv_not
  rw [finrank_span_singleton hu0] at hdim
  rw [elemBreadth_def]
  have hmono := Submodule.finrank_mono hle
  omega

private lemma three_le_elemBreadth_of_mem_range [Module.Finite K L] {x u v w : L}
    (hu : u ∈ LinearMap.range (ad ℒ x)) (hv : v ∈ LinearMap.range (ad ℒ x))
    (hw : w ∈ LinearMap.range (ad ℒ x)) (hu0 : u ≠ 0) (hv_not : v ∉ (K ∙ u))
    (hw_not : w ∉ (K ∙ u) ⊔ (K ∙ v)) : 3 ≤ elemBreadth ℒ x := by
  have hle : ((K ∙ u) ⊔ (K ∙ v)) ⊔ (K ∙ w) ≤ LinearMap.range (ad ℒ x) :=
    sup_le (sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hu)
      ((Submodule.span_singleton_le_iff_mem _ _).mpr hv))
      ((Submodule.span_singleton_le_iff_mem _ _).mpr hw)
  have hdim2 := finrank_sup_span_singleton_of_not_mem (K ∙ u) hv_not
  rw [finrank_span_singleton hu0] at hdim2
  have hdim3 := finrank_sup_span_singleton_of_not_mem ((K ∙ u) ⊔ (K ∙ v)) hw_not
  rw [hdim2] at hdim3
  rw [elemBreadth_def]
  have hmono := Submodule.finrank_mono hle
  omega

private lemma two_le_subBreadthElem_of_mem_range [Module.Finite K L] {A : Submodule K L}
    {x u v : L} (hu : u ∈ LinearMap.range ((ad ℒ x).domRestrict A))
    (hv : v ∈ LinearMap.range ((ad ℒ x).domRestrict A))
    (hu0 : u ≠ 0) (hv_not : v ∉ (K ∙ u)) : 2 ≤ subBreadthElem ℒ A x := by
  have hle : (K ∙ u) ⊔ (K ∙ v) ≤ LinearMap.range ((ad ℒ x).domRestrict A) :=
    sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hu)
      ((Submodule.span_singleton_le_iff_mem _ _).mpr hv)
  have hdim := finrank_sup_span_singleton_of_not_mem (K ∙ u) hv_not
  rw [finrank_span_singleton hu0] at hdim
  rw [subBreadthElem_def]
  have hmono := Submodule.finrank_mono hle
  omega

private lemma bracket_eq_zero_comm_of_mem_left {i : ZMod 2} {x : L} (hx : x ∈ ℒ i) (y : L) :
    bracket ℒ x y = 0 ↔ bracket ℒ y x = 0 := by
  have hside (a b : L) (ha : a ∈ ℒ (i + 0)) (hb : b ∈ ℒ (i + 1)) :
      a + b = 0 ↔ a = 0 ∧ b = 0 := by
    refine ⟨fun hab ↦ ?_, fun ⟨ha0, hb0⟩ ↦ by simp [ha0, hb0]⟩
    have ha' : proj ℒ (i + 0) (a + b) = 0 := by rw [hab, map_zero]
    rw [map_add, proj_of_mem_same ℒ ha,
      proj_of_mem_ne ℒ hb (by rcases eq_zero_or_eq_one i with rfl | rfl <;> decide),
      add_zero] at ha'
    exact ⟨ha', by simpa [ha'] using hab⟩
  have hxy : bracket ℒ x y = bracket ℒ x (proj ℒ 0 y) + bracket ℒ x (proj ℒ 1 y) := by
    rw [← map_add, proj_zero_add_proj_one]
  have hyx : bracket ℒ y x = bracket ℒ (proj ℒ 0 y) x + bracket ℒ (proj ℒ 1 y) x := by
    rw [← LinearMap.add_apply, ← map_add, proj_zero_add_proj_one]
  rw [hxy, hyx,
    hside _ _ (bracket_mem_grading hx (proj_mem ℒ 0 y)) (bracket_mem_grading hx (proj_mem ℒ 1 y)),
    hside _ _ (by simpa [add_comm] using bracket_mem_grading (proj_mem ℒ 0 y) hx)
      (by simpa [add_comm] using bracket_mem_grading (proj_mem ℒ 1 y) hx),
    bracket_eq_zero_comm_of_mem ℒ hx (proj_mem ℒ 0 y),
    bracket_eq_zero_comm_of_mem ℒ hx (proj_mem ℒ 1 y)]

private lemma bracket_mem_of_skew_mem {S : Submodule K L} {i j : ZMod 2} {x y : L}
    (hx : x ∈ ℒ i) (hy : y ∈ ℒ j) (hxy : bracket ℒ x y ∈ S) : bracket ℒ y x ∈ S := by
  rw [bracket_skew hy hx]
  rcases Int.units_eq_one_or (koszulSign j i) with h1 | h1 <;> simp [h1, S.neg_mem hxy, hxy]

private lemma bracket_not_mem_of_skew_not_mem {S : Submodule K L} {i j : ZMod 2} {x y : L}
    (hx : x ∈ ℒ i) (hy : y ∈ ℒ j) (hxy : bracket ℒ x y ∉ S) : bracket ℒ y x ∉ S := fun hm ↦
  hxy (bracket_mem_of_skew_mem ℒ hy hx hm)

private lemma bracket_right_mem_range_ad_domRestrict {i : ZMod 2} {u : L} (hu : u ∈ ℒ i)
    {S : Submodule K L} (hS : IsGradedSubmodule ℒ S) {c : L} (hc : c ∈ S) :
    bracket ℒ c u ∈ LinearMap.range ((ad ℒ u).domRestrict S) := by
  have hmem (k : ZMod 2) :
      bracket ℒ (proj ℒ k c) u ∈ LinearMap.range ((ad ℒ u).domRestrict S) :=
    bracket_mem_of_skew_mem ℒ hu (proj_mem ℒ k c) ⟨⟨proj ℒ k c, hS k c hc⟩, rfl⟩
  rw [← proj_zero_add_proj_one ℒ c, map_add, LinearMap.add_apply]
  exact Submodule.add_mem _ (hmem 0) (hmem 1)

private lemma exists_homogeneous_bracket_not_mem {T : Submodule K L}
    (hnot : ¬ derivedSubmodule ℒ ≤ T) :
    ∃ (i j : ZMod 2) (x y : L), x ∈ ℒ i ∧ y ∈ ℒ j ∧ bracket ℒ x y ∉ T := by
  rw [derivedSubmodule_le_iff] at hnot
  push Not at hnot
  rcases hnot with ⟨x, y, hxy⟩
  have h00_or :
      (bracket ℒ (proj ℒ 0 x) (proj ℒ 0 y) ∉ T) ∨
      (bracket ℒ (proj ℒ 0 x) (proj ℒ 1 y) ∉ T) ∨
      (bracket ℒ (proj ℒ 1 x) (proj ℒ 0 y) ∉ T) ∨
      (bracket ℒ (proj ℒ 1 x) (proj ℒ 1 y) ∉ T) := by
    by_contra hall
    push Not at hall
    rcases hall with ⟨h00, h01, h10, h11⟩
    apply hxy
    rw [← proj_zero_add_proj_one ℒ x, ← proj_zero_add_proj_one ℒ y]
    simp only [map_add, LinearMap.add_apply]
    exact T.add_mem (T.add_mem h00 h10) (T.add_mem h01 h11)
  rcases h00_or with h | h | h | h
  · exact ⟨0, 0, proj ℒ 0 x, proj ℒ 0 y, proj_mem ℒ 0 x, proj_mem ℒ 0 y, h⟩
  · exact ⟨0, 1, proj ℒ 0 x, proj ℒ 1 y, proj_mem ℒ 0 x, proj_mem ℒ 1 y, h⟩
  · exact ⟨1, 0, proj ℒ 1 x, proj ℒ 0 y, proj_mem ℒ 1 x, proj_mem ℒ 0 y, h⟩
  · exact ⟨1, 1, proj ℒ 1 x, proj ℒ 1 y, proj_mem ℒ 1 x, proj_mem ℒ 1 y, h⟩

private lemma exists_homogeneous_bracket_sub_not_mem {S T : Submodule K L}
    (hS : IsGradedSubmodule ℒ S) (hnot : ¬ bracketSubmodule ℒ S S ≤ T) :
    ∃ (i j : ZMod 2) (c₁ c₂ : L),
      c₁ ∈ S ∧ c₁ ∈ ℒ i ∧ c₂ ∈ S ∧ c₂ ∈ ℒ j ∧ bracket ℒ c₁ c₂ ∉ T := by
  rw [bracketSubmodule_le_iff] at hnot
  push Not at hnot
  rcases hnot with ⟨c₁, hc₁, c₂, hc₂, hc12⟩
  have hor :
      (bracket ℒ (proj ℒ 0 c₁) (proj ℒ 0 c₂) ∉ T) ∨
      (bracket ℒ (proj ℒ 0 c₁) (proj ℒ 1 c₂) ∉ T) ∨
      (bracket ℒ (proj ℒ 1 c₁) (proj ℒ 0 c₂) ∉ T) ∨
      (bracket ℒ (proj ℒ 1 c₁) (proj ℒ 1 c₂) ∉ T) := by
    by_contra hall
    push Not at hall
    rcases hall with ⟨h00, h01, h10, h11⟩
    apply hc12
    rw [← proj_zero_add_proj_one ℒ c₁, ← proj_zero_add_proj_one ℒ c₂]
    simp only [map_add, LinearMap.add_apply]
    exact T.add_mem (T.add_mem h00 h10) (T.add_mem h01 h11)
  rcases hor with h | h | h | h
  · exact ⟨0, 0, proj ℒ 0 c₁, proj ℒ 0 c₂, hS 0 c₁ hc₁, proj_mem ℒ 0 c₁,
      hS 0 c₂ hc₂, proj_mem ℒ 0 c₂, h⟩
  · exact ⟨0, 1, proj ℒ 0 c₁, proj ℒ 1 c₂, hS 0 c₁ hc₁, proj_mem ℒ 0 c₁,
      hS 1 c₂ hc₂, proj_mem ℒ 1 c₂, h⟩
  · exact ⟨1, 0, proj ℒ 1 c₁, proj ℒ 0 c₂, hS 1 c₁ hc₁, proj_mem ℒ 1 c₁,
      hS 0 c₂ hc₂, proj_mem ℒ 0 c₂, h⟩
  · exact ⟨1, 1, proj ℒ 1 c₁, proj ℒ 1 c₂, hS 1 c₁ hc₁, proj_mem ℒ 1 c₁,
      hS 1 c₂ hc₂, proj_mem ℒ 1 c₂, h⟩

/-- If `b(L) = (r, s)` with `r + s = 2` and `dim [L, L] = 2`, then `superdim [L, L] = (r, s)`. -/
theorem superdim_derivedSubmodule_of_finrank_eq_two [Module.Finite K L]
    {r s : ℕ} (hb : HasSuperbreadth ℒ r s) (hrs : r + s = 2)
    (hdim : Module.finrank K (derivedSubmodule ℒ) = 2) :
    superdim ℒ (derivedSubmodule ℒ) = (r, s) := by
  have hsum := superdim_add_eq_finrank ℒ (isGradedSubmodule_derivedSubmodule ℒ)
  rw [hdim] at hsum
  rcases hb with ⟨_, hr0, hs0⟩
  rcases Nat.eq_zero_or_pos r with rfl | hrpos
  · have hs2 : s = 2 := by omega
    subst hs2
    have h0 : (superdim ℒ (derivedSubmodule ℒ)).1 = 0 := by
      rw [← derived_inf_zero_eq_bot_iff_superdim_fst_eq_zero]
      exact hr0.mp rfl
    exact Prod.ext h0 (by omega)
  · rcases Nat.eq_zero_or_pos s with rfl | hspos
    · have hr2 : r = 2 := by omega
      subst hr2
      have h1 : (superdim ℒ (derivedSubmodule ℒ)).2 = 0 := by
        rw [← derived_inf_one_eq_bot_iff_superdim_snd_eq_zero]
        exact hs0.mp rfl
      exact Prod.ext (by omega) h1
    · have hr1 : r = 1 := by omega
      have hs1 : s = 1 := by omega
      subst hr1 hs1
      have h0ne : (superdim ℒ (derivedSubmodule ℒ)).1 ≠ 0 := by
        rw [ne_eq, ← derived_inf_zero_eq_bot_iff_superdim_fst_eq_zero]
        intro hbot
        have := hr0.mpr hbot
        omega
      have h1ne : (superdim ℒ (derivedSubmodule ℒ)).2 ≠ 0 := by
        rw [ne_eq, ← derived_inf_one_eq_bot_iff_superdim_snd_eq_zero]
        intro hbot
        have := hs0.mpr hbot
        omega
      exact Prod.ext (by omega) (by omega)

private lemma span_singleton_le
    {S : Submodule K L} {x : L} (hx : x ∈ S) : (K ∙ x) ≤ S :=
  (Submodule.span_singleton_le_iff_mem x S).mpr hx

private lemma mem_span_singleton_symm
    {u v : L} (hu0 : u ≠ 0) (hu : u ∈ (K ∙ v)) : v ∈ (K ∙ u) := by
  rcases Submodule.mem_span_singleton.mp hu with ⟨r, hr⟩
  have hr0 : r ≠ 0 := fun hr0 ↦ hu0 (by simpa [hr0] using hr.symm)
  have hsmul : r⁻¹ • (r • v) = v := by rw [smul_smul, inv_mul_cancel₀ hr0, one_smul]
  rw [← hsmul, hr]
  exact (K ∙ u).smul_mem r⁻¹ (Submodule.mem_span_singleton_self u)

private lemma three_le_elemBreadth_of_mem_range' [Module.Finite K L] {x a b c : L}
    (ha : a ∈ LinearMap.range (ad ℒ x)) (hb : b ∈ LinearMap.range (ad ℒ x))
    (hc : c ∈ LinearMap.range (ad ℒ x)) (ha0 : a ≠ 0) (hb_not : b ∉ (K ∙ a))
    (hc_not : c ∉ (K ∙ a) ⊔ (K ∙ b)) (htot : totalBreadth ℒ ≤ 2) : False := by
  have := three_le_elemBreadth_of_mem_range ℒ ha hb hc ha0 hb_not hc_not
  have := elemBreadth_le_totalBreadth ℒ x
  omega

private lemma range_ad_eq_span_singleton_of_elemBreadth_le_one [Module.Finite K L]
    (hle1 : ∀ x : L, elemBreadth ℒ x ≤ 1) {x y : L} (hxy : bracket ℒ x y ≠ 0) :
    ∀ w : L, bracket ℒ x w ∈ (K ∙ bracket ℒ x y) := fun w ↦ by
  have hle : (K ∙ bracket ℒ x y) ≤ LinearMap.range (ad ℒ x) := span_singleton_le ⟨y, rfl⟩
  have hx1 := hle1 x; rw [elemBreadth_def] at hx1
  have hmono := Submodule.finrank_mono hle
  have heq := Submodule.eq_of_le_of_finrank_eq hle
    (by rw [finrank_span_singleton hxy] at hmono ⊢; omega)
  rw [heq]; exact ⟨w, rfl⟩

private lemma finrank_derivedSubmodule_le_one_of_forall_elemBreadth_le_one [Module.Finite K L]
    (hle1 : ∀ x : L, elemBreadth ℒ x ≤ 1) :
    Module.finrank K (derivedSubmodule ℒ) ≤ 1 := by
  by_contra hgt; push Not at hgt
  have hnot_le : ¬ derivedSubmodule ℒ ≤ ⊥ := fun hle ↦ by
    have hbot : derivedSubmodule ℒ = ⊥ := eq_bot_iff.mpr hle
    rw [hbot, finrank_bot] at hgt; omega
  rcases exists_homogeneous_bracket_not_mem ℒ hnot_le with ⟨i, j, x, y, hx, hy, hxy0⟩
  rw [Submodule.mem_bot] at hxy0
  set z₁ := bracket ℒ x y
  have hnot_le_span : ¬ derivedSubmodule ℒ ≤ (K ∙ z₁) := fun hle ↦ by
    have hdim := Submodule.finrank_mono hle; rw [finrank_span_singleton hxy0] at hdim; omega
  rcases exists_homogeneous_bracket_not_mem ℒ hnot_le_span with ⟨p, q, a, b, ha, hb, hab_not⟩
  set z₂ := bracket ℒ a b
  have hz₂0 : z₂ ≠ 0 := fun h ↦ hab_not (h ▸ Submodule.zero_mem _)
  rcases Submodule.mem_span_singleton.mp
    (range_ad_eq_span_singleton_of_elemBreadth_le_one ℒ hle1 hxy0 b) with ⟨c, hc⟩
  by_cases hc0 : c = 0
  · have hxb : bracket ℒ x b = 0 := by simpa [hc0] using hc.symm
    have hay_mem := range_ad_eq_span_singleton_of_elemBreadth_le_one ℒ hle1 hz₂0 y
    have hnot_span2 : z₁ + bracket ℒ a y ∉ (K ∙ z₂) := fun hmem ↦ hab_not (by
      have hsub := (K ∙ z₂).sub_mem hmem hay_mem; rw [add_sub_cancel_right] at hsub
      exact mem_span_singleton_symm hxy0 hsub)
    have h2le := two_le_elemBreadth_of_mem_range ℒ
      ⟨b, show bracket ℒ (x + a) b = z₂ by rw [map_add, LinearMap.add_apply, hxb, zero_add]⟩
      ⟨y, show bracket ℒ (x + a) y = z₁ + bracket ℒ a y by rw [map_add, LinearMap.add_apply]⟩
      hz₂0 hnot_span2
    have := hle1 (x + a); omega
  · have hba : bracket ℒ b a ∈ (K ∙ z₂) :=
      bracket_mem_of_skew_mem ℒ ha hb (Submodule.mem_span_singleton_self z₂)
    have hba_ne : bracket ℒ b a ≠ 0 := fun h0 ↦ hz₂0 (by
      have := bracket_mem_of_skew_mem ℒ hb ha (h0 ▸ (⊥ : Submodule K L).zero_mem)
      rwa [Submodule.mem_bot] at this)
    have hsp_ba : (K ∙ bracket ℒ b a) = (K ∙ z₂) :=
      le_antisymm (span_singleton_le hba)
        (span_singleton_le (bracket_mem_of_skew_mem ℒ hb ha (Submodule.mem_span_singleton_self _)))
    have hbx_not : bracket ℒ b x ∉ (K ∙ bracket ℒ b a) := by
      rw [hsp_ba]; intro hm; apply hab_not
      have hxb_z₂ : bracket ℒ x b ∈ (K ∙ z₂) := bracket_mem_of_skew_mem ℒ hb hx hm
      rw [← hc] at hxb_z₂
      have hmem : z₁ ∈ (K ∙ z₂) := by
        simpa [smul_smul, inv_mul_cancel₀ hc0] using (K ∙ z₂).smul_mem c⁻¹ hxb_z₂
      exact mem_span_singleton_symm hxy0 hmem
    have h2le := two_le_elemBreadth_of_mem_range ℒ ⟨a, rfl⟩ ⟨x, rfl⟩ hba_ne hbx_not
    have := hle1 b; omega

/-- When `b_A(L) = 1` and `dim (L / C_L(A)) = 1`, the quotient `A / Z(L)` has dimension `1`. -/
theorem finrank_quot_center_eq_one_of_finrank_quot_centralizer_eq_one [Module.Finite K L]
    {A : Submodule K L} (hA : IsMaximalAbelianIdeal ℒ A) (hbA : subTotalBreadth ℒ A = 1)
    (hcodimC : Module.finrank K (L ⧸ centralizerSubmodule ℒ (A : Set L)) = 1) :
    Module.finrank K (↥A ⧸ (centerSubmodule ℒ).comap A.subtype) = 1 := by
  let C := centralizerSubmodule ℒ (A : Set L)
  have hC_pos : 0 < Module.finrank K (L ⧸ C) := by dsimp [C]; omega
  rcases exists_mem_sdiff_of_finrank_quotient_pos hC_pos with ⟨u₀, hu₀⟩
  rcases exists_homogeneous_mem_sdiff ℒ hu₀ with ⟨iu, u, hiu, huC⟩
  have hqu_top : (K ∙ C.mkQ u) = ⊤ := span_singleton_eq_top_of_finrank_eq_one hcodimC (fun hq0 ↦ by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hq0; exact huC hq0)
  have hker_eq : LinearMap.ker ((ad ℒ u).domRestrict A) = (centerSubmodule ℒ).comap A.subtype := by
    ext ⟨a, haA⟩
    simp only [LinearMap.mem_ker, LinearMap.domRestrict_apply, ad_apply, Submodule.mem_comap,
      Submodule.coe_subtype, mem_centerSubmodule_iff]
    refine ⟨fun hua y ↦ ?_, fun haZ ↦ (bracket_eq_zero_comm_of_mem_left ℒ hiu a).mpr (haZ u)⟩
    rcases Submodule.mem_span_singleton.mp (hqu_top ▸ trivial : C.mkQ y ∈ (K ∙ C.mkQ u)) with
      ⟨c, hc⟩
    have hy_sub : y - c • u ∈ C := by
      rw [← Submodule.Quotient.mk_eq_zero]; change C.mkQ (y - c • u) = 0
      rw [map_sub, map_smul, hc, sub_self]
    rw [← sub_add_cancel y (c • u), map_add, map_smul,
      bracket_eq_zero_right_of_mem_centralizer ℒ hA.1.isGradedSubmodule hy_sub haA,
      (bracket_eq_zero_comm_of_mem_left ℒ hiu a).mp hua, smul_zero, add_zero]
  have hsub_ne : subBreadthElem ℒ A u ≠ 0 := by
    rw [ne_eq, subBreadthElem_eq_zero_iff_mem_centralizer]; exact huC
  have hsub_le : subBreadthElem ℒ A u ≤ 1 := hbA ▸ subBreadthElem_le_subTotalBreadth ℒ A u
  have hrk := subBreadthElem_add_finrank_ker_ad_domRestrict ℒ A u
  have hqA := Submodule.finrank_quotient_add_finrank ((centerSubmodule ℒ).comap A.subtype)
  rw [hker_eq] at hrk; omega

end BreadthHelpers

section SharedCodimOne

variable {K L : Type*} [Field K] [AddCommGroup L] [Module K L] [Module.Finite K L]
variable (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ]

/-- When `b(L) = 2`, `b_A(L) = 1`, and `dim (L / C_L(A)) = 1`, `dim [L, L] = 2`. -/
theorem finrank_derivedSubmodule_eq_two_of_codim_centralizer_eq_one [NeZero (2 : K)]
    {A : Submodule K L} (hA : IsMaximalAbelianIdeal ℒ A)
    (hb : totalBreadth ℒ = 2) (hbA : subTotalBreadth ℒ A = 1)
    (hcodimC : Module.finrank K (L ⧸ centralizerSubmodule ℒ (A : Set L)) = 1) :
    Module.finrank K (derivedSubmodule ℒ) = 2 := by
  have h2le : 2 ≤ Module.finrank K (derivedSubmodule ℒ) :=
    hb ▸ totalBreadth_le_finrank_derivedSubmodule ℒ
  refine le_antisymm ?_ h2le
  let C := centralizerSubmodule ℒ (A : Set L)
  have hC_gr : IsGradedSubmodule ℒ C :=
    isGradedSubmodule_centralizerSubmodule ℒ hA.1.isGradedSubmodule
  have hC_pos : 0 < Module.finrank K (L ⧸ C) := by dsimp [C]; omega
  rcases exists_mem_sdiff_of_finrank_quotient_pos hC_pos with ⟨u₀, hu₀⟩
  rcases exists_homogeneous_mem_sdiff ℒ hu₀ with ⟨iu, u, hiu, huC⟩
  have hqu_top : (K ∙ C.mkQ u) = ⊤ := span_singleton_eq_top_of_finrank_eq_one hcodimC (fun hq0 ↦ by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hq0; exact huC hq0)
  have hdecomp_L : ∀ x : L, ∃ c ∈ C, ∃ α : K, x = c + α • u := fun x ↦ by
    rcases Submodule.mem_span_singleton.mp (hqu_top ▸ trivial : C.mkQ x ∈ (K ∙ C.mkQ u)) with
      ⟨α, hα⟩
    have hc : x - α • u ∈ C := by
      rw [← Submodule.Quotient.mk_eq_zero]; change C.mkQ (x - α • u) = 0
      rw [map_sub, map_smul, hα, sub_self]
    exact ⟨x - α • u, hc, α, (sub_add_cancel x (α • u)).symm⟩
  have huA_pos : 0 < subBreadthElem ℒ A u := by
    rw [Nat.pos_iff_ne_zero, ne_eq, subBreadthElem_eq_zero_iff_mem_centralizer]; exact huC
  have huA_le : subBreadthElem ℒ A u ≤ 1 := hbA ▸ subBreadthElem_le_subTotalBreadth ℒ A u
  have huA_eq : subBreadthElem ℒ A u = 1 := by omega
  have hrange_A_ne : LinearMap.range ((ad ℒ u).domRestrict A) ≠ ⊥ := fun hbot ↦ by
    rw [subBreadthElem_def, hbot, finrank_bot] at huA_eq; omega
  rw [Submodule.ne_bot_iff] at hrange_A_ne
  rcases hrange_A_ne with ⟨w, ⟨⟨v, hvA⟩, hvw⟩, hw0⟩
  change bracket ℒ u v = w at hvw; subst hvw; set w := bracket ℒ u v
  have hbr_c_v : ∀ c ∈ C, bracket ℒ c v = 0 := fun c hc ↦
    (mem_centralizerSubmodule_iff ℒ).mp hc v hvA
  have hw_mem (c : L) (hc : c ∈ C) : w ∈ LinearMap.range (ad ℒ (u + c)) :=
    ⟨v, by rw [ad_apply, map_add, LinearMap.add_apply, hbr_c_v c hc, add_zero]⟩
  have had_mem (c y : L) : bracket ℒ u y + bracket ℒ c y ∈ LinearMap.range (ad ℒ (u + c)) :=
    ⟨y, by rw [ad_apply, map_add, LinearMap.add_apply]⟩
  have hnot_kw {y z : L} (hy : bracket ℒ u y ∈ (K ∙ w)) (hz : z ∉ (K ∙ w)) :
      bracket ℒ u y + z ∉ (K ∙ w) := fun hm ↦
    hz (by simpa [add_sub_cancel_left] using (K ∙ w).sub_mem hm hy)
  let U : Submodule K L := LinearMap.range ((ad ℒ u).domRestrict C)
  let W : Submodule K L := bracketSubmodule ℒ C C
  let T_all : Submodule K L := W ⊔ U ⊔ (K ∙ bracket ℒ u u)
  have h_der_le : derivedSubmodule ℒ ≤ T_all := by
    rw [derivedSubmodule_le_iff]; intro x y
    rcases hdecomp_L x with ⟨c₁, hc₁, α, rfl⟩; rcases hdecomp_L y with ⟨c₂, hc₂, β, rfl⟩
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
    exact T_all.add_mem
      (T_all.add_mem (Submodule.mem_sup_left (Submodule.mem_sup_left
        (bracket_mem_bracketSubmodule ℒ hc₁ hc₂)))
        (T_all.smul_mem α (Submodule.mem_sup_left (Submodule.mem_sup_right ⟨⟨c₂, hc₂⟩, rfl⟩))))
      (T_all.smul_mem β (T_all.add_mem (Submodule.mem_sup_left (Submodule.mem_sup_right
        (bracket_right_mem_range_ad_domRestrict ℒ hiu hC_gr hc₁)))
        (T_all.smul_mem α (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)))))
  by_cases hU_le : U ≤ (K ∙ w)
  · by_cases hW_le : W ≤ (K ∙ w)
    · have hle2 : derivedSubmodule ℒ ≤ (K ∙ w) ⊔ (K ∙ bracket ℒ u u) :=
        h_der_le.trans (sup_le (sup_le (hW_le.trans le_sup_left) (hU_le.trans le_sup_left))
          le_sup_right)
      have hdim := Submodule.finrank_sup_add_finrank_inf_eq (K ∙ w) (K ∙ bracket ℒ u u)
      have h1 : Module.finrank K ↥(K ∙ w) = 1 := finrank_span_singleton hw0
      have h2 : Module.finrank K ↥(K ∙ bracket ℒ u u) ≤ 1 := by
        by_cases huu0 : bracket ℒ u u = 0
        · rw [huu0, Submodule.span_zero_singleton, finrank_bot]; exact zero_le_one
        · exact (finrank_span_singleton huu0).le
      have hmono := Submodule.finrank_mono hle2; omega
    · rcases exists_homogeneous_bracket_sub_not_mem ℒ hC_gr hW_le with
        ⟨i₁, i₂, c₁, c₂, hc₁, hi₁, hc₂, hi₂, hz₂_not⟩
      set z₂ := bracket ℒ c₁ c₂
      set S₂ := (K ∙ w) ⊔ (K ∙ z₂)
      have hdim_S₂ : Module.finrank K ↥S₂ = 2 := by
        have h := finrank_sup_span_singleton_of_not_mem (K ∙ w) hz₂_not
        rwa [finrank_span_singleton hw0] at h
      suffices h_le_S₂ : derivedSubmodule ℒ ≤ S₂ by
        rw [← hdim_S₂]; exact Submodule.finrank_mono h_le_S₂
      by_contra hnot_S₂
      rcases exists_homogeneous_bracket_not_mem ℒ hnot_S₂ with ⟨_, _, xh, yh, _, _, hxy_not⟩
      rcases hdecomp_L xh with ⟨cx, hcx, α, rfl⟩; rcases hdecomp_L yh with ⟨cy, hcy, β, rfl⟩
      have hcx_u : bracket ℒ cx u ∈ (K ∙ w) :=
        hU_le (bracket_right_mem_range_ad_domRestrict ℒ hiu hC_gr hcx)
      have hu_cy : bracket ℒ u cy ∈ (K ∙ w) := hU_le ⟨⟨cy, hcy⟩, rfl⟩
      have hu_c₂ : bracket ℒ u c₂ ∈ (K ∙ w) := hU_le ⟨⟨c₂, hc₂⟩, rfl⟩
      have hc₁_u : bracket ℒ c₁ u ∈ (K ∙ w) :=
        hU_le (bracket_right_mem_range_ad_domRestrict ℒ hiu hC_gr hc₁)
      have hcases : (bracket ℒ u u ∉ S₂) ∨ (bracket ℒ cx cy ∉ S₂) := by
        by_contra hboth; push Not at hboth; apply hxy_not
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
        exact S₂.add_mem (S₂.add_mem hboth.2 (S₂.smul_mem α (Submodule.mem_sup_left hu_cy)))
          (S₂.smul_mem β (S₂.add_mem (Submodule.mem_sup_left hcx_u) (S₂.smul_mem α hboth.1)))
      have hcontra (c : L) (hc : c ∈ C) (y₂ y₃ : L) (huy₂ : bracket ℒ u y₂ ∈ (K ∙ w))
          (huy₃ : bracket ℒ u y₃ ∈ (K ∙ w)) (hza : bracket ℒ c y₂ ∉ (K ∙ w))
          (hza_S₂ : bracket ℒ c y₂ ∈ S₂) (hzb : bracket ℒ c y₃ ∉ S₂) : False := by
        have hnot2 := hnot_kw huy₂ hza
        have hsp : (K ∙ w) ⊔ (K ∙ (bracket ℒ u y₂ + bracket ℒ c y₂)) = S₂ :=
          sup_span_singleton_eq_of_mem_of_not_mem (K ∙ w)
            (S₂.add_mem (Submodule.mem_sup_left huy₂) hza_S₂) hnot2
        have hnot3 : bracket ℒ u y₃ + bracket ℒ c y₃ ∉
            (K ∙ w) ⊔ (K ∙ (bracket ℒ u y₂ + bracket ℒ c y₂)) := by
          rw [hsp]; intro hm; apply hzb
          simpa [add_sub_cancel_left] using S₂.sub_mem hm (Submodule.mem_sup_left huy₃)
        exact three_le_elemBreadth_of_mem_range' ℒ
          (hw_mem c hc) (had_mem c y₂) (had_mem c y₃) hw0 hnot2 hnot3 hb.le
      rcases hcases with huu_not | hcxcy_not
      · have hnot2 := hnot_kw hu_c₂ hz₂_not
        have hsp : (K ∙ w) ⊔ (K ∙ (bracket ℒ u c₂ + z₂)) = S₂ :=
          sup_span_singleton_eq_of_mem_of_not_mem (K ∙ w)
            (S₂.add_mem (Submodule.mem_sup_left hu_c₂)
              (Submodule.mem_sup_right (Submodule.mem_span_singleton_self z₂))) hnot2
        have hnot3 : bracket ℒ u u + bracket ℒ c₁ u ∉
            (K ∙ w) ⊔ (K ∙ (bracket ℒ u c₂ + z₂)) := by
          rw [hsp]; intro hm; apply huu_not
          simpa [add_sub_cancel_right] using S₂.sub_mem hm (Submodule.mem_sup_left hc₁_u)
        exact three_le_elemBreadth_of_mem_range' ℒ
          (hw_mem c₁ hc₁) (had_mem c₁ c₂) (had_mem c₁ u) hw0 hnot2 hnot3 hb.le
      · have hC_not_S₂ : ¬ bracketSubmodule ℒ C C ≤ S₂ := fun hle ↦
          hcxcy_not (hle (bracket_mem_bracketSubmodule ℒ hcx hcy))
        rcases exists_homogeneous_bracket_sub_not_mem ℒ hC_gr hC_not_S₂ with
          ⟨i₃, i₄, c₃, c₄, hc₃, hi₃, hc₄, hi₄, hz₃_not⟩
        set z₃ := bracket ℒ c₃ c₄
        have hu_c₁ : bracket ℒ u c₁ ∈ (K ∙ w) := hU_le ⟨⟨c₁, hc₁⟩, rfl⟩
        have hu_c₃ : bracket ℒ u c₃ ∈ (K ∙ w) := hU_le ⟨⟨c₃, hc₃⟩, rfl⟩
        have hu_c₄ : bracket ℒ u c₄ ∈ (K ∙ w) := hU_le ⟨⟨c₄, hc₄⟩, rfl⟩
        by_cases h13 : bracket ℒ c₁ c₃ ∈ S₂
        · by_cases h32 : bracket ℒ c₃ c₂ ∈ S₂
          · by_cases h14 : bracket ℒ c₁ c₄ ∈ S₂
            · have hsum2 : bracket ℒ u c₂ + bracket ℒ c₃ c₂ ∈ S₂ :=
                S₂.add_mem (Submodule.mem_sup_left hu_c₂) h32
              have htry_c (t : K)
                  (ht_not : bracket ℒ u c₂ + bracket ℒ c₃ c₂ + t • z₂ ∉ (K ∙ w)) : False := by
                let c' := t • c₁ + c₃
                have hc' : c' ∈ C := C.add_mem (C.smul_mem t hc₁) hc₃
                have hm2 : bracket ℒ u c₂ + bracket ℒ c₃ c₂ + t • z₂ ∈
                    LinearMap.range (ad ℒ (u + c')) :=
                  ⟨c₂, by
                    rw [ad_apply, map_add, map_add, map_smul, LinearMap.add_apply,
                      LinearMap.add_apply, LinearMap.smul_apply]
                    change bracket ℒ u c₂ + (t • z₂ + bracket ℒ c₃ c₂) = _; abel⟩
                have hm3 : bracket ℒ u c₄ + t • bracket ℒ c₁ c₄ + z₃ ∈
                    LinearMap.range (ad ℒ (u + c')) :=
                  ⟨c₄, by
                    rw [ad_apply, map_add, map_add, map_smul, LinearMap.add_apply,
                      LinearMap.add_apply, LinearMap.smul_apply]
                    change bracket ℒ u c₄ + (t • bracket ℒ c₁ c₄ + z₃) = _; abel⟩
                have hsp : (K ∙ w) ⊔ (K ∙ (bracket ℒ u c₂ + bracket ℒ c₃ c₂ + t • z₂)) = S₂ :=
                  sup_span_singleton_eq_of_mem_of_not_mem (K ∙ w)
                    (S₂.add_mem hsum2 (Submodule.mem_sup_right (Submodule.smul_mem _ t
                      (Submodule.mem_span_singleton_self z₂)))) ht_not
                have hnot3 : bracket ℒ u c₄ + t • bracket ℒ c₁ c₄ + z₃ ∉
                    (K ∙ w) ⊔ (K ∙ (bracket ℒ u c₂ + bracket ℒ c₃ c₂ + t • z₂)) := by
                  rw [hsp]; intro hm; apply hz₃_not
                  simpa [add_sub_cancel_left] using
                    S₂.sub_mem hm (S₂.add_mem (Submodule.mem_sup_left hu_c₄) (S₂.smul_mem t h14))
                exact three_le_elemBreadth_of_mem_range' ℒ
                  (hw_mem c' hc') hm2 hm3 hw0 ht_not hnot3 hb.le
              rcases exists_one_or_two_not_mem (K ∙ w) hz₂_not with ht1 | ht2
              · exact htry_c 1 (by simpa using ht1)
              · exact htry_c 2 ht2
            · exact hcontra c₁ hc₁ c₂ c₄ hu_c₂ hu_c₄ hz₂_not
                (Submodule.mem_sup_right (Submodule.mem_span_singleton_self z₂)) h14
          · exact hcontra c₂ hc₂ c₁ c₃ hu_c₁ hu_c₃
              (bracket_not_mem_of_skew_not_mem ℒ hi₁ hi₂ hz₂_not)
              (bracket_mem_of_skew_mem ℒ hi₁ hi₂
                (Submodule.mem_sup_right (Submodule.mem_span_singleton_self z₂)))
              (bracket_not_mem_of_skew_not_mem ℒ hi₃ hi₂ h32)
        · exact hcontra c₁ hc₁ c₂ c₃ hu_c₂ hu_c₃ hz₂_not
            (Submodule.mem_sup_right (Submodule.mem_span_singleton_self z₂)) h13
  · rw [IsConcreteLE.not_le_iff_exists] at hU_le
    rcases hU_le with ⟨uh, ⟨⟨h, hhC⟩, huh_eq⟩, huh_not⟩
    change bracket ℒ u h = uh at huh_eq; subst huh_eq; set uh := bracket ℒ u h
    set U_space := (K ∙ w) ⊔ (K ∙ uh)
    have hdim_U : Module.finrank K ↥U_space = 2 := by
      have h := finrank_sup_span_singleton_of_not_mem (K ∙ w) huh_not
      rwa [finrank_span_singleton hw0] at h
    have hU_eq_range : U_space = LinearMap.range (ad ℒ u) := by
      refine Submodule.eq_of_le_of_finrank_eq
        (sup_le (span_singleton_le ⟨v, rfl⟩) (span_singleton_le ⟨h, rfl⟩)) ?_
      rw [hdim_U]
      have hle := elemBreadth_le_totalBreadth ℒ u; rw [elemBreadth_def, hb] at hle
      have hge := two_le_elemBreadth_of_mem_range ℒ ⟨v, rfl⟩ ⟨h, rfl⟩ hw0 huh_not
      rw [elemBreadth_def] at hge; omega
    by_cases hder_le_U : derivedSubmodule ℒ ≤ U_space
    · rw [← hdim_U]; exact Submodule.finrank_mono hder_le_U
    · rcases exists_homogeneous_bracket_not_mem ℒ hder_le_U with ⟨_, _, xh, yh, _, _, hxy_not⟩
      rcases hdecomp_L xh with ⟨cx, hcx, α, rfl⟩; rcases hdecomp_L yh with ⟨cy, hcy, β, rfl⟩
      have hcx_u : bracket ℒ cx u ∈ U_space := by
        rw [hU_eq_range]
        rcases bracket_right_mem_range_ad_domRestrict ℒ hiu hC_gr hcx with ⟨c', hc'⟩
        exact ⟨c'.1, hc'⟩
      have hu_cy : bracket ℒ u cy ∈ U_space := by rw [hU_eq_range]; exact ⟨cy, rfl⟩
      have hu_u : bracket ℒ u u ∈ U_space := by rw [hU_eq_range]; exact ⟨u, rfl⟩
      have hcxcy_not : bracket ℒ cx cy ∉ U_space := fun hm ↦ hxy_not (by
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
        exact U_space.add_mem (U_space.add_mem hm (U_space.smul_mem α hu_cy))
          (U_space.smul_mem β (U_space.add_mem hcx_u (U_space.smul_mem α hu_u))))
      have hC_not_U : ¬ bracketSubmodule ℒ C C ≤ U_space := fun hle ↦
        hcxcy_not (hle (bracket_mem_bracketSubmodule ℒ hcx hcy))
      rcases exists_homogeneous_bracket_sub_not_mem ℒ hC_gr hC_not_U with
        ⟨i₁, i₂, c₁, c₂, hc₁, hi₁, hc₂, hi₂, hz₂_not⟩
      set z₂ := bracket ℒ c₁ c₂
      have hu_c₂ : bracket ℒ u c₂ ∈ U_space := by rw [hU_eq_range]; exact ⟨c₂, rfl⟩
      have h_pair_in_kw :
          ∀ {d₁ d₂ : L} {jd₁ jd₂ : ZMod 2},
            d₁ ∈ C → d₁ ∈ ℒ jd₁ → d₂ ∈ C → d₂ ∈ ℒ jd₂ →
            bracket ℒ d₁ d₂ ∉ U_space → bracket ℒ u d₁ ∈ (K ∙ w) := by
        intro d₁ d₂ jd₁ jd₂ hd₁ hjd₁ hd₂ hjd₂ hd12
        by_contra hd₁_not_kw
        have hud₂_U : bracket ℒ u d₂ ∈ U_space := by rw [hU_eq_range]; exact ⟨d₂, rfl⟩
        have hd₁_u_not : bracket ℒ d₁ u ∉ (K ∙ w) :=
          bracket_not_mem_of_skew_not_mem ℒ hiu hjd₁ hd₁_not_kw
        have hd₁_u_U : bracket ℒ d₁ u ∈ U_space :=
          bracket_mem_of_skew_mem ℒ hiu hjd₁ (by rw [hU_eq_range]; exact ⟨d₁, rfl⟩)
        have htry_d (t : K) (ht0 : t ≠ 0)
            (ht_not : bracket ℒ u u + t • bracket ℒ d₁ u ∉ (K ∙ w)) : False := by
          have hsp2 := sup_span_singleton_eq_of_mem_of_not_mem (K ∙ w)
            (U_space.add_mem hu_u (U_space.smul_mem t hd₁_u_U)) ht_not
          have hnot3 : bracket ℒ u d₂ + t • bracket ℒ d₁ d₂ ∉
              (K ∙ w) ⊔ (K ∙ (bracket ℒ u u + t • bracket ℒ d₁ u)) := by
            rw [hsp2]; intro hm; apply hd12
            have hsub := U_space.sub_mem hm hud₂_U; rw [add_sub_cancel_left] at hsub
            simpa [ht0] using U_space.smul_mem t⁻¹ hsub
          exact three_le_elemBreadth_of_mem_range' ℒ
            (hw_mem (t • d₁) (C.smul_mem t hd₁))
            ⟨u, by rw [ad_apply, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]⟩
            ⟨d₂, by rw [ad_apply, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]⟩
            hw0 ht_not hnot3 hb.le
        rcases exists_one_or_two_not_mem (K ∙ w) hd₁_u_not with ht1 | ht2
        · exact htry_d 1 one_ne_zero (by simpa using ht1)
        · exact htry_d 2 (NeZero.ne (2 : K)) ht2
      have hc₂_kw : bracket ℒ u c₂ ∈ (K ∙ w) :=
        h_pair_in_kw hc₂ hi₂ hc₁ hi₁ (bracket_not_mem_of_skew_not_mem ℒ hi₁ hi₂ hz₂_not)
      set S₃ := U_space ⊔ (K ∙ z₂)
      by_cases hc₁h_S₃ : bracket ℒ c₁ h ∈ S₃
      · rcases Submodule.mem_sup.mp hc₁h_S₃ with ⟨su, hsu, yz, hyz, hc₁h_eq⟩
        rcases Submodule.mem_span_singleton.mp hyz with ⟨r, rfl⟩
        have hbase_not : uh - r • bracket ℒ u c₂ ∉ (K ∙ w) := fun hm ↦ huh_not (by
          simpa [sub_add_cancel] using (K ∙ w).add_mem hm ((K ∙ w).smul_mem r hc₂_kw))
        have htry_s (t : K) (ht0 : t ≠ 0)
            (ht_not : (uh - r • bracket ℒ u c₂) + t • su ∉ (K ∙ w)) : False := by
          let T_sp := (K ∙ w) ⊔ (K ∙ (uh + t • bracket ℒ c₁ h)) ⊔
            (K ∙ (bracket ℒ u c₂ + t • z₂))
          have hcomb_mem : (uh - r • bracket ℒ u c₂) + t • su ∈ T_sp := by
            have heq : (uh - r • bracket ℒ u c₂) + t • su =
                (uh + t • bracket ℒ c₁ h) - r • (bracket ℒ u c₂ + t • z₂) := by
              rw [← hc₁h_eq, smul_add, smul_add, smul_comm t r z₂]; abel
            rw [heq]
            exact Submodule.sub_mem _ (Submodule.mem_sup_left (Submodule.mem_sup_right
              (Submodule.mem_span_singleton_self _)))
              (Submodule.mem_sup_right
                (Submodule.smul_mem _ r (Submodule.mem_span_singleton_self _)))
          have hU_le_sp : U_space ≤ T_sp := by
            have hsp_eq := sup_span_singleton_eq_of_mem_of_not_mem (K ∙ w)
              (U_space.add_mem (U_space.sub_mem
                (Submodule.mem_sup_right (Submodule.mem_span_singleton_self uh))
                (U_space.smul_mem r hu_c₂)) (U_space.smul_mem t hsu)) ht_not
            change (K ∙ w) ⊔ (K ∙ uh) ≤ T_sp; rw [← hsp_eq]
            exact sup_le (le_sup_of_le_left le_sup_left) (span_singleton_le hcomb_mem)
          have hz₂_in_sp : z₂ ∈ T_sp := by
            have hsub := Submodule.sub_mem _
              (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)) (hU_le_sp hu_c₂)
            rw [add_sub_cancel_left] at hsub
            simpa [ht0] using Submodule.smul_mem _ t⁻¹ hsub
          have hdim_S₃ : Module.finrank K ↥(U_space ⊔ (K ∙ z₂)) = 3 := by
            have h := finrank_sup_span_singleton_of_not_mem U_space hz₂_not; rwa [hdim_U] at h
          have hmono := Submodule.finrank_mono
            ((sup_le hU_le_sp (span_singleton_le hz₂_in_sp)).trans
              (sup_le (sup_le (span_singleton_le (hw_mem (t • c₁) (C.smul_mem t hc₁)))
                (span_singleton_le ⟨h, by
                  rw [ad_apply, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]⟩))
                (span_singleton_le ⟨c₂, by
                  rw [ad_apply, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]⟩)))
          have hle := elemBreadth_le_totalBreadth ℒ (u + t • c₁)
          rw [elemBreadth_def, hb] at hle; omega
        by_cases hsu_kw : su ∈ (K ∙ w)
        · exact False.elim (htry_s 1 one_ne_zero (fun hm ↦ hbase_not (by
            simpa [one_smul, add_sub_cancel_right] using (K ∙ w).sub_mem hm hsu_kw)))
        · rcases exists_one_or_two_not_mem (K ∙ w) hsu_kw with ht1 | ht2
          · exact False.elim (htry_s 1 one_ne_zero (by simpa using ht1))
          · exact False.elim (htry_s 2 (NeZero.ne (2 : K)) ht2)
      · have hnot2 : bracket ℒ u c₂ + z₂ ∉ (K ∙ w) := fun hm ↦ hz₂_not (Submodule.mem_sup_left (by
          simpa [add_sub_cancel_left] using (K ∙ w).sub_mem hm hc₂_kw))
        have hsp : (K ∙ w) ⊔ (K ∙ (bracket ℒ u c₂ + z₂)) = (K ∙ w) ⊔ (K ∙ z₂) :=
          sup_span_singleton_eq_of_mem_of_not_mem (K ∙ w)
            (Submodule.add_mem_sup hc₂_kw (Submodule.mem_span_singleton_self z₂)) hnot2
        have hnot3 : uh + bracket ℒ c₁ h ∉ (K ∙ w) ⊔ (K ∙ (bracket ℒ u c₂ + z₂)) := by
          rw [hsp]; intro hm; apply hc₁h_S₃
          have hsub := S₃.sub_mem
            ((sup_le (le_sup_of_le_left le_sup_left) le_sup_right : (K ∙ w) ⊔ (K ∙ z₂) ≤ S₃) hm)
            (Submodule.mem_sup_left
              (Submodule.mem_sup_right (Submodule.mem_span_singleton_self uh)))
          rwa [add_sub_cancel_left] at hsub
        exact False.elim (three_le_elemBreadth_of_mem_range' ℒ
          (hw_mem c₁ hc₁) (had_mem c₁ c₂) (had_mem c₁ h) hw0 hnot2 hnot3 hb.le)

end SharedCodimOne

section Proposition3_9

variable {K L : Type*} [Field K] [AddCommGroup L] [Module K L] [Module.Finite K L]
variable (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ]

/-- Proposition 3.9(i) (`\label{pro3.9}`): for a finite-dimensional nilpotent Lie superalgebra
`(L, ℒ)` with `b(L) = (2, 0)`, `b_A(L) = (1, 0)`, `C_L(A)` non-abelian, and
`dim (L / C_L(A)) = 1`, if `dim (C_L(A) / A) = 1` then `dim (L / A) = 2`. -/
theorem pro3_9_i {A : Submodule K L}
    (_hN : IsNilpotent ℒ) (hA : IsMaximalAbelianIdeal ℒ A)
    (_hb : HasSuperbreadth ℒ 2 0) (_hbA : HasSubSuperbreadth ℒ A 1 0)
    (_hnonab : ¬ IsAbelianSubalgebra ℒ (centralizerSubmodule ℒ (A : Set L)))
    (hcodimC : Module.finrank K (L ⧸ centralizerSubmodule ℒ (A : Set L)) = 1)
    (hdimCA : Module.finrank K
      (↥(centralizerSubmodule ℒ (A : Set L)) ⧸
        A.comap (centralizerSubmodule ℒ (A : Set L)).subtype) = 1) :
    Module.finrank K (L ⧸ A) = 2 := by
  have hAC : A ≤ centralizerSubmodule ℒ (A : Set L) :=
    (isAbelianSubalgebra_iff_le_centralizerSubmodule ℒ).mp hA.2.1
  rw [finrank_quotient_eq_add_of_le hAC, hcodimC, hdimCA]

/-- Proposition 3.9(ii) (`\label{pro3.9}`): for a finite-dimensional nilpotent Lie superalgebra
`(L, ℒ)` with `b(L) = (2, 0)`, `b_A(L) = (1, 0)`, `C_L(A)` non-abelian, and
`dim (L / C_L(A)) = 1`, if `dim (C_L(A) / A) ≥ 2` then `superdim ℒ [L, L] = (2, 0)`. -/
theorem pro3_9_ii [NeZero (2 : K)] {A : Submodule K L}
    (_hN : IsNilpotent ℒ) (hA : IsMaximalAbelianIdeal ℒ A)
    (hb : HasSuperbreadth ℒ 2 0) (hbA : HasSubSuperbreadth ℒ A 1 0)
    (_hnonab : ¬ IsAbelianSubalgebra ℒ (centralizerSubmodule ℒ (A : Set L)))
    (hcodimC : Module.finrank K (L ⧸ centralizerSubmodule ℒ (A : Set L)) = 1)
    (_hdimCA : 2 ≤ Module.finrank K
      (↥(centralizerSubmodule ℒ (A : Set L)) ⧸
        A.comap (centralizerSubmodule ℒ (A : Set L)).subtype)) :
    superdim ℒ (derivedSubmodule ℒ) = (2, 0) :=
  superdim_derivedSubmodule_of_finrank_eq_two ℒ hb rfl
    (finrank_derivedSubmodule_eq_two_of_codim_centralizer_eq_one ℒ hA hb.1 hbA.1 hcodimC)

end Proposition3_9

section Proposition3_10

variable {K L : Type*} [Field K] [AddCommGroup L] [Module K L] [Module.Finite K L]
variable (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ]

/-- Proposition 3.10(i) (`\label{pro3.99}`): for a finite-dimensional nilpotent Lie superalgebra
`(L, ℒ)` with `b(L) = (1, 1)`, `b_A(L) = (r, s)` (`r + s = 1`), `C_L(A)` non-abelian, and
`dim (L / C_L(A)) = 1`, if `dim (C_L(A) / A) = 1` then `dim (L / A) = 2`. -/
theorem pro3_99_i {A : Submodule K L} {r s : ℕ}
    (_hN : IsNilpotent ℒ) (hA : IsMaximalAbelianIdeal ℒ A)
    (_hb : HasSuperbreadth ℒ 1 1) (_hbA : HasSubSuperbreadth ℒ A r s) (_hrs : r + s = 1)
    (_hnonab : ¬ IsAbelianSubalgebra ℒ (centralizerSubmodule ℒ (A : Set L)))
    (hcodimC : Module.finrank K (L ⧸ centralizerSubmodule ℒ (A : Set L)) = 1)
    (hdimCA : Module.finrank K
      (↥(centralizerSubmodule ℒ (A : Set L)) ⧸
        A.comap (centralizerSubmodule ℒ (A : Set L)).subtype) = 1) :
    Module.finrank K (L ⧸ A) = 2 := by
  have hAC : A ≤ centralizerSubmodule ℒ (A : Set L) :=
    (isAbelianSubalgebra_iff_le_centralizerSubmodule ℒ).mp hA.2.1
  rw [finrank_quotient_eq_add_of_le hAC, hcodimC, hdimCA]

/-- Proposition 3.10(ii) (`\label{pro3.99}`): for a finite-dimensional nilpotent Lie superalgebra
`(L, ℒ)` with `b(L) = (1, 1)`, `b_A(L) = (r, s)` (`r + s = 1`), `C_L(A)` non-abelian, and
`dim (L / C_L(A)) = 1`, if `dim (C_L(A) / A) ≥ 2` then `superdim ℒ [L, L] = (1, 1)`. -/
theorem pro3_99_ii [NeZero (2 : K)] {A : Submodule K L} {r s : ℕ}
    (_hN : IsNilpotent ℒ) (hA : IsMaximalAbelianIdeal ℒ A)
    (hb : HasSuperbreadth ℒ 1 1) (hbA : HasSubSuperbreadth ℒ A r s) (hrs : r + s = 1)
    (_hnonab : ¬ IsAbelianSubalgebra ℒ (centralizerSubmodule ℒ (A : Set L)))
    (hcodimC : Module.finrank K (L ⧸ centralizerSubmodule ℒ (A : Set L)) = 1)
    (_hdimCA : 2 ≤ Module.finrank K
      (↥(centralizerSubmodule ℒ (A : Set L)) ⧸
        A.comap (centralizerSubmodule ℒ (A : Set L)).subtype)) :
    superdim ℒ (derivedSubmodule ℒ) = (1, 1) :=
  superdim_derivedSubmodule_of_finrank_eq_two ℒ hb rfl
    (finrank_derivedSubmodule_eq_two_of_codim_centralizer_eq_one ℒ hA hb.1 (hrs ▸ hbA.1) hcodimC)

end Proposition3_10

section Lemma3_15_And_Proposition3_16

variable {K L : Type*} [Field K] [AddCommGroup L] [Module K L] [Module.Finite K L]
variable (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ]

private lemma bracketSubmodule_centralizer_top_eq_bracketSubmodule_top_ideal
    {A : Submodule K L} (hA : IsMaximalAbelianIdeal ℒ A)
    (hb : totalBreadth ℒ = 2) (hbA : subTotalBreadth ℒ A = 2) :
    ∃ x : L, subBreadthElem ℒ A x = 2 ∧
      bracketSubmodule ℒ (centralizerSubmodule ℒ (A : Set L)) ⊤ =
        LinearMap.range ((ad ℒ x).domRestrict A) ∧
      bracketSubmodule ℒ (centralizerSubmodule ℒ (A : Set L)) ⊤ = bracketSubmodule ℒ ⊤ A := by
  rcases exists_subBreadthElem_eq_subTotalBreadth ℒ A with ⟨x, hx⟩
  rw [hbA] at hx
  let C := centralizerSubmodule ℒ (A : Set L)
  let V := LinearMap.range ((ad ℒ x).domRestrict A)
  have hV_dim : Module.finrank K ↥V = 2 := by
    rw [← hx, subBreadthElem_def]
  have hrange_cx (c : L) (hc : c ∈ C) : LinearMap.range (ad ℒ (c + x)) = V := by
    have hle : V ≤ LinearMap.range (ad ℒ (c + x)) := by
      rintro _ ⟨⟨a, haA⟩, rfl⟩
      refine ⟨a, ?_⟩
      change bracket ℒ (c + x) a = bracket ℒ x a
      rw [map_add, LinearMap.add_apply, (mem_centralizerSubmodule_iff ℒ).mp hc a haA, zero_add]
    have hle2 : elemBreadth ℒ (c + x) ≤ 2 := hb ▸ elemBreadth_le_totalBreadth ℒ (c + x)
    rw [elemBreadth_def] at hle2
    have hmono := Submodule.finrank_mono hle
    exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm
  have hC_le_V : bracketSubmodule ℒ C ⊤ ≤ V := by
    rw [bracketSubmodule_le_iff]
    intro c hc y _
    have h1 : bracket ℒ (c + x) y ∈ V := by rw [← hrange_cx c hc]; exact ⟨y, rfl⟩
    have h2 : bracket ℒ x y ∈ V := by
      have h0 := hrange_cx 0 C.zero_mem; rw [zero_add] at h0; rw [← h0]; exact ⟨y, rfl⟩
    have hsub := V.sub_mem h1 h2
    have heq : bracket ℒ (c + x) y - bracket ℒ x y = bracket ℒ c y := by
      rw [map_add, LinearMap.add_apply, add_sub_cancel_right]
    rwa [heq] at hsub
  have hAC : A ≤ C := (isAbelianSubalgebra_iff_le_centralizerSubmodule ℒ).mp hA.2.1
  have hV_le_TA : V ≤ bracketSubmodule ℒ ⊤ A := by
    rintro _ ⟨⟨a, haA⟩, rfl⟩; exact bracket_mem_bracketSubmodule ℒ trivial haA
  have hTA_le_C : bracketSubmodule ℒ ⊤ A ≤ bracketSubmodule ℒ C ⊤ := by
    rw [bracketSubmodule_comm ℒ (isGradedIdeal_top ℒ).isGradedSubmodule hA.1.isGradedSubmodule]
    exact bracketSubmodule_mono ℒ hAC le_top
  exact ⟨x, hx, le_antisymm hC_le_V (hV_le_TA.trans hTA_le_C),
    le_antisymm (hC_le_V.trans hV_le_TA) hTA_le_C⟩

private lemma sup_span_singleton_eq_of_finrank_two {S : Submodule K L} {u v : L}
    (hu : u ∈ S) (hv : v ∈ S) (hu0 : u ≠ 0) (hv_not : v ∉ (K ∙ u))
    (hdim : Module.finrank K ↥S = 2) : (K ∙ u) ⊔ (K ∙ v) = S := by
  have hle : (K ∙ u) ⊔ (K ∙ v) ≤ S := sup_le (span_singleton_le hu) (span_singleton_le hv)
  have h := finrank_sup_span_singleton_of_not_mem (K ∙ u) hv_not
  rw [finrank_span_singleton hu0] at h
  exact Submodule.eq_of_le_of_finrank_eq hle (by omega)

omit [Module.Finite K L] in
private lemma mem_span_left_of_mem_sup_of_mem_of_not_mem {I : Submodule K L} {v w z : L}
    (hz_sup : z ∈ (K ∙ v) ⊔ (K ∙ w)) (hzI : z ∈ I) (hvI : v ∈ I) (hwI : w ∉ I) :
    z ∈ (K ∙ v) := by
  rcases Submodule.mem_sup.mp hz_sup with ⟨yv, hyv, yw, hyw, rfl⟩
  rcases Submodule.mem_span_singleton.mp hyw with ⟨s, rfl⟩
  by_cases hs : s = 0
  · simpa [hs] using hyv
  · exfalso; apply hwI
    have hsw : s • w ∈ I := by
      simpa [add_sub_cancel_left] using I.sub_mem hzI (span_singleton_le hvI hyv)
    simpa [hs] using I.smul_mem s⁻¹ hsw

/-- Lemma 3.15 (`\label{lem3.15}`): for a finite-dimensional nilpotent Lie superalgebra `(L, ℒ)`
and a maximal abelian graded ideal `A` with `b(L) = b_A(L) = (r, s)` (`r + s = 2`), we have
`superdim ℒ [C_L(A), L] = (r, s)`. -/
theorem lem3_15 {A : Submodule K L} {r s : ℕ}
    (_hN : IsNilpotent ℒ) (hA : IsMaximalAbelianIdeal ℒ A)
    (hb : HasSuperbreadth ℒ r s) (hbA : HasSubSuperbreadth ℒ A r s) (hrs : r + s = 2) :
    superdim ℒ (bracketSubmodule ℒ (centralizerSubmodule ℒ (A : Set L)) ⊤) = (r, s) := by
  have hb_tot : totalBreadth ℒ = 2 := hrs ▸ hb.1
  have hbA_tot : subTotalBreadth ℒ A = 2 := hrs ▸ hbA.1
  rcases bracketSubmodule_centralizer_top_eq_bracketSubmodule_top_ideal ℒ hA hb_tot hbA_tot with
    ⟨x, hx, hEqV, hEqTA⟩
  set I_C := bracketSubmodule ℒ (centralizerSubmodule ℒ (A : Set L)) ⊤
  have hI_gr : IsGradedSubmodule ℒ I_C :=
    isGradedSubmodule_bracketSubmodule ℒ
      (isGradedSubmodule_centralizerSubmodule ℒ hA.1.isGradedSubmodule)
        (isGradedIdeal_top ℒ).isGradedSubmodule
  have hsum := superdim_add_eq_finrank ℒ hI_gr
  have hdim : Module.finrank K ↥I_C = 2 := by
    rw [(LinearEquiv.ofEq I_C _ hEqV).finrank_eq, ← subBreadthElem_def, hx]
  rw [hdim] at hsum
  rcases hbA with ⟨_, hr0, hs0⟩
  have hEqI : I_C = bracketSubmodule ℒ ⊤ A := hEqTA
  have hr0' : r = 0 ↔ (superdim ℒ I_C).1 = 0 := by
    rw [← Submodule.finrank_eq_zero, ← superdim_fst] at hr0; rwa [hEqI]
  have hs0' : s = 0 ↔ (superdim ℒ I_C).2 = 0 := by
    rw [← Submodule.finrank_eq_zero, ← superdim_snd] at hs0; rwa [hEqI]
  rcases Nat.eq_zero_or_pos r with rfl | hrpos
  · have hs2 : s = 2 := by omega
    subst hs2; exact Prod.ext (hr0'.mp rfl) (by omega)
  · rcases Nat.eq_zero_or_pos s with rfl | hspos
    · have hr2 : r = 2 := by omega
      subst hr2; exact Prod.ext (by omega) (hs0'.mp rfl)
    · have hr1 : r = 1 := by omega
      have hs1 : s = 1 := by omega
      subst hr1 hs1
      have h0ne : (superdim ℒ I_C).1 ≠ 0 := fun h ↦ by have h1 := hr0'.mpr h; omega
      have h1ne : (superdim ℒ I_C).2 ≠ 0 := fun h ↦ by have h1 := hs0'.mpr h; omega
      exact Prod.ext (by omega) (by omega)

/-- For a finite-dimensional Lie superalgebra `(L, ℒ)` over a field of characteristic `≠ 2`, if
`A` is a maximal abelian graded ideal with `totalBreadth ℒ = 2` and `subTotalBreadth ℒ A = 2`,
then `dim [L, L] = 2`. -/
theorem finrank_derivedSubmodule_eq_two_of_subTotalBreadth_eq_two [NeZero (2 : K)]
    {A : Submodule K L} (hA : IsMaximalAbelianIdeal ℒ A)
    (hb_tot : totalBreadth ℒ = 2) (hbA_tot : subTotalBreadth ℒ A = 2) :
    Module.finrank K (derivedSubmodule ℒ) = 2 := by
  rcases bracketSubmodule_centralizer_top_eq_bracketSubmodule_top_ideal ℒ hA hb_tot hbA_tot with
    ⟨x₀, hx₀, hEqV, hEqTA⟩
  have hAC : A ≤ centralizerSubmodule ℒ (A : Set L) :=
    (isAbelianSubalgebra_iff_le_centralizerSubmodule ℒ).mp hA.2.1
  set C := centralizerSubmodule ℒ (A : Set L)
  set I_C := bracketSubmodule ℒ C ⊤
  have hI_dim : Module.finrank K ↥I_C = 2 := by
    rw [(LinearEquiv.ofEq I_C _ hEqV).finrank_eq, ← subBreadthElem_def, hx₀]
  have ha_mem_I_left {a : L} (haA : a ∈ A) (u : L) : bracket ℒ a u ∈ I_C :=
    bracket_mem_bracketSubmodule ℒ (hAC haA) trivial
  have ha_mem_I {a : L} (haA : a ∈ A) (u : L) : bracket ℒ u a ∈ I_C :=
    hEqTA ▸ bracket_mem_bracketSubmodule ℒ trivial haA
  have hI_eq_der : I_C = derivedSubmodule ℒ := by
    refine le_antisymm ((bracketSubmodule_le_iff ℒ).mpr fun c _ y _ ↦
      bracket_mem_derivedSubmodule ℒ c y) ((derivedSubmodule_le_iff ℒ).mpr fun y z ↦ ?_)
    have hyA_le : subBreadthElem ℒ A y ≤ 2 := hbA_tot ▸ subBreadthElem_le_subTotalBreadth ℒ A y
    rcases Nat.eq_zero_or_pos (subBreadthElem ℒ A y) with hy0 | hy_pos
    · rw [subBreadthElem_eq_zero_iff_mem_centralizer] at hy0
      exact bracket_mem_bracketSubmodule ℒ hy0 trivial
    · have hle_I_of_le (hle_ad : LinearMap.range ((ad ℒ y).domRestrict A) ≤
          LinearMap.range (ad ℒ y)) (heq_dim : subBreadthElem ℒ A y = elemBreadth ℒ y) :
          bracket ℒ y z ∈ I_C := by
        have hle_I : LinearMap.range ((ad ℒ y).domRestrict A) ≤ I_C := by
          rintro _ ⟨⟨a, haA⟩, rfl⟩; exact ha_mem_I haA y
        exact hle_I ((Submodule.eq_of_le_of_finrank_eq hle_ad heq_dim) ▸ ⟨z, rfl⟩)
      have hle_ad : LinearMap.range ((ad ℒ y).domRestrict A) ≤ LinearMap.range (ad ℒ y) := by
        rintro _ ⟨⟨a, _⟩, rfl⟩; exact ⟨a, rfl⟩
      have hy_le : elemBreadth ℒ y ≤ 2 := hb_tot ▸ elemBreadth_le_totalBreadth ℒ y
      have hy_mono : subBreadthElem ℒ A y ≤ elemBreadth ℒ y := Submodule.finrank_mono hle_ad
      by_cases hy2 : subBreadthElem ℒ A y = 2
      · exact hle_I_of_le hle_ad (by omega)
      · have hy1 : subBreadthElem ℒ A y = 1 := by omega
        by_cases hy_eb1 : elemBreadth ℒ y ≤ 1
        · exact hle_I_of_le hle_ad (by omega)
        · by_contra hw_not
          set w := bracket ℒ y z
          have hEqI_V : I_C = LinearMap.range ((ad ℒ x₀).domRestrict A) := hEqV
          have hrange_x₀ : LinearMap.range (ad ℒ x₀) = I_C := by
            rw [hEqI_V]
            have hle_ad₀ :
                LinearMap.range ((ad ℒ x₀).domRestrict A) ≤ LinearMap.range (ad ℒ x₀) := by
              rintro _ ⟨⟨a, _⟩, rfl⟩; exact ⟨a, rfl⟩
            have hx₀_le : elemBreadth ℒ x₀ ≤ 2 := hb_tot ▸ elemBreadth_le_totalBreadth ℒ x₀
            have hx₀_mono : subBreadthElem ℒ A x₀ ≤ elemBreadth ℒ x₀ :=
              Submodule.finrank_mono hle_ad₀
            rw [subBreadthElem_def, elemBreadth_def] at hx₀_mono
            rw [elemBreadth_def] at hx₀_le
            rw [subBreadthElem_def] at hx₀
            exact (Submodule.eq_of_le_of_finrank_eq hle_ad₀ (by omega)).symm
          have hR_y_ne : LinearMap.range ((ad ℒ y).domRestrict A) ≠ ⊥ := fun hbot ↦ by
            rw [subBreadthElem_def, hbot, finrank_bot] at hy1; omega
          rw [Submodule.ne_bot_iff] at hR_y_ne
          rcases hR_y_ne with ⟨v₀, ⟨⟨a₀, ha₀A⟩, hv₀_eq⟩, hv₀_ne⟩
          change bracket ℒ y a₀ = v₀ at hv₀_eq; subst hv₀_eq; set v₀ := bracket ℒ y a₀
          have hv₀_I : v₀ ∈ I_C := ha_mem_I ha₀A y
          have hR_y_eq : LinearMap.range ((ad ℒ y).domRestrict A) = (K ∙ v₀) := by
            refine (Submodule.eq_of_le_of_finrank_eq
              (span_singleton_le (S := LinearMap.range ((ad ℒ y).domRestrict A))
                ⟨⟨a₀, ha₀A⟩, rfl⟩) ?_).symm
            change Module.finrank K ↥(K ∙ v₀) = _
            rw [finrank_span_singleton hv₀_ne, ← subBreadthElem_def, hy1]
          have hrange_y : (K ∙ v₀) ⊔ (K ∙ w) = LinearMap.range (ad ℒ y) :=
            sup_span_singleton_eq_of_finrank_two ⟨a₀, rfl⟩ ⟨z, rfl⟩ hv₀_ne
              (fun hm ↦ hw_not (span_singleton_le hv₀_I hm))
              (by rw [← elemBreadth_def]; omega)
          have hnot_le_v₀ : ¬ I_C ≤ (K ∙ v₀) := fun hle ↦ by
            have hdim := Submodule.finrank_mono hle
            rw [finrank_span_singleton hv₀_ne, hI_dim] at hdim; omega
          rw [IsConcreteLE.not_le_iff_exists] at hnot_le_v₀
          rcases hnot_le_v₀ with ⟨u₁_raw, hu₁_I, hu₁_not_v₀⟩
          have hu₁_R : u₁_raw ∈ LinearMap.range ((ad ℒ x₀).domRestrict A) := by
            rwa [hEqI_V] at hu₁_I
          rcases hu₁_R with ⟨⟨a_raw, ha_rawA⟩, ha_raw_eq⟩
          change bracket ℒ x₀ a_raw = u₁_raw at ha_raw_eq
          have h_hom_a : ∃ (ia : ZMod 2) (a : L),
              a ∈ A ∧ a ∈ ℒ ia ∧ bracket ℒ x₀ a ∉ (K ∙ v₀) := by
            by_cases h0 : bracket ℒ x₀ (proj ℒ 0 a_raw) ∈ (K ∙ v₀)
            · refine ⟨1, proj ℒ 1 a_raw, hA.1.isGradedSubmodule 1 a_raw ha_rawA, proj_mem ℒ 1 a_raw,
              fun h1 ↦ ?_⟩
              apply hu₁_not_v₀; rw [← ha_raw_eq, ← proj_zero_add_proj_one ℒ a_raw, map_add]
              exact (K ∙ v₀).add_mem h0 h1
            · exact ⟨0, proj ℒ 0 a_raw, hA.1.isGradedSubmodule 0 a_raw ha_rawA, proj_mem ℒ 0 a_raw,
              h0⟩
          rcases h_hom_a with ⟨ia, a, haA, hia, hu₁_not⟩
          set u₁ := bracket ℒ x₀ a
          have hu₁_I' : u₁ ∈ I_C := ha_mem_I haA x₀
          have hu₁_ne : u₁ ≠ 0 := fun h0 ↦ hu₁_not (h0 ▸ Submodule.zero_mem _)
          have hspan_I : (K ∙ v₀) ⊔ (K ∙ u₁) = I_C :=
            sup_span_singleton_eq_of_finrank_two hv₀_I hu₁_I' hv₀_ne hu₁_not hI_dim
          have h_hom_x : ∃ (ix : ZMod 2) (x' : L),
              x' ∈ ℒ ix ∧ bracket ℒ x' a ∉ (K ∙ v₀) ∧ (x' = proj ℒ 0 x₀ ∨ x' = proj ℒ 1 x₀) := by
            by_cases h0 : bracket ℒ (proj ℒ 0 x₀) a ∈ (K ∙ v₀)
            · refine ⟨1, proj ℒ 1 x₀, proj_mem ℒ 1 x₀, fun h1 ↦ ?_, Or.inr rfl⟩
              apply hu₁_not; dsimp [u₁]
              rw [← proj_zero_add_proj_one ℒ x₀, map_add, LinearMap.add_apply]
              exact (K ∙ v₀).add_mem h0 h1
            · exact ⟨0, proj ℒ 0 x₀, proj_mem ℒ 0 x₀, h0, Or.inl rfl⟩
          rcases h_hom_x with ⟨ix, x', hix, hx'_not, hx'_proj⟩
          have hya_mem : bracket ℒ y a ∈ (K ∙ v₀) := by rw [← hR_y_eq]; exact ⟨⟨a, haA⟩, rfl⟩
          rcases Submodule.mem_span_singleton.mp hya_mem with ⟨α, hα⟩
          have hx₀a₀_I : bracket ℒ x₀ a₀ ∈ I_C := by rw [← hrange_x₀]; exact ⟨a₀, rfl⟩
          rw [← hspan_I] at hx₀a₀_I
          rcases Submodule.mem_sup.mp hx₀a₀_I with ⟨yv, hyv, yu, hyu, hx₀a₀_eq⟩
          rcases Submodule.mem_span_singleton.mp hyv with ⟨β, rfl⟩
          rcases Submodule.mem_span_singleton.mp hyu with ⟨γ, rfl⟩
          have htry_xt (t : K) (ht0 : t ≠ 0) (hdet : β + (1 - γ * α) * t ≠ 0) : False := by
            let v₁ := u₁ + (t * α) • v₀
            let v₂ := γ • u₁ + (β + t) • v₀
            have hv₁_mem : v₁ ∈ LinearMap.range (ad ℒ (x₀ + t • y)) :=
              ⟨a, by
                rw [ad_apply, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, ← hα]
                dsimp [v₁, u₁]; rw [mul_smul]⟩
            have hv₂_mem : v₂ ∈ LinearMap.range (ad ℒ (x₀ + t • y)) :=
              ⟨a₀, by
                rw [ad_apply, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
                  ← hx₀a₀_eq]
                dsimp [v₂, v₀]; rw [add_smul]; abel⟩
            have hv₁_ne : v₁ ≠ 0 := fun h0 ↦ hu₁_not (by
              have heq : u₁ = -(t * α) • v₀ := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left h0
              rw [heq]; exact (K ∙ v₀).smul_mem _ (Submodule.mem_span_singleton_self v₀))
            have hv₂_not_v₁ : v₂ ∉ (K ∙ v₁) := by
              intro hm; rcases Submodule.mem_span_singleton.mp hm with ⟨c, hc⟩
              have hcomb : (γ - c) • u₁ + ((β + t) - c * (t * α)) • v₀ = 0 := by
                dsimp [v₁, v₂] at hc; rw [smul_add, smul_smul] at hc
                calc (γ - c) • u₁ + ((β + t) - c * (t * α)) • v₀
                    = (γ • u₁ + (β + t) • v₀) - (c • u₁ + (c * (t * α)) • v₀) := by
                      rw [sub_smul, sub_smul]; abel
                  _ = 0 := sub_eq_zero.mpr hc.symm
              have hγc : γ - c = 0 := by
                by_contra hne; apply hu₁_not
                have heq : u₁ = -((γ - c)⁻¹ * ((β + t) - c * (t * α))) • v₀ := by
                  have h2 := congrArg ((γ - c)⁻¹ • ·) (eq_neg_of_add_eq_zero_left hcomb)
                  simpa [smul_smul, inv_mul_cancel₀ hne, neg_smul] using h2
                rw [heq]; exact (K ∙ v₀).smul_mem _ (Submodule.mem_span_singleton_self v₀)
              have hβc : (β + t) - c * (t * α) = 0 := by
                rw [hγc, zero_smul, zero_add] at hcomb; by_contra hne; apply hv₀_ne
                have h2 := congrArg (((β + t) - c * (t * α))⁻¹ • ·) hcomb
                simpa [smul_smul, inv_mul_cancel₀ hne] using h2
              rw [(sub_eq_zero.mp hγc).symm] at hβc; apply hdet
              have hlin : β + (1 - γ * α) * t = (β + t) - γ * (t * α) := by ring
              rwa [hlin]
            have hsp_v : (K ∙ v₁) ⊔ (K ∙ v₂) = I_C :=
              sup_span_singleton_eq_of_finrank_two
                (I_C.add_mem hu₁_I' (I_C.smul_mem (t * α) hv₀_I))
                (I_C.add_mem (I_C.smul_mem γ hu₁_I') (I_C.smul_mem (β + t) hv₀_I))
                hv₁_ne hv₂_not_v₁ hI_dim
            have hx₀z_I : bracket ℒ x₀ z ∈ I_C := by rw [← hrange_x₀]; exact ⟨z, rfl⟩
            have hw_t_not : bracket ℒ x₀ z + t • w ∉ (K ∙ v₁) ⊔ (K ∙ v₂) := by
              rw [hsp_v]; intro hm; apply hw_not
              have hsub := I_C.sub_mem hm hx₀z_I; rw [add_sub_cancel_left] at hsub
              simpa [ht0] using I_C.smul_mem t⁻¹ hsub
            exact three_le_elemBreadth_of_mem_range' ℒ hv₁_mem hv₂_mem
              ⟨z, by rw [ad_apply, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]⟩
              hv₁_ne hv₂_not_v₁ hw_t_not hb_tot.le
          by_cases hd1 : β + (1 - γ * α) * 1 ≠ 0
          · exact htry_xt 1 one_ne_zero hd1
          · push Not at hd1
            by_cases h1ga : 1 - γ * α ≠ 0
            · have hdet2 : β + (1 - γ * α) * 2 ≠ 0 := by
                have hlin : β + (1 - γ * α) * 2 = (β + (1 - γ * α) * 1) + (1 - γ * α) := by ring
                rw [hlin, hd1, zero_add]; exact h1ga
              exact htry_xt 2 (NeZero.ne (2 : K)) hdet2
            · push Not at h1ga
              have hax'_not : bracket ℒ a x' ∉ (K ∙ v₀) :=
                bracket_not_mem_of_skew_not_mem ℒ hix hia hx'_not
              have hax'_I : bracket ℒ a x' ∈ I_C := ha_mem_I_left haA x'
              have haz_I : bracket ℒ a z ∈ I_C := ha_mem_I_left haA z
              have hyx'_mem : bracket ℒ y x' ∈ (K ∙ v₀) ⊔ (K ∙ w) := by
                rw [hrange_y]; exact ⟨x', rfl⟩
              rcases Submodule.mem_sup.mp hyx'_mem with ⟨yv', hyv', yw', hyw', hyx'_eq⟩
              rcases Submodule.mem_span_singleton.mp hyv' with ⟨r, rfl⟩
              rcases Submodule.mem_span_singleton.mp hyw' with ⟨s', rfl⟩
              set haz := bracket ℒ a z
              have hw_haz_not_I : w + haz ∉ I_C := fun hm ↦ hw_not (by
                simpa [add_sub_cancel_right] using I_C.sub_mem hm haz_I)
              have hm_ya_a₀ : v₀ ∈ LinearMap.range (ad ℒ (y + a)) :=
                ⟨a₀, show bracket ℒ (y + a) a₀ = v₀ by
                  rw [map_add, LinearMap.add_apply, hA.2.1 a haA a₀ ha₀A, add_zero]⟩
              have hm_ya_z : w + haz ∈ LinearMap.range (ad ℒ (y + a)) :=
                ⟨z, by rw [ad_apply, map_add, LinearMap.add_apply]⟩
              have hy_a_in_v₀ (u : L) (r_u s_u : K) (hu_eq : r_u • v₀ + s_u • w = bracket ℒ y u) :
                  bracket ℒ a u - s_u • haz ∈ (K ∙ v₀) := by
                by_contra hnot
                have hm_u : bracket ℒ a u - s_u • haz ∈ LinearMap.range (ad ℒ (y + a)) := by
                  have heq : bracket ℒ a u - s_u • haz =
                      bracket ℒ (y + a) u - r_u • v₀ - s_u • (w + haz) := by
                    rw [map_add, LinearMap.add_apply, ← hu_eq, smul_add]; abel
                  rw [heq]
                  exact (LinearMap.range (ad ℒ (y + a))).sub_mem
                    ((LinearMap.range (ad ℒ (y + a))).sub_mem ⟨u, rfl⟩
                      ((LinearMap.range (ad ℒ (y + a))).smul_mem r_u hm_ya_a₀))
                    ((LinearMap.range (ad ℒ (y + a))).smul_mem s_u hm_ya_z)
                have hsp := sup_span_singleton_eq_of_finrank_two hv₀_I
                  (I_C.sub_mem (ha_mem_I_left haA u) (I_C.smul_mem s_u haz_I)) hv₀_ne hnot hI_dim
                exact three_le_elemBreadth_of_mem_range' ℒ hm_ya_a₀ hm_u hm_ya_z
                  hv₀_ne hnot (hsp ▸ hw_haz_not_I) hb_tot.le
              by_cases hd_not : bracket ℒ a x' - s' • haz ∉ (K ∙ v₀)
              · exact False.elim (hd_not (hy_a_in_v₀ x' r s' hyx'_eq))
              · push Not at hd_not
                have hs'_ne : s' ≠ 0 := fun hs0 ↦ hax'_not (by simpa [hs0] using hd_not)
                have hhaz_not : haz ∉ (K ∙ v₀) := fun hm ↦ hax'_not (by
                  simpa [sub_add_cancel] using (K ∙ v₀).add_mem hd_not ((K ∙ v₀).smul_mem s' hm))
                have hα_ne : α ≠ 0 := fun hα0 ↦ by
                  rw [hα0, mul_zero, sub_zero] at h1ga; exact one_ne_zero h1ga
                have hya_ne : bracket ℒ y a ≠ 0 := by
                  rw [← hα]; exact smul_ne_zero hα_ne hv₀_ne
                have hay_ne : bracket ℒ a y ≠ 0 := fun h0 ↦ hya_ne
                  ((bracket_eq_zero_comm_of_mem_left ℒ hia y).mp h0)
                have hu₁α_ne : u₁ + α • v₀ ≠ 0 := fun h0 ↦ hu₁_not (by
                  have heq : u₁ = (-α) • v₀ := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left h0
                  rw [heq]; exact (K ∙ v₀).smul_mem _ (Submodule.mem_span_singleton_self v₀))
                have hu₁α_I : u₁ + α • v₀ ∈ I_C := I_C.add_mem hu₁_I' (I_C.smul_mem α hv₀_I)
                have hx₀z_I : bracket ℒ x₀ z ∈ I_C := by rw [← hrange_x₀]; exact ⟨z, rfl⟩
                have hinf_v₀_u₁α : (K ∙ v₀) ⊓ (K ∙ (u₁ + α • v₀)) = ⊥ := by
                  refine inf_span_singleton_eq_bot_of_not_mem (K ∙ v₀) fun hm ↦ hu₁_not ?_
                  simpa [add_sub_cancel_right] using
                    (K ∙ v₀).sub_mem hm ((K ∙ v₀).smul_mem α (Submodule.mem_span_singleton_self v₀))
                have h_au_eq (u : L) (r_u s_u : K) (hu_eq : r_u • v₀ + s_u • w = bracket ℒ y u) :
                    bracket ℒ a u = s_u • haz := by
                  have h1 := hy_a_in_v₀ u r_u s_u hu_eq
                  have hx₀u_I : bracket ℒ x₀ u ∈ I_C := by rw [← hrange_x₀]; exact ⟨u, rfl⟩
                  let q₁ := bracket ℒ x₀ u + r_u • v₀ - s_u • bracket ℒ x₀ z
                  have hq₁_I : q₁ ∈ I_C := I_C.sub_mem
                    (I_C.add_mem hx₀u_I (I_C.smul_mem r_u hv₀_I)) (I_C.smul_mem s_u hx₀z_I)
                  have hq₁_sp : q₁ ∈ (K ∙ (u₁ + α • v₀)) := by
                    by_contra hnot
                    have hm1 : u₁ + α • v₀ ∈ LinearMap.range (ad ℒ (x₀ + y)) :=
                      ⟨a, by rw [ad_apply, map_add, LinearMap.add_apply, ← hα, add_comm]⟩
                    have hm2 : bracket ℒ x₀ z + w ∈ LinearMap.range (ad ℒ (x₀ + y)) :=
                      ⟨z, by rw [ad_apply, map_add, LinearMap.add_apply]⟩
                    have hm3 : q₁ ∈ LinearMap.range (ad ℒ (x₀ + y)) := by
                      have heq : q₁ = bracket ℒ (x₀ + y) u - s_u • (bracket ℒ x₀ z + w) := by
                        rw [map_add, LinearMap.add_apply, ← hu_eq, smul_add]; dsimp [q₁]; abel
                      rw [heq]
                      exact (LinearMap.range (ad ℒ (x₀ + y))).sub_mem ⟨u, rfl⟩
                        ((LinearMap.range (ad ℒ (x₀ + y))).smul_mem s_u hm2)
                    have hsp :=
                      sup_span_singleton_eq_of_finrank_two hu₁α_I hq₁_I hu₁α_ne hnot hI_dim
                    have hnot3 : bracket ℒ x₀ z + w ∉ (K ∙ (u₁ + α • v₀)) ⊔ (K ∙ q₁) := by
                      rw [hsp]; intro hm; apply hw_not
                      simpa [add_sub_cancel_left] using I_C.sub_mem hm hx₀z_I
                    exact three_le_elemBreadth_of_mem_range' ℒ hm1 hm3 hm2
                      hu₁α_ne hnot hnot3 hb_tot.le
                  have hq₂_sp : q₁ + (bracket ℒ a u - s_u • haz) ∈ (K ∙ (u₁ + α • v₀)) := by
                    by_contra hnot
                    have hm1 : u₁ + α • v₀ ∈ LinearMap.range (ad ℒ (x₀ + y + a)) :=
                      ⟨a, by
                        rw [ad_apply, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
                          ← hα, hA.2.1 a haA a haA, add_zero, add_comm]⟩
                    have hm2 : bracket ℒ x₀ z + w + haz ∈ LinearMap.range (ad ℒ (x₀ + y + a)) :=
                      ⟨z, by
                        rw [ad_apply, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply]⟩
                    have hm3 : q₁ + (bracket ℒ a u - s_u • haz) ∈
                        LinearMap.range (ad ℒ (x₀ + y + a)) := by
                      have heq : q₁ + (bracket ℒ a u - s_u • haz) =
                          bracket ℒ (x₀ + y + a) u - s_u • (bracket ℒ x₀ z + w + haz) := by
                        rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, ← hu_eq,
                          smul_add, smul_add]; dsimp [q₁]; abel
                      rw [heq]
                      exact (LinearMap.range (ad ℒ (x₀ + y + a))).sub_mem ⟨u, rfl⟩
                        ((LinearMap.range (ad ℒ (x₀ + y + a))).smul_mem s_u hm2)
                    have hsp := sup_span_singleton_eq_of_finrank_two hu₁α_I
                      (I_C.add_mem hq₁_I
                        (I_C.sub_mem (ha_mem_I_left haA u) (I_C.smul_mem s_u haz_I)))
                      hu₁α_ne hnot hI_dim
                    have hnot3 : bracket ℒ x₀ z + w + haz ∉
                        (K ∙ (u₁ + α • v₀)) ⊔ (K ∙ (q₁ + (bracket ℒ a u - s_u • haz))) := by
                      rw [hsp]; intro hm; apply hw_not
                      have hsub := I_C.sub_mem (I_C.sub_mem hm haz_I) hx₀z_I
                      simpa [add_sub_cancel_left] using hsub
                    exact three_le_elemBreadth_of_mem_range' ℒ hm1 hm3 hm2
                      hu₁α_ne hnot hnot3 hb_tot.le
                  have h2 : bracket ℒ a u - s_u • haz ∈ (K ∙ (u₁ + α • v₀)) := by
                    simpa [add_sub_cancel_left] using (K ∙ (u₁ + α • v₀)).sub_mem hq₂_sp hq₁_sp
                  have hmem_bot : bracket ℒ a u - s_u • haz ∈ (K ∙ v₀) ⊓ (K ∙ (u₁ + α • v₀)) :=
                    ⟨h1, h2⟩
                  rw [hinf_v₀_u₁α, Submodule.mem_bot] at hmem_bot
                  exact sub_eq_zero.mp hmem_bot
                have hyy_mem : bracket ℒ y y ∈ (K ∙ v₀) ⊔ (K ∙ w) := by
                  rw [hrange_y]; exact ⟨y, rfl⟩
                rcases Submodule.mem_sup.mp hyy_mem with ⟨yv_y, hyv_y, yw_y, hyw_y, hyy_eq⟩
                rcases Submodule.mem_span_singleton.mp hyv_y with ⟨r_y, rfl⟩
                rcases Submodule.mem_span_singleton.mp hyw_y with ⟨c_w, rfl⟩
                have hay_eq : bracket ℒ a y = c_w • haz := h_au_eq y r_y c_w hyy_eq
                rcases eq_zero_or_eq_one ia with rfl | rfl
                · have hay_eq' : bracket ℒ a y = -(α • v₀) := by
                    rw [← proj_zero_add_proj_one ℒ y, map_add,
                      bracket_skew hia (proj_mem ℒ 0 y), bracket_skew hia (proj_mem ℒ 1 y),
                      (by decide : koszulSign 0 0 = 1), (by decide : koszulSign 0 1 = 1),
                      one_smul, one_smul, ← neg_add, ← LinearMap.add_apply, ← map_add,
                      proj_zero_add_proj_one ℒ y, hα]
                  have hcw_ne : c_w ≠ 0 := fun hc0 ↦ hay_ne (by simp [hay_eq, hc0])
                  apply hhaz_not
                  have hhaz_v₀ : haz = (-(c_w⁻¹ * α)) • v₀ := by
                    have h2 := congrArg (c_w⁻¹ • ·) (hay_eq.symm.trans hay_eq')
                    simpa [smul_smul, inv_mul_cancel₀ hcw_ne, neg_smul] using h2
                  exact Submodule.mem_span_singleton.mpr ⟨_, hhaz_v₀.symm⟩
                · set y₀ := proj ℒ 0 y
                  have hyy₀_mem : bracket ℒ y y₀ ∈ (K ∙ v₀) ⊔ (K ∙ w) := by
                    rw [hrange_y]; exact ⟨y₀, rfl⟩
                  rcases Submodule.mem_sup.mp hyy₀_mem with ⟨yv₀, hyv₀, yw₀, hyw₀, hyy₀_eq⟩
                  rcases Submodule.mem_span_singleton.mp hyv₀ with ⟨r₀, rfl⟩
                  rcases Submodule.mem_span_singleton.mp hyw₀ with ⟨s₀, rfl⟩
                  have hay₀_eq : bracket ℒ a y₀ = s₀ • haz := h_au_eq y₀ r₀ s₀ hyy₀_eq
                  have hsum_y₀ : -((2 : K) • bracket ℒ a y₀) = α • v₀ - c_w • haz := by
                    have hya_split : bracket ℒ y a = bracket ℒ y₀ a + bracket ℒ (proj ℒ 1 y) a := by
                      rw [← LinearMap.add_apply, ← map_add, proj_zero_add_proj_one ℒ y]
                    have hay_split :
                        bracket ℒ a y = -bracket ℒ y₀ a + bracket ℒ (proj ℒ 1 y) a := by
                      rw [← proj_zero_add_proj_one ℒ y, map_add,
                        bracket_skew hia (proj_mem ℒ 0 y), bracket_skew hia (proj_mem ℒ 1 y),
                        koszulSign_zero_right, koszulSign_one_one, one_smul, Units.neg_smul,
                        one_smul, neg_neg, proj_zero_add_proj_one]
                    have hay₀_comm : bracket ℒ a y₀ = -bracket ℒ y₀ a := by
                      rw [bracket_skew hia (proj_mem ℒ 0 y), (by decide : koszulSign 1 0 = 1),
                        one_smul]
                    rw [two_smul, hα, ← hay_eq, hya_split, hay_split, hay₀_comm]
                    abel
                  rw [hay₀_eq, smul_smul] at hsum_y₀
                  have h1 : α • v₀ = (c_w - (2 : K) * s₀) • haz := by
                    have h0 := eq_add_of_sub_eq hsum_y₀.symm
                    rw [sub_smul]; exact h0.trans (by abel)
                  have hcoeff_ne : c_w - (2 : K) * s₀ ≠ 0 := fun h0 ↦ by
                    rw [h0, zero_smul] at h1
                    exact smul_ne_zero hα_ne hv₀_ne h1
                  apply hhaz_not
                  have hhaz_v₀ : haz = ((c_w - (2 : K) * s₀)⁻¹ * α) • v₀ := by
                    have h2 := congrArg ((c_w - (2 : K) * s₀)⁻¹ • ·) h1.symm
                    simpa [smul_smul, inv_mul_cancel₀ hcoeff_ne] using h2
                  exact Submodule.mem_span_singleton.mpr ⟨_, hhaz_v₀.symm⟩
  rw [← hI_eq_der]
  exact hI_dim

/-- Proposition 3.16 (`\label{pr3.16}`): for a finite-dimensional nilpotent Lie superalgebra
`(L, ℒ)` and a maximal abelian graded ideal `A` with `b(L) = b_A(L) = (r, s)` (`r + s = 2`),
we have `superdim ℒ [L, L] = (r, s)`. -/
theorem pr3_16 [NeZero (2 : K)] {A : Submodule K L} {r s : ℕ}
    (_hN : IsNilpotent ℒ) (hA : IsMaximalAbelianIdeal ℒ A)
    (hb : HasSuperbreadth ℒ r s) (hbA : HasSubSuperbreadth ℒ A r s) (hrs : r + s = 2) :
    superdim ℒ (derivedSubmodule ℒ) = (r, s) :=
  superdim_derivedSubmodule_of_finrank_eq_two ℒ hb hrs
    (finrank_derivedSubmodule_eq_two_of_subTotalBreadth_eq_two ℒ hA (hrs ▸ hb.1) (hrs ▸ hbA.1))

end Lemma3_15_And_Proposition3_16

end Papers.arxiv_2209_02507
