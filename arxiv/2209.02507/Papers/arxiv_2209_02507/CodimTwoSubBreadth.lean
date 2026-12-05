module

public import Papers.arxiv_2209_02507.UnitSubBreadth
import Papers.arxiv_2209_02507.CentralizerReduction
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Maximal Abelian Ideals of Codimension at Least Two in Centralizers

Formalization of Propositions 3.11–3.14 of A. Shamsaki, P. Niroomand, and M. Ladra,
*On the nilpotent Lie superalgebras of small superbreadth* (`arXiv:2209.02507`), treating
finite-dimensional nilpotent Lie superalgebras `(L, ℒ)` of superbreadth `2` with a maximal
abelian graded ideal `A` of relative breadth `1`.

## Main declarations

- `Papers.«arxiv-2209.02507».prr3_10`:
  Proposition 3.11 (sharp repair: for `b(L) = 2`, `b_A(L) = 1`, and `dim (L / C_L(A)) ≥ 2`,
  either `dim [L, L] = 2`, or `dim (A / Z(L)) = 1` and `dim (L / Z(L)) = 3`; see
  `CodimTwoCounterexamples` for the 6-dimensional counterexample `not_prr3_10` with
  `dim [L, L] = 3`).
- `Papers.«arxiv-2209.02507».pro3_10`:
  Proposition 3.12 (`b(L) = (2, 0)` and `b_A(L) = (1, 0)` dichotomy).
- `Papers.«arxiv-2209.02507».pro_131`:
  Proposition 3.13 (`b(L) = (0, 2)` and `b_A(L) = (0, 1)` implies `dim [L, L] = (0, 2)`).
- `Papers.«arxiv-2209.02507».pr3_14`:
  Proposition 3.14 (`b(L) = (1, 1)` and `b_A(L) = (r, s)` with `r + s = 1` implies either
  `dim (A / Z(L)) = 1` with `dim (L / Z(L)) ≤ 3`, or `superdim ℒ [L, L] = (1, 1)`).

## Source correspondence

- `main.tex` (`arXiv:2209.02507`, lines 565–685):
  Propositions `\label{prr3.10}`, `\label{pro3.10}`, `\label{pro.131}`, and `\label{pr3.14}`.

## Formalization notes

- Proposition 3.11 (`\label{prr3.10}`, `main.tex` lines 565–606): in Case 2 (`C_L(A) = A`),
  the dimension calculation in lines 594–595 miswrites the sign of `dim (C_L(A) ∩ ker ad_x)`
  and concludes `dim [L, L] = 2`. On the 6-dimensional free 2-step nilpotent Lie algebra on
  three generators (`not_prr3_10` in `CodimTwoCounterexamples`), `b(L) = 2`, `b_A(L) = 1`, and
  `dim (L / C_L(A)) = 2`, yet `dim [L, L] = 3` (while `dim (A / Z(L)) = 1` and
  `dim (L / Z(L)) = 3`, so Propositions 3.12 and 3.14 remain valid).
-/

public section

namespace Papers.arxiv_2209_02507

open LieSuperalgebra hiding Module Subalgebra
open Superalgebra
open scoped LieSuperalgebra

section LinearAndGradingHelpers

variable {K L : Type*} [Field K] [AddCommGroup L] [Module K L]

private lemma finrank_quotient_eq_add_of_le [Module.Finite K L]
    {I J : Submodule K L} (hIJ : I ≤ J) :
    Module.finrank K (L ⧸ I) =
      Module.finrank K (L ⧸ J) + Module.finrank K (↥J ⧸ I.comap J.subtype) := by
  let f : ↥J →ₗ[K] (L ⧸ I) := I.mkQ.domRestrict J
  have hker : LinearMap.ker f = I.comap J.subtype := by
    ext x; simp [f, Submodule.Quotient.mk_eq_zero]
  have hrange : LinearMap.range f = J.map I.mkQ := by ext q; simp [f]
  have hdim1 : Module.finrank K (↥J ⧸ I.comap J.subtype) = Module.finrank K ↥(J.map I.mkQ) := by
    rw [← hker, ← hrange]; exact f.quotKerEquivRange.finrank_eq
  have hdim2 := (Submodule.finrank_quotient_add_finrank (J.map I.mkQ)).symm
  rw [(Submodule.quotientQuotientEquivQuotient I J hIJ).finrank_eq] at hdim2; omega

private lemma span_singleton_le {S : Submodule K L} {x : L} (hx : x ∈ S) : (K ∙ x) ≤ S :=
  (Submodule.span_singleton_le_iff_mem x S).mpr hx

private lemma exists_mem_sdiff_of_finrank_quotient_pos
    {I : Submodule K L} (hpos : 0 < Module.finrank K (L ⧸ I)) : ∃ u : L, u ∉ I := by
  by_contra hall; push Not at hall
  have hsub : Subsingleton (L ⧸ I) :=
    Submodule.Quotient.subsingleton_iff.mpr (eq_top_iff.mpr fun x _ ↦ hall x)
  have h0 : Module.finrank K (L ⧸ I) = 0 := Module.finrank_zero_of_subsingleton
  omega

private lemma inf_span_singleton_eq_bot_of_not_mem (S : Submodule K L) {v : L} (hv : v ∉ S) :
    S ⊓ (K ∙ v) = ⊥ := by
  rw [eq_bot_iff]; intro w ⟨hwS, hwv⟩
  rcases Submodule.mem_span_singleton.mp hwv with ⟨c, rfl⟩
  by_cases hc : c = 0
  · simp [hc]
  · exfalso; exact hv (by simpa [hc] using S.smul_mem c⁻¹ hwS)

private lemma finrank_sup_span_singleton_of_not_mem [Module.Finite K L]
    (S : Submodule K L) {v : L} (hv : v ∉ S) :
    Module.finrank K ↥(S ⊔ (K ∙ v)) = Module.finrank K ↥S + 1 := by
  have hv0 : v ≠ 0 := fun h0 ↦ hv (h0.symm ▸ S.zero_mem)
  have h := Submodule.finrank_sup_add_finrank_inf_eq S (K ∙ v)
  rw [inf_span_singleton_eq_bot_of_not_mem S hv, finrank_bot, add_zero,
    finrank_span_singleton hv0] at h
  exact h

private lemma sup_span_singleton_eq_of_finrank_two [Module.Finite K L]
    {S : Submodule K L} {u v : L} (hu : u ∈ S) (hv : v ∈ S) (hu0 : u ≠ 0)
    (hv_not : v ∉ (K ∙ u)) (hdim : Module.finrank K ↥S = 2) : (K ∙ u) ⊔ (K ∙ v) = S := by
  have h := finrank_sup_span_singleton_of_not_mem (K ∙ u) hv_not
  rw [finrank_span_singleton hu0] at h
  exact Submodule.eq_of_le_of_finrank_eq
    (sup_le (span_singleton_le hu) (span_singleton_le hv)) (by omega)

private lemma mem_span_singleton_symm {u v : L} (hu0 : u ≠ 0) (hu : u ∈ (K ∙ v)) : v ∈ (K ∙ u) := by
  rcases Submodule.mem_span_singleton.mp hu with ⟨r, hr⟩
  have hr0 : r ≠ 0 := fun hr0 ↦ hu0 (by simpa [hr0] using hr.symm)
  rw [← show r⁻¹ • (r • v) = v by rw [smul_smul, inv_mul_cancel₀ hr0, one_smul], hr]
  exact (K ∙ u).smul_mem r⁻¹ (Submodule.mem_span_singleton_self u)

private lemma exists_one_or_two_not_mem (S : Submodule K L) {u v : L} (hv : v ∉ S) :
    (u + v ∉ S) ∨ (u + (2 : K) • v ∉ S) := by
  by_contra hboth; push Not at hboth; apply hv
  have heq : v = (u + (2 : K) • v) - (u + v) := by rw [two_smul]; abel
  rw [heq]; exact S.sub_mem hboth.2 hboth.1

private lemma two_le_finrank_of_mem [Module.Finite K L] {S : Submodule K L} {u v : L}
    (hu : u ∈ S) (hv : v ∈ S) (hu0 : u ≠ 0) (hv_not : v ∉ (K ∙ u)) : 2 ≤ Module.finrank K ↥S := by
  have hdim := finrank_sup_span_singleton_of_not_mem (K ∙ u) hv_not
  rw [finrank_span_singleton hu0] at hdim
  have hmono := Submodule.finrank_mono (sup_le (span_singleton_le hu) (span_singleton_le hv)); omega

private lemma mem_span_singleton_pair_of_finrank_le_two [Module.Finite K L]
    {S : Submodule K L} (hS : Module.finrank K ↥S ≤ 2) {u v w : L}
    (hu : u ∈ S) (hv : v ∈ S) (hw : w ∈ S) (hu0 : u ≠ 0) (hv_not : v ∉ (K ∙ u)) :
    ∃ r s : K, w = r • u + s • v := by
  have hle : (K ∙ u) ⊔ (K ∙ v) ≤ S := sup_le (span_singleton_le hu) (span_singleton_le hv)
  have hdim := finrank_sup_span_singleton_of_not_mem (K ∙ u) hv_not
  rw [finrank_span_singleton hu0] at hdim
  have hmono := Submodule.finrank_mono hle
  have heq := Submodule.eq_of_le_of_finrank_eq hle (by omega)
  rcases Submodule.mem_sup.mp (heq ▸ hw : w ∈ (K ∙ u) ⊔ (K ∙ v)) with ⟨yu, hyu, yv, hyv, rfl⟩
  rcases Submodule.mem_span_singleton.mp hyu with ⟨r, rfl⟩
  rcases Submodule.mem_span_singleton.mp hyv with ⟨s, rfl⟩
  exact ⟨r, s, rfl⟩

end LinearAndGradingHelpers

section BreadthAndQuotientHelpers

variable {K L : Type*} [Field K] [AddCommGroup L] [Module K L]
variable (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ]

private lemma three_le_elemBreadth_of_mem_range' [Module.Finite K L] {x a b c : L}
    (ha : a ∈ LinearMap.range (ad ℒ x)) (hb : b ∈ LinearMap.range (ad ℒ x))
    (hc : c ∈ LinearMap.range (ad ℒ x)) (ha0 : a ≠ 0) (hb_not : b ∉ (K ∙ a))
    (hc_not : c ∉ (K ∙ a) ⊔ (K ∙ b)) (htot : totalBreadth ℒ ≤ 2) : False := by
  have hle : ((K ∙ a) ⊔ (K ∙ b)) ⊔ (K ∙ c) ≤ LinearMap.range (ad ℒ x) :=
    sup_le (sup_le (span_singleton_le ha) (span_singleton_le hb)) (span_singleton_le hc)
  have hdim2 := finrank_sup_span_singleton_of_not_mem (K ∙ a) hb_not
  rw [finrank_span_singleton ha0] at hdim2
  have hdim3 := finrank_sup_span_singleton_of_not_mem ((K ∙ a) ⊔ (K ∙ b)) hc_not
  rw [hdim2] at hdim3
  have hmono := Submodule.finrank_mono hle
  have hle_tot := elemBreadth_le_totalBreadth ℒ x; rw [elemBreadth_def] at hle_tot; omega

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

private lemma bracket_skew_neg_of_koszul_one {i j : ZMod 2} {x y : L}
    (hx : x ∈ ℒ i) (hy : y ∈ ℒ j) (hk : koszulSign i j = 1) :
    bracket ℒ x y = -bracket ℒ y x := by
  rw [bracket_skew hx hy, hk, one_smul]

private lemma bracket_right_mem_range_ad_domRestrict {i : ZMod 2} {u : L} (hu : u ∈ ℒ i)
    {S : Submodule K L} (hS : IsGradedSubmodule ℒ S) {c : L} (hc : c ∈ S) :
    bracket ℒ c u ∈ LinearMap.range ((ad ℒ u).domRestrict S) := by
  have hmem (k : ZMod 2) : bracket ℒ (proj ℒ k c) u ∈ LinearMap.range ((ad ℒ u).domRestrict S) :=
    bracket_mem_of_skew_mem ℒ hu (proj_mem ℒ k c) ⟨⟨proj ℒ k c, hS k c hc⟩, rfl⟩
  rw [← proj_zero_add_proj_one ℒ c, map_add, LinearMap.add_apply]
  exact Submodule.add_mem _ (hmem 0) (hmem 1)

private lemma exists_homogeneous_bracket_sub_not_mem {S T : Submodule K L}
    (hS : IsGradedSubmodule ℒ S) (hnot : ¬ bracketSubmodule ℒ S S ≤ T) :
    ∃ (i j : ZMod 2) (c₁ c₂ : L),
      c₁ ∈ S ∧ c₁ ∈ ℒ i ∧ c₂ ∈ S ∧ c₂ ∈ ℒ j ∧ bracket ℒ c₁ c₂ ∉ T := by
  rw [bracketSubmodule_le_iff] at hnot; push Not at hnot
  rcases hnot with ⟨c₁, hc₁, c₂, hc₂, hc12⟩
  by_cases h00 : bracket ℒ (proj ℒ 0 c₁) (proj ℒ 0 c₂) ∉ T
  · exact ⟨0, 0, _, _, hS 0 c₁ hc₁, proj_mem ℒ 0 c₁, hS 0 c₂ hc₂, proj_mem ℒ 0 c₂, h00⟩
  by_cases h01 : bracket ℒ (proj ℒ 0 c₁) (proj ℒ 1 c₂) ∉ T
  · exact ⟨0, 1, _, _, hS 0 c₁ hc₁, proj_mem ℒ 0 c₁, hS 1 c₂ hc₂, proj_mem ℒ 1 c₂, h01⟩
  by_cases h10 : bracket ℒ (proj ℒ 1 c₁) (proj ℒ 0 c₂) ∉ T
  · exact ⟨1, 0, _, _, hS 1 c₁ hc₁, proj_mem ℒ 1 c₁, hS 0 c₂ hc₂, proj_mem ℒ 0 c₂, h10⟩
  by_cases h11 : bracket ℒ (proj ℒ 1 c₁) (proj ℒ 1 c₂) ∉ T
  · exact ⟨1, 1, _, _, hS 1 c₁ hc₁, proj_mem ℒ 1 c₁, hS 1 c₂ hc₂, proj_mem ℒ 1 c₂, h11⟩
  push Not at h00 h01 h10 h11; exfalso; apply hc12
  rw [← proj_zero_add_proj_one ℒ c₁, ← proj_zero_add_proj_one ℒ c₂]
  simp only [map_add, LinearMap.add_apply]; exact T.add_mem (T.add_mem h00 h10) (T.add_mem h01 h11)


private lemma finrank_derivedSubmodule_le_one_of_forall_elemBreadth_le_one [Module.Finite K L]
    (hle1 : ∀ x : L, elemBreadth ℒ x ≤ 1) : Module.finrank K (derivedSubmodule ℒ) ≤ 1 := by
  by_contra hgt; push Not at hgt
  have hrg (x y : L) (hxy : bracket ℒ x y ≠ 0) (w : L) : bracket ℒ x w ∈ (K ∙ bracket ℒ x y) := by
    have hle : (K ∙ bracket ℒ x y) ≤ LinearMap.range (ad ℒ x) := span_singleton_le ⟨y, rfl⟩
    have hx1 := hle1 x; rw [elemBreadth_def] at hx1; have hmono := Submodule.finrank_mono hle
    have heq := Submodule.eq_of_le_of_finrank_eq hle
      (by rw [finrank_span_singleton hxy] at hmono ⊢; omega)
    rw [heq]; exact ⟨w, rfl⟩
  have hnot_bot : ¬ bracketSubmodule ℒ ⊤ ⊤ ≤ ⊥ := fun hle ↦ by
    rw [bracketSubmodule_top_top_eq_derivedSubmodule] at hle
    have hbot : derivedSubmodule ℒ = ⊥ := eq_bot_iff.mpr hle
    rw [hbot, finrank_bot] at hgt; omega
  rcases exists_homogeneous_bracket_sub_not_mem ℒ (fun _ _ _ ↦ trivial) hnot_bot with
    ⟨i, j, x, y, _, hx, _, hy, hxy0⟩
  rw [Submodule.mem_bot] at hxy0; set z₁ := bracket ℒ x y
  have hnot_sp : ¬ bracketSubmodule ℒ ⊤ ⊤ ≤ (K ∙ z₁) := fun hle ↦ by
    rw [bracketSubmodule_top_top_eq_derivedSubmodule] at hle
    have hdim := Submodule.finrank_mono hle; rw [finrank_span_singleton hxy0] at hdim; omega
  rcases exists_homogeneous_bracket_sub_not_mem ℒ (fun _ _ _ ↦ trivial) hnot_sp with
    ⟨_, _, a, b, _, ha, _, hb, hab_not⟩
  set z₂ := bracket ℒ a b; have hz₂0 : z₂ ≠ 0 := fun h ↦ hab_not (h ▸ Submodule.zero_mem _)
  rcases Submodule.mem_span_singleton.mp (hrg x y hxy0 b) with ⟨c, hc⟩
  by_cases hc0 : c = 0
  · have hxb : bracket ℒ x b = 0 := by simpa [hc0] using hc.symm
    have hnot2 : z₁ + bracket ℒ a y ∉ (K ∙ z₂) := fun hm ↦ hab_not (by
      have hsub := (K ∙ z₂).sub_mem hm (hrg a b hz₂0 y); rw [add_sub_cancel_right] at hsub
      exact mem_span_singleton_symm hxy0 hsub)
    have h2le : 2 ≤ elemBreadth ℒ (x + a) := two_le_finrank_of_mem
      ⟨b, show bracket ℒ (x + a) b = z₂ by rw [map_add, LinearMap.add_apply, hxb, zero_add]⟩
      ⟨y, show bracket ℒ (x + a) y = z₁ + bracket ℒ a y by rw [map_add, LinearMap.add_apply]⟩
      hz₂0 hnot2
    have := hle1 (x + a); omega
  · have hba_ne : bracket ℒ b a ≠ 0 := fun h0 ↦ hz₂0 (by
      have := bracket_mem_of_skew_mem ℒ hb ha (h0 ▸ (⊥ : Submodule K L).zero_mem)
      rwa [Submodule.mem_bot] at this)
    have hsp_ba : (K ∙ bracket ℒ b a) = (K ∙ z₂) :=
      le_antisymm
        (span_singleton_le (bracket_mem_of_skew_mem ℒ ha hb (Submodule.mem_span_singleton_self z₂)))
        (span_singleton_le (bracket_mem_of_skew_mem ℒ hb ha (Submodule.mem_span_singleton_self _)))
    have hbx_not : bracket ℒ b x ∉ (K ∙ bracket ℒ b a) := by
      rw [hsp_ba]; intro hm; apply hab_not
      have hxb_z₂ : bracket ℒ x b ∈ (K ∙ z₂) := bracket_mem_of_skew_mem ℒ hb hx hm
      rw [← hc] at hxb_z₂
      exact mem_span_singleton_symm hxy0
        (by simpa [smul_smul, inv_mul_cancel₀ hc0] using (K ∙ z₂).smul_mem c⁻¹ hxb_z₂)
    have h2le : 2 ≤ elemBreadth ℒ b := two_le_finrank_of_mem ⟨a, rfl⟩ ⟨x, rfl⟩ hba_ne hbx_not
    have := hle1 b; omega

private lemma finrank_derivedSubmodule_le_two_of_quotient_le_one [Module.Finite K L]
    (hb : totalBreadth ℒ ≤ 2) {I : Submodule K L} (hI : IsGradedIdeal ℒ I)
    (hI_dim : Module.finrank K ↥I ≤ 1)
    (hquot : ∀ x : L, I ⊓ LinearMap.range (ad ℒ x) = ⊥ → elemBreadth ℒ x ≤ 1) :
    Module.finrank K (derivedSubmodule ℒ) ≤ 2 := by
  let _ := decompositionQuotientGrading ℒ hI.isGradedSubmodule
  let _ := quotientLieSuperalgebra ℒ hI
  have hle1_q : ∀ q : L ⧸ I, elemBreadth (quotientGrading ℒ I) q ≤ 1 := by
    intro q; rcases Submodule.mkQ_surjective I q with ⟨x, rfl⟩
    let f : ↥(LinearMap.range (ad ℒ x)) →ₗ[K] (L ⧸ I) :=
      I.mkQ.domRestrict (LinearMap.range (ad ℒ x))
    have hrange_f : LinearMap.range f = LinearMap.range (ad (quotientGrading ℒ I) (I.mkQ x)) := by
      ext y'; simp only [LinearMap.mem_range, f, LinearMap.domRestrict_apply, ad_apply]
      refine ⟨fun ⟨⟨_, ⟨z, rfl⟩⟩, hy'⟩ ↦ ⟨I.mkQ z, ?_⟩, fun ⟨q', hq'⟩ ↦ ?_⟩
      · simpa only [Submodule.mkQ_apply, ad_apply,
          quotientLieSuperalgebra_bracket_mk ℒ hI x z] using hy'
      · rcases Submodule.mkQ_surjective I q' with ⟨z, rfl⟩
        exact ⟨⟨bracket ℒ x z, ⟨z, rfl⟩⟩, by
          simpa only [Submodule.mkQ_apply, quotientLieSuperalgebra_bracket_mk ℒ hI x z] using hq'⟩
    have hker_f : Module.finrank K (LinearMap.ker f) =
        Module.finrank K ↥(I ⊓ LinearMap.range (ad ℒ x)) := by
      let g : ↥(LinearMap.ker f) →ₗ[K] ↥(I ⊓ LinearMap.range (ad ℒ x)) :=
        { toFun := fun v ↦
            ⟨v.1.1, ⟨(Submodule.Quotient.mk_eq_zero I).mp (LinearMap.mem_ker.mp v.2), v.1.2⟩⟩,
          map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      refine (LinearEquiv.ofBijective g
        ⟨fun _ _ h ↦ by injection h with h1; exact Subtype.ext (Subtype.ext h1),
         fun ⟨y, hyI, hyR⟩ ↦
           ⟨⟨⟨y, hyR⟩, LinearMap.mem_ker.mpr ((Submodule.Quotient.mk_eq_zero I).mpr hyI)⟩,
            rfl⟩⟩).finrank_eq
    have hrk := LinearMap.finrank_range_add_finrank_ker f
    rw [hrange_f, ← elemBreadth_def, hker_f] at hrk
    by_cases hbot : I ⊓ LinearMap.range (ad ℒ x) = ⊥
    · have hx1 := hquot x hbot; rw [elemBreadth_def] at hx1; omega
    · have hpos : 0 < Module.finrank K ↥(I ⊓ LinearMap.range (ad ℒ x)) :=
        Nat.pos_of_ne_zero fun h0 ↦ hbot ((Submodule.finrank_eq_zero).mp h0)
      have hx2 := hb.trans' (elemBreadth_le_totalBreadth ℒ x); rw [elemBreadth_def] at hx2; omega
  have hder_q :=
    finrank_derivedSubmodule_le_one_of_forall_elemBreadth_le_one (quotientGrading ℒ I) hle1_q
  rw [derivedSubmodule_quotient_eq_map ℒ hI] at hder_q
  let g : ↥(derivedSubmodule ℒ) →ₗ[K] (L ⧸ I) := I.mkQ.domRestrict (derivedSubmodule ℒ)
  have hrange_g : LinearMap.range g = (derivedSubmodule ℒ).map I.mkQ := by ext y; simp [g]
  have hker_g : LinearMap.ker g = I.comap (derivedSubmodule ℒ).subtype := by
    ext x; simp [g, Submodule.Quotient.mk_eq_zero]
  have hrk_g := LinearMap.finrank_range_add_finrank_ker g; rw [hrange_g, hker_g] at hrk_g
  have hcomap_le : Module.finrank K (I.comap (derivedSubmodule ℒ).subtype) ≤ Module.finrank K ↥I :=
    LinearMap.finrank_le_finrank_of_injective
      (f := { toFun := fun x ↦ ⟨x.1.1, x.2⟩,
              map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl })
      fun _ _ h ↦ by injection h with h1; exact Subtype.ext (Subtype.ext h1)
  omega

private lemma subTotalBreadth_eq_zero_of_centralizer_eq_top [Module.Finite K L]
    {A : Submodule K L} (hC : centralizerSubmodule ℒ (A : Set L) = ⊤) : subTotalBreadth ℒ A = 0 :=
  Nat.eq_zero_of_le_zero ((subTotalBreadth_le_iff ℒ).mpr fun x ↦ by
    have hx0 : subBreadthElem ℒ A x = 0 :=
      (subBreadthElem_eq_zero_iff_mem_centralizer ℒ).mpr (hC ▸ trivial)
    omega)

end BreadthAndQuotientHelpers

section Proposition3_11

variable {K L : Type*} [Field K] [AddCommGroup L] [Module K L] [Module.Finite K L]
variable (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ]

/-- Proposition 3.11 (`\label{prr3.10}`, sharp repair): for a finite-dimensional nilpotent
Lie superalgebra `(L, ℒ)` with `b(L) = 2` and a maximal abelian graded ideal `A` with
`b_A(L) = 1` and `dim (L / C_L(A)) ≥ 2`, either `dim [L, L] = 2`, or `dim (A / Z(L)) = 1`
and `dim (L / Z(L)) = 3`. -/
theorem prr3_10 [NeZero (2 : K)] (_hN : IsNilpotent ℒ) {A : Submodule K L}
    (hA : IsMaximalAbelianIdeal ℒ A) (hb : totalBreadth ℒ = 2)
    (hbA : subTotalBreadth ℒ A = 1)
    (hcodimC : 2 ≤ Module.finrank K (L ⧸ centralizerSubmodule ℒ (A : Set L))) :
    Module.finrank K (derivedSubmodule ℒ) = 2 ∨
      (Module.finrank K (↥A ⧸ (centerSubmodule ℒ).comap A.subtype) = 1 ∧
        Module.finrank K (L ⧸ centerSubmodule ℒ) = 3) := by
  have h2le : 2 ≤ Module.finrank K (derivedSubmodule ℒ) :=
    hb ▸ totalBreadth_le_finrank_derivedSubmodule ℒ
  let C := centralizerSubmodule ℒ (A : Set L)
  have hC_gr : IsGradedSubmodule ℒ C :=
    isGradedSubmodule_centralizerSubmodule ℒ hA.1.isGradedSubmodule
  have hsub1 (z : L) (hzC : z ∉ C) : subBreadthElem ℒ A z = 1 := by
    have hne : subBreadthElem ℒ A z ≠ 0 := by
      rw [ne_eq, subBreadthElem_eq_zero_iff_mem_centralizer]; exact hzC
    have hle : subBreadthElem ℒ A z ≤ 1 := hbA ▸ subBreadthElem_le_subTotalBreadth ℒ A z
    omega
  by_cases hsame : ∀ x ∉ C, ∀ y ∉ C,
      LinearMap.range ((ad ℒ x).domRestrict A) = LinearMap.range ((ad ℒ y).domRestrict A)
  · left
    refine le_antisymm ?_ h2le
    have hC_pos : 0 < Module.finrank K (L ⧸ C) := by
      change 0 < Module.finrank K (L ⧸ centralizerSubmodule ℒ (A : Set L)); omega
    rcases exists_mem_sdiff_of_finrank_quotient_pos hC_pos with ⟨x₀, hx₀C⟩
    let I := bracketSubmodule ℒ ⊤ A
    have hI_id : IsGradedIdeal ℒ I := isGradedIdeal_bracketSubmodule ℒ (isGradedIdeal_top ℒ) hA.1
    have hI_eq : I = LinearMap.range ((ad ℒ x₀).domRestrict A) := by
      refine le_antisymm ((bracketSubmodule_le_iff ℒ).mpr fun x _ a haA ↦ ?_) ?_
      · by_cases hxC : x ∈ C
        · rw [(mem_centralizerSubmodule_iff ℒ).mp hxC a haA]; exact Submodule.zero_mem _
        · rw [← hsame x hxC x₀ hx₀C]; exact ⟨⟨a, haA⟩, rfl⟩
      · rintro _ ⟨⟨a, haA⟩, rfl⟩; exact bracket_mem_bracketSubmodule ℒ trivial haA
    have hI_dim : Module.finrank K ↥I = 1 := by
      rw [hI_eq, ← subBreadthElem_def]; exact hsub1 x₀ hx₀C
    refine finrank_derivedSubmodule_le_two_of_quotient_le_one ℒ hb.le hI_id hI_dim.le
      fun x hbot ↦ ?_
    by_contra hgt; push Not at hgt
    have hx_eb2 : elemBreadth ℒ x = 2 := by
      have hle := hb ▸ elemBreadth_le_totalBreadth ℒ x; omega
    have hxC : x ∈ C := by
      by_contra hx_notC
      have hI_le : I ≤ LinearMap.range (ad ℒ x) := by
        rw [hI_eq, ← hsame x hx_notC x₀ hx₀C]
        rintro _ ⟨⟨a, _⟩, rfl⟩; exact ⟨a, rfl⟩
      have hinf : I ⊓ LinearMap.range (ad ℒ x) = I := inf_of_le_left hI_le
      rw [hinf] at hbot; have h0 : Module.finrank K ↥I = 0 := by rw [hbot, finrank_bot]
      omega
    have hI_ne_bot : I ≠ ⊥ := fun hb0 ↦ by rw [hb0, finrank_bot] at hI_dim; omega
    rw [Submodule.ne_bot_iff] at hI_ne_bot
    rcases hI_ne_bot with ⟨w, hwI, hw0⟩
    rcases (hI_eq ▸ hwI : w ∈ LinearMap.range ((ad ℒ x₀).domRestrict A)) with ⟨⟨a, haA⟩, hwa⟩
    change bracket ℒ x₀ a = w at hwa
    have hRx_ne_bot : LinearMap.range (ad ℒ x) ≠ ⊥ := fun hb0 ↦ by
      rw [elemBreadth_def, hb0, finrank_bot] at hx_eb2; omega
    rw [Submodule.ne_bot_iff] at hRx_ne_bot
    rcases hRx_ne_bot with ⟨u₁, ⟨y₁, hy₁_eq⟩, hu₁0⟩
    change bracket ℒ x y₁ = u₁ at hy₁_eq
    have hnot_u₁ : ¬ LinearMap.range (ad ℒ x) ≤ (K ∙ u₁) := fun hle ↦ by
      have hdim := Submodule.finrank_mono hle
      rw [elemBreadth_def] at hx_eb2; rw [finrank_span_singleton hu₁0] at hdim; omega
    rw [IsConcreteLE.not_le_iff_exists] at hnot_u₁
    rcases hnot_u₁ with ⟨u₂, ⟨y₂, hy₂_eq⟩, hu₂_not⟩
    change bracket ℒ x y₂ = u₂ at hy₂_eq
    have hu₂0 : u₂ ≠ 0 := fun h0 ↦ hu₂_not (h0.symm ▸ (K ∙ u₁).zero_mem)
    have hsp_x : (K ∙ u₁) ⊔ (K ∙ u₂) = LinearMap.range (ad ℒ x) :=
      sup_span_singleton_eq_of_finrank_two ⟨y₁, hy₁_eq⟩ ⟨y₂, hy₂_eq⟩ hu₁0 hu₂_not
        (by rw [← elemBreadth_def]; exact hx_eb2)
    have hI_eq_w : (K ∙ w) = I :=
      Submodule.eq_of_le_of_finrank_eq (span_singleton_le hwI)
        (by rw [finrank_span_singleton hw0, hI_dim])
    have hu_indep {b g : K} (hmem : b • u₁ + g • u₂ ∈ (K ∙ w)) : b = 0 ∧ g = 0 := by
      have hmem_x : b • u₁ + g • u₂ ∈ (K ∙ u₁) ⊔ (K ∙ u₂) :=
        Submodule.add_mem_sup ((K ∙ u₁).smul_mem b (Submodule.mem_span_singleton_self u₁))
          ((K ∙ u₂).smul_mem g (Submodule.mem_span_singleton_self u₂))
      rw [hI_eq_w] at hmem; rw [hsp_x] at hmem_x
      have hbot_mem : b • u₁ + g • u₂ ∈ I ⊓ LinearMap.range (ad ℒ x) := ⟨hmem, hmem_x⟩
      rw [hbot, Submodule.mem_bot] at hbot_mem
      have hb0 : b = 0 := by
        by_contra hb_ne; apply hu₂_not
        by_cases hg_ne : g = 0
        · rw [hg_ne, zero_smul, add_zero] at hbot_mem
          exact False.elim (hu₁0 ((smul_eq_zero.mp hbot_mem).resolve_left hb_ne))
        · have h1 := eq_neg_of_add_eq_zero_right hbot_mem
          have h2 := congrArg (g⁻¹ • ·) h1
          have heq_u2 : u₂ = (-(g⁻¹ * b)) • u₁ := by
            simpa [smul_smul, inv_mul_cancel₀ hg_ne, neg_smul] using h2
          rw [heq_u2]; exact (K ∙ u₁).smul_mem _ (Submodule.mem_span_singleton_self u₁)
      have hg0 : g = 0 := by
        rw [hb0, zero_smul, zero_add] at hbot_mem
        exact (smul_eq_zero.mp hbot_mem).resolve_right hu₂0
      exact ⟨hb0, hg0⟩
    set z₁ := bracket ℒ x₀ y₁
    set z₂ := bracket ℒ x₀ y₂
    have hdep (t : K) (ht0 : t ≠ 0) :
        ∃ α β γ : K, (β ≠ 0 ∨ γ ≠ 0) ∧
          α • w + β • (u₁ + t • z₁) + γ • (u₂ + t • z₂) = 0 := by
      have hm_w : w ∈ LinearMap.range (ad ℒ (x + t • x₀)) :=
        ⟨t⁻¹ • a, by
          rw [ad_apply, map_add, map_smul, map_smul, LinearMap.add_apply,
            LinearMap.smul_apply, (mem_centralizerSubmodule_iff ℒ).mp hxC a haA,
            hwa, zero_add, smul_smul, inv_mul_cancel₀ ht0, one_smul]⟩
      have hm_1 : u₁ + t • z₁ ∈ LinearMap.range (ad ℒ (x + t • x₀)) :=
        ⟨y₁, by rw [ad_apply, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
          hy₁_eq]⟩
      have hm_2 : u₂ + t • z₂ ∈ LinearMap.range (ad ℒ (x + t • x₀)) :=
        ⟨y₂, by rw [ad_apply, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
          hy₂_eq]⟩
      by_cases h1_w : u₁ + t • z₁ ∈ (K ∙ w)
      · rcases Submodule.mem_span_singleton.mp h1_w with ⟨c, hc⟩
        refine ⟨-c, 1, 0, Or.inl one_ne_zero, ?_⟩
        rw [neg_smul, one_smul, zero_smul, add_zero, hc, neg_add_cancel]
      · have h2_in : u₂ + t • z₂ ∈ (K ∙ w) ⊔ (K ∙ (u₁ + t • z₁)) := by
          by_contra h2_not
          exact three_le_elemBreadth_of_mem_range' ℒ hm_w hm_1 hm_2 hw0 h1_w h2_not hb.le
        rcases Submodule.mem_sup.mp h2_in with ⟨yw, hyw, y1, hy1, hsum⟩
        rcases Submodule.mem_span_singleton.mp hyw with ⟨c₁, rfl⟩
        rcases Submodule.mem_span_singleton.mp hy1 with ⟨c₂, rfl⟩
        refine ⟨c₁, c₂, -1, Or.inr (neg_ne_zero.mpr one_ne_zero), ?_⟩
        rw [hsum, neg_one_smul]; abel
    rcases hdep 1 one_ne_zero with ⟨α₁, β₁, γ₁, hne1, heq1⟩
    rcases hdep 2 (NeZero.ne (2 : K)) with ⟨α₂, β₂, γ₂, hne2, heq2⟩
    have hdet_ne : β₁ * γ₂ - β₂ * γ₁ ≠ 0 := by
      intro hdet
      have hprop : ∃ c : K, β₂ = c * β₁ ∧ γ₂ = c * γ₁ := by
        by_cases hb1 : β₁ = 0
        · have hg1 : γ₁ ≠ 0 := hne1.resolve_left (not_not.mpr hb1)
          have hb2_mul : β₂ * γ₁ = 0 := by
            rw [hb1, zero_mul, zero_sub, neg_eq_zero] at hdet; exact hdet
          have hb2 : β₂ = 0 := (mul_eq_zero.mp hb2_mul).resolve_right hg1
          exact ⟨γ₂ * γ₁⁻¹, by simp [hb1, hb2], by rw [mul_assoc, inv_mul_cancel₀ hg1, mul_one]⟩
        · refine ⟨β₂ * β₁⁻¹, by rw [mul_assoc, inv_mul_cancel₀ hb1, mul_one], ?_⟩
          have : β₁ * (γ₂ - β₂ * β₁⁻¹ * γ₁) = 0 := by
            have hinv : β₁ * (β₂ * β₁⁻¹ * γ₁) = β₂ * γ₁ := by
              calc β₁ * (β₂ * β₁⁻¹ * γ₁) = (β₁ * β₁⁻¹) * (β₂ * γ₁) := by ring
                _ = β₂ * γ₁ := by rw [mul_inv_cancel₀ hb1, one_mul]
            rw [mul_sub, hinv]; exact hdet
          exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hb1)
      rcases hprop with ⟨c, rfl, rfl⟩
      have hc0 : c ≠ 0 := fun hc0 ↦ by simp [hc0] at hne2
      have hsub : (c⁻¹ * α₂ - (2 : K) * α₁) • w - (β₁ • u₁ + γ₁ • u₂) = 0 := by
        have h0 : c⁻¹ • (α₂ • w + (c * β₁) • (u₁ + (2 : K) • z₁) + (c * γ₁) • (u₂ + (2 : K) • z₂)) -
            (2 : K) • (α₁ • w + β₁ • (u₁ + (1 : K) • z₁) + γ₁ • (u₂ + (1 : K) • z₂)) = 0 := by
          rw [heq2, heq1, smul_zero, smul_zero, sub_zero]
        rw [← h0]; simp only [smul_add, smul_smul, one_smul, ← mul_assoc,
          inv_mul_cancel₀ hc0, one_mul, sub_smul]; module
      have hmem_w : β₁ • u₁ + γ₁ • u₂ ∈ (K ∙ w) := by
        rw [(sub_eq_zero.mp hsub).symm]
        exact (K ∙ w).smul_mem _ (Submodule.mem_span_singleton_self w)
      rcases hu_indep hmem_w with ⟨hb1_0, hg1_0⟩
      rcases hne1 with h | h <;> contradiction
    have hz₁_not : z₁ ∉ (K ∙ w) := by
      intro hm; rcases Submodule.mem_span_singleton.mp hm with ⟨c, hc⟩
      have h0 : ((2 : K) * γ₂) • (α₁ • w + β₁ • (u₁ + (1 : K) • z₁) + γ₁ • (u₂ + (1 : K) • z₂)) -
          γ₁ • (α₂ • w + β₂ • (u₁ + (2 : K) • z₁) + γ₂ • (u₂ + (2 : K) • z₂)) = 0 := by
        rw [heq1, heq2, smul_zero, smul_zero, sub_zero]
      rw [← hc] at h0; simp only [smul_add, smul_smul, one_smul] at h0
      have hcomb : (2 * γ₂ * β₁ - γ₁ * β₂) • u₁ + (γ₁ * γ₂) • u₂ =
          (γ₁ * α₂ - 2 * γ₂ * α₁ + (2 * γ₁ * β₂ - 2 * γ₂ * β₁) * c) • w := by
        have h1 : (2 * γ₂ * β₁ - γ₁ * β₂) • u₁ + (γ₁ * γ₂) • u₂ -
            (γ₁ * α₂ - 2 * γ₂ * α₁ + (2 * γ₁ * β₂ - 2 * γ₂ * β₁) * c) • w = 0 := by
          rw [← h0]; module
        exact sub_eq_zero.mp h1
      rcases hu_indep (hcomb ▸ (K ∙ w).smul_mem _ (Submodule.mem_span_singleton_self w)) with
        ⟨hu1c, hu2c⟩
      rcases mul_eq_zero.mp hu2c with hg1 | hg2
      · have hb1 : β₁ ≠ 0 := hne1.resolve_right (not_not.mpr hg1)
        rw [hg1, zero_mul, sub_zero] at hu1c
        have hg2 : γ₂ = 0 := by
          rcases mul_eq_zero.mp hu1c with h2g | h2b
          · exact (mul_eq_zero.mp h2g).resolve_left (NeZero.ne (2 : K))
          · exact False.elim (hb1 h2b)
        apply hdet_ne; simp [hg1, hg2]
      · rw [hg2, mul_zero, zero_mul, zero_sub, neg_eq_zero, mul_comm] at hu1c
        apply hdet_ne; rw [hg2, mul_zero, zero_sub, neg_eq_zero]; exact hu1c
    have hz₂_not : z₂ ∉ (K ∙ w) ⊔ (K ∙ z₁) := by
      intro hm
      rcases Submodule.mem_sup.mp hm with ⟨yw, hyw, y1, hy1, hz₂_eq⟩
      rcases Submodule.mem_span_singleton.mp hyw with ⟨c₁, rfl⟩
      rcases Submodule.mem_span_singleton.mp hy1 with ⟨c₂, rfl⟩
      let p : K := (2 : K) * (β₂ + γ₂ * c₂)
      let q : K := -(β₁ + γ₁ * c₂)
      have h0 : p • (α₁ • w + β₁ • (u₁ + (1 : K) • z₁) + γ₁ • (u₂ + (1 : K) • z₂)) +
          q • (α₂ • w + β₂ • (u₁ + (2 : K) • z₁) + γ₂ • (u₂ + (2 : K) • z₂)) = 0 := by
        rw [heq1, heq2, smul_zero, smul_zero, add_zero]
      rw [← hz₂_eq] at h0; simp only [smul_add, smul_smul, one_smul] at h0
      have hcomb : (p * β₁ + q * β₂) • u₁ + (p * γ₁ + q * γ₂) • u₂ =
          (-(p * (α₁ + γ₁ * c₁) + q * (α₂ + 2 * γ₂ * c₁))) • w :=
        sub_eq_zero.mp (by rw [← h0]; simp only [p, q]; module)
      rcases hu_indep (hcomb ▸ (K ∙ w).smul_mem _ (Submodule.mem_span_singleton_self w)) with
        ⟨hu1c, hu2c⟩
      have hp_mul : p * (β₁ * γ₂ - β₂ * γ₁) = 0 := by
        calc p * (β₁ * γ₂ - β₂ * γ₁)
            = γ₂ * (p * β₁ + q * β₂) - β₂ * (p * γ₁ + q * γ₂) := by ring
          _ = 0 := by rw [hu1c, hu2c, mul_zero, mul_zero, sub_self]
      have hq_mul : q * (β₁ * γ₂ - β₂ * γ₁) = 0 := by
        calc q * (β₁ * γ₂ - β₂ * γ₁)
            = -γ₁ * (p * β₁ + q * β₂) + β₁ * (p * γ₁ + q * γ₂) := by ring
          _ = 0 := by rw [hu1c, hu2c, mul_zero, mul_zero, add_zero]
      have hp0 : p = 0 := (mul_eq_zero.mp hp_mul).resolve_right hdet_ne
      have hq0 : q = 0 := (mul_eq_zero.mp hq_mul).resolve_right hdet_ne
      have hb2_eq : β₂ + γ₂ * c₂ = 0 := (mul_eq_zero.mp hp0).resolve_left (NeZero.ne (2 : K))
      have hb1_eq : β₁ + γ₁ * c₂ = 0 := neg_eq_zero.mp hq0
      apply hdet_ne
      calc β₁ * γ₂ - β₂ * γ₁
          = γ₂ * (β₁ + γ₁ * c₂) - γ₁ * (β₂ + γ₂ * c₂) := by ring
        _ = 0 := by rw [hb1_eq, hb2_eq, mul_zero, mul_zero, sub_self]
    exact three_le_elemBreadth_of_mem_range' ℒ ⟨a, hwa⟩ ⟨y₁, rfl⟩ ⟨y₂, rfl⟩
      hw0 hz₁_not hz₂_not hb.le
  · push Not at hsame
    rcases hsame with ⟨x, hxC, y, hyC, hR_ne⟩
    let Rx := LinearMap.range ((ad ℒ x).domRestrict A)
    let Ry := LinearMap.range ((ad ℒ y).domRestrict A)
    have hRx_dim : Module.finrank K ↥Rx = 1 := by rw [← subBreadthElem_def]; exact hsub1 x hxC
    have hRy_dim : Module.finrank K ↥Ry = 1 := by rw [← subBreadthElem_def]; exact hsub1 y hyC
    have hRx_inf_Ry : Rx ⊓ Ry = ⊥ := by
      rw [eq_bot_iff]; intro v ⟨hvx, hvy⟩; by_contra hv0
      exact hR_ne ((Submodule.eq_of_le_of_finrank_eq (span_singleton_le hvx)
        (by rw [finrank_span_singleton hv0, hRx_dim])).symm.trans
        (Submodule.eq_of_le_of_finrank_eq (span_singleton_le hvy)
          (by rw [finrank_span_singleton hv0, hRy_dim])))
    have hex_hom (z : L) (hRz : Module.finrank K ↥(LinearMap.range ((ad ℒ z).domRestrict A)) = 1) :
        ∃ (i : ZMod 2) (a : L), a ∈ A ∧ a ∈ ℒ i ∧ bracket ℒ z a ≠ 0 := by
      have hne_bot : LinearMap.range ((ad ℒ z).domRestrict A) ≠ ⊥ := fun hb0 ↦ by
        rw [hb0, finrank_bot] at hRz; omega
      rw [Submodule.ne_bot_iff] at hne_bot
      rcases hne_bot with ⟨_, ⟨⟨a_raw, ha_rawA⟩, rfl⟩, hne⟩
      by_cases h0 : bracket ℒ z (proj ℒ 0 a_raw) = 0
      · refine ⟨1, proj ℒ 1 a_raw, hA.1.isGradedSubmodule 1 a_raw ha_rawA, proj_mem ℒ 1 a_raw,
        fun h1 ↦ hne ?_⟩
        change bracket ℒ z a_raw = 0
        rw [← proj_zero_add_proj_one ℒ a_raw, map_add, h0, h1, add_zero]
      · exact ⟨0, proj ℒ 0 a_raw, hA.1.isGradedSubmodule 0 a_raw ha_rawA, proj_mem ℒ 0 a_raw, h0⟩
    rcases hex_hom x hRx_dim with ⟨i₁, a₁, ha₁A, hi₁, hxa₁⟩
    rcases hex_hom y hRy_dim with ⟨i₂, b₁, hb₁A, hi₂, hyb₁⟩
    have hex_both : ∃ (ia : ZMod 2) (a : L),
        a ∈ A ∧ a ∈ ℒ ia ∧ bracket ℒ x a ≠ 0 ∧ bracket ℒ y a ≠ 0 := by
      by_cases hya₁ : bracket ℒ y a₁ ≠ 0
      · exact ⟨i₁, a₁, ha₁A, hi₁, hxa₁, hya₁⟩
      · by_cases hxb₁ : bracket ℒ x b₁ ≠ 0
        · exact ⟨i₂, b₁, hb₁A, hi₂, hxb₁, hyb₁⟩
        · push Not at hya₁ hxb₁; exfalso
          have hm1 : bracket ℒ x a₁ ∈ LinearMap.range ((ad ℒ (x + y)).domRestrict A) :=
            ⟨⟨a₁, ha₁A⟩, by
              change bracket ℒ (x + y) a₁ = bracket ℒ x a₁
              rw [LinearMap.map_add (bracket ℒ), LinearMap.add_apply, hya₁, add_zero]⟩
          have hm2 : bracket ℒ y b₁ ∈ LinearMap.range ((ad ℒ (x + y)).domRestrict A) :=
            ⟨⟨b₁, hb₁A⟩, by
              change bracket ℒ (x + y) b₁ = bracket ℒ y b₁
              rw [LinearMap.map_add (bracket ℒ), LinearMap.add_apply, hxb₁, zero_add]⟩
          have hnot : bracket ℒ y b₁ ∉ (K ∙ bracket ℒ x a₁) := fun hm ↦ hyb₁ (by
            have hmem_inf : bracket ℒ y b₁ ∈ Rx ⊓ Ry :=
              ⟨span_singleton_le (⟨⟨a₁, ha₁A⟩, rfl⟩ : bracket ℒ x a₁ ∈ Rx) hm, ⟨⟨b₁, hb₁A⟩, rfl⟩⟩
            rwa [hRx_inf_Ry, Submodule.mem_bot] at hmem_inf)
          have h2 : 2 ≤ subBreadthElem ℒ A (x + y) := two_le_finrank_of_mem hm1 hm2 hxa₁ hnot
          have hle := hbA ▸ subBreadthElem_le_subTotalBreadth ℒ A (x + y); omega
    rcases hex_both with ⟨ia, a, haA, hia, hxa, hya⟩
    set u₁ := bracket ℒ a x; set u₂ := bracket ℒ a y
    have hu₁_ne : u₁ ≠ 0 := fun h0 ↦ hxa ((bracket_eq_zero_comm_of_mem_left ℒ hia x).mp h0)
    have hu₂_ne : u₂ ≠ 0 := fun h0 ↦ hya ((bracket_eq_zero_comm_of_mem_left ℒ hia y).mp h0)
    have hu₂_not_u₁ : u₂ ∉ (K ∙ u₁) := fun hm ↦ by
      rcases Submodule.mem_span_singleton.mp hm with ⟨r, hr⟩
      have h0 : bracket ℒ a (y - r • x) = 0 := by
        rw [map_sub, map_smul]; dsimp [u₁, u₂] at hr; rw [hr, sub_self]
      have h0' : bracket ℒ y a = r • bracket ℒ x a := sub_eq_zero.mp (by
        have h1 := (bracket_eq_zero_comm_of_mem_left ℒ hia (y - r • x)).mp h0
        simp only [LinearMap.map_sub, LinearMap.map_smul, LinearMap.sub_apply,
          LinearMap.smul_apply] at h1
        exact h1)
      have hmem : bracket ℒ y a ∈ Rx ⊓ Ry :=
        ⟨h0'.symm ▸ Rx.smul_mem r ⟨⟨a, haA⟩, rfl⟩, ⟨⟨a, haA⟩, rfl⟩⟩
      rw [hRx_inf_Ry, Submodule.mem_bot] at hmem; exact hya hmem
    set S₂ := (K ∙ u₁) ⊔ (K ∙ u₂)
    have hS₂_dim : Module.finrank K ↥S₂ = 2 := by
      have h := finrank_sup_span_singleton_of_not_mem (K ∙ u₁) hu₂_not_u₁
      rwa [finrank_span_singleton hu₁_ne] at h
    have had_a_eq : LinearMap.range (ad ℒ a) = S₂ := by
      refine (Submodule.eq_of_le_of_finrank_eq
        (sup_le (span_singleton_le (⟨x, rfl⟩ : u₁ ∈ LinearMap.range (ad ℒ a)))
          (span_singleton_le (⟨y, rfl⟩ : u₂ ∈ LinearMap.range (ad ℒ a)))) ?_).symm
      rw [hS₂_dim]; have hle := hb ▸ elemBreadth_le_totalBreadth ℒ a; rw [elemBreadth_def] at hle
      have hge : 2 ≤ elemBreadth ℒ a := two_le_finrank_of_mem ⟨x, rfl⟩ ⟨y, rfl⟩ hu₁_ne hu₂_not_u₁
      rw [elemBreadth_def] at hge; omega
    have hRx_eq_xa : (K ∙ bracket ℒ x a) = Rx :=
      Submodule.eq_of_le_of_finrank_eq (span_singleton_le ⟨⟨a, haA⟩, rfl⟩)
        (by rw [finrank_span_singleton hxa, hRx_dim])
    have hRy_eq_ya : (K ∙ bracket ℒ y a) = Ry :=
      Submodule.eq_of_le_of_finrank_eq (span_singleton_le ⟨⟨a, haA⟩, rfl⟩)
        (by rw [finrank_span_singleton hya, hRy_dim])
    have h_za0_memC (z : L) (hza0 : bracket ℒ z a = 0) : z ∈ C := by
      by_contra hzC
      have hRz_ne : LinearMap.range ((ad ℒ z).domRestrict A) ≠ ⊥ := fun hb0 ↦ by
        have h1 := hsub1 z hzC; rw [subBreadthElem_def, hb0, finrank_bot] at h1; omega
      rw [Submodule.ne_bot_iff] at hRz_ne
      rcases hRz_ne with ⟨_, ⟨⟨b, hb_mem⟩, rfl⟩, hzb⟩
      have hzb_R (w : L) (hwa : bracket ℒ w a ≠ 0)
          (hw_sp : (K ∙ bracket ℒ w a) = LinearMap.range ((ad ℒ w).domRestrict A)) :
          bracket ℒ z b ∈ LinearMap.range ((ad ℒ w).domRestrict A) := by
        have h1 := hbA ▸ subBreadthElem_le_subTotalBreadth ℒ A (w + z)
        have hle_sp : (K ∙ bracket ℒ w a) ≤ LinearMap.range ((ad ℒ (w + z)).domRestrict A) :=
          span_singleton_le ⟨⟨a, haA⟩, by
            change bracket ℒ (w + z) a = bracket ℒ w a
            rw [LinearMap.map_add (bracket ℒ), LinearMap.add_apply, hza0, add_zero]⟩
        have hmono := Submodule.finrank_mono hle_sp
        rw [finrank_span_singleton hwa] at hmono; rw [subBreadthElem_def] at h1
        have heq_sp := Submodule.eq_of_le_of_finrank_eq hle_sp
          (by rw [finrank_span_singleton hwa]; exact le_antisymm hmono h1)
        have hmem_wz : bracket ℒ w b + bracket ℒ z b ∈
            LinearMap.range ((ad ℒ w).domRestrict A) := by
          rw [← hw_sp, heq_sp]; exact ⟨⟨b, hb_mem⟩, by
            change bracket ℒ (w + z) b = bracket ℒ w b + bracket ℒ z b
            rw [LinearMap.map_add (bracket ℒ), LinearMap.add_apply]⟩
        simpa [add_sub_cancel_left] using
          (LinearMap.range ((ad ℒ w).domRestrict A)).sub_mem hmem_wz ⟨⟨b, hb_mem⟩, rfl⟩
      have hmem_bot : bracket ℒ z b ∈ Rx ⊓ Ry := ⟨hzb_R x hxa hRx_eq_xa, hzb_R y hya hRy_eq_ya⟩
      rw [hRx_inf_Ry, Submodule.mem_bot] at hmem_bot; exact hzb hmem_bot
    have hdecomp_L : ∀ z : L, ∃ c ∈ C, ∃ α β : K, z = c + α • x + β • y := fun z ↦ by
      rcases Submodule.mem_sup.mp (had_a_eq ▸ ⟨z, rfl⟩ : bracket ℒ a z ∈ S₂) with
        ⟨y1, hy1, y2, hy2, haz_eq⟩
      rcases Submodule.mem_span_singleton.mp hy1 with ⟨α, rfl⟩
      rcases Submodule.mem_span_singleton.mp hy2 with ⟨β, rfl⟩
      let c := z - α • x - β • y
      have hca : bracket ℒ c a = 0 := by
        refine (bracket_eq_zero_comm_of_mem_left ℒ hia c).mp ?_
        dsimp [c]; rw [map_sub, map_sub, map_smul, map_smul, ← haz_eq]; dsimp [u₁, u₂]; abel
      exact ⟨c, h_za0_memC c hca, α, β, by dsimp [c]; abel⟩
    have hCC_le : bracketSubmodule ℒ C C ≤ S₂ := by
      by_contra hnot_CC
      rcases exists_homogeneous_bracket_sub_not_mem ℒ hC_gr hnot_CC with
        ⟨_, _, c₁, c₂, hc₁, _, hc₂, _, hz12_not⟩
      set z₁₂ := bracket ℒ c₁ c₂
      have hz12_ne : z₁₂ ≠ 0 := fun h0 ↦ hz12_not (h0 ▸ Submodule.zero_mem _)
      have hac₂ : bracket ℒ a c₂ = 0 :=
        bracket_eq_zero_right_of_mem_centralizer ℒ hA.1.isGradedSubmodule hc₂ haA
      have hc₁_eb : elemBreadth ℒ c₁ ≤ 2 := hb ▸ elemBreadth_le_totalBreadth ℒ c₁
      rw [elemBreadth_def] at hc₁_eb
      have h_lin_case (r₁ s₁ r₂ s₂ : K) (s_w : L) (hs_w : s_w ∈ S₂)
          (hx_eq : bracket ℒ c₁ x = r₁ • z₁₂ + s₁ • s_w)
          (hy_eq : bracket ℒ c₁ y = r₂ • z₁₂ + s₂ • s_w) : False := by
        rcases Submodule.mem_sup.mp hs_w with ⟨yw1, hyw1, yw2, hyw2, hsw_eq⟩
        rcases Submodule.mem_span_singleton.mp hyw1 with ⟨α₁, rfl⟩
        rcases Submodule.mem_span_singleton.mp hyw2 with ⟨α₂, rfl⟩
        have htry (t : K) (ht0 : t ≠ 0)
            (hdet : (t + s₁ * α₁) * (t + s₂ * α₂) - (s₁ * α₂) * (s₂ * α₁) ≠ 0) : False := by
          let w₁ := t • u₁ + s₁ • (α₁ • u₁ + α₂ • u₂)
          let w₂ := t • u₂ + s₂ • (α₁ • u₁ + α₂ • u₂)
          let Rt := LinearMap.range (ad ℒ (c₁ + t • a))
          have hw₁_S₂ : w₁ ∈ S₂ := S₂.add_mem
            (S₂.smul_mem t (Submodule.mem_sup_left (Submodule.mem_span_singleton_self u₁)))
            (S₂.smul_mem s₁ (hsw_eq ▸ hs_w))
          have hw₂_S₂ : w₂ ∈ S₂ := S₂.add_mem
            (S₂.smul_mem t (Submodule.mem_sup_right (Submodule.mem_span_singleton_self u₂)))
            (S₂.smul_mem s₂ (hsw_eq ▸ hs_w))
          have hm1 : w₁ ∈ Rt := by
            have heq : w₁ = bracket ℒ (c₁ + t • a) x - r₁ • bracket ℒ (c₁ + t • a) c₂ := by
              dsimp [w₁, z₁₂]; simp only [map_add, map_smul, LinearMap.add_apply,
                LinearMap.smul_apply, hx_eq, ← hsw_eq, hac₂, smul_zero, add_zero]; abel
            rw [heq]; exact Rt.sub_mem ⟨x, rfl⟩ (Rt.smul_mem r₁ ⟨c₂, rfl⟩)
          have hm2 : w₂ ∈ Rt := by
            have heq : w₂ = bracket ℒ (c₁ + t • a) y - r₂ • bracket ℒ (c₁ + t • a) c₂ := by
              dsimp [w₂, z₁₂]; simp only [map_add, map_smul, LinearMap.add_apply,
                LinearMap.smul_apply, hy_eq, ← hsw_eq, hac₂, smul_zero, add_zero]; abel
            rw [heq]; exact Rt.sub_mem ⟨y, rfl⟩ (Rt.smul_mem r₂ ⟨c₂, rfl⟩)
          have hm3 : z₁₂ ∈ Rt := ⟨c₂, by rw [ad_apply, map_add, map_smul, LinearMap.add_apply,
            LinearMap.smul_apply, hac₂, smul_zero, add_zero]⟩
          have hw_indep (p q : K) (hpq : p • w₁ + q • w₂ = 0) : p = 0 ∧ q = 0 := by
            have hcomb : (p * (t + s₁ * α₁) + q * (s₂ * α₁)) • u₁ +
                (p * (s₁ * α₂) + q * (t + s₂ * α₂)) • u₂ = 0 := by
              rw [← hpq]; dsimp [w₁, w₂]; module
            have hc1 : p * (t + s₁ * α₁) + q * (s₂ * α₁) = 0 := by
              by_contra hne; apply hu₂_not_u₁
              by_cases hc2 : p * (s₁ * α₂) + q * (t + s₂ * α₂) = 0
              · rw [hc2, zero_smul, add_zero] at hcomb
                exact False.elim (hu₁_ne ((smul_eq_zero.mp hcomb).resolve_left hne))
              · have heq : u₂ = (-((p * (s₁ * α₂) + q * (t + s₂ * α₂))⁻¹ *
                    (p * (t + s₁ * α₁) + q * (s₂ * α₁)))) • u₁ := by
                  simpa [smul_smul, inv_mul_cancel₀ hc2, neg_smul] using
                    congrArg ((p * (s₁ * α₂) + q * (t + s₂ * α₂))⁻¹ • ·)
                      (eq_neg_of_add_eq_zero_right hcomb)
                rw [heq]; exact (K ∙ u₁).smul_mem _ (Submodule.mem_span_singleton_self u₁)
            have hc2 : p * (s₁ * α₂) + q * (t + s₂ * α₂) = 0 := by
              rw [hc1, zero_smul, zero_add] at hcomb
              exact (smul_eq_zero.mp hcomb).resolve_right hu₂_ne
            have hp_mul : p * ((t + s₁ * α₁) * (t + s₂ * α₂) - (s₁ * α₂) * (s₂ * α₁)) = 0 := by
              have h0 : (t + s₂ * α₂) * (p * (t + s₁ * α₁) + q * (s₂ * α₁)) -
                  (s₂ * α₁) * (p * (s₁ * α₂) + q * (t + s₂ * α₂)) = 0 := by rw [hc1, hc2]; ring
              rw [← h0]; ring
            have hq_mul : q * ((t + s₁ * α₁) * (t + s₂ * α₂) - (s₁ * α₂) * (s₂ * α₁)) = 0 := by
              have h0 : -(s₁ * α₂) * (p * (t + s₁ * α₁) + q * (s₂ * α₁)) +
                  (t + s₁ * α₁) * (p * (s₁ * α₂) + q * (t + s₂ * α₂)) = 0 := by rw [hc1, hc2]; ring
              rw [← h0]; ring
            exact ⟨(mul_eq_zero.mp hp_mul).resolve_right hdet,
              (mul_eq_zero.mp hq_mul).resolve_right hdet⟩
          have hw₁_ne : w₁ ≠ 0 := fun h0 ↦ one_ne_zero (hw_indep 1 0 (by simp [h0])).1
          have hw₂_not : w₂ ∉ (K ∙ w₁) := fun hm ↦ by
            rcases Submodule.mem_span_singleton.mp hm with ⟨c, hc⟩
            exact neg_ne_zero.mpr one_ne_zero (hw_indep c (-1) (by rw [hc, neg_one_smul]; abel)).2
          have hsp2 := sup_span_singleton_eq_of_finrank_two hw₁_S₂ hw₂_S₂ hw₁_ne hw₂_not hS₂_dim
          exact three_le_elemBreadth_of_mem_range' ℒ hm1 hm2 hm3 hw₁_ne hw₂_not
            (hsp2 ▸ hz12_not) hb.le
        by_cases hd1 : (1 + s₁ * α₁) * (1 + s₂ * α₂) - (s₁ * α₂) * (s₂ * α₁) ≠ 0
        · exact htry 1 one_ne_zero hd1
        · push Not at hd1
          refine htry 2 (NeZero.ne (2 : K)) fun h2 ↦ NeZero.ne (2 : K) ?_
          calc (2 : K) = ((2 + s₁ * α₁) * (2 + s₂ * α₂) - s₁ * α₂ * (s₂ * α₁)) -
              2 * ((1 + s₁ * α₁) * (1 + s₂ * α₂) - s₁ * α₂ * (s₂ * α₁)) := by ring
            _ = 0 := by rw [h2, hd1, mul_zero, sub_self]
      by_cases h1_sp : bracket ℒ c₁ x ∈ (K ∙ z₁₂) ∧ bracket ℒ c₁ y ∈ (K ∙ z₁₂)
      · rcases Submodule.mem_span_singleton.mp h1_sp.1 with ⟨r₁, hr₁⟩
        rcases Submodule.mem_span_singleton.mp h1_sp.2 with ⟨r₂, hr₂⟩
        exact h_lin_case r₁ 0 r₂ 0 0 S₂.zero_mem (by simp [hr₁]) (by simp [hr₂])
      · have hex_w : ∃ w : L, bracket ℒ c₁ w ∉ (K ∙ z₁₂) := by
          by_cases hx_not : bracket ℒ c₁ x ∉ (K ∙ z₁₂)
          · exact ⟨x, hx_not⟩
          · push Not at hx_not; exact ⟨y, fun hy_in ↦ h1_sp ⟨hx_not, hy_in⟩⟩
        rcases hex_w with ⟨w, hw_not⟩
        rcases mem_span_singleton_pair_of_finrank_le_two hc₁_eb ⟨c₂, rfl⟩ ⟨w, rfl⟩ ⟨x, rfl⟩
          hz12_ne hw_not with ⟨r₁, s₁, hx_eq⟩
        rcases mem_span_singleton_pair_of_finrank_le_two hc₁_eb ⟨c₂, rfl⟩ ⟨w, rfl⟩ ⟨y, rfl⟩
          hz12_ne hw_not with ⟨r₂, s₂, hy_eq⟩
        simp only [ad_apply] at hx_eq hy_eq
        by_cases hw_in : bracket ℒ c₁ w ∈ (K ∙ z₁₂) ⊔ S₂
        · rcases Submodule.mem_sup.mp hw_in with ⟨yz, hyz, ys, hys, hw_eq⟩
          rcases Submodule.mem_span_singleton.mp hyz with ⟨δ, rfl⟩
          exact h_lin_case (r₁ + s₁ * δ) s₁ (r₂ + s₂ * δ) s₂ ys hys
            (by rw [hx_eq, ← hw_eq]; module) (by rw [hy_eq, ← hw_eq]; module)
        · have haw_S₂ : bracket ℒ a w ∈ S₂ := had_a_eq ▸ ⟨w, rfl⟩
          let Rca := LinearMap.range (ad ℒ (c₁ + a))
          have hm3 : z₁₂ ∈ Rca :=
            ⟨c₂, by rw [ad_apply, map_add, LinearMap.add_apply, hac₂, add_zero]⟩
          have hm4 : bracket ℒ c₁ w + bracket ℒ a w ∈ Rca :=
            ⟨w, by rw [ad_apply, map_add, LinearMap.add_apply]⟩
          have h4_not : bracket ℒ c₁ w + bracket ℒ a w ∉ (K ∙ z₁₂) ⊔ S₂ := fun hm ↦ hw_in (by
            simpa [add_sub_cancel_right] using
              ((K ∙ z₁₂) ⊔ S₂).sub_mem hm (Submodule.mem_sup_right haw_S₂))
          have h_vec (u : L) (r_u s_u : K)
              (hu_eq : bracket ℒ c₁ u = r_u • z₁₂ + s_u • bracket ℒ c₁ w)
              (hau : bracket ℒ a u ∈ S₂) (hne : bracket ℒ a u - s_u • bracket ℒ a w ≠ 0) :
              False := by
            let v_s := bracket ℒ a u - s_u • bracket ℒ a w
            have hvs_S₂ : v_s ∈ S₂ := S₂.sub_mem hau (S₂.smul_mem s_u haw_S₂)
            have hm_vs : v_s ∈ Rca := by
              have heq : v_s = bracket ℒ (c₁ + a) u -
                  r_u • bracket ℒ (c₁ + a) c₂ - s_u • bracket ℒ (c₁ + a) w := by
                simp only [map_add, LinearMap.add_apply, hu_eq, hac₂, add_zero]
                dsimp [v_s]; simp only [smul_add]; abel
              rw [heq]; exact Rca.sub_mem (Rca.sub_mem ⟨u, rfl⟩ (Rca.smul_mem r_u ⟨c₂, rfl⟩))
                (Rca.smul_mem s_u ⟨w, rfl⟩)
            have hz_not_vs : z₁₂ ∉ (K ∙ v_s) := fun hm ↦ hz12_not (span_singleton_le hvs_S₂ hm)
            have h4_not' : bracket ℒ c₁ w + bracket ℒ a w ∉ (K ∙ v_s) ⊔ (K ∙ z₁₂) := fun hm ↦
              h4_not ((sup_le ((span_singleton_le hvs_S₂).trans le_sup_right) le_sup_left) hm)
            exact three_le_elemBreadth_of_mem_range' ℒ hm_vs hm3 hm4 hne hz_not_vs h4_not' hb.le
          by_cases hne1 : u₁ - s₁ • bracket ℒ a w ≠ 0
          · exact h_vec x r₁ s₁ hx_eq
              (Submodule.mem_sup_left (Submodule.mem_span_singleton_self u₁)) hne1
          · push Not at hne1
            have hne2 : u₂ - s₂ • bracket ℒ a w ≠ 0 := fun h2 ↦ hu₂_not_u₁ (by
              have hu1_eq : u₁ = s₁ • bracket ℒ a w := sub_eq_zero.mp hne1
              have hu2_eq : u₂ = s₂ • bracket ℒ a w := sub_eq_zero.mp h2
              have hs1_ne : s₁ ≠ 0 := fun hs0 ↦ hu₁_ne (by simp [hu1_eq, hs0])
              have h_eq : u₂ = (s₂ * s₁⁻¹) • u₁ := by
                rw [hu2_eq, hu1_eq, smul_smul, mul_assoc, inv_mul_cancel₀ hs1_ne, mul_one]
              rw [h_eq]; exact (K ∙ u₁).smul_mem _ (Submodule.mem_span_singleton_self u₁))
            exact h_vec y r₂ s₂ hy_eq
              (Submodule.mem_sup_right (Submodule.mem_span_singleton_self u₂)) hne2
    have hdiag_and_c (u v w₁ w₂ : L) (hw₁_S₂ : w₁ ∈ S₂) (hw₂_S₂ : w₂ ∈ S₂)
        (hw₁_ne : w₁ ≠ 0) (hw₂_not : w₂ ∉ (K ∙ w₁))
        (huv_a : bracket ℒ u a ≠ 0) (hu_a_sp : (K ∙ bracket ℒ u a) = (K ∙ w₁))
        (h_au_eq : bracket ℒ a u = w₁) (h_av_eq : bracket ℒ a v = w₂) :
        bracket ℒ u u ∈ S₂ ∧ ∀ c ∈ C, bracket ℒ u c ∈ S₂ := by
      have hu_eb : elemBreadth ℒ u ≤ 2 := hb ▸ elemBreadth_le_totalBreadth ℒ u
      rw [elemBreadth_def] at hu_eb
      have hu_a_S₂ : bracket ℒ u a ∈ S₂ :=
        span_singleton_le hw₁_S₂ (hu_a_sp ▸ Submodule.mem_span_singleton_self (bracket ℒ u a))
      let Rua := LinearMap.range (ad ℒ (u + a))
      have hm_a : bracket ℒ u a ∈ Rua :=
        ⟨a, by rw [ad_apply, map_add, LinearMap.add_apply, hA.2.1 a haA a haA, add_zero]⟩
      have hsp2_gen {z : L} (hz_S₂ : z ∈ S₂) (hz_not : z ∉ (K ∙ bracket ℒ u a)) :
          (K ∙ bracket ℒ u a) ⊔ (K ∙ z) = S₂ :=
        sup_span_singleton_eq_of_finrank_two hu_a_S₂ hz_S₂ huv_a hz_not hS₂_dim
      have hsub_rg {z : L} (hz : z ∈ Rua) (r s : K) {q : L} (hq : q ∈ Rua) :
          z - r • bracket ℒ u a - s • q ∈ Rua :=
        Rua.sub_mem (Rua.sub_mem hz (Rua.smul_mem r hm_a)) (Rua.smul_mem s hq)
      refine ⟨?_, fun c hcC ↦ ?_⟩
      · by_cases huu_sp : bracket ℒ u u ∈ (K ∙ bracket ℒ u a)
        · exact span_singleton_le hu_a_S₂ huu_sp
        · rcases mem_span_singleton_pair_of_finrank_le_two hu_eb ⟨a, rfl⟩ ⟨u, rfl⟩ ⟨v, rfl⟩
            huv_a huu_sp with ⟨r, s, huv_eq⟩
          simp only [ad_apply] at huv_eq
          by_contra huu_not
          have hm_u : bracket ℒ u u + w₁ ∈ Rua :=
            ⟨u, by rw [ad_apply, map_add, LinearMap.add_apply, h_au_eq]⟩
          have hm_comb : w₂ - s • w₁ ∈ Rua := by
            have heq : w₂ - s • w₁ =
                bracket ℒ (u + a) v - r • bracket ℒ u a - s • (bracket ℒ u u + w₁) := by
              rw [map_add, LinearMap.add_apply, h_av_eq, huv_eq]; simp only [smul_add]; abel
            rw [heq]; exact hsub_rg ⟨v, rfl⟩ r s hm_u
          have hcomb_not : w₂ - s • w₁ ∉ (K ∙ bracket ℒ u a) := by
            rw [hu_a_sp]; intro hm; apply hw₂_not
            simpa [sub_add_cancel] using (K ∙ w₁).add_mem hm
              ((K ∙ w₁).smul_mem s (Submodule.mem_span_singleton_self w₁))
          have hnot3 : bracket ℒ u u + w₁ ∉ (K ∙ bracket ℒ u a) ⊔ (K ∙ (w₂ - s • w₁)) := by
            rw [hsp2_gen (S₂.sub_mem hw₂_S₂ (S₂.smul_mem s hw₁_S₂)) hcomb_not]
            intro hm; apply huu_not
            simpa [add_sub_cancel_right] using S₂.sub_mem hm hw₁_S₂
          exact three_le_elemBreadth_of_mem_range' ℒ hm_a hm_comb hm_u huv_a hcomb_not hnot3 hb.le
      · by_cases huc_sp : bracket ℒ u c ∈ (K ∙ bracket ℒ u a)
        · exact span_singleton_le hu_a_S₂ huc_sp
        · rcases mem_span_singleton_pair_of_finrank_le_two hu_eb ⟨a, rfl⟩ ⟨c, rfl⟩ ⟨v, rfl⟩
            huv_a huc_sp with ⟨r, s, huv_eq⟩
          simp only [ad_apply] at huv_eq
          by_contra huc_not
          have hac0 : bracket ℒ a c = 0 :=
            bracket_eq_zero_right_of_mem_centralizer ℒ hA.1.isGradedSubmodule hcC haA
          have hm_c : bracket ℒ u c ∈ Rua :=
            ⟨c, by rw [ad_apply, map_add, LinearMap.add_apply, hac0, add_zero]⟩
          have hm_w2 : w₂ ∈ Rua := by
            have heq : w₂ = bracket ℒ (u + a) v - r • bracket ℒ u a - s • bracket ℒ u c := by
              rw [map_add, LinearMap.add_apply, h_av_eq, huv_eq]; abel
            rw [heq]; exact hsub_rg ⟨v, rfl⟩ r s hm_c
          have hw2_not_ua : w₂ ∉ (K ∙ bracket ℒ u a) := by rwa [hu_a_sp]
          exact three_le_elemBreadth_of_mem_range' ℒ hm_a hm_w2 hm_c huv_a hw2_not_ua
            ((hsp2_gen hw₂_S₂ hw2_not_ua) ▸ huc_not) hb.le
    have h_hom_diag_c {i : ZMod 2} {z : L} (hz : z ∈ ℒ i) :
        bracket ℒ z z ∈ S₂ ∧ ∀ c ∈ C, bracket ℒ z c ∈ S₂ := by
      by_cases hza0 : bracket ℒ z a = 0
      · have hzC := h_za0_memC z hza0
        exact ⟨hCC_le (bracket_mem_bracketSubmodule ℒ hzC hzC),
          fun c hcC ↦ hCC_le (bracket_mem_bracketSubmodule ℒ hzC hcC)⟩
      · set w₁ := bracket ℒ a z
        have hw₁_S₂ : w₁ ∈ S₂ := had_a_eq ▸ ⟨z, rfl⟩
        have hw₁_ne : w₁ ≠ 0 := fun h0 ↦ hza0 ((bracket_eq_zero_comm_of_mem_left ℒ hia z).mp h0)
        have hza_sp : (K ∙ bracket ℒ z a) = (K ∙ w₁) := by
          refine Submodule.eq_of_le_of_finrank_eq (span_singleton_le ?_)
            (by rw [finrank_span_singleton hza0, finrank_span_singleton hw₁_ne])
          rw [bracket_skew hz hia]; rcases Int.units_eq_one_or (koszulSign i ia) with h1 | h1
          · rw [h1, one_smul]; exact (K ∙ w₁).neg_mem (Submodule.mem_span_singleton_self w₁)
          · rw [h1]; simp [w₁]
        have hex_v : ∃ v w₂ : L, w₂ ∈ S₂ ∧ w₂ ∉ (K ∙ w₁) ∧ bracket ℒ a v = w₂ := by
          by_cases hu1_not : u₁ ∉ (K ∙ w₁)
          · exact ⟨x, u₁, Submodule.mem_sup_left (Submodule.mem_span_singleton_self u₁),
              hu1_not, rfl⟩
          · push Not at hu1_not
            refine ⟨y, u₂, Submodule.mem_sup_right (Submodule.mem_span_singleton_self u₂),
              fun hu2_in ↦ ?_, rfl⟩
            have hle : S₂ ≤ (K ∙ w₁) :=
              sup_le (span_singleton_le hu1_not) (span_singleton_le hu2_in)
            have hmono := Submodule.finrank_mono hle
            rw [hS₂_dim, finrank_span_singleton hw₁_ne] at hmono; omega
        rcases hex_v with ⟨v, w₂, hw₂_S₂, hw₂_not, h_av_eq⟩
        exact hdiag_and_c z v w₁ w₂ hw₁_S₂ hw₂_S₂ hw₁_ne hw₂_not hza0 hza_sp rfl h_av_eq
    have h_any_diag_c (z : L) : bracket ℒ z z ∈ S₂ ∧ ∀ c ∈ C, bracket ℒ z c ∈ S₂ := by
      rcases h_hom_diag_c (proj_mem ℒ 0 z) with ⟨h00_S₂, h0c_S₂⟩
      rcases h_hom_diag_c (proj_mem ℒ 1 z) with ⟨h11_S₂, h1c_S₂⟩
      have h10 := bracket_skew_neg_of_koszul_one ℒ (proj_mem ℒ 1 z) (proj_mem ℒ 0 z) (by decide)
      refine ⟨?_, fun c hcC ↦ ?_⟩
      · have heq : bracket ℒ z z =
            bracket ℒ (proj ℒ 0 z) (proj ℒ 0 z) + bracket ℒ (proj ℒ 1 z) (proj ℒ 1 z) := by
          conv_lhs => rw [← proj_zero_add_proj_one ℒ z]
          simp only [map_add, LinearMap.add_apply, h10]; abel
        rw [heq]; exact S₂.add_mem h00_S₂ h11_S₂
      · have heq : bracket ℒ z c =
            bracket ℒ (proj ℒ 0 z) c + bracket ℒ (proj ℒ 1 z) c := by
          conv_lhs => rw [← proj_zero_add_proj_one ℒ z]
          simp only [LinearMap.map_add, LinearMap.add_apply]
        rw [heq]; exact S₂.add_mem (h0c_S₂ c hcC) (h1c_S₂ c hcC)
    rcases h_any_diag_c x with ⟨hxx_S₂, hxc_S₂⟩
    rcases h_any_diag_c y with ⟨hyy_S₂, hyc_S₂⟩
    have h_right_c (u c : L) (hcC : c ∈ C) : bracket ℒ u c ∈ S₂ := by
      rcases hdecomp_L u with ⟨c', hc', α, β, rfl⟩
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
      exact S₂.add_mem (S₂.add_mem (hCC_le (bracket_mem_bracketSubmodule ℒ hc' hcC))
        (S₂.smul_mem α (hxc_S₂ c hcC))) (S₂.smul_mem β (hyc_S₂ c hcC))
    have h_left_c (c : L) (hcC : c ∈ C) (u : L) : bracket ℒ c u ∈ S₂ := by
      have h_hom (i j : ZMod 2) : bracket ℒ (proj ℒ i c) (proj ℒ j u) ∈ S₂ :=
        bracket_mem_of_skew_mem ℒ (proj_mem ℒ j u) (proj_mem ℒ i c)
          (h_right_c (proj ℒ j u) (proj ℒ i c) (hC_gr i c hcC))
      rw [← proj_zero_add_proj_one ℒ c, ← proj_zero_add_proj_one ℒ u]
      simp only [map_add, LinearMap.add_apply]
      exact S₂.add_mem (S₂.add_mem (h_hom 0 0) (h_hom 1 0)) (S₂.add_mem (h_hom 0 1) (h_hom 1 1))
    have h_proj1_self (z : L) (hzz : bracket ℒ z z ∈ S₂) :
        bracket ℒ (proj ℒ 1 z) (proj ℒ 1 z) ∈ S₂ := by
      have h00 : bracket ℒ (proj ℒ 0 z) (proj ℒ 0 z) = 0 := by
        have hsk := bracket_skew (proj_mem ℒ 0 z) (proj_mem ℒ 0 z)
        rw [(by decide : koszulSign 0 0 = 1), one_smul] at hsk
        exact (smul_eq_zero.mp (by rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr hsk :
          (2 : K) • bracket ℒ (proj ℒ 0 z) (proj ℒ 0 z) = 0)).resolve_left (NeZero.ne (2 : K))
      have h10 := bracket_skew_neg_of_koszul_one ℒ (proj_mem ℒ 1 z) (proj_mem ℒ 0 z) (by decide)
      have hzz_eq : bracket ℒ z z = bracket ℒ (proj ℒ 1 z) (proj ℒ 1 z) := by
        conv_lhs => rw [← proj_zero_add_proj_one ℒ z]
        simp only [map_add, LinearMap.add_apply, h00, h10]; abel
      rwa [← hzz_eq]
    have hx1x1_S₂ := h_proj1_self x hxx_S₂
    have hyx_iff_hxy : bracket ℒ y x ∈ S₂ ↔ bracket ℒ x y ∈ S₂ := by
      have hsum_xy : bracket ℒ x y + bracket ℒ y x =
          (2 : K) • bracket ℒ (proj ℒ 1 x) (proj ℒ 1 y) := by
        have h00 :=
          bracket_skew_neg_of_koszul_one ℒ (proj_mem ℒ 0 y) (proj_mem ℒ 0 x) (by decide)
        have h01 :=
          bracket_skew_neg_of_koszul_one ℒ (proj_mem ℒ 1 y) (proj_mem ℒ 0 x) (by decide)
        have h10 :=
          bracket_skew_neg_of_koszul_one ℒ (proj_mem ℒ 0 y) (proj_mem ℒ 1 x) (by decide)
        have h11 : bracket ℒ (proj ℒ 1 y) (proj ℒ 1 x) = bracket ℒ (proj ℒ 1 x) (proj ℒ 1 y) := by
          rw [bracket_skew (proj_mem ℒ 1 y) (proj_mem ℒ 1 x), (by decide : koszulSign 1 1 = -1)]
          simp
        conv_lhs => rw [← proj_zero_add_proj_one ℒ x, ← proj_zero_add_proj_one ℒ y]
        simp only [map_add, LinearMap.add_apply, h00, h01, h10, h11, two_smul]; abel
      have hiff_of_sum (h2 : (2 : K) • bracket ℒ (proj ℒ 1 x) (proj ℒ 1 y) ∈ S₂) :
          bracket ℒ y x ∈ S₂ ↔ bracket ℒ x y ∈ S₂ := by
        rw [← hsum_xy] at h2
        exact ⟨fun hyx ↦ by simpa [add_sub_cancel_right] using S₂.sub_mem h2 hyx,
          fun hxy ↦ by simpa [add_sub_cancel_left] using S₂.sub_mem h2 hxy⟩
      set x₁ := proj ℒ 1 x
      set y₁ := proj ℒ 1 y
      rcases hdecomp_L x₁ with ⟨cx, hcx, αx, βx, hx₁_eq⟩
      rcases hdecomp_L y₁ with ⟨cy, hcy, αy, βy, hy₁_eq⟩
      have hexp (u₁' cu₁ : L) (hcu₁ : cu₁ ∈ C) (α₁ β₁ : K) (hu₁' : u₁' = cu₁ + α₁ • x + β₁ • y)
          (u₂' cu₂ : L) (hcu₂ : cu₂ ∈ C) (α₂ β₂ : K) (hu₂' : u₂' = cu₂ + α₂ • x + β₂ • y) :
          bracket ℒ u₁' u₂' - ((α₁ * β₂) • bracket ℒ x y + (β₁ * α₂) • bracket ℒ y x) ∈ S₂ := by
        have heq : bracket ℒ u₁' u₂' - ((α₁ * β₂) • bracket ℒ x y + (β₁ * α₂) • bracket ℒ y x) =
            bracket ℒ cu₁ (cu₂ + α₂ • x + β₂ • y) + α₁ • bracket ℒ x cu₂ + β₁ • bracket ℒ y cu₂ +
              (α₁ * α₂) • bracket ℒ x x + (β₁ * β₂) • bracket ℒ y y := by
          rw [hu₁', hu₂']; simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
            smul_add, smul_smul]; module
        rw [heq]; exact S₂.add_mem (S₂.add_mem (S₂.add_mem
          (S₂.add_mem (h_left_c cu₁ hcu₁ _) (S₂.smul_mem α₁ (hxc_S₂ cu₂ hcu₂)))
          (S₂.smul_mem β₁ (hyc_S₂ cu₂ hcu₂))) (S₂.smul_mem (α₁ * α₂) hxx_S₂))
          (S₂.smul_mem (β₁ * β₂) hyy_S₂)
      have hx₁y₁_exp := hexp x₁ cx hcx αx βx hx₁_eq y₁ cy hcy αy βy hy₁_eq
      have hy₁x₁_exp := hexp y₁ cy hcy αy βy hy₁_eq x₁ cx hcx αx βx hx₁_eq
      have hy₁x₁_eq : bracket ℒ y₁ x₁ = bracket ℒ x₁ y₁ := by
        rw [bracket_skew (proj_mem ℒ 1 y) (proj_mem ℒ 1 x), (by decide : koszulSign 1 1 = -1)]
        simp [x₁, y₁]
      by_cases hdet_xy : αx * βy - βx * αy ≠ 0
      · have hsub_in : (αx * βy - βx * αy) • (bracket ℒ x y - bracket ℒ y x) ∈ S₂ := by
          have heq : (αx * βy - βx * αy) • (bracket ℒ x y - bracket ℒ y x) =
              (bracket ℒ y₁ x₁ - ((αy * βx) • bracket ℒ x y + (βy * αx) • bracket ℒ y x)) -
                (bracket ℒ x₁ y₁ - ((αx * βy) • bracket ℒ x y + (βx * αy) • bracket ℒ y x)) := by
            rw [hy₁x₁_eq]; module
          rw [heq]; exact S₂.sub_mem hy₁x₁_exp hx₁y₁_exp
        have hdiff_in : bracket ℒ x y - bracket ℒ y x ∈ S₂ := by
          simpa [smul_smul, inv_mul_cancel₀ hdet_xy] using
            S₂.smul_mem (αx * βy - βx * αy)⁻¹ hsub_in
        exact ⟨fun hyx ↦ by simpa [sub_add_cancel] using S₂.add_mem hdiff_in hyx,
          fun hxy ↦ by simpa [sub_sub_cancel] using S₂.sub_mem hxy hdiff_in⟩
      · push Not at hdet_xy
        by_cases h2ab : 1 - (2 : K) * (αx * βy) ≠ 0
        · have hsc_in : (1 - (2 : K) * (αx * βy)) • bracket ℒ x₁ y₁ ∈ S₂ := by
            have hba : βx * αy = αx * βy := (sub_eq_zero.mp hdet_xy).symm
            have heq : (1 - (2 : K) * (αx * βy)) • bracket ℒ x₁ y₁ =
                bracket ℒ x₁ y₁ -
                  ((αx * βy) • bracket ℒ x y + (βx * αy) • bracket ℒ y x) := by
              rw [hba, ← smul_add, hsum_xy]; module
            rw [heq]; exact hx₁y₁_exp
          have hx1y1_in : bracket ℒ x₁ y₁ ∈ S₂ := by
            simpa [smul_smul, inv_mul_cancel₀ h2ab] using
              S₂.smul_mem (1 - (2 : K) * (αx * βy))⁻¹ hsc_in
          exact hiff_of_sum (S₂.smul_mem (2 : K) hx1y1_in)
        · push Not at h2ab
          have hαx_ne : αx ≠ 0 := fun h0 ↦ by
            rw [h0, zero_mul, mul_zero, sub_zero] at h2ab; exact one_ne_zero h2ab
          let lam : K := αy * αx⁻¹
          let c₀ : L := cy - lam • cx
          have hc₀C : c₀ ∈ C := C.sub_mem hcy (C.smul_mem lam hcx)
          have hy₁_rel : y₁ = c₀ + lam • x₁ := by
            have hβ_rel : βy = lam * βx := by
              have h1 : αx * βy = αy * βx := (sub_eq_zero.mp hdet_xy).trans (mul_comm βx αy)
              calc βy = αx⁻¹ * (αx * βy) := by rw [← mul_assoc, inv_mul_cancel₀ hαx_ne, one_mul]
                _ = αx⁻¹ * (αy * βx) := by rw [h1]
                _ = lam * βx := by dsimp [lam]; ring
            have hα_rel : αy = lam * αx := by
              dsimp [lam]; rw [mul_assoc, inv_mul_cancel₀ hαx_ne, mul_one]
            rw [hy₁_eq, hx₁_eq, hα_rel, hβ_rel]; dsimp [c₀]; simp only [smul_add, smul_smul]; abel
          have hx1y1_in : bracket ℒ x₁ y₁ ∈ S₂ := by
            rw [hy₁_rel, map_add, map_smul]
            exact S₂.add_mem (h_right_c x₁ c₀ hc₀C) (S₂.smul_mem lam hx1x1_S₂)
          exact hiff_of_sum (S₂.smul_mem (2 : K) hx1y1_in)
    by_cases hxy_S₂ : bracket ℒ x y ∈ S₂
    · left
      refine le_antisymm ?_ h2le
      have hyx_S₂ : bracket ℒ y x ∈ S₂ := hyx_iff_hxy.mpr hxy_S₂
      have hder_le : derivedSubmodule ℒ ≤ S₂ := by
        rw [derivedSubmodule_le_iff]; intro u v
        rcases hdecomp_L u with ⟨cu, hcu, αu, βu, rfl⟩
        rcases hdecomp_L v with ⟨cv, hcv, αv, βv, rfl⟩
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
        refine S₂.add_mem (S₂.add_mem
          (S₂.add_mem (S₂.add_mem (h_left_c cu hcu cv) (S₂.smul_mem αu (hxc_S₂ cv hcv)))
            (S₂.smul_mem βu (hyc_S₂ cv hcv)))
          (S₂.smul_mem αv (S₂.add_mem (S₂.add_mem (h_left_c cu hcu x) (S₂.smul_mem αu hxx_S₂))
            (S₂.smul_mem βu hyx_S₂))))
          (S₂.smul_mem βv (S₂.add_mem (S₂.add_mem (h_left_c cu hcu y) (S₂.smul_mem αu hxy_S₂))
            (S₂.smul_mem βu hyy_S₂)))
      rw [← hS₂_dim]; exact Submodule.finrank_mono hder_le
    · right
      have hyx_not : bracket ℒ y x ∉ S₂ := mt hyx_iff_hxy.mp hxy_S₂
      have hAC : A ≤ C := (isAbelianSubalgebra_iff_le_centralizerSubmodule ℒ).mp hA.2.1
      have hC_eq_A : C = A := by
        refine le_antisymm (fun c hcC ↦ ?_) hAC
        by_contra hcA
        have hex_pair : ∃ d₁ ∈ C, ∃ d₂ ∈ C, bracket ℒ d₁ d₂ ≠ 0 := by
          by_contra hall; push Not at hall
          exact hcA ((hA.centralizerSubmodule_eq_of_isAbelian ℒ hall) ▸ hcC)
        rcases hex_pair with ⟨d₁, hd₁C, d₂, hd₂C, hd12_ne⟩
        have hd12_S₂ : bracket ℒ d₁ d₂ ∈ S₂ :=
          hCC_le (bracket_mem_bracketSubmodule ℒ hd₁C hd₂C)
        have hnot_both : (bracket ℒ d₁ d₂ ∉ (K ∙ bracket ℒ x a)) ∨
            (bracket ℒ d₁ d₂ ∉ (K ∙ bracket ℒ y a)) := by
          by_contra hboth; push Not at hboth; apply hd12_ne
          have hmem : bracket ℒ d₁ d₂ ∈ Rx ⊓ Ry := ⟨hRx_eq_xa ▸ hboth.1, hRy_eq_ya ▸ hboth.2⟩
          rwa [hRx_inf_Ry, Submodule.mem_bot] at hmem
        have h_za_S₂ (z : L) : bracket ℒ z a ∈ S₂ := by
          have hk (k : ZMod 2) : bracket ℒ (proj ℒ k z) a ∈ S₂ :=
            bracket_mem_of_skew_mem ℒ hia (proj_mem ℒ k z) (had_a_eq ▸ ⟨proj ℒ k z, rfl⟩)
          have heq : bracket ℒ z a = bracket ℒ (proj ℒ 0 z) a + bracket ℒ (proj ℒ 1 z) a := by
            conv_lhs => rw [← proj_zero_add_proj_one ℒ z]
            simp only [LinearMap.map_add, LinearMap.add_apply]
          rw [heq]; exact S₂.add_mem (hk 0) (hk 1)
        have htry_side (u v w₂ : L) (hw₂_S₂ : w₂ ∈ S₂) (huv_a : bracket ℒ u a ≠ 0)
            (h_av_eq : bracket ℒ a v = w₂) (huc_S₂ : ∀ c ∈ C, bracket ℒ u c ∈ S₂)
            (huv_not : bracket ℒ u v ∉ S₂)
            (hnot_ua : bracket ℒ d₁ d₂ ∉ (K ∙ bracket ℒ u a)) : False := by
          have htry (t : K) (ht_not : bracket ℒ u d₂ + t • bracket ℒ d₁ d₂ ∉ (K ∙ bracket ℒ u a)) :
              False := by
            let Rd := LinearMap.range (ad ℒ (u + a + t • d₁))
            have hm1 : bracket ℒ u a ∈ Rd := ⟨a, by
              rw [ad_apply, map_add, map_add, map_smul, LinearMap.add_apply, LinearMap.add_apply,
                LinearMap.smul_apply, hA.2.1 a haA a haA,
                (mem_centralizerSubmodule_iff ℒ).mp hd₁C a haA, smul_zero, add_zero, add_zero]⟩
            have hm2 : bracket ℒ u d₂ + t • bracket ℒ d₁ d₂ ∈ Rd := ⟨d₂, by
              rw [ad_apply, map_add, map_add, map_smul, LinearMap.add_apply, LinearMap.add_apply,
                LinearMap.smul_apply,
                bracket_eq_zero_right_of_mem_centralizer ℒ hA.1.isGradedSubmodule hd₂C haA,
                  add_zero]⟩
            have hm3 : bracket ℒ u v + w₂ + t • bracket ℒ d₁ v ∈ Rd := ⟨v, by
              rw [ad_apply, map_add, map_add, map_smul, LinearMap.add_apply, LinearMap.add_apply,
                LinearMap.smul_apply, h_av_eq]⟩
            have hv2_S₂ : bracket ℒ u d₂ + t • bracket ℒ d₁ d₂ ∈ S₂ :=
              S₂.add_mem (huc_S₂ d₂ hd₂C) (S₂.smul_mem t hd12_S₂)
            have hsp2 :=
              sup_span_singleton_eq_of_finrank_two (h_za_S₂ u) hv2_S₂ huv_a ht_not hS₂_dim
            have hnot3 : bracket ℒ u v + w₂ + t • bracket ℒ d₁ v ∉
                (K ∙ bracket ℒ u a) ⊔ (K ∙ (bracket ℒ u d₂ + t • bracket ℒ d₁ d₂)) := by
              rw [hsp2]; intro hm; apply huv_not
              simpa [add_sub_cancel_right] using
                S₂.sub_mem (S₂.sub_mem hm (S₂.smul_mem t (h_left_c d₁ hd₁C v))) hw₂_S₂
            exact three_le_elemBreadth_of_mem_range' ℒ hm1 hm2 hm3 huv_a ht_not hnot3 hb.le
          rcases exists_one_or_two_not_mem (K ∙ bracket ℒ u a) hnot_ua with ht1 | ht2
          · exact htry 1 (by simpa using ht1)
          · exact htry 2 ht2
        rcases hnot_both with hnot_xa | hnot_ya
        · exact htry_side x y u₂ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self u₂))
            hxa rfl hxc_S₂ hxy_S₂ hnot_xa
        · exact htry_side y x u₁ (Submodule.mem_sup_left (Submodule.mem_span_singleton_self u₁))
            hya rfl hyc_S₂ hyx_not hnot_ya
      have hdim_LA : Module.finrank K (L ⧸ A) = 2 := by
        have hqx : A.mkQ x ≠ 0 := fun h0 ↦ hxC (hC_eq_A ▸ (Submodule.Quotient.mk_eq_zero A).mp h0)
        have hqy_not : A.mkQ y ∉ (K ∙ A.mkQ x) := by
          intro hm; rcases Submodule.mem_span_singleton.mp hm with ⟨r, hr⟩
          have hy_sub : y - r • x ∈ C := by
            rw [hC_eq_A, ← Submodule.Quotient.mk_eq_zero]
            change A.mkQ (y - r • x) = 0; rw [map_sub, map_smul, hr, sub_self]
          apply hu₂_not_u₁
          have h0 := (bracket_eq_zero_comm_of_mem_left ℒ hia (y - r • x)).mpr
            ((mem_centralizerSubmodule_iff ℒ).mp hy_sub a haA)
          rw [map_sub, map_smul] at h0; dsimp [u₁, u₂]
          rw [sub_eq_zero.mp h0]; exact (K ∙ _).smul_mem r (Submodule.mem_span_singleton_self _)
        have htop : (K ∙ A.mkQ x) ⊔ (K ∙ A.mkQ y) = ⊤ := by
          rw [eq_top_iff]; intro q _
          rcases Submodule.mkQ_surjective A q with ⟨z, rfl⟩
          rcases hdecomp_L z with ⟨c, hcC, α, β, rfl⟩
          have hcA : A.mkQ c = 0 := (Submodule.Quotient.mk_eq_zero A).mpr (hC_eq_A ▸ hcC)
          change A.mkQ (c + α • x + β • y) ∈ _
          rw [map_add, map_add, map_smul, map_smul, hcA, zero_add]
          exact Submodule.add_mem_sup
            ((K ∙ A.mkQ x).smul_mem α (Submodule.mem_span_singleton_self _))
            ((K ∙ A.mkQ y).smul_mem β (Submodule.mem_span_singleton_self _))
        have hdim := finrank_sup_span_singleton_of_not_mem (K ∙ A.mkQ x) hqy_not
        rw [htop, finrank_top, finrank_span_singleton hqx] at hdim; omega
      let Z := centerSubmodule ℒ
      let ZA := Z.comap A.subtype
      have hdim_AZ : Module.finrank K (↥A ⧸ ZA) = 1 := by
        have hpos : 0 < Module.finrank K (↥A ⧸ ZA) := by
          by_contra h0; push Not at h0
          have hsub : Subsingleton (↥A ⧸ ZA) := Module.finrank_zero_iff (R := K).mp (by omega)
          have haZ : (⟨a, haA⟩ : ↥A) ∈ ZA := by
            rw [← Submodule.Quotient.mk_eq_zero]; exact Subsingleton.elim _ _
          exact hu₁_ne ((mem_centerSubmodule_iff ℒ).mp haZ x)
        have hxy_notC : x + y ∉ C := fun hxyC ↦ hu₂_not_u₁ (by
          have h0 := (bracket_eq_zero_comm_of_mem_left ℒ hia (x + y)).mpr
            ((mem_centralizerSubmodule_iff ℒ).mp hxyC a haA)
          rw [map_add] at h0; dsimp [u₁, u₂]
          rw [eq_neg_of_add_eq_zero_right h0]
          exact (K ∙ _).neg_mem (Submodule.mem_span_singleton_self _))
        have hxya_ne : bracket ℒ (x + y) a ≠ 0 := fun h0 ↦ hxa (by
          rw [map_add, LinearMap.add_apply] at h0
          have hmem : bracket ℒ x a ∈ Rx ⊓ Ry := ⟨⟨⟨a, haA⟩, rfl⟩,
            by rw [eq_neg_of_add_eq_zero_left h0]; exact Ry.neg_mem ⟨⟨a, haA⟩, rfl⟩⟩
          rwa [hRx_inf_Ry, Submodule.mem_bot] at hmem)
        have hRxy_eq : (K ∙ bracket ℒ (x + y) a) = LinearMap.range ((ad ℒ (x + y)).domRestrict A) :=
          Submodule.eq_of_le_of_finrank_eq (span_singleton_le ⟨⟨a, haA⟩, rfl⟩)
            (by rw [finrank_span_singleton hxya_ne, ← subBreadthElem_def, hsub1 (x + y) hxy_notC])
        have hhom_ZA {i : ZMod 2} {b : L} (hbA : b ∈ A) (hib : b ∈ ℒ i)
            (hxb0 : bracket ℒ x b = 0) : (⟨b, hbA⟩ : ↥A) ∈ ZA := by
          have hyb_in : bracket ℒ y b ∈ (K ∙ bracket ℒ (x + y) a) := by
            rw [hRxy_eq]; refine ⟨⟨b, hbA⟩, ?_⟩
            change bracket ℒ (x + y) b = bracket ℒ y b
            rw [LinearMap.map_add (bracket ℒ), LinearMap.add_apply, hxb0, zero_add]
          rcases Submodule.mem_span_singleton.mp hyb_in with ⟨r, hr⟩
          have hr0 : r = 0 := by
            by_contra hr_ne; apply hxa
            have hmem : r • bracket ℒ x a ∈ Rx ⊓ Ry := by
              refine ⟨Rx.smul_mem r ⟨⟨a, haA⟩, rfl⟩, ?_⟩
              have heq : r • bracket ℒ x a = bracket ℒ y b - r • bracket ℒ y a := by
                rw [← hr, LinearMap.map_add (bracket ℒ), LinearMap.add_apply, smul_add]; abel
              rw [heq]; exact Ry.sub_mem ⟨⟨b, hbA⟩, rfl⟩ (Ry.smul_mem r ⟨⟨a, haA⟩, rfl⟩)
            rw [hRx_inf_Ry, Submodule.mem_bot] at hmem
            exact (smul_eq_zero.mp hmem).resolve_left hr_ne
          have hyb0 : bracket ℒ y b = 0 := by simpa [hr0] using hr.symm
          have hbx0 : bracket ℒ b x = 0 := (bracket_eq_zero_comm_of_mem_left ℒ hib x).mpr hxb0
          have hby0 : bracket ℒ b y = 0 := (bracket_eq_zero_comm_of_mem_left ℒ hib y).mpr hyb0
          rw [Submodule.mem_comap, Submodule.coe_subtype, mem_centerSubmodule_iff]
          intro z; rcases hdecomp_L z with ⟨c, hcC, α, β, rfl⟩
          simp only [map_add, map_smul, hA.2.1 b hbA c (hC_eq_A ▸ hcC), hbx0, hby0,
            smul_zero, add_zero]
        have hopp_xb0 {b : L} (hbA : b ∈ A) (hib : b ∈ ℒ (ia + 1)) : bracket ℒ x b = 0 := by
          by_contra hxb
          have hsum_lin (u v w : L) :
              bracket ℒ (u + v) w = bracket ℒ u w + bracket ℒ v w := by
            rw [LinearMap.map_add (bracket ℒ), LinearMap.add_apply]
          have hxb_Rx : bracket ℒ x b ∈ (K ∙ bracket ℒ x a) := by
            rw [hRx_eq_xa]; exact ⟨⟨b, hbA⟩, rfl⟩
          rcases Submodule.mem_span_singleton.mp hxb_Rx with ⟨r, hr⟩
          have hr0 : r ≠ 0 := fun hr0 ↦ hxb (by simpa [hr0] using hr.symm)
          have hxyb_in : bracket ℒ (x + y) b ∈ (K ∙ bracket ℒ (x + y) a) := by
            rw [hRxy_eq]; exact ⟨⟨b, hbA⟩, rfl⟩
          rcases Submodule.mem_span_singleton.mp hxyb_in with ⟨s, hs⟩
          have hyb_Ry : bracket ℒ y b ∈ (K ∙ bracket ℒ y a) := by
            rw [hRy_eq_ya]; exact ⟨⟨b, hbA⟩, rfl⟩
          rcases Submodule.mem_span_singleton.mp hyb_Ry with ⟨t, ht⟩
          have heq_sr : (s - r) • bracket ℒ x a = (t - s) • bracket ℒ y a := by
            rw [hsum_lin x y b, hsum_lin x y a, ← hr, ← ht] at hs
            exact sub_eq_zero.mp (by
              calc (s - r) • bracket ℒ x a - (t - s) • bracket ℒ y a
                  = s • (bracket ℒ x a + bracket ℒ y a) -
                      (r • bracket ℒ x a + t • bracket ℒ y a) := by module
                _ = 0 := sub_eq_zero.mpr hs)
          have hmem_inf : (s - r) • bracket ℒ x a ∈ Rx ⊓ Ry :=
            ⟨Rx.smul_mem _ ⟨⟨a, haA⟩, rfl⟩, heq_sr ▸ Ry.smul_mem _ ⟨⟨a, haA⟩, rfl⟩⟩
          rw [hRx_inf_Ry, Submodule.mem_bot] at hmem_inf
          have hsr : s = r := sub_eq_zero.mp ((smul_eq_zero.mp hmem_inf).resolve_right hxa)
          have htr : t = r := sub_eq_zero.mp
            ((smul_eq_zero.mp (by rwa [hsr, sub_self, zero_smul, eq_comm] at heq_sr)).resolve_right
              hya)
          have hyr : r • bracket ℒ y a = bracket ℒ y b := by rw [← htr, ht]
          rcases hdecomp_L (proj ℒ 1 x) with ⟨cx, hcx, αx, βx, hx₁_eq⟩
          have hx₁_rel : bracket ℒ (proj ℒ 1 x) b = r • bracket ℒ (proj ℒ 1 x) a := by
            rw [hx₁_eq]
            simp only [LinearMap.map_add, LinearMap.map_smul, LinearMap.add_apply,
              LinearMap.smul_apply, hA.2.1 cx (hC_eq_A ▸ hcx) b hbA,
              hA.2.1 cx (hC_eq_A ▸ hcx) a haA, ← hr, ← hyr, zero_add]
            module
          have hsum_x : bracket ℒ (proj ℒ 0 x) b + bracket ℒ (proj ℒ 1 x) b =
              r • bracket ℒ (proj ℒ 0 x) a + r • bracket ℒ (proj ℒ 1 x) a := by
            have h1 : bracket ℒ x b = r • bracket ℒ x a := hr.symm
            rw [← proj_zero_add_proj_one ℒ x, hsum_lin, hsum_lin, smul_add] at h1; exact h1
          have hia_ne : ia + 1 ≠ ia := by rcases eq_zero_or_eq_one ia with rfl | rfl <;> decide
          have hm1a : bracket ℒ (proj ℒ 1 x) a ∈ ℒ (ia + 1) :=
            (add_comm (1 : ZMod 2) ia) ▸ bracket_mem_grading (proj_mem ℒ 1 x) hia
          have hm0a : bracket ℒ (proj ℒ 0 x) a ∈ ℒ ia := by
            simpa using bracket_mem_grading (proj_mem ℒ 0 x) hia
          have hm0b : bracket ℒ (proj ℒ 0 x) b ∈ ℒ (ia + 1) := by
            simpa using bracket_mem_grading (proj_mem ℒ 0 x) hib
          have hm1b : bracket ℒ (proj ℒ 1 x) b ∈ ℒ ia :=
            (by rcases eq_zero_or_eq_one ia with rfl | rfl <;> decide :
              (1 : ZMod 2) + (ia + 1) = ia) ▸ bracket_mem_grading (proj_mem ℒ 1 x) hib
          have hproj_ia := congrArg (proj ℒ ia) hsum_x
          simp only [map_add, map_smul, proj_of_mem_ne ℒ hm0b hia_ne, proj_of_mem_same ℒ hm1b,
            proj_of_mem_same ℒ hm0a, proj_of_mem_ne ℒ hm1a hia_ne, smul_zero, zero_add, add_zero]
            at hproj_ia
          have heq_a : bracket ℒ (proj ℒ 1 x) a = bracket ℒ (proj ℒ 0 x) a := by
            have h1 : r • bracket ℒ (proj ℒ 1 x) a = r • bracket ℒ (proj ℒ 0 x) a :=
              hx₁_rel.symm.trans hproj_ia
            simpa [smul_smul, inv_mul_cancel₀ hr0] using congrArg (r⁻¹ • ·) h1
          have h0a : bracket ℒ (proj ℒ 0 x) a = 0 := by
            have hp := congrArg (proj ℒ ia) heq_a
            rw [proj_of_mem_ne ℒ hm1a hia_ne, proj_of_mem_same ℒ hm0a] at hp; exact hp.symm
          apply hxa; rw [← proj_zero_add_proj_one ℒ x, hsum_lin, heq_a, h0a, add_zero]
        have hdecomp_ia (w : L) : proj ℒ ia w + proj ℒ (ia + 1) w = w := by
          rcases eq_zero_or_eq_one ia with rfl | rfl
          · simp [proj_zero_add_proj_one ℒ w]
          · rw [add_comm, (by decide : (1 : ZMod 2) + 1 = 0)]; exact proj_zero_add_proj_one ℒ w
        have hker_le : LinearMap.ker ((ad ℒ x).domRestrict A) ≤ ZA := by
          rintro ⟨b, hbA⟩ hb_ker
          have hxb_opp : bracket ℒ x (proj ℒ (ia + 1) b) = 0 :=
            hopp_xb0 (hA.1.isGradedSubmodule (ia + 1) b hbA) (proj_mem ℒ (ia + 1) b)
          have hxb_ia : bracket ℒ x (proj ℒ ia b) = 0 := by
            have h1 : bracket ℒ x (proj ℒ ia b + proj ℒ (ia + 1) b) = 0 := by
              rw [hdecomp_ia]; exact hb_ker
            rw [map_add, hxb_opp, add_zero] at h1; exact h1
          have hz_sum := ZA.add_mem
            (hhom_ZA (hA.1.isGradedSubmodule ia b hbA) (proj_mem ℒ ia b) hxb_ia)
            (hhom_ZA (hA.1.isGradedSubmodule (ia + 1) b hbA) (proj_mem ℒ (ia + 1) b) hxb_opp)
          convert hz_sum using 1; ext; exact (hdecomp_ia b).symm
        have hrk := subBreadthElem_add_finrank_ker_ad_domRestrict ℒ A x
        rw [hsub1 x hxC] at hrk
        have hqA := Submodule.finrank_quotient_add_finrank ZA
        have hmono := Submodule.finrank_mono hker_le
        omega
      refine ⟨hdim_AZ, ?_⟩
      rw [finrank_quotient_eq_add_of_le (hA.centerSubmodule_le ℒ), hdim_LA, hdim_AZ]

end Proposition3_11

section Propositions3_12_to_3_14

variable {K L : Type*} [Field K] [AddCommGroup L] [Module K L] [Module.Finite K L]
variable (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ]

/-- Proposition 3.12 (`\label{pro3.10}`): for a finite-dimensional nilpotent Lie superalgebra
`(L, ℒ)` with `b(L) = (2, 0)` and a maximal abelian graded ideal `A` with `b_A(L) = (1, 0)`,
either `dim (A / Z(L)) = 1` with `dim (L / Z(L)) ≤ 3`, or `superdim ℒ [L, L] = (2, 0)`. -/
theorem pro3_10 [NeZero (2 : K)] (hN : IsNilpotent ℒ) {A : Submodule K L}
    (hA : IsMaximalAbelianIdeal ℒ A) (hb : HasSuperbreadth ℒ 2 0)
    (hbA : HasSubSuperbreadth ℒ A 1 0) :
    (Module.finrank K (↥A ⧸ (centerSubmodule ℒ).comap A.subtype) = 1 ∧
        Module.finrank K (L ⧸ centerSubmodule ℒ) ≤ 3) ∨
      superdim ℒ (derivedSubmodule ℒ) = (2, 0) := by
  have hb_tot : totalBreadth ℒ = 2 := by rw [hb.1]
  have hbA_tot : subTotalBreadth ℒ A = 1 := by rw [hbA.1]
  let C := centralizerSubmodule ℒ (A : Set L)
  have hAC : A ≤ C := (isAbelianSubalgebra_iff_le_centralizerSubmodule ℒ).mp hA.2.1
  rcases Nat.lt_trichotomy (Module.finrank K (L ⧸ C)) 1 with h0 | h1 | h2
  · have hC_top : C = ⊤ :=
      Submodule.Quotient.subsingleton_iff.mp (Module.finrank_zero_iff (R := K).mp (by omega))
    have h0' := subTotalBreadth_eq_zero_of_centralizer_eq_top ℒ hC_top; omega
  · have hAZ := finrank_quot_center_eq_one_of_finrank_quot_centralizer_eq_one ℒ hA hbA_tot h1
    by_cases hCA2 : 2 ≤ Module.finrank K (↥C ⧸ A.comap C.subtype)
    · right
      have hnonab : ¬ IsAbelianSubalgebra ℒ C := fun hab ↦ by
        have hCA_eq : C = A := hA.centralizerSubmodule_eq_of_isAbelian ℒ hab
        have hsub : Subsingleton (↥C ⧸ A.comap C.subtype) :=
          Submodule.Quotient.subsingleton_iff.mpr (eq_top_iff.mpr fun ⟨c, hc⟩ _ ↦ by
            rw [Submodule.mem_comap, Submodule.coe_subtype]; exact hCA_eq ▸ hc)
        have h0 : Module.finrank K (↥C ⧸ A.comap C.subtype) = 0 :=
          Module.finrank_zero_of_subsingleton
        omega
      exact pro3_9_ii ℒ hN hA hb hbA hnonab h1 hCA2
    · left; refine ⟨hAZ, ?_⟩
      rw [finrank_quotient_eq_add_of_le (hA.centerSubmodule_le ℒ),
        finrank_quotient_eq_add_of_le hAC, h1, hAZ]; omega
  · rcases prr3_10 ℒ hN hA hb_tot hbA_tot h2 with hder | ⟨hAZ, hLZ⟩
    · exact Or.inr (superdim_derivedSubmodule_of_finrank_eq_two ℒ hb (by norm_num) hder)
    · exact Or.inl ⟨hAZ, hLZ.le⟩

/-- Proposition 3.13 (`\label{pro.131}`): for a finite-dimensional nilpotent Lie superalgebra
`(L, ℒ)` with `b(L) = (0, 2)` and a maximal abelian graded ideal `A` with `b_A(L) = (0, 1)`,
`superdim ℒ [L, L] = (0, 2)`. -/
theorem pro_131 [NeZero (2 : K)] (hN : IsNilpotent ℒ) {A : Submodule K L}
    (hA : IsMaximalAbelianIdeal ℒ A) (hb : HasSuperbreadth ℒ 0 2)
    (hbA : HasSubSuperbreadth ℒ A 0 1) :
    superdim ℒ (derivedSubmodule ℒ) = (0, 2) := by
  have hb_tot : totalBreadth ℒ = 2 := by rw [hb.1]
  have hbA_tot : subTotalBreadth ℒ A = 1 := by rw [hbA.1]
  have h2le : 2 ≤ Module.finrank K (derivedSubmodule ℒ) :=
    hb_tot ▸ totalBreadth_le_finrank_derivedSubmodule ℒ
  refine superdim_derivedSubmodule_of_finrank_eq_two ℒ hb (by norm_num) (le_antisymm ?_ h2le)
  have hCA : centralizerSubmodule ℒ (A : Set L) = A :=
    centralizerSubmodule_eq_of_hasSuperbreadth_zero_left ℒ hN hb (by decide) hA
  let Z := centerSubmodule ℒ
  have hder0 : derivedSubmodule ℒ ⊓ ℒ 0 = ⊥ := hb.2.1.mp rfl
  have hbr_same {i : ZMod 2} {u v : L} (hu : u ∈ ℒ i) (hv : v ∈ ℒ i) : bracket ℒ u v = 0 := by
    have hmem : bracket ℒ u v ∈ derivedSubmodule ℒ ⊓ ℒ 0 :=
      ⟨bracket_mem_derivedSubmodule ℒ u v,
        (by rcases eq_zero_or_eq_one i with rfl | rfl <;> decide : i + i = 0) ▸
          bracket_mem_grading hu hv⟩
    rwa [hder0, Submodule.mem_bot] at hmem
  have hbr_self (w : L) : bracket ℒ w w = 0 := by
    have h10 := bracket_skew_neg_of_koszul_one ℒ (proj_mem ℒ 1 w) (proj_mem ℒ 0 w) (by decide)
    calc bracket ℒ w w
        = bracket ℒ (proj ℒ 0 w + proj ℒ 1 w) (proj ℒ 0 w + proj ℒ 1 w) := by
          rw [proj_zero_add_proj_one]
      _ = bracket ℒ (proj ℒ 0 w) (proj ℒ 0 w) + bracket ℒ (proj ℒ 0 w) (proj ℒ 1 w) +
            (bracket ℒ (proj ℒ 1 w) (proj ℒ 0 w) + bracket ℒ (proj ℒ 1 w) (proj ℒ 1 w)) := by
          simp only [map_add, LinearMap.add_apply]; abel
      _ = 0 := by
          rw [hbr_same (proj_mem ℒ 0 w) (proj_mem ℒ 0 w),
            hbr_same (proj_mem ℒ 1 w) (proj_mem ℒ 1 w), h10]; abel
  have hbr_antisymm (u v : L) : bracket ℒ v u = -bracket ℒ u v := by
    have h0 := hbr_self (u + v)
    simp only [map_add, LinearMap.add_apply, hbr_self u, hbr_self v, zero_add, add_zero] at h0
    exact eq_neg_of_add_eq_zero_left h0
  rcases Nat.lt_trichotomy (Module.finrank K (L ⧸ A)) 1 with h0 | h1 | h2
  · have hA_top : A = ⊤ :=
      Submodule.Quotient.subsingleton_iff.mp (Module.finrank_zero_iff (R := K).mp (by omega))
    have h0' := subTotalBreadth_eq_zero_of_centralizer_eq_top ℒ (hCA.trans hA_top); omega
  · exfalso
    have hAZ := finrank_quot_center_eq_one_of_finrank_quot_centralizer_eq_one ℒ hA hbA_tot
      (by rw [hCA]; exact h1)
    have hLZ2 : Module.finrank K (L ⧸ Z) = 2 := by
      rw [finrank_quotient_eq_add_of_le (hA.centerSubmodule_le ℒ), h1, hAZ]
    let bZ := Module.finBasis K (L ⧸ Z)
    let e2 : Fin 2 ≃ Fin (Module.finrank K (L ⧸ Z)) := finCongr hLZ2.symm
    choose lift hlift using fun j : Fin 2 ↦ Submodule.mkQ_surjective Z (bZ (e2 j))
    have hder_le : derivedSubmodule ℒ ≤ (K ∙ bracket ℒ (lift 0) (lift 1)) := by
      rw [derivedSubmodule_le_iff]; intro x y
      have hdecomp (w : L) : ∃ (z : L) (α β : K), z ∈ Z ∧ w = z + α • lift 0 + β • lift 1 := by
        have hq : Z.mkQ w = ∑ j : Fin 2, (bZ.repr (Z.mkQ w) (e2 j)) • bZ (e2 j) := by
          rw [Equiv.sum_comp e2 (fun k ↦ (bZ.repr (Z.mkQ w) k) • bZ k), bZ.sum_repr]
        rw [Fin.sum_univ_two, ← hlift 0, ← hlift 1] at hq
        let z := w - (bZ.repr (Z.mkQ w) (e2 0)) • lift 0 - (bZ.repr (Z.mkQ w) (e2 1)) • lift 1
        have hzZ : z ∈ Z := by
          rw [← Submodule.Quotient.mk_eq_zero]; dsimp [z]; change Z.mkQ (w - _ - _) = 0
          simp only [Submodule.mkQ_apply] at hq
          simp only [map_sub, map_smul, Submodule.mkQ_apply]; rw [sub_sub, ← hq, sub_self]
        exact ⟨z, _, _, hzZ, by dsimp [z]; abel⟩
      rcases hdecomp x with ⟨zx, αx, βx, hzx, rfl⟩
      rcases hdecomp y with ⟨zy, αy, βy, hzy, rfl⟩
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        (mem_centerSubmodule_iff ℒ).mp hzx, bracket_eq_zero_of_mem_center_right ℒ _ hzy,
        hbr_self (lift 0), hbr_self (lift 1), hbr_antisymm (lift 0) (lift 1),
        smul_zero, zero_add, add_zero]
      have heq : αy • βx • -bracket ℒ (lift 0) (lift 1) +
          βy • αx • bracket ℒ (lift 0) (lift 1) =
          (αx * βy - βx * αy) • bracket ℒ (lift 0) (lift 1) := by module
      rw [heq]; exact (K ∙ _).smul_mem _ (Submodule.mem_span_singleton_self _)
    have hsp1 : Module.finrank K ↥(K ∙ bracket ℒ (lift 0) (lift 1)) ≤ 1 := by
      by_cases hb0 : bracket ℒ (lift 0) (lift 1) = 0
      · rw [hb0, Submodule.span_zero_singleton, finrank_bot]; exact zero_le_one
      · exact (finrank_span_singleton hb0).le
    have := Submodule.finrank_mono hder_le; omega
  · rcases prr3_10 ℒ hN hA hb_tot hbA_tot (by rw [hCA]; exact h2) with hder | ⟨_, hLZ3⟩
    · exact hder.le
    · have hZ_gr := isGradedSubmodule_centerSubmodule ℒ
      let _ := decompositionQuotientGrading ℒ hZ_gr
      let d0 := Module.finrank K (quotientGrading ℒ Z 0); let d1 :=
        Module.finrank K (quotientGrading ℒ Z 1)
      let b0 := Module.finBasis K (quotientGrading ℒ Z 0)
      let b1 := Module.finBasis K (quotientGrading ℒ Z 1)
      have hd_sum : d0 + d1 = 3 := by
        have h := quotSuperdim_add_eq_finrank_quotient ℒ hZ_gr; rw [hLZ3] at h
        rw [quotSuperdim_fst, quotSuperdim_snd] at h
        dsimp only [d0, d1]; rw [quotientGrading_def, quotientGrading_def]; exact h
      choose lift0 hlift0_mem hlift0_q using fun j : Fin d0 ↦ mem_quotientGrading_iff.mp (b0 j).2
      choose lift1 hlift1_mem hlift1_q using fun j : Fin d1 ↦ mem_quotientGrading_iff.mp (b1 j).2
      have hdecomp_Z (w : L) : ∃ (z : L) (α : Fin d0 → K) (β : Fin d1 → K),
          z ∈ Z ∧ w = z + (∑ j : Fin d0, α j • lift0 j) + (∑ j : Fin d1, β j • lift1 j) := by
        let q0 : quotientGrading ℒ Z 0 := ⟨proj (quotientGrading ℒ Z) 0 (Z.mkQ w), proj_mem _ 0 _⟩
        let q1 : quotientGrading ℒ Z 1 := ⟨proj (quotientGrading ℒ Z) 1 (Z.mkQ w), proj_mem _ 1 _⟩
        have hq0 : q0.1 = ∑ j : Fin d0, (b0.repr q0 j) • Z.mkQ (lift0 j) := by
          simpa only [Submodule.coe_sum, Submodule.coe_smul, Submodule.mkQ_apply, hlift0_q] using
            (congrArg Subtype.val (b0.sum_repr q0)).symm
        have hq1 : q1.1 = ∑ j : Fin d1, (b1.repr q1 j) • Z.mkQ (lift1 j) := by
          simpa only [Submodule.coe_sum, Submodule.coe_smul, Submodule.mkQ_apply, hlift1_q] using
            (congrArg Subtype.val (b1.sum_repr q1)).symm
        let z := w - (∑ j : Fin d0, (b0.repr q0 j) • lift0 j) -
          (∑ j : Fin d1, (b1.repr q1 j) • lift1 j)
        have hzZ : z ∈ Z := by
          rw [← Submodule.Quotient.mk_eq_zero]; dsimp [z]; change Z.mkQ (w - _ - _) = 0
          rw [map_sub, map_sub, map_sum, map_sum]; simp only [map_smul]
          rw [← hq0, ← hq1, (proj_zero_add_proj_one (quotientGrading ℒ Z) (Z.mkQ w)).symm]; abel
        exact ⟨z, fun j ↦ b0.repr q0 j, fun j ↦ b1.repr q1 j, hzZ, by dsimp [z]; abel⟩
      have hspan_le : derivedSubmodule ℒ ≤
          Submodule.span K {w | ∃ (j₀ : Fin d0) (j₁ : Fin d1),
            bracket ℒ (lift0 j₀) (lift1 j₁) = w} := by
        rw [derivedSubmodule_le_iff]; intro x y
        rcases hdecomp_Z x with ⟨zx, αx, βx, hzx, rfl⟩
        rcases hdecomp_Z y with ⟨zy, αy, βy, hzy, rfl⟩
        simp only [map_add, LinearMap.add_apply, (mem_centerSubmodule_iff ℒ).mp hzx,
          bracket_eq_zero_of_mem_center_right ℒ _ hzy, zero_add]
        refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) (Submodule.add_mem _ ?_ ?_) <;>
          · simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
            refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _
              (Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ ?_)
            first
            | rw [hbr_same (hlift0_mem k) (hlift0_mem j)]; exact Submodule.zero_mem _
            | (rw [hbr_antisymm (lift0 j) (lift1 k)]
               exact Submodule.neg_mem _ (Submodule.subset_span ⟨j, k, rfl⟩))
            | exact Submodule.subset_span ⟨k, j, rfl⟩
            | rw [hbr_same (hlift1_mem k) (hlift1_mem j)]; exact Submodule.zero_mem _
      have hcard_prod : Fintype.card (Fin d0 × Fin d1) ≤ 2 := by
        simp only [Fintype.card_prod, Fintype.card_fin]
        have hcases : d0 = 0 ∨ d0 = 1 ∨ d0 = 2 ∨ d0 = 3 := by omega
        rcases hcases with h0 | h0 | h0 | h0 <;> rw [h0] at hd_sum ⊢ <;> omega
      have hgen_le : Submodule.span K {w | ∃ (j₀ : Fin d0) (j₁ : Fin d1),
            bracket ℒ (lift0 j₀) (lift1 j₁) = w} ≤
          Submodule.span K
            (Set.range fun p : Fin d0 × Fin d1 ↦ bracket ℒ (lift0 p.1) (lift1 p.2)) :=
        Submodule.span_mono fun _ ⟨j₀, j₁, hw⟩ ↦ ⟨(j₀, j₁), hw⟩
      have hfin_le : Module.finrank K ↥(Submodule.span K
          (Set.range fun p : Fin d0 × Fin d1 ↦ bracket ℒ (lift0 p.1) (lift1 p.2))) ≤
          Fintype.card (Fin d0 × Fin d1) := by
        classical
        refine (finrank_span_le_card _).trans ?_
        rw [Set.toFinset_range]; exact Finset.card_image_le.trans (by simp)
      exact (Submodule.finrank_mono (hspan_le.trans hgen_le)).trans (hfin_le.trans hcard_prod)

/-- Proposition 3.14 (`\label{pr3.14}`): for a finite-dimensional nilpotent Lie superalgebra
`(L, ℒ)` with `b(L) = (1, 1)` and a maximal abelian graded ideal `A` with `b_A(L) = (r, s)`
and `r + s = 1`, either `A / Z(L)` has total dimension `1` with `dim (L / Z(L)) ≤ 3`, or
`superdim ℒ [L, L] = (1, 1)`. -/
theorem pr3_14 [NeZero (2 : K)] (hN : IsNilpotent ℒ) {A : Submodule K L}
    (hA : IsMaximalAbelianIdeal ℒ A) (hb : HasSuperbreadth ℒ 1 1)
    {r s : ℕ} (hbA : HasSubSuperbreadth ℒ A r s) (hrs : r + s = 1) :
    (((quotSuperdim ℒ (centerSubmodule ℒ)).1 - (quotSuperdim ℒ A).1) +
        ((quotSuperdim ℒ (centerSubmodule ℒ)).2 - (quotSuperdim ℒ A).2) = 1 ∧
        Module.finrank K (L ⧸ centerSubmodule ℒ) ≤ 3) ∨
      superdim ℒ (derivedSubmodule ℒ) = (1, 1) := by
  have hb_tot : totalBreadth ℒ = 2 := hb.1
  have hbA_tot : subTotalBreadth ℒ A = 1 := hbA.1.trans hrs
  let C := centralizerSubmodule ℒ (A : Set L); let Z := centerSubmodule ℒ
  have hZA : Z ≤ A := hA.centerSubmodule_le ℒ
  have hAC : A ≤ C := (isAbelianSubalgebra_iff_le_centralizerSubmodule ℒ).mp hA.2.1
  have hdiff_eq (hAZ : Module.finrank K (↥A ⧸ Z.comap A.subtype) = 1) :
      ((quotSuperdim ℒ Z).1 - (quotSuperdim ℒ A).1) +
        ((quotSuperdim ℒ Z).2 - (quotSuperdim ℒ A).2) = 1 := by
    have hle_i (i : ZMod 2) : Module.finrank K ↥(Submodule.map A.mkQ (ℒ i)) ≤
        Module.finrank K ↥(Submodule.map Z.mkQ (ℒ i)) :=
      (Submodule.finrank_mono (by rintro _ ⟨x, hxi, rfl⟩; exact ⟨Z.mkQ x, ⟨x, hxi, rfl⟩, rfl⟩ :
        Submodule.map A.mkQ (ℒ i) ≤
          (Submodule.map Z.mkQ (ℒ i)).map (Submodule.mapQ Z A LinearMap.id hZA))).trans
        (Submodule.finrank_map_le _ _)
    have hle0 := hle_i 0; have hle1 := hle_i 1
    have hsumZ := quotSuperdim_add_eq_finrank_quotient ℒ (isGradedSubmodule_centerSubmodule ℒ)
    have hsumA := quotSuperdim_add_eq_finrank_quotient ℒ hA.1.isGradedSubmodule
    have hq := finrank_quotient_eq_add_of_le hZA; dsimp only [Z] at *
    simp only [quotSuperdim_fst, quotSuperdim_snd] at hsumZ hsumA ⊢; omega
  rcases Nat.lt_trichotomy (Module.finrank K (L ⧸ C)) 1 with h0 | h1 | h2
  · have hC_top : C = ⊤ :=
      Submodule.Quotient.subsingleton_iff.mp (Module.finrank_zero_iff (R := K).mp (by omega))
    have h0' := subTotalBreadth_eq_zero_of_centralizer_eq_top ℒ hC_top; omega
  · by_cases hCA2 : 2 ≤ Module.finrank K (↥C ⧸ A.comap C.subtype)
    · exact Or.inr (superdim_derivedSubmodule_of_finrank_eq_two ℒ hb (by norm_num)
        (finrank_derivedSubmodule_eq_two_of_codim_centralizer_eq_one ℒ hA hb_tot hbA_tot h1))
    · have hAZ := finrank_quot_center_eq_one_of_finrank_quot_centralizer_eq_one ℒ hA hbA_tot h1
      refine Or.inl ⟨hdiff_eq hAZ, ?_⟩
      rw [finrank_quotient_eq_add_of_le hZA, finrank_quotient_eq_add_of_le hAC, h1, hAZ]; omega
  · rcases prr3_10 ℒ hN hA hb_tot hbA_tot h2 with hder | ⟨hAZ, hLZ⟩
    · exact Or.inr (superdim_derivedSubmodule_of_finrank_eq_two ℒ hb (by norm_num) hder)
    · exact Or.inl ⟨hdiff_eq hAZ, hLZ.le⟩

end Propositions3_12_to_3_14

end Papers.arxiv_2209_02507
