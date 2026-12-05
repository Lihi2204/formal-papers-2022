module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Chugh, Supartha Podder, Swagato
   Sanyal, "Decision Tree Complexity versus Block Sensitivity and Degree", arXiv:2209.08042,
   https://arxiv.org/abs/2209.08042. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.QueryComplexity.Measures
public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Computability.QueryComplexity.Degree
public import CslibFrontier.Computability.QueryComplexity.OneSided
public import Papers.arxiv_2209_08042.Basic
import CslibFrontier.Computability.DecisionTree.Certificate
import CslibFrontier.Computability.QueryComplexity.NisanSzegedy
import CslibFrontier.Computability.QueryComplexity.Relations
import CslibFrontier.Foundations.BooleanAnalysis.Influence
import CslibFrontier.Foundations.BooleanAnalysis.MaximalSupport
import Mathlib.Tactic.Linarith

/-!
# Query complexity via maximin certificate complexity

This module formalizes Lemma `lemma:d_n_cstar` (Appendix C, `sec:cminstar_key`, Algorithm
`algo: decision-tree`) of `arXiv:2209.08042`: repeatedly querying a minimum-size certificate of
the current restriction yields a decision tree of depth at most
`C_min^*(f) * (bs_0(f) + bs_1(f)) ≤ 2 * C_min^*(f) * bs(f)` and also at most
`C_min^*(f) * deg(f)`.

## Main results

* `complexity_le_maximinCertificateComplexity_mul_blockSensitivityFor_add`:
  `D(f) ≤ C_min^*(f) * (bs_0(f) + bs_1(f))`.
* `lemma_d_n_cstar_bs`: `D(f) ≤ 2 * C_min^*(f) * bs(f)`.
* `lemma_d_n_cstar_deg`: `D(f) ≤ C_min^*(f) * deg(f)`.
-/

public section

namespace Papers.arxiv_2209_08042

open Cslib Cslib.BitString Cslib.QueryComplexity Cslib.DecisionTree Finset

/-! ### Part 1: `D(f) ≤ C_min^*(f) * (bs_0(f) + bs_1(f)) ≤ 2 * C_min^*(f) * bs(f)` -/

/-- Partial assignment fixing coordinates in `S` to match `a`. -/
private def partialOfPiecewise {n : ℕ} (S : Finset (Fin n)) (a : BitString n) :
    BitString.PartialAssignment (Fin n) :=
  fun i ↦ if i ∈ S then some (a i) else none

private theorem comp_partialOfPiecewise_fill {n : ℕ} (f : BooleanFunction n)
    (S : Finset (Fin n)) (a : BitString n) :
    (fun y ↦ f (S.piecewise a y)) = f ∘ (partialOfPiecewise S a).fill := by
  funext y
  simp only [Function.comp_apply]
  congr 1
  funext i
  by_cases hi : i ∈ S <;> simp [partialOfPiecewise, hi]

/-- Querying a certificate `S` for an input `w` of value `b` strictly lowers `bs_{!b}` on every
resulting subcube restriction. -/
private theorem blockSensitivityFor_comp_piecewise_not_le {n : ℕ} {f : BooleanFunction n}
    {w : BitString n} {S : Finset (Fin n)} (hS : IsCertificate f w S) (a : BitString n)
    {m : ℕ} (hm : blockSensitivityFor f (!f w) ≤ m + 1) :
    blockSensitivityFor (fun y ↦ f (S.piecewise a y)) (!f w) ≤ m := by
  refine Finset.sup_le fun z hz ↦ ?_
  have hz' : f (S.piecewise a z) = !f w := (mem_filter.1 hz).2
  set B₀ : Block n := {i ∈ S | S.piecewise a z i ≠ w i}
  have hB₀ : IsSensitiveBlock f (S.piecewise a z) B₀ := by
    change f (flipBlock B₀ (S.piecewise a z)) ≠ f (S.piecewise a z)
    rw [hS _ fun i hi ↦ ?_, hz']
    · cases f w <;> decide
    by_cases h : S.piecewise a z i = w i
    · rw [flipBlock_apply_of_notMem (by simp [B₀, h]), h]
    · rw [flipBlock_apply_of_mem (by simp [B₀, hi]; simpa [hi] using h)]
      cases hx : S.piecewise a z i <;> cases hw : w i <;> simp_all
  have hstep := blockSensitivityAt_comp_piecewise_add_one_le (f := f) (B₀ := B₀) a z
    (filter_subset _ S) hB₀
  have hle := (blockSensitivityAt_le_blockSensitivityFor hz').trans hm
  omega

/-- **Lemma `lemma:d_n_cstar` (1), sharpened**:
`D(f) ≤ C_min^*(f) * (bs_0(f) + bs_1(f))`. -/
theorem complexity_le_maximinCertificateComplexity_mul_blockSensitivityFor_add {n : ℕ}
    (f : BooleanFunction n) :
    DecisionTree.complexity f ≤
      maximinCertificateComplexity f *
        (blockSensitivityFor f false + blockSensitivityFor f true) := by
  suffices ∀ m (g : BooleanFunction n),
      blockSensitivityFor g false + blockSensitivityFor g true ≤ m →
      DecisionTree.complexity g ≤ maximinCertificateComplexity g * m from this _ f le_rfl
  intro m
  induction m with
  | zero =>
    intro g hg
    have hconst : Function.IsConst g := by
      intro x y
      by_contra hxy
      set B : Block n := univ.filter fun i ↦ y i ≠ x i
      have hB : IsSensitiveBlock g x B := by
        change g (flipBlock B x) ≠ g x
        rw [flipBlock_filter_ne]
        exact Ne.symm hxy
      have h1 : 1 ≤ blockSensitivityAt g x := by
        simpa using card_le_blockSensitivityAt (F := {B})
          ⟨fun B' hB' ↦ mem_singleton.1 hB' ▸ hB, by simp⟩
      have h2 := blockSensitivityAt_le_blockSensitivityFor (f := g) (x := x) rfl
      cases hgx : g x <;> rw [hgx] at h2 <;> omega
    rw [complexity_eq_zero_iff.2 hconst]
    exact Nat.zero_le _
  | succ m ih =>
    intro g hg
    by_cases hc : Function.IsConst g
    · rw [complexity_eq_zero_iff.2 hc]
      exact Nat.zero_le _
    · obtain ⟨w, S, hS, hScard⟩ := exists_isCertificate_card_eq_minCertificateComplexity g
      -- Because `g` is non-constant, some input takes value `!g w`, so `bs_{!g w}(g) ≥ 1`.
      have hpos : 1 ≤ blockSensitivityFor g (!g w) := by
        have hex : ∃ z, g z ≠ g w := by
          by_contra hall
          push Not at hall
          exact hc fun x y ↦ (hall x).trans (hall y).symm
        obtain ⟨z, hz⟩ := hex
        have hgz : g z = !g w := by cases h1 : g z <;> cases h2 : g w <;> simp_all
        set B : Block n := univ.filter fun i ↦ w i ≠ z i
        have hB : IsSensitiveBlock g z B := by
          change g (flipBlock B z) ≠ g z
          rw [flipBlock_filter_ne]
          exact hz.symm
        have h1 : 1 ≤ blockSensitivityAt g z := by
          simpa using card_le_blockSensitivityAt (F := {B})
            ⟨fun B' hB' ↦ mem_singleton.1 hB' ▸ hB, by simp⟩
        exact h1.trans (blockSensitivityAt_le_blockSensitivityFor hgz)
      refine (complexity_le_card_add S
          (d := maximinCertificateComplexity g * m) fun a ↦ ?_).trans ?_
      · have hga_eq : (fun y ↦ g (S.piecewise a y)) = g ∘ (partialOfPiecewise S a).fill :=
          comp_partialOfPiecewise_fill g S a
        have hdrop : blockSensitivityFor (fun y ↦ g (S.piecewise a y)) (!g w) ≤
            blockSensitivityFor g (!g w) - 1 :=
          blockSensitivityFor_comp_piecewise_not_le hS a (by omega)
        have hkeep : blockSensitivityFor (fun y ↦ g (S.piecewise a y)) (g w) ≤
            blockSensitivityFor g (g w) := by
          rw [hga_eq]
          exact blockSensitivityFor_comp_fill_le g _ _
        have hsum : blockSensitivityFor (fun y ↦ g (S.piecewise a y)) false +
            blockSensitivityFor (fun y ↦ g (S.piecewise a y)) true ≤ m := by
          cases hgw : g w <;> simp only [hgw, Bool.not_false, Bool.not_true] at hdrop hkeep hpos <;>
            omega
        have hcstar : maximinCertificateComplexity (fun y ↦ g (S.piecewise a y)) ≤
            maximinCertificateComplexity g := by
          rw [hga_eq]
          exact maximinCertificateComplexity_comp_fill_le g _
        exact (ih _ hsum).trans (Nat.mul_le_mul_right m hcstar)
      · rw [hScard, Nat.mul_succ, add_comm]
        exact Nat.add_le_add_left (minCertificateComplexity_le_maximinCertificateComplexity g) _

/-- **Lemma `lemma:d_n_cstar` (1)**: for every Boolean function `f`,
`D(f) ≤ 2 * C_min^*(f) * bs(f)`. -/
theorem lemma_d_n_cstar_bs {n : ℕ} (f : BooleanFunction n) :
    DecisionTree.complexity f ≤ 2 * maximinCertificateComplexity f * blockSensitivity f := by
  have h1 := complexity_le_maximinCertificateComplexity_mul_blockSensitivityFor_add f
  have hf := blockSensitivityFor_le_blockSensitivity f false
  have ht := blockSensitivityFor_le_blockSensitivity f true
  calc DecisionTree.complexity f
      ≤ maximinCertificateComplexity f *
          (blockSensitivityFor f false + blockSensitivityFor f true) := h1
    _ ≤ maximinCertificateComplexity f * (blockSensitivity f + blockSensitivity f) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add hf ht)
    _ = 2 * maximinCertificateComplexity f * blockSensitivity f := by ring

/-! ### Part 2: `D(f) ≤ C_min^*(f) * deg(f)` -/

/-- Characters factor across `S.piecewise a y` into fixed coordinates `U ∩ S` and free
coordinates `U \ S`. -/
private theorem chi_piecewise {n : ℕ} (U S : Finset (Fin n)) (a y : BitString n) :
    chi ℝ U (S.piecewise a y) = chi ℝ (U ∩ S) a * chi ℝ (U \ S) y := by
  rw [chi_eq_prod_signVal, chi_eq_prod_signVal, chi_eq_prod_signVal,
    ← prod_inter_mul_prod_sdiff U S (fun i ↦ signVal (S.piecewise a y i))]
  congr 1
  · refine prod_congr rfl fun i hi ↦ ?_
    simp [(mem_inter.1 hi).2]
  · refine prod_congr rfl fun i hi ↦ ?_
    simp [(mem_sdiff.1 hi).2]

/-- Restricting a non-constant Boolean function along any certificate strictly lowers its
polynomial degree (`sec:cminstar_key`, Part 2). -/
theorem degree_comp_piecewise_lt_of_isCertificate {n : ℕ} {f : BooleanFunction n}
    {w : BitString n} {S : Finset (Fin n)} (hS : IsCertificate f w S) (hdeg : 0 < degree f)
    (a : BitString n) :
    degree (fun y ↦ f (S.piecewise a y)) < degree f := by
  classical
  set g : BooleanFunction n := fun y ↦ f (S.piecewise a y)
  have hg_eq : g = f ∘ (partialOfPiecewise S a).fill := comp_partialOfPiecewise_fill f S a
  have hg_le : degree g ≤ degree f := by
    rw [hg_eq]
    exact degree_comp_fill_le f _
  -- Show `degree g ≤ degree f - 1` by verifying that every Fourier coefficient on `|T| ≥ degree f`
  -- vanishes.
  suffices hle : degree g ≤ degree f - 1 by omega
  rw [degree, totalDegree_le_iff_fourierCoeff_eq_zero]
  intro T hT
  by_cases hgt : degree f < #T
  · exact fourierCoeff_eq_zero_of_mem_lowDegree
      (degree_le_iff_mem_lowDegree.1 hg_le) hgt
  · have hTcard : #T = degree f := by omega
    by_cases hinter : (T ∩ S).Nonempty
    · -- Any coordinate in `T ∩ S` is ignored by `g`, so the derivative vanishes.
      obtain ⟨i, hi⟩ := hinter
      obtain ⟨hiT, hiS⟩ := mem_inter.1 hi
      have hderiv : derivative i (fun y ↦ bitVal ℝ (g y)) = 0 := by
        funext y
        simp only [derivative, Pi.zero_apply, g]
        have h1 : S.piecewise a (Function.update y i false) = S.piecewise a y := by
          funext j
          by_cases hj : j ∈ S
          · simp [hj]
          · have hji : j ≠ i := fun h ↦ hj (h ▸ hiS)
            simp [hj, hji]
        have h2 : S.piecewise a (Function.update y i true) = S.piecewise a y := by
          funext j
          by_cases hj : j ∈ S
          · simp [hj]
          · have hji : j ≠ i := fun h ↦ hj (h ▸ hiS)
            simp [hj, hji]
        rw [h1, h2, sub_self, zero_div]
      have hfc := fourierCoeff_derivative i (fun y ↦ bitVal ℝ (g y)) (T.erase i)
      have hfc0 : fourierCoeff (0 : BitString n → ℝ) (T.erase i) = 0 := by
        simp [fourierCoeff]
      simp only [notMem_erase, ↓reduceIte, insert_erase hiT, hderiv, hfc0] at hfc
      exact hfc.symm
    · -- When `T` is disjoint from `S`, `f̂(T)` vanishes because `S` is a certificate, and
      -- higher-degree terms vanish because `#U > degree f`.
      have hdisj : Disjoint T S :=
        disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 hinter)
      have hfT : fourierCoeff (fun x ↦ bitVal ℝ (f x)) T = 0 := by
        by_contra hne
        have hTne : T.Nonempty := card_pos.1 (by omega)
        obtain ⟨y, hy, hfy⟩ := exists_ne_on_face_of_fourierCoeff_maximal hTne hne
          (fun U hTU ↦ fourierCoeff_eq_zero_of_mem_lowDegree (mem_lowDegree_totalDegree _)
            (hTcard.symm.trans_lt (card_lt_card hTU))) w
        exact hfy (congrArg (bitVal ℝ) (hS y fun i hiS ↦ hy i (disjoint_right.1 hdisj hiS)))
      have hg_expand : (fun y ↦ bitVal ℝ (g y)) =
          fun y ↦ ∑ U : Finset (Fin n),
            (fourierCoeff (fun x ↦ bitVal ℝ (f x)) U * chi ℝ (U ∩ S) a) * chi ℝ (U \ S) y := by
        funext y
        simp only [g]
        rw [← sum_fourierCoeff_mul_chi (fun x ↦ bitVal ℝ (f x)) (S.piecewise a y)]
        refine sum_congr rfl fun U _ ↦ ?_
        rw [chi_piecewise, mul_assoc]
      rw [hg_expand, fourierCoeff_sum_mul]
      refine sum_eq_zero fun U _ ↦ ?_
      rw [fourierCoeff_chi]
      by_cases hUT : U \ S = T
      · have hTsub : T ⊆ U := hUT ▸ sdiff_subset
        by_cases heq : U = T
        · subst heq
          simp [hfT]
        · have hssub : T ⊂ U := Finset.ssubset_iff_subset_ne.2 ⟨hTsub, Ne.symm heq⟩
          have hfU : fourierCoeff (fun x ↦ bitVal ℝ (f x)) U = 0 :=
            fourierCoeff_eq_zero_of_mem_lowDegree (mem_lowDegree_totalDegree _)
              (hTcard.symm.trans_lt (card_lt_card hssub))
          simp [hfU]
      · simp [hUT]

/-- **Lemma `lemma:d_n_cstar` (2)**: for every Boolean function `f`,
`D(f) ≤ C_min^*(f) * deg(f)`. -/
theorem lemma_d_n_cstar_deg {n : ℕ} (f : BooleanFunction n) :
    DecisionTree.complexity f ≤ maximinCertificateComplexity f * degree f := by
  suffices ∀ d (g : BooleanFunction n), degree g ≤ d →
      DecisionTree.complexity g ≤ maximinCertificateComplexity g * d from this _ f le_rfl
  intro d
  induction d with
  | zero =>
    intro g hg
    have hbs0 : blockSensitivity g = 0 := Nat.eq_zero_of_le_zero <| by
      simpa [Nat.eq_zero_of_le_zero hg] using blockSensitivity_le_two_mul_degree_sq g
    simpa [hbs0] using complexity_le_blockSensitivity_pow_three g
  | succ d ih =>
    intro g hg
    by_cases h0 : degree g = 0
    · have hbs0 : blockSensitivity g = 0 := Nat.eq_zero_of_le_zero <| by
        simpa [h0] using blockSensitivity_le_two_mul_degree_sq g
      have hD0 : DecisionTree.complexity g = 0 := Nat.eq_zero_of_le_zero <| by
        simpa [hbs0] using complexity_le_blockSensitivity_pow_three g
      rw [hD0]
      exact Nat.zero_le _
    · obtain ⟨w, S, hS, hScard⟩ := exists_isCertificate_card_eq_minCertificateComplexity g
      refine (complexity_le_card_add S
          (d := maximinCertificateComplexity g * d) fun a ↦ ?_).trans ?_
      · have hga_eq : (fun y ↦ g (S.piecewise a y)) = g ∘ (partialOfPiecewise S a).fill :=
          comp_partialOfPiecewise_fill g S a
        have hlt := degree_comp_piecewise_lt_of_isCertificate hS (Nat.pos_of_ne_zero h0) a
        have hle_d : degree (fun y ↦ g (S.piecewise a y)) ≤ d := by
          have : degree (fun y ↦ g (S.piecewise a y)) < d + 1 := by
            convert hlt.trans_le hg
          omega
        have hcstar : maximinCertificateComplexity (fun y ↦ g (S.piecewise a y)) ≤
            maximinCertificateComplexity g := by
          rw [hga_eq]
          exact maximinCertificateComplexity_comp_fill_le g _
        exact (ih _ hle_d).trans (Nat.mul_le_mul_right d hcstar)
      · rw [hScard, Nat.mul_succ, add_comm]
        exact Nat.add_le_add_left (minCertificateComplexity_le_maximinCertificateComplexity g) _

end Papers.arxiv_2209_08042
