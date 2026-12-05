module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shir Peleg, Amir Shpilka, "Robust
   Sylvester-Gallai type theorem for quadratic polynomials", arXiv:2202.04932,
   https://arxiv.org/abs/2202.04932. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Finiteness.Defs
public import Papers.arxiv_2202_04932.RobustSG
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Robust Sylvester–Gallai Extensions and Linear Subspace Intersections

This module formalizes Section 3 and the Appendix of `arXiv:2202.04932`, together with the linear
subspace intersection lemmas used in Section 2 and Section 5.2:

## Main results

* `Papers.arxiv_2202_04932.robust_sg_mod_subspace`: robust Sylvester–Gallai theorem modulo an
  `r`-dimensional subspace (`thm:lin-rob-space`), giving `dim(span 𝒯) ≤ r + 25 / δ + 1`.
* `Papers.arxiv_2202_04932.bipartite_robust_sg_vectors`: vector/projective bipartite robust
  Sylvester–Gallai extraction (`cla:case-1-cut`, vector form).
* `Papers.arxiv_2202_04932.bipartite_robust_sg_affine`: affine bipartite robust
  Sylvester–Gallai extraction (`cla:case-1-cut`, affine form).
* `Papers.arxiv_2202_04932.finrank_inf_or_sup_two_dim_subspaces`: Claim 2.20 of [Peleg-Shpilka-SG]
  (`cla:linear-spaces-intersaction`).
* `Papers.arxiv_2202_04932.sup_three_subspaces_eq_of_finrank_le_four`: `lem:3-are-V`.
-/

public section

namespace Papers.arxiv_2202_04932

open Finset

private lemma range_pair_eq' {V : Type*} (a b : V) : Set.range ![a, b] = {a, b} := by
  ext z
  simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

private lemma submodule_eq_of_le_of_finrank_eq {V : Type*} [AddCommGroup V] [Module ℂ V]
    {A B : Submodule ℂ V} [Module.Finite ℂ B] (hle : A ≤ B)
    (heq : Module.finrank ℂ A = Module.finrank ℂ B) : A = B := by
  by_contra hne
  have hlt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hle hne)
  omega

private lemma finite_sup {V : Type*} [AddCommGroup V] [Module ℂ V]
    (A B : Submodule ℂ V) [Module.Finite ℂ A] [Module.Finite ℂ B] :
    Module.Finite ℂ (A ⊔ B : Submodule ℂ V) := by
  let f : (A × B) →ₗ[ℂ] (A ⊔ B : Submodule ℂ V) :=
    { toFun := fun p => ⟨p.1.1 + p.2.1, Submodule.add_mem_sup p.1.2 p.2.2⟩
      map_add' := fun _ _ => by ext; simp [add_add_add_comm]
      map_smul' := fun _ _ => by ext; simp [smul_add] }
  exact Module.Finite.of_surjective f fun ⟨x, hx⟩ => by
    rcases Submodule.mem_sup.mp hx with ⟨a, ha, b, hb, rfl⟩
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩

private lemma finite_inf_left {V : Type*} [AddCommGroup V] [Module ℂ V]
    (A B : Submodule ℂ V) [Module.Finite ℂ A] :
    Module.Finite ℂ (A ⊓ B : Submodule ℂ V) :=
  Module.Finite.of_injective (Submodule.inclusion inf_le_left) (Submodule.inclusion_injective _)

private lemma finrank_sup_le' {V : Type*} [AddCommGroup V] [Module ℂ V]
    (A B : Submodule ℂ V) [Module.Finite ℂ A] [Module.Finite ℂ B] :
    Module.finrank ℂ (A ⊔ B : Submodule ℂ V) ≤ Module.finrank ℂ A + Module.finrank ℂ B := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq A B
  omega

private lemma span_pair_eq_of_mem_span_pair {V : Type*} [AddCommGroup V] [Module ℂ V]
    {u v w : V} (huv : LinearIndependent ℂ ![u, v]) (huw : LinearIndependent ℂ ![u, w])
    (hmem : w ∈ Submodule.span ℂ ({u, v} : Set V)) :
    Submodule.span ℂ ({u, w} : Set V) = Submodule.span ℂ ({u, v} : Set V) := by
  have hle : Submodule.span ℂ ({u, w} : Set V) ≤ Submodule.span ℂ ({u, v} : Set V) := by
    rw [Submodule.span_le]
    rintro z (rfl | rfl)
    · exact Submodule.subset_span (Set.mem_insert _ _)
    · exact hmem
  have hdim1 : Module.finrank ℂ (Submodule.span ℂ ({u, w} : Set V)) = 2 := by
    rw [← range_pair_eq' u w, finrank_span_eq_card huw, Fintype.card_fin]
  have hdim2 : Module.finrank ℂ (Submodule.span ℂ ({u, v} : Set V)) = 2 := by
    rw [← range_pair_eq' u v, finrank_span_eq_card huv, Fintype.card_fin]
  have : Module.Finite ℂ (Submodule.span ℂ ({u, v} : Set V)) :=
    Module.Finite.span_of_finite ℂ (Set.toFinite _)
  exact submodule_eq_of_le_of_finrank_eq hle (by rw [hdim1, hdim2])

private lemma mem_span_pair_symm_third {V : Type*} [AddCommGroup V] [Module ℂ V]
    {u v w : V} (huv : LinearIndependent ℂ ![u, v]) (huw : LinearIndependent ℂ ![u, w])
    (hmem : w ∈ Submodule.span ℂ ({u, v} : Set V)) :
    v ∈ Submodule.span ℂ ({u, w} : Set V) := by
  rw [span_pair_eq_of_mem_span_pair huv huw hmem]
  exact Submodule.subset_span (Set.mem_insert_of_mem _ rfl)

/-! ### Theorem `thm:lin-rob-space`: Robust-SG modulo a subspace -/

private lemma robust_sg_mod_subspace_aux {V : Type*} [AddCommGroup V] [Module ℂ V]
    (𝒯 : Finset V) (hT_pw : PairwiseLinIndep 𝒯) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hT_ne : 𝒯.Nonempty) :
    ∀ k : ℕ, ∀ (W : Submodule ℂ V) [Module.Finite ℂ W] (𝒦 : Finset V),
      (∀ x, x ∈ 𝒦 ↔ x ∈ 𝒯 ∧ x ∉ W) →
      𝒦.card = k →
      (∀ p ∈ 𝒦, δ * (𝒯.card : ℝ) ≤
        ({q : V | q ∈ 𝒯 ∧ q ≠ p ∧ ∃ t ∈ 𝒯, t ≠ p ∧ t ≠ q ∧
          t ∈ Submodule.span ℂ ({p, q} : Set V)}).ncard) →
      (Module.finrank ℂ (W ⊔ Submodule.span ℂ (𝒦 : Set V) : Submodule ℂ V) : ℝ) ≤
        (Module.finrank ℂ W : ℝ) +
          10 * (𝒦.card : ℝ) / (δ * (𝒯.card : ℝ)) + 15 / δ := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro W hWfin 𝒦 hK hk hdeg_set
    have hT_pos : (0 : ℝ) < 𝒯.card := Nat.cast_pos.mpr hT_ne.card_pos
    have hδT_pos : 0 < δ * (𝒯.card : ℝ) := mul_pos hδ0 hT_pos
    let Γ : V → Finset V := fun p =>
      (𝒯.erase p).filter fun q =>
        ∃ t ∈ (𝒯.erase p).erase q, t ∈ Submodule.span ℂ ({p, q} : Set V)
    have hdeg : ∀ p ∈ 𝒦, δ * (𝒯.card : ℝ) ≤ (Γ p).card := by
      intro p hp
      have hset : (Γ p : Set V) = {q : V | q ∈ 𝒯 ∧ q ≠ p ∧ ∃ t ∈ 𝒯, t ≠ p ∧ t ≠ q ∧
          t ∈ Submodule.span ℂ ({p, q} : Set V)} := by
        ext q; simp only [Γ, Finset.mem_coe, mem_filter, mem_erase, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨⟨hqp, hqT⟩, t, ⟨htq, htp, htT⟩, htspan⟩
          exact ⟨hqT, hqp, t, htT, htp, htq, htspan⟩
        · rintro ⟨hqT, hqp, t, htT, htp, htq, htspan⟩
          exact ⟨⟨hqp, hqT⟩, t, ⟨htq, htp, htT⟩, htspan⟩
      have h1 := hdeg_set p hp
      rwa [← hset, Set.ncard_coe_finset] at h1
    by_cases hstep : ∃ p ∈ 𝒦,
        (1 / 10 : ℝ) * δ * (𝒯.card : ℝ) ≤ ((Γ p).filter fun q => q ∈ W).card
    · obtain ⟨p, hpK, hpW⟩ := hstep
      have hpT : p ∈ 𝒯 := (hK p).mp hpK |>.1
      have hp_notW : p ∉ W := (hK p).mp hpK |>.2
      let W' : Submodule ℂ V := W ⊔ Submodule.span ℂ ({p} : Set V)
      have hW'fin : Module.Finite ℂ W' :=
        finite_sup W (Submodule.span ℂ ({p} : Set V))
      let 𝒦' : Finset V := 𝒯.filter fun x => x ∉ W'
      have hK' : ∀ x, x ∈ 𝒦' ↔ x ∈ 𝒯 ∧ x ∉ W' := fun x => by simp [𝒦']
      have hmove : ∀ w ∈ (Γ p).filter (fun q => q ∈ W),
          ∃ q ∈ 𝒦 \ 𝒦', q ≠ p ∧ q ∈ Submodule.span ℂ ({p, w} : Set V) := by
        intro w hw
        rcases mem_filter.mp hw with ⟨hwΓ, hwW⟩
        rcases mem_filter.mp hwΓ with ⟨hw_er, q, hq_er, hq_span⟩
        have hwT : w ∈ 𝒯 := mem_of_mem_erase hw_er
        have hwp : w ≠ p := ne_of_mem_erase hw_er
        have hqw : q ≠ w := ne_of_mem_erase hq_er
        have hqp : q ≠ p := ne_of_mem_erase (mem_of_mem_erase hq_er)
        have hqT : q ∈ 𝒯 := mem_of_mem_erase (mem_of_mem_erase hq_er)
        have hq_notW : q ∉ W := by
          intro hqW
          have hmem' : q ∈ Submodule.span ℂ ({w, p} : Set V) := by rwa [Set.pair_comm]
          have hp_in : p ∈ Submodule.span ℂ ({w, q} : Set V) :=
            mem_span_pair_symm_third (hT_pw.2 w hwT p hpT hwp)
              (hT_pw.2 w hwT q hqT hqw.symm) hmem'
          have hspanW : Submodule.span ℂ ({w, q} : Set V) ≤ W := by
            rw [Submodule.span_le]; rintro z (rfl | rfl) <;> assumption
          exact hp_notW (hspanW hp_in)
        have hq_inW' : q ∈ W' := by
          have hle : Submodule.span ℂ ({p, w} : Set V) ≤ W' := by
            rw [Submodule.span_le]
            rintro z (rfl | rfl)
            · exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
            · exact Submodule.mem_sup_left hwW
          exact hle hq_span
        exact ⟨q, mem_sdiff.mpr ⟨(hK q).mpr ⟨hqT, hq_notW⟩,
          fun h => (hK' q).mp h |>.2 hq_inW'⟩, hqp, hq_span⟩
      choose qOf hqOf_mem hqOf_ne hqOf_span using hmove
      have hqOf_inj : Set.InjOn (fun w : {w // w ∈ (Γ p).filter fun q => q ∈ W} =>
          qOf w.1 w.2) Set.univ := by
        intro w₁ _ w₂ _ heq
        by_contra hne
        have hne_val : w₁.1 ≠ w₂.1 := fun h => hne (Subtype.ext h)
        have hw₁_er := (mem_filter.mp (mem_filter.mp w₁.2).1).1
        have hw₂_er := (mem_filter.mp (mem_filter.mp w₂.2).1).1
        have hw₁T : w₁.1 ∈ 𝒯 := mem_of_mem_erase hw₁_er
        have hw₂T : w₂.1 ∈ 𝒯 := mem_of_mem_erase hw₂_er
        have hw₁p : w₁.1 ≠ p := ne_of_mem_erase hw₁_er
        have hw₂p : w₂.1 ≠ p := ne_of_mem_erase hw₂_er
        have hw₁W : w₁.1 ∈ W := (mem_filter.mp w₁.2).2
        have hw₂W : w₂.1 ∈ W := (mem_filter.mp w₂.2).2
        set q := qOf w₁.1 w₁.2
        have hqT : q ∈ 𝒯 := (hK q).mp (mem_sdiff.mp (hqOf_mem w₁.1 w₁.2)).1 |>.1
        have hqp : q ≠ p := hqOf_ne w₁.1 w₁.2
        have hsp1 := span_pair_eq_of_mem_span_pair (hT_pw.2 p hpT w₁.1 hw₁T hw₁p.symm)
          (hT_pw.2 p hpT q hqT hqp.symm) (hqOf_span w₁.1 w₁.2)
        have hsp2 := span_pair_eq_of_mem_span_pair (hT_pw.2 p hpT w₂.1 hw₂T hw₂p.symm)
          (hT_pw.2 p hpT q hqT hqp.symm)
          (by change qOf w₁.1 w₁.2 ∈ _; dsimp only at heq; rw [heq]; exact hqOf_span w₂.1 w₂.2)
        have hw1_in : w₁.1 ∈ Submodule.span ℂ ({p, q} : Set V) := by
          rw [hsp1]; exact Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
        have hw2_in : w₂.1 ∈ Submodule.span ℂ ({p, q} : Set V) := by
          rw [hsp2]; exact Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
        have hsp_ww : Submodule.span ℂ ({w₁.1, w₂.1} : Set V) =
          Submodule.span ℂ ({p, q} : Set V) := by
          have hle : Submodule.span ℂ ({w₁.1, w₂.1} : Set V) ≤
            Submodule.span ℂ ({p, q} : Set V) := by
            rw [Submodule.span_le]; rintro z (rfl | rfl) <;> assumption
          have hdim1 : Module.finrank ℂ (Submodule.span ℂ ({w₁.1, w₂.1} : Set V)) = 2 := by
            rw [← range_pair_eq' w₁.1 w₂.1,
              finrank_span_eq_card (hT_pw.2 w₁.1 hw₁T w₂.1 hw₂T hne_val),
              Fintype.card_fin]
          have hdim2 : Module.finrank ℂ (Submodule.span ℂ ({p, q} : Set V)) = 2 := by
            rw [← range_pair_eq' p q, finrank_span_eq_card (hT_pw.2 p hpT q hqT hqp.symm),
              Fintype.card_fin]
          have : Module.Finite ℂ (Submodule.span ℂ ({p, q} : Set V)) :=
            Module.Finite.span_of_finite ℂ (Set.toFinite _)
          exact submodule_eq_of_le_of_finrank_eq hle (by rw [hdim1, hdim2])
        have hp_inW : p ∈ W := by
          have hleW : Submodule.span ℂ ({w₁.1, w₂.1} : Set V) ≤ W := by
            rw [Submodule.span_le]; rintro z (rfl | rfl) <;> assumption
          exact hleW (hsp_ww.symm ▸ Submodule.subset_span (Set.mem_insert _ _))
        exact hp_notW hp_inW
      have hK'_sub : 𝒦' ⊆ 𝒦 := fun x hx =>
        (hK x).mpr ⟨(hK' x).mp hx |>.1,
          fun h => (hK' x).mp hx |>.2 (Submodule.mem_sup_left h)⟩
      have hdrop_card : ((Γ p).filter fun q => q ∈ W).card ≤ (𝒦 \ 𝒦').card := by
        have h1 : ((Γ p).filter fun q => q ∈ W).card =
            ((univ : Finset {w // w ∈ (Γ p).filter fun q => q ∈ W}).image
              fun w => qOf w.1 w.2).card := by
          rw [card_image_of_injOn (fun a _ b _ h => hqOf_inj (Set.mem_univ a) (Set.mem_univ b) h),
            card_univ, Fintype.card_coe]
        rw [h1]
        refine card_le_card fun q hq => ?_
        rcases mem_image.mp hq with ⟨w, _, rfl⟩
        exact hqOf_mem w.1 w.2
      have hK'_lt : 𝒦'.card < k := by
        rw [← hk]
        have hp_notK' : p ∉ 𝒦' := fun h =>
          (hK' p).mp h |>.2
            (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton p)))
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hK'_sub,
          fun heq => hp_notK' (heq ▸ hpK)⟩)
      have hIH := ih 𝒦'.card hK'_lt W' 𝒦' hK' rfl (fun q hq => hdeg_set q (hK'_sub hq))
      have hsup_eq : W ⊔ Submodule.span ℂ (𝒦 : Set V) = W' ⊔ Submodule.span ℂ (𝒦' : Set V) := by
        refine le_antisymm ?_ ?_
        · refine sup_le (le_sup_left.trans le_sup_left) ?_
          rw [Submodule.span_le]
          intro x hx
          by_cases hx' : x ∈ W'
          · exact Submodule.mem_sup_left hx'
          · exact Submodule.mem_sup_right (Submodule.subset_span
              ((hK' x).mpr ⟨(hK x).mp hx |>.1, hx'⟩))
        · refine sup_le (sup_le le_sup_left ?_)
            ((Submodule.span_mono (fun x hx => hK'_sub hx)).trans le_sup_right)
          rw [Submodule.span_singleton_le_iff_mem]
          exact Submodule.mem_sup_right (Submodule.subset_span hpK)
      have hdim_W' : Module.finrank ℂ W' ≤ Module.finrank ℂ W + 1 := by
        have hle := finrank_sup_le' W (Submodule.span ℂ ({p} : Set V))
        have h1 : Module.finrank ℂ (Submodule.span ℂ ({p} : Set V)) = 1 :=
          finrank_span_singleton (hT_pw.1 p hpT)
        exact hle.trans (by omega)
      have hK_split : (𝒦'.card : ℝ) + ((𝒦 \ 𝒦').card : ℝ) = 𝒦.card := by
        have := Finset.card_sdiff_add_card_eq_card hK'_sub
        exact_mod_cast (by omega : 𝒦'.card + (𝒦 \ 𝒦').card = 𝒦.card)
      have hdropR : (1 / 10 : ℝ) * δ * (𝒯.card : ℝ) ≤ (𝒦 \ 𝒦').card :=
        hpW.trans (by exact_mod_cast hdrop_card)
      have hdim_W'R : (Module.finrank ℂ W' : ℝ) ≤ (Module.finrank ℂ W : ℝ) + 1 := by
        exact_mod_cast hdim_W'
      have hpot : 1 + 10 * (𝒦'.card : ℝ) / (δ * (𝒯.card : ℝ)) ≤
          10 * (𝒦.card : ℝ) / (δ * (𝒯.card : ℝ)) := by
        rw [← sub_nonneg]
        have hrew : 10 * (𝒦.card : ℝ) / (δ * (𝒯.card : ℝ)) -
            (1 + 10 * (𝒦'.card : ℝ) / (δ * (𝒯.card : ℝ))) =
            (10 * ((𝒦 \ 𝒦').card : ℝ) - δ * (𝒯.card : ℝ)) / (δ * (𝒯.card : ℝ)) := by
          field_simp; linarith
        rw [hrew]
        exact div_nonneg (by linarith) hδT_pos.le
      rw [hsup_eq]
      linarith
    · push Not at hstep
      have hK_sg : IsDeltaSGVectors 𝒦 (4 / 5 * δ) := by
        refine ⟨⟨fun v hv => hT_pw.1 v ((hK v).mp hv).1,
          fun u hu v hv huv => hT_pw.2 u ((hK u).mp hu).1 v ((hK v).mp hv).1 huv⟩, ?_⟩
        intro p hpK
        have hpT : p ∈ 𝒯 := ((hK p).mp hpK).1
        let goodK : Finset V := (𝒦.erase p).filter fun q =>
          ∃ t ∈ (𝒦.erase p).erase q, t ∈ Submodule.span ℂ ({p, q} : Set V)
        have hgood_set : (goodK : Set V) = {v : V | v ∈ 𝒦 ∧ v ≠ p ∧ ∃ w ∈ 𝒦, w ≠ p ∧ w ≠ v ∧
            w ∈ Submodule.span ℂ ({p, v} : Set V)} := by
          ext v; simp only [goodK, Finset.mem_coe, mem_filter, mem_erase, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨⟨hvp, hvK⟩, w, ⟨hwv, hwp, hwK⟩, hwspan⟩
            exact ⟨hvK, hvp, w, hwK, hwp, hwv, hwspan⟩
          · rintro ⟨hvK, hvp, w, hwK, hwp, hwv, hwspan⟩
            exact ⟨⟨hvp, hvK⟩, w, ⟨hwv, hwp, hwK⟩, hwspan⟩
        rw [← hgood_set, Set.ncard_coe_finset]
        let badK : Finset V := ((Γ p).filter fun q => q ∉ W) \ goodK
        have hbad_map : ∀ q ∈ badK, ∃ w ∈ (Γ p).filter (fun x => x ∈ W),
            w ∈ Submodule.span ℂ ({p, q} : Set V) := by
          intro q hq
          rcases mem_sdiff.mp hq with ⟨hq1, hq_not_good⟩
          rcases mem_filter.mp hq1 with ⟨hqΓ, hq_notW⟩
          rcases mem_filter.mp hqΓ with ⟨hq_er, w, hw_er, hw_span⟩
          have hqT : q ∈ 𝒯 := mem_of_mem_erase hq_er
          have hqp : q ≠ p := ne_of_mem_erase hq_er
          have hqw : w ≠ q := ne_of_mem_erase hw_er
          have hwp : w ≠ p := ne_of_mem_erase (mem_of_mem_erase hw_er)
          have hwT : w ∈ 𝒯 := mem_of_mem_erase (mem_of_mem_erase hw_er)
          have hwW : w ∈ W := by
            by_contra hw_notW
            apply hq_not_good
            exact mem_filter.mpr ⟨mem_erase.mpr ⟨hqp, (hK q).mpr ⟨hqT, hq_notW⟩⟩,
              w, mem_erase.mpr ⟨hqw, mem_erase.mpr ⟨hwp, (hK w).mpr ⟨hwT, hw_notW⟩⟩⟩, hw_span⟩
          have hwΓ : w ∈ Γ p := by
            refine mem_filter.mpr ⟨mem_erase.mpr ⟨hwp, hwT⟩, q,
              mem_erase.mpr ⟨hqw.symm, mem_erase.mpr ⟨hqp, hqT⟩⟩, ?_⟩
            exact mem_span_pair_symm_third (hT_pw.2 p hpT q hqT hqp.symm)
              (hT_pw.2 p hpT w hwT hwp.symm) hw_span
          exact ⟨w, mem_filter.mpr ⟨hwΓ, hwW⟩, hw_span⟩
        choose wOf hwOf_mem hwOf_span using hbad_map
        have hwOf_inj : Set.InjOn (fun q : {q // q ∈ badK} => wOf q.1 q.2) Set.univ := by
          intro q₁ _ q₂ _ heq
          by_contra hne
          have hne_val : q₁.1 ≠ q₂.1 := fun h => hne (Subtype.ext h)
          rcases mem_sdiff.mp q₁.2 with ⟨hq₁_filt, hq₁_not_good⟩
          rcases mem_filter.mp hq₁_filt with ⟨hq₁Γ, hq₁_notW⟩
          rcases mem_filter.mp hq₁Γ with ⟨hq₁_er, _⟩
          rcases mem_sdiff.mp q₂.2 with ⟨hq₂_filt, _⟩
          rcases mem_filter.mp hq₂_filt with ⟨hq₂Γ, hq₂_notW⟩
          rcases mem_filter.mp hq₂Γ with ⟨hq₂_er, _⟩
          have hq₁T : q₁.1 ∈ 𝒯 := mem_of_mem_erase hq₁_er
          have hq₂T : q₂.1 ∈ 𝒯 := mem_of_mem_erase hq₂_er
          have hq₁p : q₁.1 ≠ p := ne_of_mem_erase hq₁_er
          have hq₂p : q₂.1 ≠ p := ne_of_mem_erase hq₂_er
          set w := wOf q₁.1 q₁.2
          have hw_er := (mem_filter.mp (mem_filter.mp (hwOf_mem q₁.1 q₁.2)).1).1
          have hwT : w ∈ 𝒯 := mem_of_mem_erase hw_er
          have hwp : w ≠ p := ne_of_mem_erase hw_er
          have hspan1 := span_pair_eq_of_mem_span_pair (hT_pw.2 p hpT q₁.1 hq₁T hq₁p.symm)
            (hT_pw.2 p hpT w hwT hwp.symm) (hwOf_span q₁.1 q₁.2)
          have hspan2 := span_pair_eq_of_mem_span_pair (hT_pw.2 p hpT q₂.1 hq₂T hq₂p.symm)
            (hT_pw.2 p hpT w hwT hwp.symm)
            (by change wOf q₁.1 q₁.2 ∈ _; dsimp only at heq; rw [heq]; exact hwOf_span q₂.1 q₂.2)
          have hq₂_in : q₂.1 ∈ Submodule.span ℂ ({p, q₁.1} : Set V) := by
            rw [← hspan1, hspan2]
            exact Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
          apply hq₁_not_good
          exact mem_filter.mpr ⟨mem_erase.mpr ⟨hq₁p, (hK q₁.1).mpr ⟨hq₁T, hq₁_notW⟩⟩,
            q₂.1, mem_erase.mpr ⟨hne_val.symm, mem_erase.mpr ⟨hq₂p,
              (hK q₂.1).mpr ⟨hq₂T, hq₂_notW⟩⟩⟩, hq₂_in⟩
        have hbad_le : badK.card ≤ ((Γ p).filter fun x => x ∈ W).card := by
          have hcard_eq : badK.card = ((univ : Finset {q // q ∈ badK}).image
              fun q => wOf q.1 q.2).card := by
            rw [card_image_of_injOn (fun a _ b _ h => hwOf_inj (Set.mem_univ a) (Set.mem_univ b) h),
              card_univ, Fintype.card_coe]
          rw [hcard_eq]
          refine card_le_card fun x hx => ?_
          rcases mem_image.mp hx with ⟨q, _, rfl⟩
          exact hwOf_mem q.1 q.2
        have hpart : (Γ p).card =
            ((Γ p).filter fun x => x ∈ W).card + ((Γ p).filter fun x => x ∉ W).card := by
          rw [← card_union_of_disjoint (disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
          congr 1; ext x; simp only [mem_union, mem_filter]; tauto
        have hgood_sub : ((Γ p).filter fun x => x ∉ W).card ≤ goodK.card + badK.card := by
          have h1 : (Γ p).filter (fun x => x ∉ W) ⊆ goodK ∪ badK := by
            intro x hx
            by_cases hxg : x ∈ goodK
            · exact mem_union_left _ hxg
            · exact mem_union_right _ (mem_sdiff.mpr ⟨hx, hxg⟩)
          exact (card_le_card h1).trans (card_union_le _ _)
        have hdeg_p : δ * (𝒯.card : ℝ) ≤ (Γ p).card := hdeg p hpK
        have hW_lt : (((Γ p).filter fun x => x ∈ W).card : ℝ) <
            (1 / 10 : ℝ) * δ * (𝒯.card : ℝ) := hstep p hpK
        have hK_le_T : (𝒦.card : ℝ) ≤ 𝒯.card := by
          exact_mod_cast card_le_card (fun x hx => ((hK x).mp hx).1)
        have h1 : ((Γ p).card : ℝ) =
            (((Γ p).filter fun x => x ∈ W).card : ℝ) +
              (((Γ p).filter fun x => x ∉ W).card : ℝ) := by exact_mod_cast hpart
        have h2 : (((Γ p).filter fun x => x ∉ W).card : ℝ) ≤
            (goodK.card : ℝ) + (badK.card : ℝ) := by exact_mod_cast hgood_sub
        have h3 : (badK.card : ℝ) ≤ (((Γ p).filter fun x => x ∈ W).card : ℝ) := by
          exact_mod_cast hbad_le
        nlinarith
      have hK_dim := dsw_robust_sg_vectors 𝒦 (by positivity) (by linarith) hK_sg
      have hK_dim' : (Module.finrank ℂ (Submodule.span ℂ (𝒦 : Set V)) : ℝ) ≤ 15 / δ := by
        have : 12 / (4 / 5 * δ) = 15 / δ := by field_simp; ring
        linarith
      have : Module.Finite ℂ (Submodule.span ℂ (𝒦 : Set V)) :=
        Module.Finite.span_of_finite ℂ (Finset.finite_toSet 𝒦)
      have hsup_leR : (Module.finrank ℂ (W ⊔ Submodule.span ℂ (𝒦 : Set V) : Submodule ℂ V) : ℝ) ≤
          (Module.finrank ℂ W : ℝ) + (Module.finrank ℂ (Submodule.span ℂ (𝒦 : Set V)) : ℝ) := by
        exact_mod_cast finrank_sup_le' W (Submodule.span ℂ (𝒦 : Set V))
      have hnn : (0 : ℝ) ≤ 10 * (𝒦.card : ℝ) / (δ * (𝒯.card : ℝ)) := by positivity
      linarith

/-- **Robust Sylvester–Gallai theorem modulo a subspace** (`thm:lin-rob-space`):
let `0 < δ ≤ 1`, let `W` be an `r`-dimensional subspace of a `ℂ`-vector space `V`, and let
`𝒯 ⊆ V` be a finite pairwise linearly independent set (partitioned as `𝒲 = 𝒯 ∩ W` and
`𝒦 = 𝒯 \ W`). If every `p ∈ 𝒯 \ W` spans a third vector of `𝒯` with at least `δ |𝒯|` vectors
`q ∈ 𝒯 \ {p}`, then `dim(span 𝒯) ≤ r + 25 / δ + 1`. -/
theorem robust_sg_mod_subspace {V : Type*} [AddCommGroup V] [Module ℂ V]
    (W : Submodule ℂ V) [Module.Finite ℂ W] (𝒯 : Finset V) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hT_pw : PairwiseLinIndep 𝒯)
    (hdeg : ∀ p ∈ 𝒯, p ∉ W → δ * (𝒯.card : ℝ) ≤
      ({q : V | q ∈ 𝒯 ∧ q ≠ p ∧ ∃ t ∈ 𝒯, t ≠ p ∧ t ≠ q ∧
        t ∈ Submodule.span ℂ ({p, q} : Set V)}).ncard) :
    (Module.finrank ℂ (Submodule.span ℂ (𝒯 : Set V)) : ℝ) ≤
      (Module.finrank ℂ W : ℝ) + 25 / δ + 1 := by
  classical
  rcases 𝒯.eq_empty_or_nonempty with rfl | hT_ne
  · have hbot : Submodule.span ℂ ((∅ : Finset V) : Set V) = ⊥ := by simp
    rw [hbot, finrank_bot, Nat.cast_zero]
    positivity
  let 𝒦 : Finset V := 𝒯.filter fun x => x ∉ W
  have hK_iff : ∀ x, x ∈ 𝒦 ↔ x ∈ 𝒯 ∧ x ∉ W := fun x => by simp [𝒦]
  have haux := robust_sg_mod_subspace_aux 𝒯 hT_pw hδ0 hδ1 hT_ne 𝒦.card W 𝒦 hK_iff rfl
    (fun p hp => hdeg p ((hK_iff p).mp hp).1 ((hK_iff p).mp hp).2)
  have hspan_le : Submodule.span ℂ (𝒯 : Set V) ≤ W ⊔ Submodule.span ℂ (𝒦 : Set V) := by
    rw [Submodule.span_le]
    intro x hx
    by_cases hxW : x ∈ W
    · exact Submodule.mem_sup_left hxW
    · exact Submodule.mem_sup_right (Submodule.subset_span ((hK_iff x).mpr ⟨hx, hxW⟩))
  have : Module.Finite ℂ (Submodule.span ℂ (𝒦 : Set V)) :=
    Module.Finite.span_of_finite ℂ (Finset.finite_toSet 𝒦)
  have : Module.Finite ℂ (W ⊔ Submodule.span ℂ (𝒦 : Set V) : Submodule ℂ V) :=
    finite_sup W (Submodule.span ℂ (𝒦 : Set V))
  have hfin_le : (Module.finrank ℂ (Submodule.span ℂ (𝒯 : Set V)) : ℝ) ≤
      (Module.finrank ℂ (W ⊔ Submodule.span ℂ (𝒦 : Set V) : Submodule ℂ V) : ℝ) := by
    exact_mod_cast Submodule.finrank_mono hspan_le
  have hK_le : (𝒦.card : ℝ) ≤ 𝒯.card := by exact_mod_cast card_le_card (filter_subset _ _)
  have hT_pos : (0 : ℝ) < 𝒯.card := Nat.cast_pos.mpr hT_ne.card_pos
  have h10 : 10 * (𝒦.card : ℝ) / (δ * (𝒯.card : ℝ)) ≤ 10 / δ := by
    rw [div_le_div_iff₀ (mul_pos hδ0 hT_pos) hδ0]
    nlinarith
  have h25 : (10 : ℝ) / δ + 15 / δ = 25 / δ := by ring
  linarith

/-! ### Claim `cla:case-1-cut`: Bipartite robust-SG extraction -/

private lemma bipartite_robust_sg_vectors_aux {V : Type*} [AddCommGroup V] [Module ℂ V]
    [DecidableEq V]
    (S ℬ : Finset V) (hS_pw : PairwiseLinIndep S) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∀ m : ℕ, ∀ T : Finset V, T ⊆ S → T.card = m → T.Nonempty →
      2 * δ * (S.card : ℝ) * (T.card : ℝ) ≤
        ∑ x ∈ T, (({y : V | y ∈ (if x ∈ ℬ then T \ ℬ else T ∩ ℬ) ∧
          ∃ z ∈ (T.erase x).erase y, z ∈ Submodule.span ℂ ({x, y} : Set V)}).ncard : ℝ) →
      ∃ ℬ' ⊆ ℬ, (δ / 2) * (S.card : ℝ) ≤ (ℬ'.card : ℝ) ∧
        (Module.finrank ℂ (Submodule.span ℂ (ℬ' : Set V)) : ℝ) ≤ 24 / δ := by
  classical
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro T hTS hm hT_ne havg_set
    let ΓT : V → Finset V := fun x =>
      (if x ∈ ℬ then T \ ℬ else T ∩ ℬ).filter fun y =>
        ∃ z ∈ (T.erase x).erase y, z ∈ Submodule.span ℂ ({x, y} : Set V)
    have havg : 2 * δ * (S.card : ℝ) * (T.card : ℝ) ≤ ∑ x ∈ T, ((ΓT x).card : ℝ) := by
      have hrew : ∀ x ∈ T, (({y : V | y ∈ (if x ∈ ℬ then T \ ℬ else T ∩ ℬ) ∧
          ∃ z ∈ (T.erase x).erase y, z ∈ Submodule.span ℂ ({x, y} : Set V)}).ncard : ℝ) =
          ((ΓT x).card : ℝ) := fun x _ => by
        have hcoe : (ΓT x : Set V) = {y : V | y ∈ (if x ∈ ℬ then T \ ℬ else T ∩ ℬ) ∧
            ∃ z ∈ (T.erase x).erase y, z ∈ Submodule.span ℂ ({x, y} : Set V)} := by
          ext y; simp [ΓT]
        rw [← hcoe, Set.ncard_coe_finset]
      rwa [Finset.sum_congr rfl hrew] at havg_set
    have hS_ne : S.Nonempty := hT_ne.mono hTS
    have hS_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS_ne.card_pos
    have hT_pos : (0 : ℝ) < T.card := Nat.cast_pos.mpr hT_ne.card_pos
    by_cases hmin : ∀ x ∈ T, (δ / 2) * (S.card : ℝ) ≤ ((ΓT x).card : ℝ)
    · have hT_sg : IsDeltaSGVectors T (δ / 2) := by
        refine ⟨⟨fun v hv => hS_pw.1 v (hTS hv),
          fun u hu v hv huv => hS_pw.2 u (hTS hu) v (hTS hv) huv⟩, ?_⟩
        intro u hu
        let G : Finset V := (T.erase u).filter fun v =>
          ∃ w ∈ (T.erase u).erase v, w ∈ Submodule.span ℂ ({u, v} : Set V)
        have hG_set : (G : Set V) = {v : V | v ∈ T ∧ v ≠ u ∧ ∃ w ∈ T, w ≠ u ∧ w ≠ v ∧
            w ∈ Submodule.span ℂ ({u, v} : Set V)} := by
          ext v; simp only [G, Finset.mem_coe, mem_filter, mem_erase, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨⟨hvu, hvT⟩, w, ⟨hwv, hwu, hwT⟩, hwspan⟩
            exact ⟨hvT, hvu, w, hwT, hwu, hwv, hwspan⟩
          · rintro ⟨hvT, hvu, w, hwT, hwu, hwv, hwspan⟩
            exact ⟨⟨hvu, hvT⟩, w, ⟨hwv, hwu, hwT⟩, hwspan⟩
        rw [← hG_set, Set.ncard_coe_finset]
        have hsub : ΓT u ⊆ G := by
          intro v hv
          rcases mem_filter.mp hv with ⟨hv_side, z, hz, hzspan⟩
          have hvT : v ∈ T := by
            split_ifs at hv_side
            · exact (mem_sdiff.mp hv_side).1
            · exact (mem_inter.mp hv_side).1
          have hvu : v ≠ u := by
            intro h; subst h
            split_ifs at hv_side with huB
            · exact (mem_sdiff.mp hv_side).2 huB
            · exact huB (mem_inter.mp hv_side).2
          exact mem_filter.mpr ⟨mem_erase.mpr ⟨hvu, hvT⟩, z, hz, hzspan⟩
        have hT_le_S : (T.card : ℝ) ≤ S.card := by exact_mod_cast card_le_card hTS
        have hle1 : (δ / 2) * ((T.card : ℝ) - 1) ≤ (δ / 2) * (S.card : ℝ) := by nlinarith
        exact hle1.trans ((hmin u hu).trans (by exact_mod_cast card_le_card hsub))
      have hdimT := dsw_robust_sg_vectors T (by positivity) (by linarith) hT_sg
      have hdimT' : (Module.finrank ℂ (Submodule.span ℂ (T : Set V)) : ℝ) ≤ 24 / δ := by
        have : 12 / (δ / 2) = 24 / δ := by field_simp; ring
        linarith
      have hex_out : ∃ u ∈ T, u ∉ ℬ := by
        by_contra hall
        push Not at hall
        have hzero : ∑ x ∈ T, ((ΓT x).card : ℝ) = 0 := by
          refine sum_eq_zero fun x hx => ?_
          have hxB : x ∈ ℬ := hall x hx
          have hemp : T \ ℬ = ∅ := by
            ext y; simp only [mem_sdiff, notMem_empty, iff_false, not_and, not_not]
            exact hall y
          simp [ΓT, hxB, hemp]
        have hpos : 0 < 2 * δ * (S.card : ℝ) * (T.card : ℝ) := by positivity
        linarith
      obtain ⟨u, huT, huB⟩ := hex_out
      refine ⟨T ∩ ℬ, inter_subset_right, ?_, ?_⟩
      · have hsub : ΓT u ⊆ T ∩ ℬ := by
          intro v hv; simp only [ΓT, huB, ↓reduceIte, mem_filter] at hv; exact hv.1
        exact (hmin u huT).trans (by exact_mod_cast card_le_card hsub)
      · have : Module.Finite ℂ (Submodule.span ℂ (T : Set V)) :=
          Module.Finite.span_of_finite ℂ (Finset.finite_toSet T)
        have hle : (Module.finrank ℂ (Submodule.span ℂ ((T ∩ ℬ : Finset V) : Set V)) : ℝ) ≤
            (Module.finrank ℂ (Submodule.span ℂ (T : Set V)) : ℝ) := by
          exact_mod_cast Submodule.finrank_mono
            (Submodule.span_mono (fun x hx => (mem_inter.mp hx).1))
        exact hle.trans hdimT'
    · push Not at hmin
      obtain ⟨v, hvT, hv_low⟩ := hmin
      let T' := T.erase v
      let ΓT' : V → Finset V := fun x =>
        (if x ∈ ℬ then T' \ ℬ else T' ∩ ℬ).filter fun y =>
          ∃ z ∈ (T'.erase x).erase y, z ∈ Submodule.span ℂ ({x, y} : Set V)
      have hloss : ∑ x ∈ T, (ΓT x).card ≤ ∑ x ∈ T', (ΓT' x).card + 4 * (ΓT v).card := by
        have hsymm : ∀ x ∈ T, ∀ y ∈ T, y ∈ ΓT x ↔ x ∈ ΓT y := by
          intro x hx y hy
          constructor
          · intro h
            rcases mem_filter.mp h with ⟨hy_side, z, hz, hzspan⟩
            have hxy_side : (x ∈ ℬ ∧ y ∉ ℬ) ∨ (x ∉ ℬ ∧ y ∈ ℬ) := by
              by_cases hxB : x ∈ ℬ
              · simp only [hxB, ↓reduceIte, mem_sdiff] at hy_side; exact Or.inl ⟨hxB, hy_side.2⟩
              · simp only [hxB, ↓reduceIte, mem_inter] at hy_side; exact Or.inr ⟨hxB, hy_side.2⟩
            have hx_side : x ∈ if y ∈ ℬ then T \ ℬ else T ∩ ℬ := by
              rcases hxy_side with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, hx]
            refine mem_filter.mpr ⟨hx_side, z, ?_, by rwa [Set.pair_comm]⟩
            exact mem_erase.mpr ⟨(mem_erase.mp (mem_erase.mp hz).2).1,
              mem_erase.mpr ⟨(mem_erase.mp hz).1, mem_of_mem_erase (mem_of_mem_erase hz)⟩⟩
          · intro h
            rcases mem_filter.mp h with ⟨hx_side, z, hz, hzspan⟩
            have hxy_side : (x ∈ ℬ ∧ y ∉ ℬ) ∨ (x ∉ ℬ ∧ y ∈ ℬ) := by
              by_cases hyB : y ∈ ℬ
              · simp only [hyB, ↓reduceIte, mem_sdiff] at hx_side; exact Or.inr ⟨hx_side.2, hyB⟩
              · simp only [hyB, ↓reduceIte, mem_inter] at hx_side; exact Or.inl ⟨hx_side.2, hyB⟩
            have hy_side : y ∈ if x ∈ ℬ then T \ ℬ else T ∩ ℬ := by
              rcases hxy_side with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, hy]
            refine mem_filter.mpr ⟨hy_side, z, ?_, by rwa [Set.pair_comm]⟩
            exact mem_erase.mpr ⟨(mem_erase.mp (mem_erase.mp hz).2).1,
              mem_erase.mpr ⟨(mem_erase.mp hz).1, mem_of_mem_erase (mem_of_mem_erase hz)⟩⟩
        have hT_split : ∑ x ∈ T, (ΓT x).card = (ΓT v).card + ∑ x ∈ T', (ΓT x).card :=
          (Finset.add_sum_erase T (fun x => (ΓT x).card) hvT).symm
        let lostCross : Finset (V × V) :=
          (T' ×ˢ T').filter fun p => p.2 ∈ ΓT p.1 ∧ p.2 ∉ ΓT' p.1
        have hdiff_le : ∑ x ∈ T', (ΓT x).card ≤
            ∑ x ∈ T', (ΓT' x).card + (ΓT v).card + lostCross.card := by
          have hsub_each : ∀ x ∈ T', (ΓT x).card ≤
              (ΓT' x).card + (if v ∈ ΓT x then 1 else 0) +
                (T'.filter fun y => y ∈ ΓT x ∧ y ∉ ΓT' x).card := by
            intro x _
            have h1 : ΓT x ⊆ ΓT' x ∪ (if v ∈ ΓT x then {v} else ∅) ∪
                (T'.filter fun y => y ∈ ΓT x ∧ y ∉ ΓT' x) := by
              intro y hy
              by_cases hy' : y ∈ ΓT' x
              · exact mem_union_left _ (mem_union_left _ hy')
              · by_cases hyv : y = v
                · subst hyv
                  exact mem_union_left _ (mem_union_right _ (by simp [hy]))
                · have hyT : y ∈ T := by
                    have := (mem_filter.mp hy).1
                    split_ifs at this
                    · exact (mem_sdiff.mp this).1
                    · exact (mem_inter.mp this).1
                  exact mem_union_right _ (mem_filter.mpr ⟨mem_erase.mpr ⟨hyv, hyT⟩, hy, hy'⟩)
            calc (ΓT x).card
                ≤ (ΓT' x ∪ (if v ∈ ΓT x then ({v} : Finset V) else ∅) ∪
                    (T'.filter fun y => y ∈ ΓT x ∧ y ∉ ΓT' x)).card := card_le_card h1
              _ ≤ (ΓT' x ∪ (if v ∈ ΓT x then ({v} : Finset V) else ∅)).card +
                    (T'.filter fun y => y ∈ ΓT x ∧ y ∉ ΓT' x).card := card_union_le _ _
              _ ≤ (ΓT' x).card + (if v ∈ ΓT x then ({v} : Finset V) else ∅).card +
                    (T'.filter fun y => y ∈ ΓT x ∧ y ∉ ΓT' x).card :=
                    Nat.add_le_add_right (card_union_le _ _) _
              _ = _ := by split_ifs <;> simp
          have hsum_v : ∑ x ∈ T', (if v ∈ ΓT x then 1 else 0) = (ΓT v).card := by
            rw [← Finset.card_filter]
            congr 1; ext x
            simp only [T', mem_filter, mem_erase]
            constructor
            · rintro ⟨⟨_, hxT⟩, hvx⟩; exact (hsymm v hvT x hxT).mpr hvx
            · intro hxv
              have hx_side := (mem_filter.mp hxv).1
              have hxT : x ∈ T := by
                split_ifs at hx_side
                · exact (mem_sdiff.mp hx_side).1
                · exact (mem_inter.mp hx_side).1
              have hxv_ne : x ≠ v := by
                rintro rfl
                split_ifs at hx_side with hvB
                · exact (mem_sdiff.mp hx_side).2 hvB
                · exact hvB (mem_inter.mp hx_side).2
              exact ⟨⟨hxv_ne, hxT⟩, (hsymm v hvT x hxT).mp hxv⟩
          have hsum_lost : ∑ x ∈ T', (T'.filter fun y => y ∈ ΓT x ∧ y ∉ ΓT' x).card =
              lostCross.card := by
            have h1 : lostCross = T'.biUnion fun x =>
                (T'.filter fun y => y ∈ ΓT x ∧ y ∉ ΓT' x).image fun y => (x, y) := by
              ext ⟨x, y⟩
              simp only [lostCross, mem_filter, mem_product, mem_biUnion, mem_image, Prod.mk.injEq]
              constructor
              · rintro ⟨⟨hx, hy⟩, h1, h2⟩; exact ⟨x, hx, y, ⟨hy, h1, h2⟩, rfl, rfl⟩
              · rintro ⟨x', hx', y', ⟨hy', h1, h2⟩, rfl, rfl⟩; exact ⟨⟨hx', hy'⟩, h1, h2⟩
            rw [h1, card_biUnion]
            · refine sum_congr rfl fun x _ =>
                (card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)).symm
            · intro x₁ _ x₂ _ hne
              dsimp only [Function.onFun]
              rw [Finset.disjoint_left]
              intro p hp1 hp2
              rcases mem_image.mp hp1 with ⟨y₁, _, rfl⟩
              rcases mem_image.mp hp2 with ⟨y₂, _, h⟩
              exact hne (Prod.mk.inj h).1.symm
          have htot := Finset.sum_le_sum hsub_each
          simp only [sum_add_distrib, hsum_v, hsum_lost] at htot
          exact htot
        have hlost_le : lostCross.card ≤ 2 * (ΓT v).card := by
          let L1 := lostCross.filter fun p => p.1 ∈ ΓT v
          let L2 := lostCross.filter fun p => p.2 ∈ ΓT v
          have hcover : lostCross ⊆ L1 ∪ L2 := by
            intro ⟨x, y⟩ hp
            rcases mem_filter.mp hp with ⟨hxy_prod, hyΓx, hy_notΓ'x⟩
            rcases mem_product.mp hxy_prod with ⟨hxT', hyT'⟩
            have hxT : x ∈ T := mem_of_mem_erase hxT'
            have hyT : y ∈ T := mem_of_mem_erase hyT'
            have hxv : x ≠ v := ne_of_mem_erase hxT'
            have hyv : y ≠ v := ne_of_mem_erase hyT'
            rcases mem_filter.mp hyΓx with ⟨hy_side, z, hz, hzspan⟩
            have hxy : x ≠ y := by
              rintro rfl
              split_ifs at hy_side with hxB
              · exact (mem_sdiff.mp hy_side).2 hxB
              · exact hxB (mem_inter.mp hy_side).2
            have hzv : z = v := by
              by_contra hzv
              apply hy_notΓ'x
              have hy_side' : y ∈ if x ∈ ℬ then T' \ ℬ else T' ∩ ℬ := by
                split_ifs at hy_side ⊢
                · exact mem_sdiff.mpr ⟨hyT', (mem_sdiff.mp hy_side).2⟩
                · exact mem_inter.mpr ⟨hyT', (mem_inter.mp hy_side).2⟩
              refine mem_filter.mpr ⟨hy_side', z, mem_erase.mpr ⟨(mem_erase.mp hz).1,
                mem_erase.mpr ⟨(mem_erase.mp (mem_erase.mp hz).2).1,
                  mem_erase.mpr ⟨hzv, mem_of_mem_erase (mem_of_mem_erase hz)⟩⟩⟩, hzspan⟩
            subst z
            have hxy_side : (x ∈ ℬ ∧ y ∉ ℬ) ∨ (x ∉ ℬ ∧ y ∈ ℬ) := by
              by_cases hxB : x ∈ ℬ
              · simp only [hxB, ↓reduceIte, mem_sdiff] at hy_side; exact Or.inl ⟨hxB, hy_side.2⟩
              · simp only [hxB, ↓reduceIte, mem_inter] at hy_side; exact Or.inr ⟨hxB, hy_side.2⟩
            have hxy_li : LinearIndependent ℂ ![x, y] := hS_pw.2 x (hTS hxT) y (hTS hyT) hxy
            have hy_in_vx : y ∈ Submodule.span ℂ ({v, x} : Set V) := by
              rw [Set.pair_comm]
              exact mem_span_pair_symm_third hxy_li (hS_pw.2 x (hTS hxT) v (hTS hvT) hxv) hzspan
            have hx_in_vy : x ∈ Submodule.span ℂ ({v, y} : Set V) := by
              rw [Set.pair_comm]
              have hzspan' : v ∈ Submodule.span ℂ ({y, x} : Set V) := by rwa [Set.pair_comm]
              exact mem_span_pair_symm_third (hS_pw.2 y (hTS hyT) x (hTS hxT) hxy.symm)
                (hS_pw.2 y (hTS hyT) v (hTS hvT) hyv) hzspan'
            by_cases hvB : v ∈ ℬ
            · rcases hxy_side with ⟨_, hyB⟩ | ⟨hxB, _⟩
              · exact mem_union_right _ (mem_filter.mpr ⟨hp, mem_filter.mpr
                  ⟨by simp [hvB, hyT, hyB], x, mem_erase.mpr ⟨hxy, mem_erase.mpr ⟨hxv, hxT⟩⟩,
                    hx_in_vy⟩⟩)
              · exact mem_union_left _ (mem_filter.mpr ⟨hp, mem_filter.mpr
                  ⟨by simp [hvB, hxT, hxB], y, mem_erase.mpr ⟨hxy.symm, mem_erase.mpr ⟨hyv, hyT⟩⟩,
                    hy_in_vx⟩⟩)
            · rcases hxy_side with ⟨hxB, _⟩ | ⟨_, hyB⟩
              · exact mem_union_left _ (mem_filter.mpr ⟨hp, mem_filter.mpr
                  ⟨by simp [hvB, hxT, hxB], y, mem_erase.mpr ⟨hxy.symm, mem_erase.mpr ⟨hyv, hyT⟩⟩,
                    hy_in_vx⟩⟩)
              · exact mem_union_right _ (mem_filter.mpr ⟨hp, mem_filter.mpr
                  ⟨by simp [hvB, hyT, hyB], x, mem_erase.mpr ⟨hxy, mem_erase.mpr ⟨hxv, hxT⟩⟩,
                    hx_in_vy⟩⟩)
          have hL1_le : L1.card ≤ (ΓT v).card := by
            have hinj : Set.InjOn Prod.fst (L1 : Set (V × V)) := by
              rintro ⟨x, y₁⟩ h1 ⟨x', y₂⟩ h2 hxx
              dsimp only at hxx; subst hxx
              suffices y₁ = y₂ by rw [this]
              by_contra hyne
              have hp1 := (mem_filter.mp h1).1
              have hp2 := (mem_filter.mp h2).1
              rcases mem_filter.mp hp1 with ⟨hprod1, hy1Γx, hy1_not⟩
              rcases mem_filter.mp hp2 with ⟨hprod2, hy2Γx, _⟩
              rcases mem_product.mp hprod1 with ⟨hxT', hy1T'⟩
              rcases mem_product.mp hprod2 with ⟨_, hy2T'⟩
              have hxT : x ∈ T := mem_of_mem_erase hxT'
              have hy1T : y₁ ∈ T := mem_of_mem_erase hy1T'
              have hy2T : y₂ ∈ T := mem_of_mem_erase hy2T'
              have hxv : x ≠ v := ne_of_mem_erase hxT'
              have hv_in : ∀ {y}, y ∈ T' → y ∈ ΓT x → y ∉ ΓT' x →
                  v ∈ Submodule.span ℂ ({x, y} : Set V) := by
                intro y hyT' hyΓx hy_not
                rcases mem_filter.mp hyΓx with ⟨hy_side, z, hz, hzspan⟩
                by_cases hzv : z = v
                · exact hzv ▸ hzspan
                · exfalso; apply hy_not
                  have hy_side' : y ∈ if x ∈ ℬ then T' \ ℬ else T' ∩ ℬ := by
                    split_ifs at hy_side ⊢
                    · exact mem_sdiff.mpr ⟨hyT', (mem_sdiff.mp hy_side).2⟩
                    · exact mem_inter.mpr ⟨hyT', (mem_inter.mp hy_side).2⟩
                  exact mem_filter.mpr ⟨hy_side', z, mem_erase.mpr ⟨(mem_erase.mp hz).1,
                    mem_erase.mpr ⟨(mem_erase.mp (mem_erase.mp hz).2).1,
                      mem_erase.mpr ⟨hzv, mem_of_mem_erase (mem_of_mem_erase hz)⟩⟩⟩, hzspan⟩
              have hv1 := hv_in hy1T' hy1Γx hy1_not
              have hv2 := hv_in hy2T' hy2Γx (mem_filter.mp hp2).2.2
              have hxy1 : x ≠ y₁ := by
                have hy_side := (mem_filter.mp hy1Γx).1
                rintro rfl; split_ifs at hy_side with hxB
                · exact (mem_sdiff.mp hy_side).2 hxB
                · exact hxB (mem_inter.mp hy_side).2
              have hxy2 : x ≠ y₂ := by
                have hy_side := (mem_filter.mp hy2Γx).1
                rintro rfl; split_ifs at hy_side with hxB
                · exact (mem_sdiff.mp hy_side).2 hxB
                · exact hxB (mem_inter.mp hy_side).2
              have hsp1 := span_pair_eq_of_mem_span_pair (hS_pw.2 x (hTS hxT) y₁ (hTS hy1T) hxy1)
                (hS_pw.2 x (hTS hxT) v (hTS hvT) hxv) hv1
              have hsp2 := span_pair_eq_of_mem_span_pair (hS_pw.2 x (hTS hxT) y₂ (hTS hy2T) hxy2)
                (hS_pw.2 x (hTS hxT) v (hTS hvT) hxv) hv2
              have hy2_in : y₂ ∈ Submodule.span ℂ ({x, y₁} : Set V) := by
                rw [← hsp1, hsp2]
                exact Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
              apply hy1_not
              have hy_side := (mem_filter.mp hy1Γx).1
              have hy_side' : y₁ ∈ if x ∈ ℬ then T' \ ℬ else T' ∩ ℬ := by
                split_ifs at hy_side ⊢
                · exact mem_sdiff.mpr ⟨hy1T', (mem_sdiff.mp hy_side).2⟩
                · exact mem_inter.mpr ⟨hy1T', (mem_inter.mp hy_side).2⟩
              exact mem_filter.mpr ⟨hy_side', y₂,
                mem_erase.mpr ⟨Ne.symm hyne, mem_erase.mpr ⟨hxy2.symm, hy2T'⟩⟩, hy2_in⟩
            calc L1.card = (L1.image Prod.fst).card := (card_image_of_injOn hinj).symm
              _ ≤ (ΓT v).card := card_le_card fun x hx => by
                  rcases mem_image.mp hx with ⟨p, hp, rfl⟩
                  exact (mem_filter.mp hp).2
          have hL2_le : L2.card ≤ (ΓT v).card := by
            have hswap_sub : L2.image Prod.swap ⊆ L1 := by
              intro p hp
              rcases mem_image.mp hp with ⟨⟨x, y⟩, hxy, rfl⟩
              rcases mem_filter.mp hxy with ⟨hxy_lost, hyΓv⟩
              rcases mem_filter.mp hxy_lost with ⟨hprod, hyΓx, hy_not⟩
              rcases mem_product.mp hprod with ⟨hxT', hyT'⟩
              have hxT : x ∈ T := mem_of_mem_erase hxT'
              have hyT : y ∈ T := mem_of_mem_erase hyT'
              have hsymm' : ∀ a ∈ T', ∀ b ∈ T', b ∈ ΓT' a ↔ a ∈ ΓT' b := by
                intro a ha b hb
                constructor
                · intro h
                  rcases mem_filter.mp h with ⟨hb_side, z, hz, hzspan⟩
                  have hab_side : (a ∈ ℬ ∧ b ∉ ℬ) ∨ (a ∉ ℬ ∧ b ∈ ℬ) := by
                    by_cases haB : a ∈ ℬ
                    · simp only [haB, ↓reduceIte, mem_sdiff] at hb_side; exact Or.inl ⟨haB,
                      hb_side.2⟩
                    · simp only [haB, ↓reduceIte, mem_inter] at hb_side; exact Or.inr ⟨haB,
                      hb_side.2⟩
                  have ha_side : a ∈ if b ∈ ℬ then T' \ ℬ else T' ∩ ℬ := by
                    rcases hab_side with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, ha]
                  exact mem_filter.mpr ⟨ha_side, z,
                    mem_erase.mpr ⟨(mem_erase.mp (mem_erase.mp hz).2).1,
                    mem_erase.mpr ⟨(mem_erase.mp hz).1, mem_of_mem_erase (mem_of_mem_erase hz)⟩⟩,
                    by rwa [Set.pair_comm]⟩
                · intro h
                  rcases mem_filter.mp h with ⟨ha_side, z, hz, hzspan⟩
                  have hab_side : (a ∈ ℬ ∧ b ∉ ℬ) ∨ (a ∉ ℬ ∧ b ∈ ℬ) := by
                    by_cases hbB : b ∈ ℬ
                    · simp only [hbB, ↓reduceIte, mem_sdiff] at ha_side; exact Or.inr ⟨ha_side.2,
                      hbB⟩
                    · simp only [hbB, ↓reduceIte, mem_inter] at ha_side; exact Or.inl ⟨ha_side.2,
                      hbB⟩
                  have hb_side : b ∈ if a ∈ ℬ then T' \ ℬ else T' ∩ ℬ := by
                    rcases hab_side with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, hb]
                  exact mem_filter.mpr ⟨hb_side, z,
                    mem_erase.mpr ⟨(mem_erase.mp (mem_erase.mp hz).2).1,
                    mem_erase.mpr ⟨(mem_erase.mp hz).1, mem_of_mem_erase (mem_of_mem_erase hz)⟩⟩,
                    by rwa [Set.pair_comm]⟩
              refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hyT', hxT'⟩,
                (hsymm x hxT y hyT).mp hyΓx, fun h => hy_not ((hsymm' x hxT' y hyT').mpr h)⟩, hyΓv⟩
            calc L2.card = (L2.image Prod.swap).card :=
                  (card_image_of_injective L2 Prod.swap_injective).symm
              _ ≤ L1.card := card_le_card hswap_sub
              _ ≤ (ΓT v).card := hL1_le
          calc lostCross.card ≤ (L1 ∪ L2).card := card_le_card hcover
            _ ≤ L1.card + L2.card := card_union_le L1 L2
            _ ≤ 2 * (ΓT v).card := by omega
        omega
      have hT'_card : T'.card < m := by
        rw [← hm]; exact Finset.card_erase_lt_of_mem hvT
      have hT'_ne : T'.Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty] at h
        have hT1 : T.card = 1 := by
          have := Finset.card_erase_add_one hvT
          rw [show T.erase v = ∅ from h, card_empty] at this
          omega
        have hzero : ∑ x ∈ T, ((ΓT x).card : ℝ) = 0 := by
          obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hT1
          have hemp : ΓT a = ∅ := by
            ext y; simp only [ΓT, mem_filter, notMem_empty, iff_false, not_and]
            intro hy_side
            have hya : y = a := by
              split_ifs at hy_side
              · exact mem_singleton.mp (mem_sdiff.mp hy_side).1
              · exact mem_singleton.mp (mem_inter.mp hy_side).1
            subst hya
            split_ifs at hy_side with haB
            · exact absurd haB (mem_sdiff.mp hy_side).2
            · exact absurd (mem_inter.mp hy_side).2 haB
          simp [hemp]
        have hpos : 0 < 2 * δ * (S.card : ℝ) * (T.card : ℝ) := by positivity
        linarith
      have havg' : 2 * δ * (S.card : ℝ) * (T'.card : ℝ) ≤ ∑ x ∈ T', ((ΓT' x).card : ℝ) := by
        have hlossR : ∑ x ∈ T, ((ΓT x).card : ℝ) ≤
            ∑ x ∈ T', ((ΓT' x).card : ℝ) + 4 * ((ΓT v).card : ℝ) := by
          exact_mod_cast hloss
        have hcardR : (T'.card : ℝ) + 1 = T.card := by
          exact_mod_cast Finset.card_erase_add_one hvT
        nlinarith
      have havg'_set : 2 * δ * (S.card : ℝ) * (T'.card : ℝ) ≤
          ∑ x ∈ T', (({y : V | y ∈ (if x ∈ ℬ then T' \ ℬ else T' ∩ ℬ) ∧
            ∃ z ∈ (T'.erase x).erase y, z ∈ Submodule.span ℂ ({x, y} : Set V)}).ncard : ℝ) := by
        have hrew : ∀ x ∈ T', (({y : V | y ∈ (if x ∈ ℬ then T' \ ℬ else T' ∩ ℬ) ∧
            ∃ z ∈ (T'.erase x).erase y, z ∈ Submodule.span ℂ ({x, y} : Set V)}).ncard : ℝ) =
            ((ΓT' x).card : ℝ) := fun x _ => by
          have hcoe : (ΓT' x : Set V) = {y : V | y ∈ (if x ∈ ℬ then T' \ ℬ else T' ∩ ℬ) ∧
              ∃ z ∈ (T'.erase x).erase y, z ∈ Submodule.span ℂ ({x, y} : Set V)} := by
            ext y; simp [ΓT']
          rw [← hcoe, Set.ncard_coe_finset]
        rwa [Finset.sum_congr rfl hrew]
      exact ih T'.card hT'_card T' ((Finset.erase_subset v T).trans hTS) rfl hT'_ne havg'_set

/-- **Vector/projective bipartite robust Sylvester–Gallai extraction** (vector form of
`cla:case-1-cut`): if `S` is a finite set of pairwise linearly independent vectors over `ℂ` and
`ℬ ⊆ S` has at least `δ |S|²` pairs in `ℬ × (S \ ℬ)` spanning a third vector of `S`, then there
exists `ℬ' ⊆ ℬ` with `|ℬ'| ≥ (δ / 2) |S|` (hence `≥ (δ / 6) |S|`) and
`dim(span ℬ') ≤ 24 / δ`. -/
theorem bipartite_robust_sg_vectors {V : Type*} [AddCommGroup V] [Module ℂ V]
    (S ℬ : Finset V) (hBS : ℬ ⊆ S) (hS_pw : PairwiseLinIndep S)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hpairs : δ * (S.card : ℝ) ^ 2 ≤
      ({p : V × V | p.1 ∈ ℬ ∧ p.2 ∈ S ∧ p.2 ∉ ℬ ∧
        ∃ z ∈ S, z ≠ p.1 ∧ z ≠ p.2 ∧ z ∈ Submodule.span ℂ ({p.1, p.2} : Set V)}).ncard) :
    ∃ ℬ' ⊆ ℬ, (δ / 2) * (S.card : ℝ) ≤ (ℬ'.card : ℝ) ∧
      (Module.finrank ℂ (Submodule.span ℂ (ℬ' : Set V)) : ℝ) ≤ 24 / δ := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hS_ne
  · refine ⟨∅, empty_subset _, by simp, ?_⟩
    have hbot : Submodule.span ℂ ((∅ : Finset V) : Set V) = ⊥ := by simp
    rw [hbot, finrank_bot, Nat.cast_zero]
    positivity
  let ΓS : V → Finset V := fun x =>
    (if x ∈ ℬ then S \ ℬ else S ∩ ℬ).filter fun y =>
      ∃ z ∈ (S.erase x).erase y, z ∈ Submodule.span ℂ ({x, y} : Set V)
  let E := (ℬ ×ˢ (S \ ℬ)).filter fun p =>
    ∃ z ∈ (S.erase p.1).erase p.2, z ∈ Submodule.span ℂ ({p.1, p.2} : Set V)
  have hE_set : (E : Set (V × V)) = {p : V × V | p.1 ∈ ℬ ∧ p.2 ∈ S ∧ p.2 ∉ ℬ ∧
      ∃ z ∈ S, z ≠ p.1 ∧ z ≠ p.2 ∧ z ∈ Submodule.span ℂ ({p.1, p.2} : Set V)} := by
    ext ⟨x, y⟩
    simp only [E, Finset.mem_coe, mem_filter, mem_product, mem_sdiff, mem_erase, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨hxB, hyS, hyB⟩, z, ⟨hzy, hzx, hzS⟩, hzspan⟩
      exact ⟨hxB, hyS, hyB, z, hzS, hzx, hzy, hzspan⟩
    · rintro ⟨hxB, hyS, hyB, z, hzS, hzx, hzy, hzspan⟩
      exact ⟨⟨hxB, hyS, hyB⟩, z, ⟨hzy, hzx, hzS⟩, hzspan⟩
  rw [← hE_set, Set.ncard_coe_finset] at hpairs
  have hsum_eq : ∑ x ∈ S, (ΓS x).card = 2 * E.card := by
    have hpart : ∑ x ∈ S, (ΓS x).card =
        ∑ x ∈ ℬ, (ΓS x).card + ∑ x ∈ S \ ℬ, (ΓS x).card := by
      rw [← sum_union disjoint_sdiff, union_sdiff_of_subset hBS]
    have h1 : ∑ x ∈ ℬ, (ΓS x).card = E.card := by
      have hbi : E = ℬ.biUnion fun x => (ΓS x).image fun y => (x, y) := by
        ext ⟨x, y⟩
        simp only [E, ΓS, mem_filter, mem_product, mem_biUnion, mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨hxB, hySB⟩, z, hz, hzspan⟩
          exact ⟨x, hxB, y, ⟨by simp [hxB, hySB], z, hz, hzspan⟩, rfl, rfl⟩
        · rintro ⟨x', hx'B, y', ⟨hy', z, hz, hzspan⟩, rfl, rfl⟩
          simp only [hx'B, ↓reduceIte] at hy'
          exact ⟨⟨hx'B, hy'⟩, z, hz, hzspan⟩
      rw [hbi, card_biUnion]
      · refine sum_congr rfl fun x _ =>
          (card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)).symm
      · intro x₁ _ x₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        rcases mem_image.mp hp1 with ⟨y₁, _, rfl⟩
        rcases mem_image.mp hp2 with ⟨y₂, _, h⟩
        exact hne (Prod.mk.inj h).1.symm
    have h2 : ∑ x ∈ S \ ℬ, (ΓS x).card = E.card := by
      have hbi : E = (S \ ℬ).biUnion fun y => (ΓS y).image fun x => (x, y) := by
        ext ⟨x, y⟩
        simp only [E, ΓS, mem_filter, mem_product, mem_biUnion, mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨hxB, hySB⟩, z, hz, hzspan⟩
          have hy_notB : y ∉ ℬ := (mem_sdiff.mp hySB).2
          have hxS : x ∈ S := hBS hxB
          have hxy_inter : x ∈ S ∩ ℬ := mem_inter.mpr ⟨hxS, hxB⟩
          refine ⟨y, hySB, x, ⟨by simp [hy_notB, hxy_inter], z,
            mem_erase.mpr ⟨(mem_erase.mp (mem_erase.mp hz).2).1,
              mem_erase.mpr ⟨(mem_erase.mp hz).1, mem_of_mem_erase (mem_of_mem_erase hz)⟩⟩,
            by rwa [Set.pair_comm]⟩, rfl, rfl⟩
        · rintro ⟨y', hy'SB, x', ⟨hx', z, hz, hzspan⟩, rfl, rfl⟩
          have hy'_notB : y' ∉ ℬ := (mem_sdiff.mp hy'SB).2
          simp only [hy'_notB, ↓reduceIte, mem_inter] at hx'
          exact ⟨⟨hx'.2, hy'SB⟩, z,
            mem_erase.mpr ⟨(mem_erase.mp (mem_erase.mp hz).2).1,
              mem_erase.mpr ⟨(mem_erase.mp hz).1, mem_of_mem_erase (mem_of_mem_erase hz)⟩⟩,
            by rwa [Set.pair_comm]⟩
      rw [hbi, card_biUnion]
      · refine sum_congr rfl fun y _ =>
          (card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)).symm
      · intro y₁ _ y₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        rcases mem_image.mp hp1 with ⟨x₁, _, rfl⟩
        rcases mem_image.mp hp2 with ⟨x₂, _, h⟩
        exact hne (Prod.mk.inj h).2.symm
    omega
  have havg : 2 * δ * (S.card : ℝ) * (S.card : ℝ) ≤ ∑ x ∈ S, ((ΓS x).card : ℝ) := by
    have hsumR : ∑ x ∈ S, ((ΓS x).card : ℝ) = 2 * (E.card : ℝ) := by exact_mod_cast hsum_eq
    rw [hsumR]
    nlinarith [sq (S.card : ℝ)]
  have havg_set : 2 * δ * (S.card : ℝ) * (S.card : ℝ) ≤
      ∑ x ∈ S, (({y : V | y ∈ (if x ∈ ℬ then S \ ℬ else S ∩ ℬ) ∧
        ∃ z ∈ (S.erase x).erase y, z ∈ Submodule.span ℂ ({x, y} : Set V)}).ncard : ℝ) := by
    have hrew : ∀ x ∈ S, (({y : V | y ∈ (if x ∈ ℬ then S \ ℬ else S ∩ ℬ) ∧
        ∃ z ∈ (S.erase x).erase y, z ∈ Submodule.span ℂ ({x, y} : Set V)}).ncard : ℝ) =
        ((ΓS x).card : ℝ) := fun x _ => by
      have hcoe : (ΓS x : Set V) = {y : V | y ∈ (if x ∈ ℬ then S \ ℬ else S ∩ ℬ) ∧
          ∃ z ∈ (S.erase x).erase y, z ∈ Submodule.span ℂ ({x, y} : Set V)} := by
        ext y; simp [ΓS]
      rw [← hcoe, Set.ncard_coe_finset]
    rwa [Finset.sum_congr rfl hrew]
  exact bipartite_robust_sg_vectors_aux S ℬ hS_pw hδ0 hδ1 S.card S Subset.rfl rfl hS_ne havg_set

/-- **Affine bipartite robust Sylvester–Gallai extraction** (`cla:case-1-cut`):
if `V ⊂ ℂᵈ` is a finite set of `n` points and `ℬ ⊆ V` has at least `δ n²` pairs in `ℬ × (V \ ℬ)`
lying on an affine special line (containing a third point of `V`), then there exists `ℬ' ⊆ ℬ` with
`|ℬ'| ≥ (δ / 6) n` and `dim(span ℬ') ≤ 24 / δ`. -/
theorem bipartite_robust_sg_affine {d : ℕ} (V ℬ : Finset (Fin d → ℂ)) (hBV : ℬ ⊆ V)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hpairs : δ * (V.card : ℝ) ^ 2 ≤
      ({p : (Fin d → ℂ) × (Fin d → ℂ) | p.1 ∈ ℬ ∧ p.2 ∈ V ∧ p.2 ∉ ℬ ∧
        ∃ z ∈ V, z ≠ p.1 ∧ z ≠ p.2 ∧
          z ∈ affineSpan ℂ ({p.1, p.2} : Set (Fin d → ℂ))}).ncard) :
    ∃ ℬ' ⊆ ℬ, (δ / 6) * (V.card : ℝ) ≤ (ℬ'.card : ℝ) ∧
      (Module.finrank ℂ (Submodule.span ℂ (ℬ' : Set (Fin d → ℂ))) : ℝ) ≤ 24 / δ := by
  classical
  let lift : (Fin d → ℂ) → (Fin d → ℂ) × ℂ := fun v => (v, 1)
  have hlift_inj : Function.Injective lift := fun a b h => (Prod.mk.inj h).1
  let S' := V.image lift
  let B' := ℬ.image lift
  have hB'S' : B' ⊆ S' := image_subset_image hBV
  have hS'_card : S'.card = V.card := card_image_of_injective V hlift_inj
  have hS'_pw : PairwiseLinIndep S' := by
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases mem_image.mp hx with ⟨v, _, rfl⟩
      intro h0; exact one_ne_zero (congrArg Prod.snd h0)
    · intro x hx y hy hxy
      rcases mem_image.mp hx with ⟨u, _, rfl⟩
      rcases mem_image.mp hy with ⟨v, _, rfl⟩
      have huv : u ≠ v := fun h => hxy (congrArg lift h)
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have h1 : c 0 • u + c 1 • v = 0 := by
        simpa [Fin.sum_univ_two, lift] using congrArg Prod.fst hc
      have h2 : c 0 + c 1 = 0 := by
        simpa [Fin.sum_univ_two, lift] using congrArg Prod.snd hc
      have hc1 : c 1 = -c 0 := eq_neg_of_add_eq_zero_right h2
      rw [hc1, neg_smul, ← sub_eq_add_neg, ← smul_sub] at h1
      have hc0 : c 0 = 0 := (smul_eq_zero.mp h1).resolve_right (sub_ne_zero.mpr huv)
      intro i; fin_cases i
      · exact hc0
      · simp [hc1, hc0]
  have hpairs' : δ * (S'.card : ℝ) ^ 2 ≤
      ({p : ((Fin d → ℂ) × ℂ) × ((Fin d → ℂ) × ℂ) | p.1 ∈ B' ∧ p.2 ∈ S' ∧ p.2 ∉ B' ∧
        ∃ z ∈ S', z ≠ p.1 ∧ z ≠ p.2 ∧
          z ∈ Submodule.span ℂ ({p.1, p.2} : Set ((Fin d → ℂ) × ℂ))}).ncard := by
    let A := (ℬ ×ˢ (V \ ℬ)).filter fun p =>
      ∃ z ∈ (V.erase p.1).erase p.2, z ∈ affineSpan ℂ ({p.1, p.2} : Set (Fin d → ℂ))
    let B := (B' ×ˢ (S' \ B')).filter fun p =>
      ∃ z ∈ (S'.erase p.1).erase p.2,
        z ∈ Submodule.span ℂ ({p.1, p.2} : Set ((Fin d → ℂ) × ℂ))
    have hA_eq : (A : Set ((Fin d → ℂ) × (Fin d → ℂ))) =
        {p | p.1 ∈ ℬ ∧ p.2 ∈ V ∧ p.2 ∉ ℬ ∧
          ∃ z ∈ V, z ≠ p.1 ∧ z ≠ p.2 ∧ z ∈ affineSpan ℂ ({p.1, p.2} : Set (Fin d → ℂ))} := by
      ext ⟨u, v⟩
      simp only [A, Finset.mem_coe, mem_filter, mem_product, mem_sdiff, mem_erase,
        Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨hu, hv, hvB⟩, z, ⟨hzv, hzu, hzV⟩, hza⟩
        exact ⟨hu, hv, hvB, z, hzV, hzu, hzv, hza⟩
      · rintro ⟨hu, hv, hvB, z, hzV, hzu, hzv, hza⟩
        exact ⟨⟨hu, hv, hvB⟩, z, ⟨hzv, hzu, hzV⟩, hza⟩
    have hB_eq : (B : Set (((Fin d → ℂ) × ℂ) × ((Fin d → ℂ) × ℂ))) =
        {p | p.1 ∈ B' ∧ p.2 ∈ S' ∧ p.2 ∉ B' ∧
          ∃ z ∈ S', z ≠ p.1 ∧ z ≠ p.2 ∧
            z ∈ Submodule.span ℂ ({p.1, p.2} : Set ((Fin d → ℂ) × ℂ))} := by
      ext ⟨u, v⟩
      simp only [B, Finset.mem_coe, mem_filter, mem_product, mem_sdiff, mem_erase,
        Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨hu, hv, hvB⟩, z, ⟨hzv, hzu, hzS⟩, hza⟩
        exact ⟨hu, hv, hvB, z, hzS, hzu, hzv, hza⟩
      · rintro ⟨hu, hv, hvB, z, hzS, hzu, hzv, hza⟩
        exact ⟨⟨hu, hv, hvB⟩, z, ⟨hzv, hzu, hzS⟩, hza⟩
    rw [← hA_eq, Set.ncard_coe_finset] at hpairs
    rw [hS'_card, ← hB_eq, Set.ncard_coe_finset]
    refine hpairs.trans ?_
    let lift2 : (Fin d → ℂ) × (Fin d → ℂ) → ((Fin d → ℂ) × ℂ) × ((Fin d → ℂ) × ℂ) :=
      fun p => (lift p.1, lift p.2)
    have hlift2_inj : Function.Injective lift2 := fun a b h =>
      Prod.ext (hlift_inj (Prod.mk.inj h).1) (hlift_inj (Prod.mk.inj h).2)
    have hsub : A.image lift2 ⊆ B := by
      intro q hq
      rcases mem_image.mp hq with ⟨⟨u, v⟩, hp, rfl⟩
      rcases mem_filter.mp hp with ⟨hprod, z, hz, hzaff⟩
      rcases mem_product.mp hprod with ⟨huB, hvVB⟩
      have hvV : v ∈ V := (mem_sdiff.mp hvVB).1
      have hv_notB : v ∉ ℬ := (mem_sdiff.mp hvVB).2
      have hzv : z ≠ v := ne_of_mem_erase hz
      have hzu : z ≠ u := ne_of_mem_erase (mem_of_mem_erase hz)
      have hzV : z ∈ V := mem_of_mem_erase (mem_of_mem_erase hz)
      refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem lift huB,
        mem_sdiff.mpr ⟨mem_image_of_mem lift hvV, fun h => by
          rcases mem_image.mp h with ⟨w, hwB, hwv⟩
          have hwv' : w = v := hlift_inj hwv
          exact hv_notB (hwv' ▸ hwB)⟩⟩,
        lift z, mem_erase.mpr ⟨fun h => hzv (hlift_inj h),
          mem_erase.mpr ⟨fun h => hzu (hlift_inj h), mem_image_of_mem lift hzV⟩⟩, ?_⟩
      rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hzaff
      rcases hzaff with ⟨t, rfl⟩
      rw [Submodule.mem_span_pair]
      refine ⟨1 - t, t, ?_⟩
      ext
      · simp only [lift2, lift, Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, AffineMap.lineMap_apply_module]
      · simp only [lift2, lift, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        ring
    exact_mod_cast (card_image_of_injective A hlift2_inj).symm.le.trans (card_le_card hsub)
  obtain ⟨B'', hB''sub, hB''card, hB''dim⟩ :=
    bipartite_robust_sg_vectors S' B' hB'S' hS'_pw hδ0 hδ1 hpairs'
  let ℬ' : Finset (Fin d → ℂ) := ℬ.filter fun x => lift x ∈ B''
  have hℬ'img : ℬ'.image lift = B'' := by
    ext y
    simp only [ℬ', mem_image, mem_filter]
    constructor
    · rintro ⟨x, ⟨_, hx⟩, rfl⟩; exact hx
    · intro hy
      rcases mem_image.mp (hB''sub hy) with ⟨x, hxB, rfl⟩
      exact ⟨x, ⟨hxB, hy⟩, rfl⟩
  have hℬ'card : ℬ'.card = B''.card := by
    rw [← hℬ'img, card_image_of_injective _ hlift_inj]
  refine ⟨ℬ', filter_subset _ _, ?_, ?_⟩
  · rw [hℬ'card]
    rw [hS'_card] at hB''card
    nlinarith [Nat.cast_nonneg (α := ℝ) V.card]
  · have hproj : Submodule.span ℂ (ℬ' : Set (Fin d → ℂ)) =
        (Submodule.span ℂ (B'' : Set ((Fin d → ℂ) × ℂ))).map (LinearMap.fst ℂ (Fin d → ℂ) ℂ) := by
      rw [Submodule.map_span]
      congr 1; ext x
      simp only [Set.mem_image, Finset.mem_coe, ← hℬ'img, mem_image, LinearMap.fst_apply]
      constructor
      · intro hx; exact ⟨lift x, ⟨x, hx, rfl⟩, rfl⟩
      · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩; exact hz
    rw [hproj]
    have : Module.Finite ℂ (Submodule.span ℂ (B'' : Set ((Fin d → ℂ) × ℂ))) :=
      Module.Finite.span_of_finite ℂ (Finset.finite_toSet B'')
    have hle : (Module.finrank ℂ
        ((Submodule.span ℂ (B'' : Set ((Fin d → ℂ) × ℂ))).map (LinearMap.fst ℂ (Fin d →
          ℂ) ℂ)) : ℝ) ≤
        (Module.finrank ℂ (Submodule.span ℂ (B'' : Set ((Fin d → ℂ) × ℂ))) : ℝ) := by
      exact_mod_cast Submodule.finrank_map_le _ _
    exact hle.trans hB''dim

/-! ### Subspace intersection lemmas (`cla:linear-spaces-intersaction`, `lem:3-are-V`) -/

/-- **Claim 2.20 of [Peleg-Shpilka-SG]** (`cla:linear-spaces-intersaction`):
let `Vᵢ` (`i ∈ ι`, `|ι| ≥ 2`) be `2`-dimensional subspaces over `ℂ` such that every distinct pair
intersects in a `1`-dimensional subspace. Then either `dim(⋂ᵢ Vᵢ) = 1` or `dim(∑ᵢ Vᵢ) = 3`. -/
theorem finrank_inf_or_sup_two_dim_subspaces {V ι : Type*} [AddCommGroup V] [Module ℂ V]
    [Fintype ι] (hcard : 2 ≤ Fintype.card ι) (U : ι → Submodule ℂ V)
    [∀ i, Module.Finite ℂ (U i)]
    (hdim : ∀ i, Module.finrank ℂ (U i) = 2)
    (hinter : ∀ i j, i ≠ j → Module.finrank ℂ (U i ⊓ U j : Submodule ℂ V) = 1) :
    Module.finrank ℂ (⨅ i, U i : Submodule ℂ V) = 1 ∨
      Module.finrank ℂ (⨆ i, U i : Submodule ℂ V) = 3 := by
  classical
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨i₁, i₂, h12⟩ := exists_pair_ne ι
  set L : Submodule ℂ V := U i₁ ⊓ U i₂
  set W : Submodule ℂ V := U i₁ ⊔ U i₂
  have : Module.Finite ℂ L := finite_inf_left (U i₁) (U i₂)
  have hL_dim : Module.finrank ℂ L = 1 := hinter i₁ i₂ h12
  have hW_dim : Module.finrank ℂ W = 3 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq (U i₁) (U i₂)
    change Module.finrank ℂ W + Module.finrank ℂ L =
      Module.finrank ℂ (U i₁) + Module.finrank ℂ (U i₂) at h
    rw [hdim i₁, hdim i₂, hL_dim] at h
    omega
  by_cases hall : ∀ i, L ≤ U i
  · left
    have heq : (⨅ i, U i : Submodule ℂ V) = L :=
      le_antisymm (le_inf (iInf_le U i₁) (iInf_le U i₂)) (le_iInf hall)
    rw [heq, hL_dim]
  · right
    push Not at hall
    obtain ⟨k, hk⟩ := hall
    have hleW_of_not : ∀ j, ¬ (L ≤ U j) → U j ≤ W := by
      intro j hj
      have hj1 : j ≠ i₁ := fun h => hj (h ▸ inf_le_left)
      have hj2 : j ≠ i₂ := fun h => hj (h ▸ inf_le_right)
      set A := U j ⊓ U i₁
      set B := U j ⊓ U i₂
      have : Module.Finite ℂ A := finite_inf_left (U j) (U i₁)
      have : Module.Finite ℂ B := finite_inf_left (U j) (U i₂)
      have : Module.Finite ℂ (A ⊓ B : Submodule ℂ V) := finite_inf_left A B
      have hA_dim : Module.finrank ℂ A = 1 := hinter j i₁ hj1
      have hB_dim : Module.finrank ℂ B = 1 := hinter j i₂ hj2
      have hAB_inf : A ⊓ B = ⊥ := by
        have hle_L : A ⊓ B ≤ L := le_inf (inf_le_left.trans inf_le_right)
          (inf_le_right.trans inf_le_right)
        have hle_Uj : A ⊓ B ≤ U j := inf_le_left.trans inf_le_left
        have hlt : A ⊓ B < L := lt_of_le_of_ne hle_L fun heq => hj (heq ▸ hle_Uj)
        have hdim0 : Module.finrank ℂ (A ⊓ B : Submodule ℂ V) = 0 := by
          have := Submodule.finrank_lt_finrank_of_lt hlt
          omega
        exact Submodule.finrank_eq_zero.mp hdim0
      have hAB_sup_dim : Module.finrank ℂ (A ⊔ B : Submodule ℂ V) = 2 := by
        have h := Submodule.finrank_sup_add_finrank_inf_eq A B
        rw [hA_dim, hB_dim, hAB_inf, finrank_bot] at h
        omega
      have hAB_eq : A ⊔ B = U j :=
        submodule_eq_of_le_of_finrank_eq (sup_le inf_le_left inf_le_left) (by rw [hAB_sup_dim,
          hdim j])
      rw [← hAB_eq]
      exact sup_le (inf_le_right.trans le_sup_left) (inf_le_right.trans le_sup_right)
    have hkW : U k ≤ W := hleW_of_not k hk
    have hallW : ∀ j, U j ≤ W := by
      intro j
      by_cases hj : L ≤ U j
      · have hjk : j ≠ k := fun h => hk (h ▸ hj)
        set C := U j ⊓ U k
        have : Module.Finite ℂ C := finite_inf_left (U j) (U k)
        have : Module.Finite ℂ (L ⊓ C : Submodule ℂ V) := finite_inf_left L C
        have hC_dim : Module.finrank ℂ C = 1 := hinter j k hjk
        have hLC_inf : L ⊓ C = ⊥ := by
          have hlt : L ⊓ C < L := lt_of_le_of_ne inf_le_left fun heq =>
            hk (heq ▸ (inf_le_right.trans inf_le_right))
          have hdim0 : Module.finrank ℂ (L ⊓ C : Submodule ℂ V) = 0 := by
            have := Submodule.finrank_lt_finrank_of_lt hlt
            omega
          exact Submodule.finrank_eq_zero.mp hdim0
        have hLC_sup_dim : Module.finrank ℂ (L ⊔ C : Submodule ℂ V) = 2 := by
          have h := Submodule.finrank_sup_add_finrank_inf_eq L C
          rw [hL_dim, hC_dim, hLC_inf, finrank_bot] at h
          omega
        have hLC_eq : L ⊔ C = U j :=
          submodule_eq_of_le_of_finrank_eq (sup_le hj inf_le_left) (by rw [hLC_sup_dim, hdim j])
        rw [← hLC_eq]
        exact sup_le (inf_le_left.trans le_sup_left) (inf_le_right.trans hkW)
      · exact hleW_of_not j hj
    have hsup_eq : (⨆ i, U i : Submodule ℂ V) = W :=
      le_antisymm (iSup_le hallW) (sup_le (le_iSup U i₁) (le_iSup U i₂))
    rw [hsup_eq, hW_dim]

/-- **Lemma `lem:3-are-V`**: if `W` has dimension at most `4` and `V₁, V₂, V₃ ≤ W` satisfy
`dim V₂ ≥ 2`, `V₁ ≰ V₂`, and `V₃ ≰ V₁ ⊔ V₂`, then `V₁ ⊔ V₂ ⊔ V₃ = W`. -/
theorem sup_three_subspaces_eq_of_finrank_le_four {V : Type*} [AddCommGroup V] [Module ℂ V]
    {W V₁ V₂ V₃ : Submodule ℂ V} [Module.Finite ℂ W] (hW : Module.finrank ℂ W ≤ 4)
    (h1W : V₁ ≤ W) (h2W : V₂ ≤ W) (h3W : V₃ ≤ W)
    (h2 : 2 ≤ Module.finrank ℂ V₂)
    (h12 : ¬ V₁ ≤ V₂) (h312 : ¬ V₃ ≤ V₁ ⊔ V₂) :
    V₁ ⊔ V₂ ⊔ V₃ = W := by
  have : Module.Finite ℂ (V₁ ⊔ V₂ : Submodule ℂ V) :=
    Module.Finite.of_injective (Submodule.inclusion (sup_le h1W h2W))
      (Submodule.inclusion_injective _)
  have : Module.Finite ℂ (V₁ ⊔ V₂ ⊔ V₃ : Submodule ℂ V) :=
    Module.Finite.of_injective (Submodule.inclusion (sup_le (sup_le h1W h2W) h3W))
      (Submodule.inclusion_injective _)
  have hlt1 : V₂ < V₁ ⊔ V₂ := lt_of_le_of_ne le_sup_right fun heq => h12 (heq ▸ le_sup_left)
  have hdim12 : 3 ≤ Module.finrank ℂ (V₁ ⊔ V₂ : Submodule ℂ V) := by
    have := Submodule.finrank_lt_finrank_of_lt hlt1
    omega
  have hlt2 : V₁ ⊔ V₂ < V₁ ⊔ V₂ ⊔ V₃ :=
    lt_of_le_of_ne le_sup_left fun heq => h312 (heq ▸ le_sup_right)
  have hdim123 : 4 ≤ Module.finrank ℂ (V₁ ⊔ V₂ ⊔ V₃ : Submodule ℂ V) := by
    have := Submodule.finrank_lt_finrank_of_lt hlt2
    omega
  have hle : V₁ ⊔ V₂ ⊔ V₃ ≤ W := sup_le (sup_le h1W h2W) h3W
  have hdim_le : Module.finrank ℂ (V₁ ⊔ V₂ ⊔ V₃ : Submodule ℂ V) ≤ Module.finrank ℂ W :=
    Submodule.finrank_mono hle
  exact submodule_eq_of_le_of_finrank_eq hle (by omega)

end Papers.arxiv_2202_04932

end
