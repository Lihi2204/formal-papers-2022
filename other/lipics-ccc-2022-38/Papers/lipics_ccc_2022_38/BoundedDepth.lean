module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deepanshu Kush, Shubhangi Saraf, "Improved
   Low-Depth Set-Multilinear Circuit Lower Bounds", lipics-ccc-2022-38, DOI:
   https://doi.org/10.4230/LIPIcs.CCC.2022.38. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.lipics_ccc_2022_38.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Papers.lipics_ccc_2022_38.FormulaStructure
import Papers.lipics_ccc_2022_38.ProbBounds
import Papers.lipics_ccc_2022_38.RelativeRank

/-!
# Bounded-Depth Set-Multilinear Formula Lower Bounds (Lemma 10 and Theorem 9)

This module proves Lemma 10 and Theorem 9 of Kush and Saraf (LIPIcs CCC 2022) under standard
Lean axioms:
- `lemma10_relrk_bound`: high-probability upper bound on `relrk_w(C)` for bounded product-depth
  set-multilinear formulas;
- `theorem9_nw_depth_lower_bound`: `d ^ (d ^ (1 / Δ) / (24 * Δ))` size lower bound for
  product-depth `≤ Δ` set-multilinear formulas computing `NW_{2^k, d}`.
-/

public section

namespace Papers.lipics_ccc_2022_38

open PaperLib
open scoped BigOperators

section Helpers

private theorem list_le_sum_of_mem {l : List ℕ} {a : ℕ} (ha : a ∈ l) : a ≤ l.sum := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [List.sum_cons]
    rcases List.mem_cons.mp ha with rfl | hxs
    · omega
    · exact le_trans (ih hxs) (Nat.le_add_left _ _)

private theorem mem_subset_of_smProdTerm {F : Type*} [CommSemiring F] {n d Δ : ℕ}
    {S : Finset (Fin d)} (t : SMProdTerm F n d S Δ)
    {tf : Finset (Fin d) × AlgFormula F (Fin n × Fin d)}
    (htf : tf ∈ t.factors) : tf.1 ⊆ S := by
  rw [← t.cover]
  intro x hx
  have hmem : tf.1 ∈ t.factors.map Prod.fst := List.mem_map.mpr ⟨tf, htf, rfl⟩
  clear htf
  generalize t.factors.map Prod.fst = l at hmem ⊢
  induction l with
  | nil => simp at hmem
  | cons a l ih =>
    simp only [List.foldr_cons, Finset.mem_union]
    rcases List.mem_cons.mp hmem with rfl | hl
    · exact Or.inl hx
    · exact Or.inr (ih hl)

private theorem list_map_sum_eq_fin_sum {α β : Type*} [AddCommMonoid β]
    (l : List α) (f : α → β) : (l.map f).sum = ∑ i : Fin l.length, f l[i] := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Fin.sum_univ_succ, ih]
    rfl

private theorem list_map_prod_eq_fin_prod {α β : Type*} [CommMonoid β]
    (l : List α) (f : α → β) : (l.map f).prod = ∏ i : Fin l.length, f l[i] := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, Fin.prod_univ_succ, ih]
    rfl

private theorem foldr_union_eq_biUnion {α : Type*} [DecidableEq α] (l : List (Finset α)) :
    l.foldr (· ∪ ·) ∅ = Finset.univ.biUnion fun i : Fin l.length => l[i] := by
  induction l with
  | nil => simp
  | cons a l ih =>
    ext x
    simp only [List.foldr_cons, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
      ih]
    constructor
    · rintro (hx | ⟨i, hi⟩)
      · exact ⟨0, by simpa using hx⟩
      · exact ⟨i.succ, by simpa using hi⟩
    · rintro ⟨i, hi⟩
      refine Fin.cases (motive := fun i => x ∈ (a :: l)[i] → _) ?_ ?_ i hi
      · intro h; exact Or.inl (by simpa using h)
      · intro j hj; exact Or.inr ⟨j, by simpa using hj⟩

private theorem pairwise_disjoint_fin_of_pairwise {α : Type*}
    {l : List (Finset α)} (hl : l.Pairwise Disjoint) :
    Set.PairwiseDisjoint (Set.univ : Set (Fin l.length)) (fun i => l[i]) := by
  intro i _ j _ hij
  have hij_nat : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
  rcases lt_or_gt_of_ne hij_nat with hlt | hlt
  · exact (List.pairwise_iff_getElem.mp hl) i.1 j.1 i.2 j.2 hlt
  · exact ((List.pairwise_iff_getElem.mp hl) j.1 i.1 j.2 i.2 hlt).symm

private theorem prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
        (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      ((h0 a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

private theorem prod_fin_le_entry {ι : Type*} [Fintype ι] (f : ι → ℝ)
    (h0 : ∀ i, 0 ≤ f i) (h1 : ∀ i, f i ≤ 1) (i₀ : ι) :
    (∏ i : ι, f i) ≤ f i₀ := by
  classical
  calc
    (∏ i : ι, f i) = f i₀ * ∏ i ∈ Finset.univ.erase i₀, f i :=
      (Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i₀)).symm
    _ ≤ f i₀ * 1 := by
      refine mul_le_mul_of_nonneg_left ?_ (h0 i₀)
      simpa using prod_le_prod_of_nonneg (Finset.univ.erase i₀) f (fun _ => 1)
        (fun _ _ => h0 _) (fun _ _ => h1 _)
    _ = f i₀ := mul_one _

private theorem smProdTerm_part_disj_cover {F : Type*} [CommSemiring F] {n d Δ : ℕ}
    {S : Finset (Fin d)} (t : SMProdTerm F n d S Δ) :
    Set.PairwiseDisjoint (Set.univ : Set (Fin t.factors.length)) (fun i => t.factors[i].1) ∧
      Finset.univ.biUnion (fun i : Fin t.factors.length => t.factors[i].1) = S := by
  refine ⟨?_, ?_⟩
  · have h1 := pairwise_disjoint_fin_of_pairwise t.disj
    intro a _ b _ hab
    have h2 := h1 (Set.mem_univ (⟨a.1, by simp⟩ : Fin (t.factors.map Prod.fst).length))
      (Set.mem_univ (⟨b.1, by simp⟩ : Fin (t.factors.map Prod.fst).length))
      (fun h => hab (Fin.ext (congrArg (Fin.val (n := (t.factors.map Prod.fst).length)) h)))
    simpa using h2
  · calc
      Finset.univ.biUnion (fun i : Fin t.factors.length => t.factors[i].1)
          = (t.factors.map Prod.fst).foldr (· ∪ ·) ∅ := by
            rw [foldr_union_eq_biUnion]
            ext x
            simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Fin.getElem_fin,
              List.getElem_map]
            constructor
            · rintro ⟨i, hi⟩; exact ⟨⟨i.1, by simp⟩, hi⟩
            · rintro ⟨i, hi⟩; exact ⟨⟨i.1, by simpa using i.2⟩, hi⟩
      _ = S := t.cover

private theorem relrk_smProdTerm_le_factor {F : Type*} [Field F] {k d Δ : ℕ}
    {S : Finset (Fin d)} (hk : 1 ≤ k) (σ : Fin d → Bool)
    (t : SMProdTerm F (2 ^ k) d S Δ) (i₀ : Fin t.factors.length) :
    relrk (symWord k hk S fun j => σ j.1) t.eval ≤
      relrk (symWord k hk t.factors[i₀].1 fun j => σ j.1) t.factors[i₀].2.evalComm := by
  have hle_prod := relrk_smul_le (symWord k hk S fun j => σ j.1) t.coeff
    (t.factors.map fun tf => tf.2.evalComm).prod
  have hprod_eq : (t.factors.map fun tf => tf.2.evalComm).prod =
      ∏ i : Fin t.factors.length, t.factors[i].2.evalComm :=
    list_map_prod_eq_fin_prod t.factors (fun tf => tf.2.evalComm)
  let part : Fin t.factors.length → Finset (Fin d) := fun i => t.factors[i].1
  obtain ⟨hdisj, hcover⟩ := smProdTerm_part_disj_cover t
  have hsm : ∀ i : Fin t.factors.length, IsSetMultilinear (part i) t.factors[i].2.evalComm :=
    fun i => (t.syntactic t.factors[i] (List.getElem_mem i.2)).evalComm_isSetMultilinear
  have hmul := relrk_prod_fin (symWord k hk S fun j => σ j.1) part hdisj hcover
    (fun i => t.factors[i].2.evalComm) hsm
  have hprod_le : (∏ i : Fin t.factors.length,
      relrk (restrictWord (symWord k hk S fun j => σ j.1)
        (hcover ▸ Finset.subset_biUnion_of_mem part (Finset.mem_univ i)))
        t.factors[i].2.evalComm) ≤
      relrk (restrictWord (symWord k hk S fun j => σ j.1)
        (hcover ▸ Finset.subset_biUnion_of_mem part (Finset.mem_univ i₀)))
        t.factors[i₀].2.evalComm :=
    prod_fin_le_entry _ (fun _ => relrk_nonneg _ _) (fun _ => relrk_le_one _ _) i₀
  have hres_eq :
      relrk (restrictWord (symWord k hk S fun j => σ j.1)
        (hcover ▸ Finset.subset_biUnion_of_mem part (Finset.mem_univ i₀)))
        t.factors[i₀].2.evalComm =
      relrk (symWord k hk t.factors[i₀].1 fun j => σ j.1) t.factors[i₀].2.evalComm :=
    relrk_restrictWord_symWord_eq k hk _ σ _
  change relrk (symWord k hk S fun j => σ j.1)
    (t.coeff • (t.factors.map fun tf => tf.2.evalComm).prod) ≤ _
  exact hle_prod.trans (by rw [hprod_eq, hmul, ← hres_eq]; exact hprod_le)

private theorem relrk_smProdTerm_le_prod_imbalance {F : Type*} [Field F] {k d Δ : ℕ}
    {S : Finset (Fin d)} (hk : 1 ≤ k) (σ : Fin d → Bool)
    (t : SMProdTerm F (2 ^ k) d S Δ) :
    relrk (symWord k hk S fun j => σ j.1) t.eval ≤
      (2 : ℝ) ^ (-(k : ℝ) * (∑ i : Fin t.factors.length,
        (|signSum σ t.factors[i].1| : ℝ)) / 2) := by
  have hle_prod := relrk_smul_le (symWord k hk S fun j => σ j.1) t.coeff
    (t.factors.map fun tf => tf.2.evalComm).prod
  have hprod_eq : (t.factors.map fun tf => tf.2.evalComm).prod =
      ∏ i : Fin t.factors.length, t.factors[i].2.evalComm :=
    list_map_prod_eq_fin_prod t.factors (fun tf => tf.2.evalComm)
  let part : Fin t.factors.length → Finset (Fin d) := fun i => t.factors[i].1
  obtain ⟨hdisj, hcover⟩ := smProdTerm_part_disj_cover t
  have hsm : ∀ i : Fin t.factors.length, IsSetMultilinear (part i) t.factors[i].2.evalComm :=
    fun i => (t.syntactic t.factors[i] (List.getElem_mem i.2)).evalComm_isSetMultilinear
  have hmul := relrk_prod_fin (symWord k hk S fun j => σ j.1) part hdisj hcover
    (fun i => t.factors[i].2.evalComm) hsm
  have hfactor : ∀ i : Fin t.factors.length,
      relrk (restrictWord (symWord k hk S fun j => σ j.1)
        (hcover ▸ Finset.subset_biUnion_of_mem part (Finset.mem_univ i)))
        t.factors[i].2.evalComm ≤
      (2 : ℝ) ^ (-(k : ℝ) * (|signSum σ (part i)| : ℝ) / 2) := by
    intro i
    rw [relrk_restrictWord_symWord_eq]
    refine (relrk_le_imbalance _ _).trans_eq ?_
    rw [symWord_wordSum_eq_mul_signSum, abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
    congr 1; ring
  have hprod_imb : (∏ i : Fin t.factors.length,
      relrk (restrictWord (symWord k hk S fun j => σ j.1)
        (hcover ▸ Finset.subset_biUnion_of_mem part (Finset.mem_univ i)))
        t.factors[i].2.evalComm) ≤
      ∏ i : Fin t.factors.length, (2 : ℝ) ^ (-(k : ℝ) * (|signSum σ (part i)| : ℝ) / 2) :=
    prod_le_prod_of_nonneg Finset.univ _ _ (fun _ _ => relrk_nonneg _ _) (fun i _ => hfactor i)
  have hpow_sum :
      (∏ i : Fin t.factors.length, (2 : ℝ) ^ (-(k : ℝ) * (|signSum σ (part i)| : ℝ) / 2)) =
      (2 : ℝ) ^ (-(k : ℝ) * (∑ i : Fin t.factors.length, (|signSum σ (part i)| : ℝ)) / 2) := by
    rw [← Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1
    simp only [div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum]
  change relrk (symWord k hk S fun j => σ j.1)
    (t.coeff • (t.factors.map fun tf => tf.2.evalComm).prod) ≤ _
  calc
    relrk (symWord k hk S fun j => σ j.1)
        (t.coeff • (t.factors.map fun tf => tf.2.evalComm).prod)
        ≤ relrk (symWord k hk S fun j => σ j.1)
            (t.factors.map fun tf => tf.2.evalComm).prod := hle_prod
    _ = relrk (symWord k hk S fun j => σ j.1)
            (∏ i : Fin t.factors.length, t.factors[i].2.evalComm) := by rw [hprod_eq]
    _ = ∏ i : Fin t.factors.length,
          relrk (restrictWord (symWord k hk S fun j => σ j.1)
            (hcover ▸ Finset.subset_biUnion_of_mem part (Finset.mem_univ i)))
            t.factors[i].2.evalComm := hmul
    _ ≤ ∏ i : Fin t.factors.length, (2 : ℝ) ^ (-(k : ℝ) * (|signSum σ (part i)| : ℝ) / 2) :=
        hprod_imb
    _ = (2 : ℝ) ^ (-(k : ℝ) * (∑ i : Fin t.factors.length, (|signSum σ (part i)| : ℝ)) / 2) :=
        hpow_sum

private theorem unifProb_claim11_on {d Δ : ℕ} {S : Finset (Fin d)}
    (hd : 2 ^ 18 ≤ S.card) (hΔ : 1 ≤ Δ)
    (hL : 2 ≤ (S.card : ℝ) ^ (1 / ((Δ : ℝ) + 1)))
    {ι : Type*} (I : Finset ι) (T : ι → Finset (Fin d))
    (hsub : ∀ i ∈ I, T i ⊆ S)
    (hdisj : (I : Set ι).PairwiseDisjoint T)
    (hcover : I.biUnion T = S)
    (hsmall : ∀ i ∈ I, ((T i).card : ℝ) < (S.card : ℝ) ^ ((Δ : ℝ) / ((Δ : ℝ) + 1))) :
    unifProb (fun σ : Fin d → Bool =>
      (∑ i ∈ I, (|signSum σ (T i)| : ℝ)) < (S.card : ℝ) ^ (1 / ((Δ : ℝ) + 1)) / 10) ≤
    (S.card : ℝ) ^ (-((S.card : ℝ) ^ (1 / ((Δ : ℝ) + 1)) / 12)) := by
  classical
  let eS : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let emb : Fin S.card ↪ Fin d := ⟨fun a => (eS a).1, fun a b h => eS.injective (Subtype.ext h)⟩
  have hemb : ∀ a, emb a = (eS a).1 := fun _ => rfl
  let T' : ι → Finset (Fin S.card) := fun i => Finset.univ.filter fun a => emb a ∈ T i
  have hT'_card : ∀ i ∈ I, (T' i).card = (T i).card := by
    intro i hi
    refine Finset.card_bij (fun a _ => emb a) ?_ (fun _ _ _ _ h => emb.injective h) ?_
    · intro a ha; exact (Finset.mem_filter.mp ha).2
    · intro x hx
      refine ⟨eS.symm ⟨x, hsub i hi hx⟩, ?_, ?_⟩
      · simp only [T', Finset.mem_filter, Finset.mem_univ, true_and, hemb, eS.apply_symm_apply]
        exact hx
      · rw [hemb, eS.apply_symm_apply]
  have hT'_disj : (I : Set ι).PairwiseDisjoint T' := by
    intro i hi j hj hij
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro a hai haj
    exact Finset.disjoint_left.mp (hdisj hi hj hij)
      (Finset.mem_filter.mp hai).2 (Finset.mem_filter.mp haj).2
  have hT'_cover : I.biUnion T' = Finset.univ := by
    ext a
    simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
    have haS : emb a ∈ I.biUnion T := hcover.symm ▸ (eS a).2
    rw [Finset.mem_biUnion] at haS
    rcases haS with ⟨i, hi, hia⟩
    exact ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hia⟩⟩
  have hT'_small : ∀ i ∈ I, ((T' i).card : ℝ) < (S.card : ℝ) ^ ((Δ : ℝ) / ((Δ : ℝ) + 1)) := by
    intro i hi; rw [hT'_card i hi]; exact hsmall i hi
  have hsign_eq : ∀ σ : Fin d → Bool, ∀ i ∈ I,
      signSum σ (T i) = signSum (fun a => σ (emb a)) (T' i) := by
    intro σ i hi
    have hs1 : signSum σ (T i) = ∑ j ∈ T i, signVal (σ j) := rfl
    have hs2 : signSum (fun a => σ (emb a)) (T' i) = ∑ a ∈ T' i, signVal (σ (emb a)) := rfl
    rw [hs1, hs2]
    refine Finset.sum_bij (fun x hx => eS.symm ⟨x, hsub i hi hx⟩) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [T', Finset.mem_filter, Finset.mem_univ, true_and, hemb, eS.apply_symm_apply]
      exact hx
    · intro x _ y _ h
      have h' := congrArg (fun a => (eS a).1) h
      simpa using h'
    · intro a ha
      refine ⟨emb a, (Finset.mem_filter.mp ha).2, ?_⟩
      apply eS.symm_apply_apply
    · intro x _
      rw [hemb, eS.apply_symm_apply]
  have hprob_eq :
      unifProb (fun σ : Fin d → Bool =>
        (∑ i ∈ I, (|signSum σ (T i)| : ℝ)) < (S.card : ℝ) ^ (1 / ((Δ : ℝ) + 1)) / 10) =
      unifProb (fun τ : Fin S.card → Bool =>
        (∑ i ∈ I, (|signSum τ (T' i)| : ℝ)) < (S.card : ℝ) ^ (1 / ((Δ : ℝ) + 1)) / 10) := by
    rw [← unifProb_comp_emb emb (fun τ : Fin S.card → Bool =>
      (∑ i ∈ I, (|signSum τ (T' i)| : ℝ)) < (S.card : ℝ) ^ (1 / ((Δ : ℝ) + 1)) / 10)]
    congr 1
    ext σ
    have hsum : (∑ i ∈ I, (|signSum σ (T i)| : ℝ)) =
        ∑ i ∈ I, (|signSum (fun a => σ (emb a)) (T' i)| : ℝ) :=
      Finset.sum_congr rfl fun i hi => by rw [hsign_eq σ i hi]
    rw [hsum]
  rw [hprob_eq]
  exact claim11_prob_bound hd hΔ hL I T' hT'_disj hT'_cover hT'_small

end Helpers

section BoundedDepthLowerBounds

private lemma lemma10_badProb_on {F : Type*} [Field F] {k d Δ : ℕ} (hk : 1 ≤ k)
    (hΔ : 1 ≤ Δ) :
    ∀ (S : Finset (Fin d)) (Φ : AlgFormula F (Fin (2 ^ k) × Fin d)),
      512 ≤ (S.card : ℝ) ^ (1 / (Δ : ℝ)) →
      IsSetMultilinearFormulaOn S Φ →
      Φ.prodDepth ≤ Δ →
      unifProb (fun σ : Fin d → Bool =>
        ¬ (relrk (symWord k hk S fun j => σ j.1) Φ.evalComm ≤
          (Φ.size : ℝ) * (2 : ℝ) ^ (-(k : ℝ) * (S.card : ℝ) ^ (1 / (Δ : ℝ)) / 20))) ≤
        (Φ.size : ℝ) * (S.card : ℝ) ^ (-((S.card : ℝ) ^ (1 / (Δ : ℝ)) / (12 * (Δ : ℝ)))) := by
  induction Δ, hΔ using Nat.le_induction with
  | base =>
    intro S Φ h512 hΦ hdepth
    have hSpos : 1 ≤ S.card := by
      by_contra h0
      have hSc : S.card = 0 := by omega
      simp [hSc] at h512
      norm_num at h512
    have hSne : S.Nonempty := Finset.card_pos.mp hSpos
    rcases exists_syntacticSM_of_isSetMultilinearFormulaOn hΦ with
      ⟨Ψ, hΨ_syn, hΨ_eval, hΨ_size, hΨ_depth⟩
    rcases exists_smProdTerm_decomp hSne le_rfl hΨ_syn (hΨ_depth.trans hdepth) with
      ⟨ts, hts_eval, hts_size⟩
    have hgood : ∀ σ : Fin d → Bool,
        relrk (symWord k hk S fun j => σ j.1) Φ.evalComm ≤
          (Φ.size : ℝ) * (2 : ℝ) ^ (-(k : ℝ) * (S.card : ℝ) ^ (1 / ((1 : ℕ) : ℝ)) / 20) := by
      intro σ
      have hterm : ∀ t ∈ ts,
          relrk (symWord k hk S fun j => σ j.1) t.eval ≤
            (t.size : ℝ) * (2 : ℝ) ^ (-(k : ℝ) * (S.card : ℝ) / 2) := by
        intro t ht
        have hlen1 : ∀ tf ∈ t.factors, tf.1.card = 1 := by
          intro tf htf
          have hc_le : tf.1.card ≤ 1 :=
            (t.syntactic tf htf).card_le_one_of_prodDepth_zero
              (Nat.le_zero.mp (t.prodDepth_le tf htf)) (t.eval_ne_zero tf htf)
          have hc_ge : 1 ≤ tf.1.card := Finset.card_pos.mpr (t.nonempty tf htf)
          omega
        obtain ⟨hdisj, hcover⟩ := smProdTerm_part_disj_cover t
        have hsum_abs :
            (∑ i : Fin t.factors.length, (|signSum σ t.factors[i].1| : ℝ)) = (S.card : ℝ) := by
          have heach : ∀ i : Fin t.factors.length, (|signSum σ t.factors[i].1| : ℝ) = 1 := by
            intro i
            obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (hlen1 t.factors[i] (List.getElem_mem i.2))
            have hsing : signSum σ {x} = signVal (σ x) := by
              change (∑ j ∈ ({x} : Finset (Fin d)), signVal (σ j)) = signVal (σ x)
              exact Finset.sum_singleton _ x
            rw [hx, hsing]
            cases σ x <;> simp
          have hcard_sum : (∑ i : Fin t.factors.length, t.factors[i].1.card) = S.card := by
            calc
              (∑ i : Fin t.factors.length, t.factors[i].1.card)
                  = (Finset.univ.biUnion (fun i : Fin t.factors.length => t.factors[i].1)).card :=
                    (Finset.card_biUnion (fun a _ b _ hab =>
                      hdisj (Set.mem_univ a) (Set.mem_univ b) hab)).symm
              _ = S.card := congrArg Finset.card hcover
          calc
            (∑ i : Fin t.factors.length, (|signSum σ t.factors[i].1| : ℝ))
                = ∑ _i : Fin t.factors.length, (1 : ℝ) := Finset.sum_congr rfl fun i _ => heach i
            _ = ∑ i : Fin t.factors.length, ((t.factors[i].1.card : ℕ) : ℝ) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [hlen1 t.factors[i] (List.getElem_mem i.2), Nat.cast_one]
            _ = ((∑ i : Fin t.factors.length, t.factors[i].1.card : ℕ) : ℝ) := by
                push_cast; rfl
            _ = (S.card : ℝ) := by rw [hcard_sum]
        have h1 : relrk (symWord k hk S fun j => σ j.1) t.eval ≤
            (2 : ℝ) ^ (-(k : ℝ) * (S.card : ℝ) / 2) := by
          calc
            relrk (symWord k hk S fun j => σ j.1) t.eval
                ≤ (2 : ℝ) ^ (-(k : ℝ) *
                    (∑ i : Fin t.factors.length, (|signSum σ t.factors[i].1| : ℝ)) / 2) :=
                  relrk_smProdTerm_le_prod_imbalance hk σ t
            _ = (2 : ℝ) ^ (-(k : ℝ) * (S.card : ℝ) / 2) := by rw [hsum_abs]
        have hts1 : (1 : ℝ) ≤ (t.size : ℝ) := by
          exact_mod_cast t.one_le_size_of_nonempty hSne
        calc
          relrk (symWord k hk S fun j => σ j.1) t.eval
              ≤ 1 * (2 : ℝ) ^ (-(k : ℝ) * (S.card : ℝ) / 2) := by simpa using h1
          _ ≤ (t.size : ℝ) * (2 : ℝ) ^ (-(k : ℝ) * (S.card : ℝ) / 2) := by gcongr
      have hsum_rel : relrk (symWord k hk S fun j => σ j.1) Φ.evalComm ≤
          ∑ i : Fin ts.length, relrk (symWord k hk S fun j => σ j.1) ts[i].eval := by
        rw [← hΨ_eval, hts_eval, list_map_sum_eq_fin_sum]
        exact relrk_sum_le _ _ _
      have hexp_le : (2 : ℝ) ^ (-(k : ℝ) * (S.card : ℝ) / 2) ≤
          (2 : ℝ) ^ (-(k : ℝ) * (S.card : ℝ) ^ (1 / ((1 : ℕ) : ℝ)) / 20) := by
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        simp only [Nat.cast_one, div_one, Real.rpow_one]
        have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        have hs0 : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
        nlinarith
      have hsz_sum : (∑ i : Fin ts.length, (ts[i].size : ℝ)) ≤ (Φ.size : ℝ) := by
        have h1 : (∑ i : Fin ts.length, ts[i].size) ≤ Φ.size := by
          rw [← list_map_sum_eq_fin_sum]
          exact hts_size.trans hΨ_size
        exact_mod_cast h1
      calc
        relrk (symWord k hk S fun j => σ j.1) Φ.evalComm
            ≤ ∑ i : Fin ts.length, relrk (symWord k hk S fun j => σ j.1) ts[i].eval := hsum_rel
        _ ≤ ∑ i : Fin ts.length, (ts[i].size : ℝ) * (2 : ℝ) ^ (-(k : ℝ) * (S.card : ℝ) / 2) :=
            Finset.sum_le_sum fun i _ => hterm ts[i] (List.getElem_mem i.2)
        _ = (∑ i : Fin ts.length, (ts[i].size : ℝ)) * (2 : ℝ) ^ (-(k : ℝ) * (S.card : ℝ) / 2) :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ (Φ.size : ℝ) * (2 : ℝ) ^ (-(k : ℝ) * (S.card : ℝ) ^ (1 / ((1 : ℕ) : ℝ)) / 20) :=
            mul_le_mul hsz_sum hexp_le (by positivity) (by positivity)
    have hzero : unifProb (fun σ : Fin d → Bool =>
        ¬ (relrk (symWord k hk S fun j => σ j.1) Φ.evalComm ≤
          (Φ.size : ℝ) * (2 : ℝ) ^ (-(k : ℝ) * (S.card : ℝ) ^ (1 / ((1 : ℕ) : ℝ)) / 20))) = 0 := by
      classical
      rw [unifProb_eq_card_div]
      have hemp : (Finset.univ.filter fun σ : Fin d → Bool =>
          ¬ (relrk (symWord k hk S fun j => σ j.1) Φ.evalComm ≤
            (Φ.size : ℝ) * (2 : ℝ) ^ (-(k : ℝ) * (S.card : ℝ) ^ (1 / ((1 : ℕ) : ℝ)) / 20))) =
              ∅ :=
        Finset.filter_eq_empty_iff.mpr fun σ _ => not_not.mpr (hgood σ)
      rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]
    rw [hzero]
    positivity
  | succ Δ hΔ ih =>
    intro S Φ h512 hΦ hdepth
    have hΔpos : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr hΔ
    have hΔ1pos : (0 : ℝ) < (Δ : ℝ) + 1 := by positivity
    have hS_pow : (512 : ℝ) ^ (Δ + 1) ≤ (S.card : ℝ) := by
      have h1 : ((512 : ℝ) ^ (Δ + 1 : ℕ)) = ((512 : ℝ) ^ ((Δ : ℝ) + 1)) := by
        rw [← Real.rpow_natCast]; push_cast; rfl
      rw [h1]
      have h2 := Real.rpow_le_rpow (by positivity) h512 hΔ1pos.le
      push_cast at h2
      rw [← Real.rpow_mul (Nat.cast_nonneg _), one_div_mul_cancel hΔ1pos.ne', Real.rpow_one] at h2
      exact h2
    have hS_ge_2_18 : 2 ^ 18 ≤ S.card := by
      have h218 : (2 ^ 18 : ℝ) ≤ (512 : ℝ) ^ (Δ + 1) := by
        have hsq : (2 ^ 18 : ℝ) = (512 : ℝ) ^ (2 : ℕ) := by norm_num
        rw [hsq]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      exact_mod_cast h218.trans hS_pow
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (by omega)
    have hSge1 : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast (by omega : 1 ≤ S.card)
    rcases exists_syntacticSM_of_isSetMultilinearFormulaOn hΦ with
      ⟨Ψ, hΨ_syn, hΨ_eval, hΨ_size, hΨ_depth⟩
    rcases exists_smProdTerm_decomp hSne (by omega : 1 ≤ Δ + 1) hΨ_syn (hΨ_depth.trans hdepth) with
      ⟨ts, hts_eval, hts_size⟩
    let L : ℝ := (S.card : ℝ) ^ (1 / ((Δ : ℝ) + 1))
    have h512_L : 512 ≤ L := by simpa [L] using h512
    let Tthr : ℝ := (S.card : ℝ) ^ ((Δ : ℝ) / ((Δ : ℝ) + 1))
    let badTerm : Fin ts.length → (Fin d → Bool) → Prop := fun idx σ =>
      ¬ (relrk (symWord k hk S fun j => σ j.1) ts[idx].eval ≤
        (ts[idx].size : ℝ) * (2 : ℝ) ^ (-(k : ℝ) * L / 20))
    have hterm_prob : ∀ idx : Fin ts.length,
        unifProb (badTerm idx) ≤
          (ts[idx].size : ℝ) * (S.card : ℝ) ^ (-(L / (12 * ((Δ : ℝ) + 1)))) := by
      intro idx
      let t := ts[idx]
      by_cases htype1 : ∃ i₀ : Fin t.factors.length, Tthr ≤ (t.factors[i₀].1.card : ℝ)
      · rcases htype1 with ⟨i₀, hi₀⟩
        let T := t.factors[i₀].1
        let g := t.factors[i₀].2
        have hg_sm : IsSetMultilinearFormulaOn T g :=
          (t.syntactic t.factors[i₀] (List.getElem_mem i₀.2)).isSetMultilinearFormulaOn
        have hg_dep : g.prodDepth ≤ Δ := by
          have hle : g.prodDepth ≤ (Δ + 1) - 1 :=
            t.prodDepth_le t.factors[i₀] (List.getElem_mem i₀.2)
          omega
        have hL_le_Tpow : L ≤ (T.card : ℝ) ^ (1 / (Δ : ℝ)) := by
          have h1 := Real.rpow_le_rpow (by positivity) hi₀ (by positivity : 0 ≤ 1 / (Δ : ℝ))
          have h2 : Tthr ^ (1 / (Δ : ℝ)) = L := by
            dsimp [Tthr, L]
            rw [← Real.rpow_mul hSpos.le]
            congr 1; field_simp [hΔpos.ne', hΔ1pos.ne']
          exact h2 ▸ h1
        have hT512 : 512 ≤ (T.card : ℝ) ^ (1 / (Δ : ℝ)) := h512_L.trans hL_le_Tpow
        have hIH := ih T g hT512 hg_sm hg_dep
        have hTge1 : (1 : ℝ) ≤ (T.card : ℝ) := by
          have h1 : (1 : ℝ) ≤ Tthr := Real.one_le_rpow hSge1 (by positivity)
          exact h1.trans hi₀
        have hg_le_t : (g.size : ℝ) ≤ (t.size : ℝ) := by
          exact_mod_cast list_le_sum_of_mem (a := g.size)
            (List.mem_map.mpr ⟨t.factors[i₀], List.getElem_mem i₀.2, rfl⟩)
        have hmono : ∀ σ : Fin d → Bool, badTerm idx σ →
            ¬ (relrk (symWord k hk T fun j => σ j.1) g.evalComm ≤
              (g.size : ℝ) * (2 : ℝ) ^ (-(k : ℝ) * (T.card : ℝ) ^ (1 / (Δ : ℝ)) / 20)) := by
          intro σ hbad hok
          apply hbad
          have hrel := relrk_smProdTerm_le_factor hk σ t i₀
          have hexp : (2 : ℝ) ^ (-(k : ℝ) * (T.card : ℝ) ^ (1 / (Δ : ℝ)) / 20) ≤
              (2 : ℝ) ^ (-(k : ℝ) * L / 20) := by
            refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
            have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
            nlinarith
          calc
            relrk (symWord k hk S fun j => σ j.1) t.eval
                ≤ relrk (symWord k hk T fun j => σ j.1) g.evalComm := hrel
            _ ≤ (g.size : ℝ) * (2 : ℝ) ^ (-(k : ℝ) * (T.card : ℝ) ^ (1 / (Δ : ℝ)) / 20) := hok
            _ ≤ (t.size : ℝ) * (2 : ℝ) ^ (-(k : ℝ) * L / 20) :=
                mul_le_mul hg_le_t hexp (by positivity) (by positivity)
        have hTpow_le : (T.card : ℝ) ^ (-((T.card : ℝ) ^ (1 / (Δ : ℝ)) / (12 * (Δ : ℝ)))) ≤
            (S.card : ℝ) ^ (-(L / (12 * ((Δ : ℝ) + 1)))) := by
          have hexp1 : -((T.card : ℝ) ^ (1 / (Δ : ℝ)) / (12 * (Δ : ℝ))) ≤
              -(L / (12 * (Δ : ℝ))) := by
            have h1 : L / (12 * (Δ : ℝ)) ≤ (T.card : ℝ) ^ (1 / (Δ : ℝ)) / (12 * (Δ : ℝ)) :=
              div_le_div_of_nonneg_right hL_le_Tpow (by positivity)
            linarith
          have hstep1 : (T.card : ℝ) ^ (-((T.card : ℝ) ^ (1 / (Δ : ℝ)) / (12 * (Δ : ℝ)))) ≤
              (T.card : ℝ) ^ (-(L / (12 * (Δ : ℝ)))) :=
            Real.rpow_le_rpow_of_exponent_le hTge1 hexp1
          have hL0 : 0 ≤ L := by dsimp [L]; positivity
          have hstep2 : (T.card : ℝ) ^ (-(L / (12 * (Δ : ℝ)))) ≤
              Tthr ^ (-(L / (12 * (Δ : ℝ)))) :=
            Real.rpow_le_rpow_of_nonpos (by dsimp [Tthr]; positivity) hi₀ (by
              have : 0 ≤ L / (12 * (Δ : ℝ)) := by positivity
              linarith)
          have hstep3 : Tthr ^ (-(L / (12 * (Δ : ℝ)))) =
              (S.card : ℝ) ^ (-(L / (12 * ((Δ : ℝ) + 1)))) := by
            dsimp [Tthr]
            rw [← Real.rpow_mul hSpos.le]
            congr 1; field_simp [hΔpos.ne', hΔ1pos.ne']
          exact hstep1.trans (hstep2.trans_eq hstep3)
        calc
          unifProb (badTerm idx)
              ≤ unifProb (fun σ : Fin d → Bool =>
                  ¬ (relrk (symWord k hk T fun j => σ j.1) g.evalComm ≤
                    (g.size : ℝ) * (2 : ℝ) ^ (-(k : ℝ) * (T.card : ℝ) ^ (1 / (Δ : ℝ)) / 20))) :=
                unifProb_mono hmono
          _ ≤ (g.size : ℝ) * (T.card : ℝ) ^ (-((T.card : ℝ) ^ (1 / (Δ : ℝ)) / (12 * (Δ : ℝ)))) :=
                hIH
          _ ≤ (t.size : ℝ) * (S.card : ℝ) ^ (-(L / (12 * ((Δ : ℝ) + 1)))) :=
                mul_le_mul hg_le_t hTpow_le (by positivity) (by positivity)
      · push Not at htype1
        have hL_ge2 : 2 ≤ L := by linarith
        let I : Finset (Fin t.factors.length) := Finset.univ
        let part : Fin t.factors.length → Finset (Fin d) := fun i => t.factors[i].1
        have hsub : ∀ i ∈ I, part i ⊆ S := fun i _ =>
          mem_subset_of_smProdTerm t (List.getElem_mem i.2)
        obtain ⟨hdisj0, hcover⟩ := smProdTerm_part_disj_cover t
        have hdisj : (I : Set (Fin t.factors.length)).PairwiseDisjoint part :=
          hdisj0.subset (Set.subset_univ _)
        have hsmall : ∀ i ∈ I, ((part i).card : ℝ) < Tthr := fun i _ => htype1 i
        have h11 := unifProb_claim11_on hS_ge_2_18 hΔ (by simpa [L] using hL_ge2)
          I part hsub hdisj hcover hsmall
        have hmono : ∀ σ : Fin d → Bool, badTerm idx σ →
            (∑ i ∈ I, (|signSum σ (part i)| : ℝ)) < L / 10 := by
          intro σ hbad
          by_contra hge
          push Not at hge
          apply hbad
          have h1 := relrk_smProdTerm_le_prod_imbalance hk σ t
          have hts1 : (1 : ℝ) ≤ (t.size : ℝ) := by
            exact_mod_cast t.one_le_size_of_nonempty hSne
          have hexp : (2 : ℝ) ^ (-(k : ℝ) * (∑ i : Fin t.factors.length,
              (|signSum σ t.factors[i].1| : ℝ)) / 2) ≤ (2 : ℝ) ^ (-(k : ℝ) * L / 20) := by
            refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
            have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
            have hge' : L / 10 ≤ ∑ i : Fin t.factors.length, (|signSum σ t.factors[i].1| : ℝ) :=
              hge
            nlinarith
          calc
            relrk (symWord k hk S fun j => σ j.1) t.eval
                ≤ (2 : ℝ) ^ (-(k : ℝ) * (∑ i : Fin t.factors.length,
                    (|signSum σ t.factors[i].1| : ℝ)) / 2) := h1
            _ ≤ (2 : ℝ) ^ (-(k : ℝ) * L / 20) := hexp
            _ = 1 * (2 : ℝ) ^ (-(k : ℝ) * L / 20) := (one_mul _).symm
            _ ≤ (t.size : ℝ) * (2 : ℝ) ^ (-(k : ℝ) * L / 20) := by gcongr
        have hts1 : (1 : ℝ) ≤ (t.size : ℝ) := by
          exact_mod_cast t.one_le_size_of_nonempty hSne
        have hpow_le : (S.card : ℝ) ^ (-(L / 12)) ≤
            (S.card : ℝ) ^ (-(L / (12 * ((Δ : ℝ) + 1)))) := by
          refine Real.rpow_le_rpow_of_exponent_le hSge1 ?_
          have hL0 : 0 ≤ L := by dsimp [L]; positivity
          have h12 : L / (12 * ((Δ : ℝ) + 1)) ≤ L / 12 :=
            div_le_div_of_nonneg_left hL0 (by norm_num) (by nlinarith)
          linarith
        calc
          unifProb (badTerm idx)
              ≤ unifProb (fun σ : Fin d → Bool =>
                  (∑ i ∈ I, (|signSum σ (part i)| : ℝ)) < L / 10) := unifProb_mono hmono
          _ ≤ (S.card : ℝ) ^ (-(L / 12)) := h11
          _ = 1 * (S.card : ℝ) ^ (-(L / 12)) := (one_mul _).symm
          _ ≤ (t.size : ℝ) * (S.card : ℝ) ^ (-(L / (12 * ((Δ : ℝ) + 1)))) :=
              mul_le_mul hts1 hpow_le (by positivity) (by positivity)
    have hsz_sum : (∑ idx : Fin ts.length, (ts[idx].size : ℝ)) ≤ (Φ.size : ℝ) := by
      have h1 : (∑ idx : Fin ts.length, ts[idx].size) ≤ Φ.size := by
        rw [← list_map_sum_eq_fin_sum]
        exact hts_size.trans hΨ_size
      exact_mod_cast h1
    have hbad_union : ∀ σ : Fin d → Bool,
        ¬ (relrk (symWord k hk S fun j => σ j.1) Φ.evalComm ≤
          (Φ.size : ℝ) * (2 : ℝ) ^ (-(k : ℝ) * L / 20)) →
        ∃ idx ∈ (Finset.univ : Finset (Fin ts.length)), badTerm idx σ := by
      intro σ hbad
      by_contra hall
      push Not at hall
      apply hbad
      have hsum_rel : relrk (symWord k hk S fun j => σ j.1) Φ.evalComm ≤
          ∑ idx : Fin ts.length, relrk (symWord k hk S fun j => σ j.1) ts[idx].eval := by
        rw [← hΨ_eval, hts_eval, list_map_sum_eq_fin_sum]
        exact relrk_sum_le _ _ _
      have hterm_le : ∀ idx : Fin ts.length,
          relrk (symWord k hk S fun j => σ j.1) ts[idx].eval ≤
            (ts[idx].size : ℝ) * (2 : ℝ) ^ (-(k : ℝ) * L / 20) := fun idx =>
        not_not.mp (hall idx (Finset.mem_univ _))
      calc
        relrk (symWord k hk S fun j => σ j.1) Φ.evalComm
            ≤ ∑ idx : Fin ts.length, relrk (symWord k hk S fun j => σ j.1) ts[idx].eval := hsum_rel
        _ ≤ ∑ idx : Fin ts.length, (ts[idx].size : ℝ) * (2 : ℝ) ^ (-(k : ℝ) * L / 20) :=
            Finset.sum_le_sum fun idx _ => hterm_le idx
        _ = (∑ idx : Fin ts.length, (ts[idx].size : ℝ)) * (2 : ℝ) ^ (-(k : ℝ) * L / 20) :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ (Φ.size : ℝ) * (2 : ℝ) ^ (-(k : ℝ) * L / 20) :=
            mul_le_mul_of_nonneg_right hsz_sum (by positivity)
    calc
      unifProb (fun σ : Fin d → Bool =>
          ¬ (relrk (symWord k hk S fun j => σ j.1) Φ.evalComm ≤
            (Φ.size : ℝ) * (2 : ℝ) ^ (-(k : ℝ) * (S.card : ℝ) ^ (1 / ((Δ + 1 : ℕ) : ℝ)) / 20)))
          ≤ unifProb (fun σ : Fin d → Bool =>
              ∃ idx ∈ (Finset.univ : Finset (Fin ts.length)), badTerm idx σ) := by
            simpa [L] using unifProb_mono hbad_union
      _ ≤ ∑ idx : Fin ts.length, unifProb (badTerm idx) := unifProb_exists_le _ _
      _ ≤ ∑ idx : Fin ts.length,
            (ts[idx].size : ℝ) * (S.card : ℝ) ^ (-(L / (12 * ((Δ : ℝ) + 1)))) :=
          Finset.sum_le_sum fun idx _ => hterm_prob idx
      _ = (∑ idx : Fin ts.length, (ts[idx].size : ℝ)) *
            (S.card : ℝ) ^ (-(L / (12 * ((Δ : ℝ) + 1)))) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (Φ.size : ℝ) * (S.card : ℝ) ^ (-((S.card : ℝ) ^ (1 / ((Δ + 1 : ℕ) : ℝ)) /
            (12 * ((Δ + 1 : ℕ) : ℝ)))) := by
          push_cast
          exact mul_le_mul_of_nonneg_right hsz_sum (by positivity)

lemma loglog_ge_30_imp_ge_4 {d : ℕ}
    (hlog : 30 ≤ Real.logb 2 (Real.logb 2 (d : ℝ))) : 4 ≤ d := by
  by_contra hlt
  have hcases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · simp at hlog; norm_num at hlog
  · simp at hlog; norm_num at hlog
  · have h1 : Real.logb 2 ((2 : ℕ) : ℝ) = 1 := by
      simp [Real.logb_self_eq_one]
    rw [h1, Real.logb_one] at hlog
    norm_num at hlog
  · have hpos : 0 < Real.logb 2 ((3 : ℕ) : ℝ) := by
      simpa using Real.logb_pos (by norm_num) (by norm_num : (1 : ℝ) < 3)
    have hlt2 : Real.logb 2 ((3 : ℕ) : ℝ) < 2 := by
      rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)]; norm_num
    have hlt1 : Real.logb 2 (Real.logb 2 ((3 : ℕ) : ℝ)) < 1 := by
      rw [Real.logb_lt_iff_lt_rpow (by norm_num) hpos, Real.rpow_one]; exact hlt2
    linarith

/-- Lemma 10: For a set-multilinear formula `Φ` of product-depth `≤ Δ`
(`1 ≤ Δ ≤ log₂ d / log₂(log₂ d)`) and leaf size at most `s`, for a uniformly random symmetric word
`w ∈ {k, -k}^d`, `relrk_w(Φ) ≤ s * 2 ^ (-k * d ^ (1 / Δ) / 20)` with probability at least
`1 - s * d ^ (-d ^ (1 / Δ) / (12 * Δ))`. -/
theorem lemma10_relrk_bound {F : Type*} [Field F] {k d Δ s : ℕ} (hk : 1 ≤ k)
    (hlog : 30 ≤ Real.logb 2 (Real.logb 2 (d : ℝ)))
    (hΔ1 : 1 ≤ Δ) (hΔ2 : (Δ : ℝ) ≤ Real.logb 2 (d : ℝ) / Real.logb 2 (Real.logb 2 (d : ℝ)))
    {Φ : AlgFormula F (Fin (2 ^ k) × Fin d)} (hΦ : IsSetMultilinearFormula Φ)
    (hdepth : Φ.prodDepth ≤ Δ) (hs : Φ.size ≤ s) :
    1 - (s : ℝ) * (d : ℝ) ^ (-((d : ℝ) ^ (1 / (Δ : ℝ)) / (12 * (Δ : ℝ)))) ≤
      unifProb (fun σ : Fin d → Bool =>
        relrk (symWord k hk Finset.univ fun j => σ j.1) Φ.evalComm ≤
          (s : ℝ) * (2 : ℝ) ^ (-(k : ℝ) * (d : ℝ) ^ (1 / (Δ : ℝ)) / 20)) := by
  have hd4 : 4 ≤ d := loglog_ge_30_imp_ge_4 hlog
  have h512 : (512 : ℝ) ≤ (d : ℝ) ^ (1 / (Δ : ℝ)) := (depth_regime_bounds hd4 hlog hΔ1 hΔ2).1
  have hbad := lemma10_badProb_on (F := F) hk hΔ1 Finset.univ Φ (by simpa using h512) hΦ hdepth
  simp only [Finset.card_univ, Fintype.card_fin] at hbad
  have hs_le : (Φ.size : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hmono : unifProb (fun σ : Fin d → Bool =>
      ¬ (relrk (symWord k hk Finset.univ fun j => σ j.1) Φ.evalComm ≤
        (s : ℝ) * (2 : ℝ) ^ (-(k : ℝ) * (d : ℝ) ^ (1 / (Δ : ℝ)) / 20))) ≤
      unifProb (fun σ : Fin d → Bool =>
      ¬ (relrk (symWord k hk Finset.univ fun j => σ j.1) Φ.evalComm ≤
        (Φ.size : ℝ) * (2 : ℝ) ^ (-(k : ℝ) * (d : ℝ) ^ (1 / (Δ : ℝ)) / 20))) := by
    refine unifProb_mono fun σ hnot hok => hnot (hok.trans ?_)
    exact mul_le_mul_of_nonneg_right hs_le (by positivity)
  have hcompl := unifProb_compl (fun σ : Fin d → Bool =>
    relrk (symWord k hk Finset.univ fun j => σ j.1) Φ.evalComm ≤
      (s : ℝ) * (2 : ℝ) ^ (-(k : ℝ) * (d : ℝ) ^ (1 / (Δ : ℝ)) / 20))
  have hbad_le : unifProb (fun σ : Fin d → Bool =>
      ¬ (relrk (symWord k hk Finset.univ fun j => σ j.1) Φ.evalComm ≤
        (s : ℝ) * (2 : ℝ) ^ (-(k : ℝ) * (d : ℝ) ^ (1 / (Δ : ℝ)) / 20))) ≤
      (s : ℝ) * (d : ℝ) ^ (-((d : ℝ) ^ (1 / (Δ : ℝ)) / (12 * (Δ : ℝ)))) :=
    hmono.trans (hbad.trans (mul_le_mul_of_nonneg_right hs_le (by positivity)))
  linarith

lemma exists_good_sign_of_prob_lt {d : ℕ} (target : ℤ)
    (htarget : 1 / (2 * Real.sqrt (2 * (d : ℝ) + 1)) ≤
      unifProb (fun σ : Fin d → Bool => signSum σ Finset.univ = target))
    (P : (Fin d → Bool) → Prop)
    (hbad : unifProb (fun σ : Fin d → Bool => ¬ P σ) <
      1 / (2 * Real.sqrt (2 * (d : ℝ) + 1))) :
    ∃ σ : Fin d → Bool, signSum σ Finset.univ = target ∧ P σ := by
  by_contra hall
  push Not at hall
  have hmono : unifProb (fun σ : Fin d → Bool => signSum σ Finset.univ = target) ≤
      unifProb (fun σ : Fin d → Bool => ¬ P σ) :=
    unifProb_mono fun σ hσ => hall σ hσ
  linarith

/-- Theorem 9 (general bijection `e : Fin (2 ^ k) ≃ K`): any set-multilinear formula of
product-depth `≤ Δ` (`1 ≤ Δ ≤ log₂ d / log₂(log₂ d)`) computing `NW_{2^k, d}` has leaf size
(and hence total node size) at least `d ^ (d ^ (1 / Δ) / (24 * Δ))`. -/
theorem theorem9_nw_depth_lower_bound_equiv {F K : Type*} [Field F] [Field K] {k d Δ : ℕ}
    (hk : 1 ≤ k) (e : Fin (2 ^ k) ≃ K) (hd_le : d ≤ 2 ^ k)
    (hlog : 30 ≤ Real.logb 2 (Real.logb 2 (d : ℝ)))
    (hΔ1 : 1 ≤ Δ) (hΔ2 : (Δ : ℝ) ≤ Real.logb 2 (d : ℝ) / Real.logb 2 (Real.logb 2 (d : ℝ)))
    {Φ : AlgFormula F (Fin (2 ^ k) × Fin d)} (hΦ : IsSetMultilinearFormula Φ)
    (hdepth : Φ.prodDepth ≤ Δ) (hcomp : Φ.evalComm = nwPoly (F := F) e hd_le) :
    (d : ℝ) ^ ((d : ℝ) ^ (1 / (Δ : ℝ)) / (24 * (Δ : ℝ))) ≤ (Φ.size : ℝ) := by
  have hd4 : 4 ≤ d := loglog_ge_30_imp_ge_4 hlog
  obtain ⟨h512, hbound2, hbound3⟩ := depth_regime_bounds hd4 hlog hΔ1 hΔ2
  by_contra hlt
  push Not at hlt
  have hbad := lemma10_badProb_on (F := F) hk hΔ1 Finset.univ Φ
    (by simpa using h512) hΦ hdepth
  simp only [Finset.card_univ, Fintype.card_fin] at hbad
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hbad_lt : unifProb (fun σ : Fin d → Bool =>
      ¬ (relrk (symWord k hk Finset.univ fun j => σ j.1) Φ.evalComm ≤
        (Φ.size : ℝ) * (2 : ℝ) ^ (-(k : ℝ) * (d : ℝ) ^ (1 / (Δ : ℝ)) / 20))) <
      1 / (2 * Real.sqrt (2 * (d : ℝ) + 1)) := by
    have hpow_pos : 0 < (d : ℝ) ^ (-((d : ℝ) ^ (1 / (Δ : ℝ)) / (12 * (Δ : ℝ)))) := by positivity
    have hmul : (Φ.size : ℝ) * (d : ℝ) ^ (-((d : ℝ) ^ (1 / (Δ : ℝ)) / (12 * (Δ : ℝ)))) <
        (d : ℝ) ^ ((d : ℝ) ^ (1 / (Δ : ℝ)) / (24 * (Δ : ℝ))) *
          (d : ℝ) ^ (-((d : ℝ) ^ (1 / (Δ : ℝ)) / (12 * (Δ : ℝ)))) :=
      mul_lt_mul_of_pos_right hlt hpow_pos
    have hexp : (d : ℝ) ^ ((d : ℝ) ^ (1 / (Δ : ℝ)) / (24 * (Δ : ℝ))) *
        (d : ℝ) ^ (-((d : ℝ) ^ (1 / (Δ : ℝ)) / (12 * (Δ : ℝ)))) =
        (d : ℝ) ^ (-((d : ℝ) ^ (1 / (Δ : ℝ)) / (24 * (Δ : ℝ)))) := by
      rw [← Real.rpow_add hdpos]; congr 1; ring
    exact (hbad.trans_lt hmul).trans (hexp ▸ hbound2)
  have htarget_prob :
      ∃ target : ℤ,
        (1 / (2 * Real.sqrt (2 * (d : ℝ) + 1)) ≤
          unifProb (fun σ : Fin d → Bool => signSum σ Finset.univ = target)) ∧
        (∀ σ : Fin d → Bool, signSum σ Finset.univ = target →
          (2 : ℝ) ^ (-(k : ℝ) / 2) ≤
            relrk (symWord k hk Finset.univ fun j => σ j.1) Φ.evalComm) := by
    rcases Nat.even_or_odd d with heven | hodd
    · refine ⟨0, ?_, fun σ hσ => ?_⟩
      · have h1 := inv_sqrt_le_unifProb_signSum_eq_zero_even heven
        have h2 : 1 / (2 * Real.sqrt (2 * (d : ℝ) + 1)) ≤ 1 / Real.sqrt (2 * (d : ℝ) + 1) := by
          have hsq : 0 < Real.sqrt (2 * (d : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
          exact one_div_le_one_div_of_le hsq (by linarith)
        exact h2.trans h1
      · have hbal : wordSum (symWord k hk Finset.univ fun j => σ j.1) = 0 := by
          rw [symWord_wordSum_eq_mul_signSum, hσ]; simp
        rw [hcomp, relrk_nwPoly_eq_one hk e hd_le σ hbal]
        rw [← Real.rpow_zero (2 : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
          have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          linarith)
    · refine ⟨1, inv_sqrt_le_unifProb_signSum_eq_one_odd hodd, fun σ hσ => ?_⟩
      rw [hcomp, relrk_nwPoly_of_odd hk e hd_le hodd σ hσ]
  rcases htarget_prob with ⟨target, htarget, hrel_lb⟩
  obtain ⟨σ, hσ, hok⟩ := exists_good_sign_of_prob_lt target htarget _ hbad_lt
  have hchain : (2 : ℝ) ^ (-(k : ℝ) / 2) ≤
      (Φ.size : ℝ) * (2 : ℝ) ^ (-(k : ℝ) * (d : ℝ) ^ (1 / (Δ : ℝ)) / 20) :=
    (hrel_lb σ hσ).trans hok
  have hsz_ge : (2 : ℝ) ^ ((k : ℝ) * ((d : ℝ) ^ (1 / (Δ : ℝ)) / 20 - 1 / 2)) ≤ (Φ.size : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hchain
      (by positivity : 0 ≤ (2 : ℝ) ^ ((k : ℝ) * (d : ℝ) ^ (1 / (Δ : ℝ)) / 20))
    have hL : (2 : ℝ) ^ (-(k : ℝ) / 2) * (2 : ℝ) ^ ((k : ℝ) * (d : ℝ) ^ (1 / (Δ : ℝ)) / 20) =
        (2 : ℝ) ^ ((k : ℝ) * ((d : ℝ) ^ (1 / (Δ : ℝ)) / 20 - 1 / 2)) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
    have hR : (Φ.size : ℝ) * (2 : ℝ) ^ (-(k : ℝ) * (d : ℝ) ^ (1 / (Δ : ℝ)) / 20) *
        (2 : ℝ) ^ ((k : ℝ) * (d : ℝ) ^ (1 / (Δ : ℝ)) / 20) = (Φ.size : ℝ) := by
      rw [mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        show -(k : ℝ) * (d : ℝ) ^ (1 / (Δ : ℝ)) / 20 +
          (k : ℝ) * (d : ℝ) ^ (1 / (Δ : ℝ)) / 20 = 0 by ring,
        Real.rpow_zero, mul_one]
    linarith
  have hd_le_2k : (d : ℝ) ≤ (2 : ℝ) ^ (k : ℝ) := by
    rw [Real.rpow_natCast]; exact_mod_cast hd_le
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h2_ge : (d : ℝ) ^ ((d : ℝ) ^ (1 / (Δ : ℝ)) / (24 * (Δ : ℝ))) <
      (2 : ℝ) ^ ((k : ℝ) * ((d : ℝ) ^ (1 / (Δ : ℝ)) / 20 - 1 / 2)) := by
    have h1 : (d : ℝ) ^ ((d : ℝ) ^ (1 / (Δ : ℝ)) / (24 * (Δ : ℝ))) ≤
        ((2 : ℝ) ^ (k : ℝ)) ^ ((d : ℝ) ^ (1 / (Δ : ℝ)) / (24 * (Δ : ℝ))) :=
      Real.rpow_le_rpow hdpos.le hd_le_2k (by positivity)
    have h2 : ((2 : ℝ) ^ (k : ℝ)) ^ ((d : ℝ) ^ (1 / (Δ : ℝ)) / (24 * (Δ : ℝ))) =
        (2 : ℝ) ^ ((k : ℝ) * ((d : ℝ) ^ (1 / (Δ : ℝ)) / (24 * (Δ : ℝ)))) := by
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have h3 : (2 : ℝ) ^ ((k : ℝ) * ((d : ℝ) ^ (1 / (Δ : ℝ)) / (24 * (Δ : ℝ)))) <
        (2 : ℝ) ^ ((k : ℝ) * ((d : ℝ) ^ (1 / (Δ : ℝ)) / 20 - 1 / 2)) := by
      refine Real.rpow_lt_rpow_of_exponent_lt (by norm_num) ?_
      exact mul_lt_mul_of_pos_left hbound3 (by linarith)
    exact (h1.trans_eq h2).trans_lt h3
  linarith

/-- Theorem 9 (canonical `nwPolyTwoPow`): any set-multilinear formula of product-depth `≤ Δ`
(`1 ≤ Δ ≤ log₂ d / log₂(log₂ d)`) computing `NW_{2^k, d}` has leaf size at least
`d ^ (d ^ (1 / Δ) / (24 * Δ))`. -/
theorem theorem9_nw_depth_lower_bound {F : Type*} [Field F] {k d Δ : ℕ} (hk : 1 ≤ k)
    (hd_le : d ≤ 2 ^ k) (hlog : 30 ≤ Real.logb 2 (Real.logb 2 (d : ℝ)))
    (hΔ1 : 1 ≤ Δ) (hΔ2 : (Δ : ℝ) ≤ Real.logb 2 (d : ℝ) / Real.logb 2 (Real.logb 2 (d : ℝ)))
    {Φ : AlgFormula F (Fin (2 ^ k) × Fin d)} (hΦ : IsSetMultilinearFormula Φ)
    (hdepth : Φ.prodDepth ≤ Δ) (hcomp : Φ.evalComm = nwPolyTwoPow F k d hk hd_le) :
    (d : ℝ) ^ ((d : ℝ) ^ (1 / (Δ : ℝ)) / (24 * (Δ : ℝ))) ≤ (Φ.size : ℝ) :=
  theorem9_nw_depth_lower_bound_equiv hk (galoisEquiv k hk) hd_le hlog hΔ1 hΔ2 hΦ hdepth hcomp

end BoundedDepthLowerBounds

end Papers.lipics_ccc_2022_38
