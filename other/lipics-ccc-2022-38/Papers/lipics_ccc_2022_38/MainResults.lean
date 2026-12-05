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
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Papers.lipics_ccc_2022_38.BoundedDepth
import Papers.lipics_ccc_2022_38.FormulaStructure
import Papers.lipics_ccc_2022_38.ProbBounds
import Papers.lipics_ccc_2022_38.RelativeRank

/-!
# Main Lower Bounds (Lemma 14, Theorem 12, Theorem 1, Theorem 3) and Non-Vacuity Witnesses

This module proves the unbounded-depth lower bounds (Lemma 14 and Theorem 12) and the general
`N = n^2` lower bounds (Theorem 1 and Theorem 3) of Kush and Saraf (LIPIcs CCC 2022) under
standard Lean axioms, together with unconditional non-vacuity witnesses showing that the theorem
hypotheses are jointly inhabited.
-/

public section

namespace Papers.lipics_ccc_2022_38

open PaperLib
open scoped BigOperators

section UnboundedDepthLowerBounds

private theorem list_map_sum_eq_fin_sum_mr {α β : Type*} [AddCommMonoid β]
    (l : List α) (f : α → β) : (l.map f).sum = ∑ i : Fin l.length, f l[i] := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Fin.sum_univ_succ, ih]
    rfl

private theorem prod_le_prod_of_nonneg_mr {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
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

private theorem unifProb_claim15_on {d ℓ : ℕ} {S : Finset (Fin d)}
    (hd : 2 ^ 50 ≤ S.card) (hℓ : 1 ≤ ℓ)
    (T : Fin ℓ → Finset (Fin d))
    (hsub : ∀ j : Fin ℓ, T j ⊆ S)
    (hdisj : Set.PairwiseDisjoint Set.univ T)
    (hlo : ∀ j : Fin ℓ, (1 / 3 : ℝ) ^ (j.1 + 1) * (S.card : ℝ) ≤ ((T j).card : ℝ))
    (hlast : (T ⟨ℓ - 1, by omega⟩).card = 1) :
    unifProb (fun σ : Fin d → Bool =>
      (∑ j : Fin ℓ, (|signSum σ (T j)| : ℝ)) < Real.logb 2 (S.card : ℝ) / 10) ≤
    (S.card : ℝ) ^ (-(Real.logb 2 (S.card : ℝ) / 60)) := by
  classical
  let eS : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let emb : Fin S.card ↪ Fin d := ⟨fun a => (eS a).1, fun a b h => eS.injective (Subtype.ext h)⟩
  have hemb : ∀ a, emb a = (eS a).1 := fun _ => rfl
  let T' : Fin ℓ → Finset (Fin S.card) := fun j => Finset.univ.filter fun a => emb a ∈ T j
  have hT'_card : ∀ j : Fin ℓ, (T' j).card = (T j).card := by
    intro j
    refine Finset.card_bij (fun a _ => emb a) ?_ (fun _ _ _ _ h => emb.injective h) ?_
    · intro a ha; exact (Finset.mem_filter.mp ha).2
    · intro x hx
      refine ⟨eS.symm ⟨x, hsub j hx⟩, ?_, ?_⟩
      · simp only [T', Finset.mem_filter, Finset.mem_univ, true_and, hemb, eS.apply_symm_apply]
        exact hx
      · rw [hemb, eS.apply_symm_apply]
  have hT'_disj : Set.PairwiseDisjoint Set.univ T' := by
    intro i _ j _ hij
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro a hai haj
    exact Finset.disjoint_left.mp (hdisj (Set.mem_univ i) (Set.mem_univ j) hij)
      (Finset.mem_filter.mp hai).2 (Finset.mem_filter.mp haj).2
  have hT'_lo : ∀ j : Fin ℓ, (1 / 3 : ℝ) ^ (j.1 + 1) * (S.card : ℝ) ≤ ((T' j).card : ℝ) := by
    intro j; rw [hT'_card j]; exact hlo j
  have hT'_last : (T' ⟨ℓ - 1, by omega⟩).card = 1 := by
    rw [hT'_card]; exact hlast
  have hsign_eq : ∀ σ : Fin d → Bool, ∀ j : Fin ℓ,
      signSum σ (T j) = signSum (fun a => σ (emb a)) (T' j) := by
    intro σ j
    have hs1 : signSum σ (T j) = ∑ x ∈ T j, signVal (σ x) := rfl
    have hs2 : signSum (fun a => σ (emb a)) (T' j) = ∑ a ∈ T' j, signVal (σ (emb a)) := rfl
    rw [hs1, hs2]
    refine Finset.sum_bij (fun x hx => eS.symm ⟨x, hsub j hx⟩) ?_ ?_ ?_ ?_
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
        (∑ j : Fin ℓ, (|signSum σ (T j)| : ℝ)) < Real.logb 2 (S.card : ℝ) / 10) =
      unifProb (fun τ : Fin S.card → Bool =>
        (∑ j : Fin ℓ, (|signSum τ (T' j)| : ℝ)) < Real.logb 2 (S.card : ℝ) / 10) := by
    rw [← unifProb_comp_emb emb (fun τ : Fin S.card → Bool =>
      (∑ j : Fin ℓ, (|signSum τ (T' j)| : ℝ)) < Real.logb 2 (S.card : ℝ) / 10)]
    congr 1
    ext σ
    have hsum : (∑ j : Fin ℓ, (|signSum σ (T j)| : ℝ)) =
        ∑ j : Fin ℓ, (|signSum (fun a => σ (emb a)) (T' j)| : ℝ) :=
      Finset.sum_congr rfl fun j _ => by rw [hsign_eq σ j]
    rw [hsum]
  rw [hprob_eq]
  exact claim15_prob_bound hd hℓ T' hT'_disj hT'_lo hT'_last

/-- Lemma 14: For an unbounded-depth set-multilinear formula `Φ` of leaf size at most `s`
(`d ≥ 2 ^ 50`), for a uniformly random symmetric word `w ∈ {k, -k}^d`,
`relrk_w(Φ) ≤ s * 2 ^ (-k * log₂ d / 20)` with probability at least `1 - s * d ^ (-log₂ d / 60)`. -/
theorem lemma14_relrk_bound {F : Type*} [Field F] {k d s : ℕ} (hk : 1 ≤ k) (hd : 2 ^ 50 ≤ d)
    {Φ : AlgFormula F (Fin (2 ^ k) × Fin d)} (hΦ : IsSetMultilinearFormula Φ)
    (hs : Φ.size ≤ s) :
    1 - (s : ℝ) * (d : ℝ) ^ (-(Real.logb 2 (d : ℝ) / 60)) ≤
      unifProb (fun σ : Fin d → Bool =>
        relrk (symWord k hk Finset.univ fun j => σ j.1) Φ.evalComm ≤
          (s : ℝ) * (2 : ℝ) ^ (-(k : ℝ) * Real.logb 2 (d : ℝ) / 20)) := by
  have hd3 : 3 ≤ (Finset.univ : Finset (Fin d)).card := by
    simp only [Finset.card_univ, Fintype.card_fin]
    have : 3 ≤ 2 ^ 50 := by norm_num
    omega
  rcases lemma13_product_lemma hd3 hΦ with ⟨ts, hts_len, hts_eval⟩
  let badTerm : Fin ts.length → (Fin d → Bool) → Prop := fun idx σ =>
    ¬ (relrk (symWord k hk Finset.univ fun j => σ j.1)
        (∏ j : Fin ts[idx].len, ts[idx].factor j) ≤
      (2 : ℝ) ^ (-(k : ℝ) * Real.logb 2 (d : ℝ) / 20))
  have hterm_prob : ∀ idx : Fin ts.length,
      unifProb (badTerm idx) ≤ (d : ℝ) ^ (-(Real.logb 2 (d : ℝ) / 60)) := by
    intro idx
    let t := ts[idx]
    have h15 : unifProb (fun σ : Fin d → Bool =>
        (∑ j : Fin t.len, (|signSum σ (t.part j)| : ℝ)) < Real.logb 2 (d : ℝ) / 10) ≤
        (d : ℝ) ^ (-(Real.logb 2 (d : ℝ) / 60)) := by
      simpa only [Finset.card_univ, Fintype.card_fin] using
        unifProb_claim15_on (S := (Finset.univ : Finset (Fin d)))
          (by simpa using hd) t.len_pos t.part (fun _ => Finset.subset_univ _) t.disj
          (by simpa using t.card_ge) t.last_card
    have hmono : ∀ σ : Fin d → Bool, badTerm idx σ →
        (∑ j : Fin t.len, (|signSum σ (t.part j)| : ℝ)) < Real.logb 2 (d : ℝ) / 10 := by
      intro σ hbad
      by_contra hge
      push Not at hge
      apply hbad
      have hmul := relrk_prod_fin (symWord k hk Finset.univ fun j => σ j.1) t.part
        t.disj t.cover t.factor t.sm
      have hfac : ∀ j : Fin t.len,
          relrk (restrictWord (symWord k hk Finset.univ fun j => σ j.1)
            (t.cover ▸ Finset.subset_biUnion_of_mem t.part (Finset.mem_univ j)))
            (t.factor j) ≤
          (2 : ℝ) ^ (-(k : ℝ) * (|signSum σ (t.part j)| : ℝ) / 2) := by
        intro j
        rw [relrk_restrictWord_symWord_eq]
        refine (relrk_le_imbalance _ _).trans_eq ?_
        rw [symWord_wordSum_eq_mul_signSum, abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
        congr 1; ring
      have hprod_imb :
          (∏ j : Fin t.len,
            relrk (restrictWord (symWord k hk Finset.univ fun j => σ j.1)
              (t.cover ▸ Finset.subset_biUnion_of_mem t.part (Finset.mem_univ j)))
              (t.factor j)) ≤
          ∏ j : Fin t.len, (2 : ℝ) ^ (-(k : ℝ) * (|signSum σ (t.part j)| : ℝ) / 2) :=
        prod_le_prod_of_nonneg_mr Finset.univ _ _ (fun _ _ => relrk_nonneg _ _)
          (fun j _ => hfac j)
      have hpow_sum :
          (∏ j : Fin t.len, (2 : ℝ) ^ (-(k : ℝ) * (|signSum σ (t.part j)| : ℝ) / 2)) =
          (2 : ℝ) ^ (-(k : ℝ) * (∑ j : Fin t.len, (|signSum σ (t.part j)| : ℝ)) / 2) := by
        rw [← Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2)]
        congr 1
        simp only [div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum]
      have hexp : (2 : ℝ) ^ (-(k : ℝ) * (∑ j : Fin t.len, (|signSum σ (t.part j)| : ℝ)) / 2) ≤
          (2 : ℝ) ^ (-(k : ℝ) * Real.logb 2 (d : ℝ) / 20) := by
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        nlinarith
      exact hmul ▸ (hprod_imb.trans (hpow_sum ▸ hexp))
    simpa [t] using (unifProb_mono hmono).trans h15
  have hbad_union : ∀ σ : Fin d → Bool,
      ¬ (relrk (symWord k hk Finset.univ fun j => σ j.1) Φ.evalComm ≤
        (s : ℝ) * (2 : ℝ) ^ (-(k : ℝ) * Real.logb 2 (d : ℝ) / 20)) →
      ∃ idx ∈ (Finset.univ : Finset (Fin ts.length)), badTerm idx σ := by
    intro σ hbad
    by_contra hall
    push Not at hall
    apply hbad
    have hsum_rel : relrk (symWord k hk Finset.univ fun j => σ j.1) Φ.evalComm ≤
        ∑ idx : Fin ts.length,
          relrk (symWord k hk Finset.univ fun j => σ j.1)
            (∏ j : Fin ts[idx].len, ts[idx].factor j) := by
      rw [hts_eval, list_map_sum_eq_fin_sum_mr]
      exact relrk_sum_le _ _ _
    have hts_le_s : (ts.length : ℝ) ≤ (s : ℝ) := by
      exact_mod_cast hts_len.trans hs
    have hterm_le : ∀ idx : Fin ts.length,
        relrk (symWord k hk Finset.univ fun j => σ j.1)
          (∏ j : Fin ts[idx].len, ts[idx].factor j) ≤
          (2 : ℝ) ^ (-(k : ℝ) * Real.logb 2 (d : ℝ) / 20) := fun idx =>
      not_not.mp (hall idx (Finset.mem_univ _))
    calc
      relrk (symWord k hk Finset.univ fun j => σ j.1) Φ.evalComm
          ≤ ∑ idx : Fin ts.length,
              relrk (symWord k hk Finset.univ fun j => σ j.1)
                (∏ j : Fin ts[idx].len, ts[idx].factor j) := hsum_rel
      _ ≤ ∑ _idx : Fin ts.length, (2 : ℝ) ^ (-(k : ℝ) * Real.logb 2 (d : ℝ) / 20) :=
          Finset.sum_le_sum fun idx _ => hterm_le idx
      _ = (ts.length : ℝ) * (2 : ℝ) ^ (-(k : ℝ) * Real.logb 2 (d : ℝ) / 20) := by simp
      _ ≤ (s : ℝ) * (2 : ℝ) ^ (-(k : ℝ) * Real.logb 2 (d : ℝ) / 20) :=
          mul_le_mul_of_nonneg_right hts_le_s (by positivity)
  have hbad_le : unifProb (fun σ : Fin d → Bool =>
      ¬ (relrk (symWord k hk Finset.univ fun j => σ j.1) Φ.evalComm ≤
        (s : ℝ) * (2 : ℝ) ^ (-(k : ℝ) * Real.logb 2 (d : ℝ) / 20))) ≤
      (s : ℝ) * (d : ℝ) ^ (-(Real.logb 2 (d : ℝ) / 60)) := by
    have hts_le_s : (ts.length : ℝ) ≤ (s : ℝ) := by exact_mod_cast hts_len.trans hs
    calc
      unifProb (fun σ : Fin d → Bool =>
          ¬ (relrk (symWord k hk Finset.univ fun j => σ j.1) Φ.evalComm ≤
            (s : ℝ) * (2 : ℝ) ^ (-(k : ℝ) * Real.logb 2 (d : ℝ) / 20)))
          ≤ unifProb (fun σ : Fin d → Bool =>
              ∃ idx ∈ (Finset.univ : Finset (Fin ts.length)), badTerm idx σ) :=
            unifProb_mono hbad_union
      _ ≤ ∑ idx : Fin ts.length, unifProb (badTerm idx) := unifProb_exists_le _ _
      _ ≤ ∑ _idx : Fin ts.length, (d : ℝ) ^ (-(Real.logb 2 (d : ℝ) / 60)) :=
          Finset.sum_le_sum fun idx _ => hterm_prob idx
      _ = (ts.length : ℝ) * (d : ℝ) ^ (-(Real.logb 2 (d : ℝ) / 60)) := by simp
      _ ≤ (s : ℝ) * (d : ℝ) ^ (-(Real.logb 2 (d : ℝ) / 60)) :=
          mul_le_mul_of_nonneg_right hts_le_s (by positivity)
  have hcompl := unifProb_compl (fun σ : Fin d → Bool =>
    relrk (symWord k hk Finset.univ fun j => σ j.1) Φ.evalComm ≤
      (s : ℝ) * (2 : ℝ) ^ (-(k : ℝ) * Real.logb 2 (d : ℝ) / 20))
  linarith

/-- Theorem 12 (general bijection `e : Fin (2 ^ k) ≃ K`): any set-multilinear formula
computing `NW_{2^k, d}` (`d ≥ 2 ^ 120`) has leaf size at least `d ^ (log₂ d / 120)`. -/
theorem theorem12_nw_unbounded_lower_bound_equiv {F K : Type*} [Field F] [Field K] {k d : ℕ}
    (hk : 1 ≤ k) (e : Fin (2 ^ k) ≃ K) (hd_le : d ≤ 2 ^ k) (hd : 2 ^ 120 ≤ d)
    {Φ : AlgFormula F (Fin (2 ^ k) × Fin d)} (hΦ : IsSetMultilinearFormula Φ)
    (hcomp : Φ.evalComm = nwPoly (F := F) e hd_le) :
    (d : ℝ) ^ (Real.logb 2 (d : ℝ) / 120) ≤ (Φ.size : ℝ) := by
  have hd50 : 2 ^ 50 ≤ d := (by norm_num : 2 ^ 50 ≤ 2 ^ 120).trans hd
  obtain ⟨hbound1, hbound2⟩ := unbounded_regime_bounds hd
  by_contra hlt
  push Not at hlt
  have h14 := lemma14_relrk_bound hk hd50 hΦ (le_refl Φ.size)
  have hcompl := unifProb_compl (fun σ : Fin d → Bool =>
    relrk (symWord k hk Finset.univ fun j => σ j.1) Φ.evalComm ≤
      (Φ.size : ℝ) * (2 : ℝ) ^ (-(k : ℝ) * Real.logb 2 (d : ℝ) / 20))
  have hbad : unifProb (fun σ : Fin d → Bool =>
      ¬ (relrk (symWord k hk Finset.univ fun j => σ j.1) Φ.evalComm ≤
        (Φ.size : ℝ) * (2 : ℝ) ^ (-(k : ℝ) * Real.logb 2 (d : ℝ) / 20))) ≤
      (Φ.size : ℝ) * (d : ℝ) ^ (-(Real.logb 2 (d : ℝ) / 60)) := by linarith
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hbad_lt : unifProb (fun σ : Fin d → Bool =>
      ¬ (relrk (symWord k hk Finset.univ fun j => σ j.1) Φ.evalComm ≤
        (Φ.size : ℝ) * (2 : ℝ) ^ (-(k : ℝ) * Real.logb 2 (d : ℝ) / 20))) <
      1 / (2 * Real.sqrt (2 * (d : ℝ) + 1)) := by
    have hpow_pos : 0 < (d : ℝ) ^ (-(Real.logb 2 (d : ℝ) / 60)) := by positivity
    have hmul : (Φ.size : ℝ) * (d : ℝ) ^ (-(Real.logb 2 (d : ℝ) / 60)) <
        (d : ℝ) ^ (Real.logb 2 (d : ℝ) / 120) * (d : ℝ) ^ (-(Real.logb 2 (d : ℝ) / 60)) :=
      mul_lt_mul_of_pos_right hlt hpow_pos
    have hexp : (d : ℝ) ^ (Real.logb 2 (d : ℝ) / 120) *
        (d : ℝ) ^ (-(Real.logb 2 (d : ℝ) / 60)) =
        (d : ℝ) ^ (-(Real.logb 2 (d : ℝ) / 120)) := by
      rw [← Real.rpow_add hdpos]; congr 1; ring
    exact (hbad.trans_lt hmul).trans (hexp ▸ hbound1)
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
      (Φ.size : ℝ) * (2 : ℝ) ^ (-(k : ℝ) * Real.logb 2 (d : ℝ) / 20) :=
    (hrel_lb σ hσ).trans hok
  have hsz_ge : (2 : ℝ) ^ ((k : ℝ) * (Real.logb 2 (d : ℝ) / 20 - 1 / 2)) ≤ (Φ.size : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hchain
      (by positivity : 0 ≤ (2 : ℝ) ^ ((k : ℝ) * Real.logb 2 (d : ℝ) / 20))
    have hL : (2 : ℝ) ^ (-(k : ℝ) / 2) * (2 : ℝ) ^ ((k : ℝ) * Real.logb 2 (d : ℝ) / 20) =
        (2 : ℝ) ^ ((k : ℝ) * (Real.logb 2 (d : ℝ) / 20 - 1 / 2)) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
    have hR : (Φ.size : ℝ) * (2 : ℝ) ^ (-(k : ℝ) * Real.logb 2 (d : ℝ) / 20) *
        (2 : ℝ) ^ ((k : ℝ) * Real.logb 2 (d : ℝ) / 20) = (Φ.size : ℝ) := by
      rw [mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        show -(k : ℝ) * Real.logb 2 (d : ℝ) / 20 +
          (k : ℝ) * Real.logb 2 (d : ℝ) / 20 = 0 by ring,
        Real.rpow_zero, mul_one]
    linarith
  have hd_le_2k : (d : ℝ) ≤ (2 : ℝ) ^ (k : ℝ) := by
    rw [Real.rpow_natCast]; exact_mod_cast hd_le
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h2_ge : (d : ℝ) ^ (Real.logb 2 (d : ℝ) / 120) <
      (2 : ℝ) ^ ((k : ℝ) * (Real.logb 2 (d : ℝ) / 20 - 1 / 2)) := by
    have hlog_nonneg : 0 ≤ Real.logb 2 (d : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ d))
    have h1 : (d : ℝ) ^ (Real.logb 2 (d : ℝ) / 120) ≤
        ((2 : ℝ) ^ (k : ℝ)) ^ (Real.logb 2 (d : ℝ) / 120) :=
      Real.rpow_le_rpow hdpos.le hd_le_2k (div_nonneg hlog_nonneg (by norm_num))
    have h2 : ((2 : ℝ) ^ (k : ℝ)) ^ (Real.logb 2 (d : ℝ) / 120) =
        (2 : ℝ) ^ ((k : ℝ) * (Real.logb 2 (d : ℝ) / 120)) := by
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have h3 : (2 : ℝ) ^ ((k : ℝ) * (Real.logb 2 (d : ℝ) / 120)) <
        (2 : ℝ) ^ ((k : ℝ) * (Real.logb 2 (d : ℝ) / 20 - 1 / 2)) := by
      refine Real.rpow_lt_rpow_of_exponent_lt (by norm_num) ?_
      exact mul_lt_mul_of_pos_left hbound2 (by linarith)
    exact (h1.trans_eq h2).trans_lt h3
  linarith

/-- Theorem 12 (canonical `nwPolyTwoPow`): any set-multilinear formula computing `NW_{2^k, d}`
(`d ≥ 2 ^ 120`) has leaf size at least `d ^ (log₂ d / 120)`. -/
theorem theorem12_nw_unbounded_lower_bound {F : Type*} [Field F] {k d : ℕ} (hk : 1 ≤ k)
    (hd_le : d ≤ 2 ^ k) (hd : 2 ^ 120 ≤ d)
    {Φ : AlgFormula F (Fin (2 ^ k) × Fin d)} (hΦ : IsSetMultilinearFormula Φ)
    (hcomp : Φ.evalComm = nwPolyTwoPow F k d hk hd_le) :
    (d : ℝ) ^ (Real.logb 2 (d : ℝ) / 120) ≤ (Φ.size : ℝ) :=
  theorem12_nw_unbounded_lower_bound_equiv hk (galoisEquiv k hk) hd_le hd hΦ hcomp

end UnboundedDepthLowerBounds

section Theorems1And3

/-- Explicit hard set-multilinear polynomial `P_N` over `N = n^2` variables (`Fin n × Fin n`)
of degree `d = n`: for `n ≥ 2`, `hardPoly F n` embeds `NW_{2^k, 2^k}` (`k = Nat.log 2 n`,
`m = 2^k`) on the first `m` coordinates and pads the remaining coordinates `j ≥
  m` with `x_{0, j}`. -/
noncomputable def hardPoly (F : Type*) [CommSemiring F] (n : ℕ) :
    MvPolynomial (Fin n × Fin n) F :=
  if hn : 2 ≤ n then
    let k := Nat.log 2 n
    let m := 2 ^ k
    have hk : 1 ≤ k := Nat.log_pos (by decide) hn
    have hm_le : m ≤ n := Nat.pow_log_le_self 2 (by omega)
    let embed : Fin m × Fin m → Fin n × Fin n :=
      fun p => (⟨p.1.1, lt_of_lt_of_le p.1.2 hm_le⟩, ⟨p.2.1, lt_of_lt_of_le p.2.2 hm_le⟩)
    let tailProd : MvPolynomial (Fin n × Fin n) F :=
      ∏ j ∈ Finset.univ.filter (fun j : Fin n => m ≤ j.1), MvPolynomial.X (⟨0, by omega⟩, j)
    MvPolynomial.rename embed (nwPolyTwoPow F k m hk le_rfl) * tailProd
  else 0

private lemma isSetMultilinear_rename_embed {F : Type*} [CommSemiring F] {m n : ℕ}
    (hm : m ≤ n) {P : MvPolynomial (Fin m × Fin m) F}
    (hP : IsSetMultilinear Finset.univ P) :
    IsSetMultilinear (Finset.univ.filter fun j : Fin n => j.1 < m)
      (MvPolynomial.rename (fun p : Fin m × Fin m =>
        (⟨p.1.1, lt_of_lt_of_le p.1.2 hm⟩, ⟨p.2.1, lt_of_lt_of_le p.2.2 hm⟩)) P) := by
  let embed : Fin m × Fin m → Fin n × Fin n :=
    fun p => (⟨p.1.1, lt_of_lt_of_le p.1.2 hm⟩, ⟨p.2.1, lt_of_lt_of_le p.2.2 hm⟩)
  rw [P.as_sum]
  change IsSetMultilinear _ (MvPolynomial.rename embed _)
  rw [map_sum]
  refine isSetMultilinear_sum _ _ fun d_exp hd => ?_
  rcases exists_smMonomial_of_mem_support hP hd with ⟨a, rfl⟩
  have hmon : MvPolynomial.monomial (smMonomial Finset.univ a)
      (P.coeff (smMonomial Finset.univ a)) =
      P.coeff (smMonomial Finset.univ a) • ∏ j : (Finset.univ : Finset (Fin m)),
        MvPolynomial.X (a j, j.1) := by
    rw [prod_X_eq_monomial_smMonomial, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hmon, map_smul]
  refine isSetMultilinear_smul _ ?_
  rw [map_prod]
  simp only [MvPolynomial.rename_X, embed]
  let S₁ := Finset.univ.filter fun j : Fin n => j.1 < m
  have hprod : (∏ j : (Finset.univ : Finset (Fin m)),
      MvPolynomial.X (R := F) (⟨(a j).1, lt_of_lt_of_le (a j).2 hm⟩,
        ⟨j.1.1, lt_of_lt_of_le j.1.2 hm⟩)) =
      MvPolynomial.monomial (smMonomial S₁ fun j : S₁ =>
        ⟨(a ⟨⟨j.1.1, (Finset.mem_filter.mp j.2).2⟩, Finset.mem_univ _⟩).1,
          lt_of_lt_of_le (a _).2 hm⟩) 1 := by
    rw [← prod_X_eq_monomial_smMonomial]
    refine Finset.prod_bij (fun (j : (Finset.univ : Finset (Fin m))) _ =>
      (⟨⟨j.1.1, lt_of_lt_of_le j.1.2 hm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.1.2⟩⟩ : S₁))
      (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => Subtype.ext (Fin.ext (congrArg (fun x : S₁ => x.1.1) h)))
      (fun k _ => ⟨⟨⟨k.1.1, (Finset.mem_filter.mp k.2).2⟩, Finset.mem_univ _⟩,
        Finset.mem_univ _, by ext; rfl⟩)
      (fun j _ => by rfl)
  rw [hprod]
  exact isSetMultilinear_monomial_smMonomial _ _ _

/-- `hardPoly F n` is set-multilinear with respect to `(X_1, ..., X_n)` for `n ≥ 2`. -/
theorem isSetMultilinear_hardPoly {F : Type*} [CommSemiring F] {n : ℕ} (hn : 2 ≤ n) :
    IsSetMultilinear Finset.univ (hardPoly F n) := by
  unfold hardPoly
  split_ifs
  let k := Nat.log 2 n
  let m := 2 ^ k
  have hk : 1 ≤ k := Nat.log_pos (by decide) hn
  have hm_le : m ≤ n := Nat.pow_log_le_self 2 (by omega)
  let S₁ := Finset.univ.filter fun j : Fin n => j.1 < m
  let S₂ := Finset.univ.filter fun j : Fin n => m ≤ j.1
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    have h1 := (Finset.mem_filter.mp hj1).2
    have h2 := (Finset.mem_filter.mp hj2).2
    omega
  have hunion : S₁ ∪ S₂ = Finset.univ := by
    ext j
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, S₁, S₂]
    omega
  have h1 : IsSetMultilinear S₁ _ :=
    isSetMultilinear_rename_embed hm_le (isSetMultilinear_nwPolyTwoPow F k m hk le_rfl)
  have h2 : IsSetMultilinear S₂
      (∏ j ∈ S₂, MvPolynomial.X (R := F) ((⟨0, by omega⟩ : Fin n), j)) := by
    have hprod : (∏ j ∈ S₂, MvPolynomial.X (R := F) ((⟨0, by omega⟩ : Fin n), j)) =
        MvPolynomial.monomial (smMonomial S₂ fun _ => (⟨0, by omega⟩ : Fin n)) 1 := by
      rw [← prod_X_eq_monomial_smMonomial]
      exact (Finset.prod_coe_sort S₂ _).symm
    rw [hprod]
    exact isSetMultilinear_monomial_smMonomial _ _ _
  have h12 := isSetMultilinear_mul hdisj h1 h2
  rwa [hunion] at h12

private lemma eval₂_restrict_hardPoly {F : Type*} [CommSemiring F] {n : ℕ} (hn : 2 ≤ n) :
    MvPolynomial.eval₂ MvPolynomial.C
      (fun p : Fin n × Fin n =>
        if h1 : p.1.1 < 2 ^ Nat.log 2 n then
          if h2 : p.2.1 < 2 ^ Nat.log 2 n then
            MvPolynomial.X (⟨p.1.1, h1⟩, ⟨p.2.1, h2⟩)
          else if p.1.1 = 0 then 1 else 0
        else 0)
      (hardPoly F n) =
      nwPolyTwoPow F (Nat.log 2 n) (2 ^ Nat.log 2 n) (Nat.log_pos (by decide) hn) le_rfl := by
  let k := Nat.log 2 n
  let m := 2 ^ k
  have hk : 1 ≤ k := Nat.log_pos (by decide) hn
  have hm_le : m ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hm_pos : 0 < m := Nat.pow_pos (by norm_num)
  let v : Fin n × Fin n → MvPolynomial (Fin m × Fin m) F := fun p =>
    if h1 : p.1.1 < m then
      if h2 : p.2.1 < m then MvPolynomial.X (⟨p.1.1, h1⟩, ⟨p.2.1, h2⟩)
      else if p.1.1 = 0 then 1 else 0
    else 0
  let embed : Fin m × Fin m → Fin n × Fin n :=
    fun p => (⟨p.1.1, lt_of_lt_of_le p.1.2 hm_le⟩, ⟨p.2.1, lt_of_lt_of_le p.2.2 hm_le⟩)
  change MvPolynomial.eval₂Hom MvPolynomial.C v (hardPoly F n) = nwPolyTwoPow F k m hk le_rfl
  unfold hardPoly
  split_ifs
  rw [map_mul]
  have hleft : MvPolynomial.eval₂Hom MvPolynomial.C v
      (MvPolynomial.rename embed (nwPolyTwoPow F k m hk le_rfl)) =
      nwPolyTwoPow F k m hk le_rfl := by
    rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_rename]
    have hv : v ∘ embed = fun p : Fin m × Fin m => MvPolynomial.X p := by
      ext p; simp [v, embed, p.1.2, p.2.2]
    rw [hv]
    simp
  have hright : MvPolynomial.eval₂Hom MvPolynomial.C v
      (∏ j ∈ Finset.univ.filter (fun j : Fin n => m ≤ j.1),
        MvPolynomial.X (⟨0, by omega⟩, j)) = 1 := by
    rw [map_prod]
    refine Finset.prod_eq_one fun j hj => ?_
    have hj_ge : m ≤ j.1 := (Finset.mem_filter.mp hj).2
    have hnot : ¬ j.1 < m := by omega
    simp [v, hm_pos, hnot]
  rw [hleft, hright, mul_one]

private lemma two_pow_log_bounds {n : ℕ} (hn : 2 ≤ n) :
    1 ≤ Nat.log 2 n ∧ 2 ^ Nat.log 2 n ≤ n ∧ (n : ℝ) / 2 < ((2 ^ Nat.log 2 n : ℕ) : ℝ) := by
  refine ⟨Nat.log_pos (by decide) hn, Nat.pow_log_le_self 2 (by omega), ?_⟩
  have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by decide) n
  have hltR : (n : ℝ) < (2 : ℝ) * ((2 ^ Nat.log 2 n : ℕ) : ℝ) := by
    exact_mod_cast (by simpa [pow_succ'] using hlt : n < 2 * 2 ^ Nat.log 2 n)
  linarith

private lemma ge_eight_of_loglog_half_ge_30 {n : ℕ}
    (hlog : 30 ≤ Real.logb 2 (Real.logb 2 ((n : ℝ) / 2))) : 8 ≤ n := by
  by_contra hlt
  have hcases : n = 0 ∨ n = 1 ∨ (2 ≤ n ∧ n ≤ 7) := by omega
  rcases hcases with rfl | rfl | ⟨hn2, hn7⟩
  · simp at hlog; norm_num at hlog
  · have hhalf : Real.logb 2 ((1 : ℝ) / 2) = -1 := by
      rw [one_div, Real.logb_inv, Real.logb_self_eq_one (by norm_num)]
    have hneg1 : Real.logb 2 (-1 : ℝ) = 0 := by
      simp [Real.logb]
    rw [Nat.cast_one, hhalf, hneg1] at hlog
    linarith
  · have hge1 : (1 : ℝ) ≤ (n : ℝ) / 2 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      linarith
    have hlt4 : (n : ℝ) / 2 < 4 := by
      have : (n : ℝ) ≤ 7 := by exact_mod_cast hn7
      linarith
    have hlog_nonneg : 0 ≤ Real.logb 2 ((n : ℝ) / 2) := Real.logb_nonneg (by norm_num) hge1
    have hlog_lt2 : Real.logb 2 ((n : ℝ) / 2) < 2 := by
      rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by linarith)]; norm_num; exact hlt4
    rcases eq_or_lt_of_le hlog_nonneg with h0 | hpos
    · rw [← h0] at hlog; simp at hlog; norm_num at hlog
    · have hloglog_lt1 : Real.logb 2 (Real.logb 2 ((n : ℝ) / 2)) < 1 := by
        rw [Real.logb_lt_iff_lt_rpow (by norm_num) hpos, Real.rpow_one]; exact hlog_lt2
      linarith

/-- Theorem 1: For any field `F` and large enough `n` (`30 ≤ log₂(log₂(n / 2))`, with `N = n^2`
variables and degree `d = n`), any product-depth `≤ Δ` (`Δ ≥ 1`) set-multilinear formula
computing `hardPoly F n` has leaf size (and total node size) at least
`N ^ (n ^ (1 / Δ) / (960 * Δ))` (and in particular for `1 ≤ Δ ≤ log₂ N / log₂(log₂ N)`). -/
theorem theorem1_depth_lower_bound {F : Type*} [Field F] {n Δ : ℕ}
    (hlog : 30 ≤ Real.logb 2 (Real.logb 2 ((n : ℝ) / 2)))
    (hΔ1 : 1 ≤ Δ) (_hΔ2 : (Δ : ℝ) ≤
      Real.logb 2 ((n : ℝ) ^ 2) / Real.logb 2 (Real.logb 2 ((n : ℝ) ^ 2)))
    {Φ : AlgFormula F (Fin n × Fin n)} (hΦ : IsSetMultilinearFormula Φ)
    (hdepth : Φ.prodDepth ≤ Δ) (hcomp : Φ.evalComm = hardPoly F n) :
    ((n : ℝ) ^ 2) ^ ((n : ℝ) ^ (1 / (Δ : ℝ)) / (960 * (Δ : ℝ))) ≤ (Φ.size : ℝ) := by
  have hn_ge8 : 8 ≤ n := ge_eight_of_loglog_half_ge_30 hlog
  have hn2 : 2 ≤ n := by omega
  obtain ⟨hk, hm_le, hm_gt⟩ := two_pow_log_bounds hn2
  let k := Nat.log 2 n
  let m := 2 ^ k
  have hm_pos : 1 ≤ m := Nat.one_le_pow k 2 (by norm_num)
  rcases restrictFormula_evalComm hm_pos hm_le Φ hΦ with
    ⟨Ψ, hΨ_sm, hΨ_sz, hΨ_dep, hΨ_eval⟩
  rw [hcomp, eval₂_restrict_hardPoly hn2] at hΨ_eval
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hm_Rpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm_loglog : 30 ≤ Real.logb 2 (Real.logb 2 (m : ℝ)) := by
    have h1 : Real.logb 2 ((n : ℝ) / 2) ≤ Real.logb 2 (m : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) hm_gt.le
    have hge4 : (4 : ℝ) ≤ (n : ℝ) / 2 := by
      have : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge8
      linarith
    have hpos1 : 0 < Real.logb 2 ((n : ℝ) / 2) := Real.logb_pos (by norm_num) (by linarith)
    exact hlog.trans (Real.logb_le_logb_of_le (by norm_num) hpos1 h1)
  have hm4 : 4 ≤ m := loglog_ge_30_imp_ge_4 hm_loglog
  have hlogm_ge_pow30 : (2 : ℝ) ^ (30 : ℝ) ≤ Real.logb 2 (m : ℝ) := by
    have hpos : 0 < Real.logb 2 (m : ℝ) := by
      rw [Real.logb_pos_iff (by norm_num) hm_Rpos]; exact_mod_cast (by omega : 1 < m)
    exact (Real.le_logb_iff_rpow_le (by norm_num) hpos).mp hm_loglog
  have hm_ge_2_120 : 2 ^ 120 ≤ m := by
    have h120 : (120 : ℝ) ≤ Real.logb 2 (m : ℝ) := by
      have h230 : (120 : ℝ) ≤ (2 : ℝ) ^ (30 : ℝ) := by
        rw [show (30 : ℝ) = (30 : ℕ) by norm_num, Real.rpow_natCast]; norm_num
      linarith
    have hpow : (2 : ℝ) ^ (120 : ℕ) ≤ (m : ℝ) := by
      rw [← Real.rpow_natCast]; exact (Real.le_logb_iff_rpow_le (by norm_num) hm_Rpos).mp h120
    exact_mod_cast hpow
  have hm_lb : (m : ℝ) ^ ((m : ℝ) ^ (1 / (Δ : ℝ)) / (120 * (Δ : ℝ))) ≤ (Ψ.size : ℝ) := by
    by_cases hregime : (Δ : ℝ) ≤ Real.logb 2 (m : ℝ) / Real.logb 2 (Real.logb 2 (m : ℝ))
    · have h9 := theorem9_nw_depth_lower_bound hk le_rfl hm_loglog hΔ1 hregime hΨ_sm
        (hΨ_dep.trans hdepth) hΨ_eval
      have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
      have hexp : (m : ℝ) ^ (1 / (Δ : ℝ)) / (120 * (Δ : ℝ)) ≤
          (m : ℝ) ^ (1 / (Δ : ℝ)) / (24 * (Δ : ℝ)) := by
        refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
        have : (0 : ℝ) ≤ (Δ : ℝ) := Nat.cast_nonneg Δ
        linarith
      exact (Real.rpow_le_rpow_of_exponent_le hm_ge1 hexp).trans h9
    · push Not at hregime
      have h12 := theorem12_nw_unbounded_lower_bound hk le_rfl hm_ge_2_120 hΨ_sm hΨ_eval
      have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
      have hloglog_pos : 0 < Real.logb 2 (Real.logb 2 (m : ℝ)) := by linarith
      have hlog_div_lt : Real.logb 2 (m : ℝ) / (Δ : ℝ) < Real.logb 2 (Real.logb 2 (m : ℝ)) := by
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (Δ : ℝ))]
        have h := (div_lt_iff₀ hloglog_pos).mp hregime
        linarith
      have hm_pow_lt_log : (m : ℝ) ^ (1 / (Δ : ℝ)) < Real.logb 2 (m : ℝ) := by
        have hm_eq : (m : ℝ) = (2 : ℝ) ^ Real.logb 2 (m : ℝ) :=
          (Real.rpow_logb (by norm_num) (by norm_num) hm_Rpos).symm
        have hlog_eq : Real.logb 2 (m : ℝ) = (2 : ℝ) ^ Real.logb 2 (Real.logb 2 (m : ℝ)) :=
          (Real.rpow_logb (by norm_num) (by norm_num) (by linarith : 0 < Real.logb 2 (m : ℝ))).symm
        conv_lhs => rw [hm_eq, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        conv_rhs => rw [hlog_eq]
        exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
          (by rw [mul_one_div]; exact hlog_div_lt)
      have hexp : (m : ℝ) ^ (1 / (Δ : ℝ)) / (120 * (Δ : ℝ)) ≤ Real.logb 2 (m : ℝ) / 120 := by
        have hΔge1 : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ1
        have h1 : (m : ℝ) ^ (1 / (Δ : ℝ)) / (120 * (Δ : ℝ)) ≤
            (m : ℝ) ^ (1 / (Δ : ℝ)) / 120 :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) (by nlinarith)
        exact h1.trans (div_le_div_of_nonneg_right hm_pow_lt_log.le (by norm_num))
      exact (Real.rpow_le_rpow_of_exponent_le hm_ge1 hexp).trans h12
  have hn_sq_le_m : ((n : ℝ) ^ 2) ^ (1 / 4 : ℝ) ≤ (m : ℝ) := by
    have hsqrt_le : (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) / 2 := by
      rw [← Real.sqrt_eq_rpow]
      have h4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 4 ≤ n)
      rw [← Real.rpow_le_rpow_iff (by positivity) (by positivity) (by norm_num : (0 : ℝ) < 2),
        show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast, Real.rpow_natCast,
        Real.sq_sqrt hn_pos.le]
      nlinarith
    have hpow_eq : ((n : ℝ) ^ 2) ^ (1 / 4 : ℝ) = (n : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
    exact hpow_eq ▸ hsqrt_le.trans hm_gt.le
  have hm_pow_ge : (n : ℝ) ^ (1 / (Δ : ℝ)) / 2 ≤ (m : ℝ) ^ (1 / (Δ : ℝ)) := by
    have h1 : ((n : ℝ) / 2) ^ (1 / (Δ : ℝ)) ≤ (m : ℝ) ^ (1 / (Δ : ℝ)) :=
      Real.rpow_le_rpow (by positivity) hm_gt.le (by positivity)
    have h2 : (n : ℝ) ^ (1 / (Δ : ℝ)) / 2 ≤ ((n : ℝ) / 2) ^ (1 / (Δ : ℝ)) := by
      conv_rhs => rw [div_eq_mul_inv, Real.mul_rpow hn_pos.le (by positivity)]
      rw [show (n : ℝ) ^ (1 / (Δ : ℝ)) / 2 = (n : ℝ) ^ (1 / (Δ : ℝ)) * (2 : ℝ)⁻¹ by ring]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [show ((2 : ℝ)⁻¹) ^ (1 / (Δ : ℝ)) = (2 : ℝ) ^ (-(1 / (Δ : ℝ))) by
        rw [← Real.rpow_neg_one, ← Real.rpow_mul (by norm_num), neg_one_mul]]
      conv_lhs => rw [← Real.rpow_neg_one (2 : ℝ)]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have hΔge1 : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ1
      have : 1 / (Δ : ℝ) ≤ 1 := div_le_one_of_le₀ hΔge1 (by positivity)
      linarith
    exact h2.trans h1
  have hΨ_le_Φ : (Ψ.size : ℝ) ≤ (Φ.size : ℝ) := by exact_mod_cast hΨ_sz
  calc
    ((n : ℝ) ^ 2) ^ ((n : ℝ) ^ (1 / (Δ : ℝ)) / (960 * (Δ : ℝ)))
        = (((n : ℝ) ^ 2) ^ (1 / 4 : ℝ)) ^ ((n : ℝ) ^ (1 / (Δ : ℝ)) / (240 * (Δ : ℝ))) := by
          rw [← Real.rpow_mul (by positivity)]; congr 1; ring
    _ ≤ (m : ℝ) ^ ((n : ℝ) ^ (1 / (Δ : ℝ)) / (240 * (Δ : ℝ))) :=
        Real.rpow_le_rpow (by positivity) hn_sq_le_m (by positivity)
    _ ≤ (m : ℝ) ^ ((m : ℝ) ^ (1 / (Δ : ℝ)) / (120 * (Δ : ℝ))) := by
        refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm_pos) ?_
        rw [show (n : ℝ) ^ (1 / (Δ : ℝ)) / (240 * (Δ : ℝ)) =
            ((n : ℝ) ^ (1 / (Δ : ℝ)) / 2) / (120 * (Δ : ℝ)) by ring]
        exact div_le_div_of_nonneg_right hm_pow_ge (by positivity)
    _ ≤ (Ψ.size : ℝ) := hm_lb
    _ ≤ (Φ.size : ℝ) := hΨ_le_Φ

/-- Theorem 3: For any field `F` and large enough `n` (`n ≥ 2 ^ 121`, with `N = n^2` variables and
degree `d = n`), any unbounded-depth set-multilinear formula computing `hardPoly F n` has leaf size
(and total node size) at least `N ^ (log₂ N / 1920)`. -/
theorem theorem3_unbounded_lower_bound {F : Type*} [Field F] {n : ℕ} (hn : 2 ^ 121 ≤ n)
    {Φ : AlgFormula F (Fin n × Fin n)} (hΦ : IsSetMultilinearFormula Φ)
    (hcomp : Φ.evalComm = hardPoly F n) :
    ((n : ℝ) ^ 2) ^ (Real.logb 2 ((n : ℝ) ^ 2) / 1920) ≤ (Φ.size : ℝ) := by
  have hn2 : 2 ≤ n := (by norm_num : 2 ≤ 2 ^ 121).trans hn
  obtain ⟨hk, hm_le, hm_gt⟩ := two_pow_log_bounds hn2
  let k := Nat.log 2 n
  let m := 2 ^ k
  have hm_pos : 1 ≤ m := Nat.one_le_pow k 2 (by norm_num)
  have hm_ge_2_120 : 2 ^ 120 ≤ m := by
    have h1 : (2 ^ 120 : ℝ) < (m : ℝ) := by
      have h2 : (2 ^ 121 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith [show (2 ^ 120 : ℝ) = (2 ^ 121 : ℝ) / 2 by norm_num]
    exact_mod_cast h1.le
  rcases restrictFormula_evalComm hm_pos hm_le Φ hΦ with
    ⟨Ψ, hΨ_sm, hΨ_sz, _, hΨ_eval⟩
  rw [hcomp, eval₂_restrict_hardPoly hn2] at hΨ_eval
  have h12 := theorem12_nw_unbounded_lower_bound hk le_rfl hm_ge_2_120 hΨ_sm hΨ_eval
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ge4 : (4 : ℝ) ≤ (n : ℝ) := by
    have : (4 : ℝ) ≤ (2 ^ 121 : ℝ) := by norm_num
    exact this.trans (by exact_mod_cast hn)
  have hn_sq_le_m : ((n : ℝ) ^ 2) ^ (1 / 4 : ℝ) ≤ (m : ℝ) := by
    have hsqrt_le : (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) / 2 := by
      rw [← Real.sqrt_eq_rpow]
      rw [← Real.rpow_le_rpow_iff (by positivity) (by positivity) (by norm_num : (0 : ℝ) < 2),
        show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast, Real.rpow_natCast,
        Real.sq_sqrt hn_pos.le]
      nlinarith
    have hpow_eq : ((n : ℝ) ^ 2) ^ (1 / 4 : ℝ) = (n : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
    exact hpow_eq ▸ hsqrt_le.trans hm_gt.le
  have hlog_ge : Real.logb 2 ((n : ℝ) ^ 2) / 4 ≤ Real.logb 2 (m : ℝ) := by
    have hlog2_sq : Real.logb 2 ((n : ℝ) ^ 2) = 2 * Real.logb 2 (n : ℝ) := by
      rw [← Real.rpow_natCast (n : ℝ) 2, Real.logb_rpow_eq_mul_logb_of_pos hn_pos]; norm_num
    have hlog_sqrt : Real.logb 2 ((n : ℝ) ^ (1 / 2 : ℝ)) ≤ Real.logb 2 (m : ℝ) := by
      refine Real.logb_le_logb_of_le (by norm_num) (by positivity) ?_
      have hpow_eq : ((n : ℝ) ^ 2) ^ (1 / 4 : ℝ) = (n : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
      exact hpow_eq ▸ hn_sq_le_m
    rw [Real.logb_rpow_eq_mul_logb_of_pos hn_pos] at hlog_sqrt
    linarith
  have hΨ_le_Φ : (Ψ.size : ℝ) ≤ (Φ.size : ℝ) := by exact_mod_cast hΨ_sz
  calc
    ((n : ℝ) ^ 2) ^ (Real.logb 2 ((n : ℝ) ^ 2) / 1920)
        = (((n : ℝ) ^ 2) ^ (1 / 4 : ℝ)) ^ (Real.logb 2 ((n : ℝ) ^ 2) / 480) := by
          rw [← Real.rpow_mul (by positivity)]; congr 1; ring
    _ ≤ (m : ℝ) ^ (Real.logb 2 ((n : ℝ) ^ 2) / 480) :=
        Real.rpow_le_rpow (by positivity) hn_sq_le_m (by
          have : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
          exact div_nonneg (Real.logb_nonneg (by norm_num) this) (by norm_num))
    _ ≤ (m : ℝ) ^ (Real.logb 2 (m : ℝ) / 120) := by
        refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm_pos) ?_
        linarith
    _ ≤ (Ψ.size : ℝ) := h12
    _ ≤ (Φ.size : ℝ) := hΨ_le_Φ

end Theorems1And3

section NonVacuity

private theorem list_foldr_max_le_mr {α : Type*} (l : List α) (f : α → ℕ) (m : ℕ)
    (h : ∀ x ∈ l, f x ≤ m) : (l.map f).foldr max 0 ≤ m := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact max_le (h a List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem a hx))

/-- Explicit sum-of-products set-multilinear formula computing `NW_{2^k, d}` directly from
Definition 4, witnessing non-vacuity of `IsSetMultilinearFormula` and `Φ.evalComm = nwPolyTwoPow`
with `Φ.prodDepth ≤ 1`. -/
noncomputable def nwFormula (F : Type*) [CommSemiring F] (k d : ℕ) (hk : 1 ≤ k)
    (hd : d ≤ 2 ^ k) : AlgFormula F (Fin (2 ^ k) × Fin d) :=
  let e := galoisEquiv k hk
  AlgFormula.sum
    ((Finset.univ : Finset (Fin ((d + 1) / 2) → Fin (2 ^ k))).toList.map fun c =>
      ((1 : F), AlgFormula.prod
        ((List.finRange d).map fun j =>
          ((1 : F), AlgFormula.var
            (e.symm ((polyOfCoeffs (e ∘ c)).eval (e ⟨j.1, lt_of_lt_of_le j.2 hd⟩)), j)))))

private theorem nwPolyTwoPow_eq (F : Type*) [CommSemiring F] (k d : ℕ) (hk : 1 ≤ k)
    (hd : d ≤ 2 ^ k) :
    nwPolyTwoPow F k d hk hd =
      ∑ c : Fin ((d + 1) / 2) → Fin (2 ^ k),
        ∏ j : Fin d,
          MvPolynomial.X ((galoisEquiv k hk).symm ((polyOfCoeffs (galoisEquiv k hk ∘ c)).eval
            (galoisEquiv k hk ⟨j.1, lt_of_lt_of_le j.2 hd⟩)), j) :=
  rfl

theorem nwFormula_evalComm (F : Type*) [CommSemiring F] (k d : ℕ) (hk : 1 ≤ k)
    (hd : d ≤ 2 ^ k) :
    (nwFormula F k d hk hd).evalComm = nwPolyTwoPow F k d hk hd := by
  classical
  unfold nwFormula
  rw [nwPolyTwoPow_eq, AlgFormula.evalComm_sum, List.map_map]
  have hinner : ∀ c : Fin ((d + 1) / 2) → Fin (2 ^ k),
      ((1 : F), AlgFormula.prod ((List.finRange d).map fun j =>
        ((1 : F), AlgFormula.var
          ((galoisEquiv k hk).symm ((polyOfCoeffs (galoisEquiv k hk ∘ c)).eval
            (galoisEquiv k hk ⟨j.1, lt_of_lt_of_le j.2 hd⟩)), j)))).2.evalComm =
      ∏ j : Fin d, MvPolynomial.X (R := F)
        ((galoisEquiv k hk).symm ((polyOfCoeffs (galoisEquiv k hk ∘ c)).eval
          (galoisEquiv k hk ⟨j.1, lt_of_lt_of_le j.2 hd⟩)), j) := by
    intro c
    rw [AlgFormula.evalComm_prod, List.map_map]
    simp only [Function.comp_def, one_smul, AlgFormula.evalComm_var]
    rw [← List.prod_toFinset _ (List.nodup_finRange d)]
    have hfin : (List.finRange d).toFinset = Finset.univ := by ext j; simp
    rw [hfin]
  have hmap :
      ((Finset.univ : Finset (Fin ((d + 1) / 2) → Fin (2 ^ k))).toList.map
        ((fun cg : F × AlgFormula F (Fin (2 ^ k) × Fin d) => cg.1 • cg.2.evalComm) ∘
          fun c => ((1 : F), AlgFormula.prod ((List.finRange d).map fun j =>
            ((1 : F), AlgFormula.var
              ((galoisEquiv k hk).symm ((polyOfCoeffs (galoisEquiv k hk ∘ c)).eval
                (galoisEquiv k hk ⟨j.1, lt_of_lt_of_le j.2 hd⟩)), j)))))) =
      ((Finset.univ : Finset (Fin ((d + 1) / 2) → Fin (2 ^ k))).toList.map fun c =>
        ∏ j : Fin d, MvPolynomial.X (R := F)
          ((galoisEquiv k hk).symm ((polyOfCoeffs (galoisEquiv k hk ∘ c)).eval
            (galoisEquiv k hk ⟨j.1, lt_of_lt_of_le j.2 hd⟩)), j)) :=
    List.map_congr_left fun c _ => by simp [hinner c]
  rw [hmap, ← List.sum_toFinset _ (Finset.nodup_toList _)]
  simp

theorem nwFormula_isSetMultilinearFormula (F : Type*) [CommSemiring F] (k d : ℕ) (hk : 1 ≤ k)
    (hd : d ≤ 2 ^ k) :
    IsSetMultilinearFormula (nwFormula F k d hk hd) := by
  refine ⟨fun g hg => ?_, ?_⟩
  · unfold nwFormula at hg
    cases hg with
    | refl =>
      refine ⟨Finset.univ, ?_⟩
      change IsSetMultilinear Finset.univ (nwFormula F k d hk hd).evalComm
      rw [nwFormula_evalComm]
      exact isSetMultilinear_nwPolyTwoPow F k d hk hd
    | child_sum hmem hsub =>
      rw [List.mem_map] at hmem
      rcases hmem with ⟨c, _, rfl⟩
      dsimp only at hsub
      cases hsub with
      | refl =>
        refine ⟨Finset.univ, ?_⟩
        rw [AlgFormula.evalComm_prod, List.map_map]
        simp only [Function.comp_def, one_smul, AlgFormula.evalComm_var]
        rw [← List.prod_toFinset _ (List.nodup_finRange d)]
        have hfin : (List.finRange d).toFinset = Finset.univ := by ext j; simp
        rw [hfin]
        have hprod :
            (∏ j : Fin d, MvPolynomial.X (R := F)
              ((galoisEquiv k hk).symm ((polyOfCoeffs (galoisEquiv k hk ∘ c)).eval
                (galoisEquiv k hk ⟨j.1, lt_of_lt_of_le j.2 hd⟩)), j)) =
            MvPolynomial.monomial
              (smMonomial Finset.univ fun j : (Finset.univ : Finset (Fin d)) =>
                (galoisEquiv k hk).symm ((polyOfCoeffs (galoisEquiv k hk ∘ c)).eval
                  (galoisEquiv k hk ⟨j.1.1, lt_of_lt_of_le j.1.2 hd⟩))) 1 := by
          rw [← prod_X_eq_monomial_smMonomial]
          exact (Finset.prod_coe_sort Finset.univ _).symm
        exact hprod ▸ isSetMultilinear_monomial_smMonomial _ _ _
      | child_prod hmem2 hsub2 =>
        rw [List.mem_map] at hmem2
        rcases hmem2 with ⟨j, _, rfl⟩
        dsimp only at hsub2
        cases hsub2 with
        | refl =>
          refine ⟨{j}, ?_⟩
          rw [AlgFormula.evalComm_var]
          exact isSetMultilinear_X _ j
  · rw [nwFormula_evalComm]
    exact isSetMultilinear_nwPolyTwoPow F k d hk hd

theorem nwFormula_prodDepth_le_one (F : Type*) [CommSemiring F] (k d : ℕ) (hk : 1 ≤ k)
    (hd : d ≤ 2 ^ k) :
    (nwFormula F k d hk hd).prodDepth ≤ 1 := by
  unfold nwFormula
  rw [AlgFormula.prodDepth_sum, List.map_map]
  refine list_foldr_max_le_mr _ _ 1 fun c _ => ?_
  dsimp only [Function.comp_def]
  rw [AlgFormula.prodDepth_prod, List.map_map]
  have h0 : ((List.finRange d).map fun j =>
      ((1 : F), AlgFormula.var (F := F)
        ((galoisEquiv k hk).symm ((polyOfCoeffs (galoisEquiv k hk ∘ c)).eval
          (galoisEquiv k hk ⟨j.1, lt_of_lt_of_le j.2 hd⟩)), j)).2.prodDepth).foldr max 0 ≤ 0 :=
    list_foldr_max_le_mr _ _ 0 fun j _ => by simp [AlgFormula.prodDepth_var]
  dsimp only [Function.comp_def] at h0 ⊢
  omega

theorem nwPolyTwoPow_ne_zero (F : Type*) [CommSemiring F] [Nontrivial F]
    (k d : ℕ) (hk : 1 ≤ k) (hd : d ≤ 2 ^ k) :
    nwPolyTwoPow F k d hk hd ≠ 0 := by
  classical
  intro h0
  let e := galoisEquiv k hk
  let c₀ : Fin ((d + 1) / 2) → Fin (2 ^ k) := fun _ => e.symm 0
  let m₀ := smMonomial Finset.univ (fun _ : (Finset.univ : Finset (Fin d)) => e.symm 0)
  have hcoeff : (nwPolyTwoPow F k d hk hd).coeff m₀ = 1 := by
    rw [nwPolyTwoPow_eq, MvPolynomial.coeff_sum]
    have hterm : ∀ c : Fin ((d + 1) / 2) → Fin (2 ^ k),
        (∏ j : Fin d, MvPolynomial.X (R := F)
          (e.symm ((polyOfCoeffs (e ∘ c)).eval (e ⟨j.1, lt_of_lt_of_le j.2 hd⟩)), j)) =
        MvPolynomial.monomial
          (smMonomial Finset.univ fun j : (Finset.univ : Finset (Fin d)) =>
            e.symm ((polyOfCoeffs (e ∘ c)).eval (e ⟨j.1.1, lt_of_lt_of_le j.1.2 hd⟩))) 1 := by
      intro c
      rw [← prod_X_eq_monomial_smMonomial]
      exact (Finset.prod_coe_sort Finset.univ _).symm
    have hterm_coeff : ∀ c : Fin ((d + 1) / 2) → Fin (2 ^ k),
        (∏ j : Fin d, MvPolynomial.X (R := F)
          (e.symm ((polyOfCoeffs (e ∘ c)).eval (e ⟨j.1, lt_of_lt_of_le j.2 hd⟩)), j)).coeff m₀ =
        if (smMonomial Finset.univ fun j : (Finset.univ : Finset (Fin d)) =>
          e.symm ((polyOfCoeffs (e ∘ c)).eval (e ⟨j.1.1, lt_of_lt_of_le j.1.2 hd⟩))) = m₀
        then 1 else 0 := fun c => by rw [hterm c, MvPolynomial.coeff_monomial]
    rw [Finset.sum_congr rfl fun c _ => hterm_coeff c]
    rw [Finset.sum_eq_single c₀]
    · have heq : (smMonomial Finset.univ fun j : (Finset.univ : Finset (Fin d)) =>
          e.symm ((polyOfCoeffs (e ∘ c₀)).eval (e ⟨j.1.1, lt_of_lt_of_le j.1.2 hd⟩))) = m₀ := by
        congr 1; funext j
        have hpc : polyOfCoeffs (e ∘ c₀) = 0 := by
          ext r
          rw [coeff_polyOfCoeffs]
          split_ifs with hr
          · simp [c₀, e]
          · simp
        simp [hpc]
      simp [heq]
    · intro c _ hc
      split_ifs with heq
      · exfalso
        apply hc
        have hinj := smMonomial_injective (n := 2 ^ k) Finset.univ heq
        have heval : ∀ r : Fin d,
            (polyOfCoeffs (e ∘ c)).eval (e ⟨r.1, lt_of_lt_of_le r.2 hd⟩) = 0 := by
          intro r
          have hr := congrFun hinj ⟨r, Finset.mem_univ _⟩
          have hr' := congrArg e hr
          simpa [e] using hr'
        have hp0 : polyOfCoeffs (e ∘ c) = 0 := by
          apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _
            (s := Finset.image (fun r : Fin d => e ⟨r.1, lt_of_lt_of_le r.2 hd⟩) Finset.univ)
          · intro x hx
            rcases Finset.mem_image.mp hx with ⟨r, _, rfl⟩
            exact heval r
          · rw [Finset.card_image_of_injective _
                (fun a b h => Fin.ext (Fin.mk.inj (e.injective h)))]
            simp only [Finset.card_univ, Fintype.card_fin]
            have hdeg := degree_polyOfCoeffs_lt (e ∘ c)
            by_cases hpc : polyOfCoeffs (e ∘ c) = 0
            · simp only [hpc, Polynomial.natDegree_zero]
              by_contra hd0
              have hd_eq : d = 0 := by omega
              subst hd_eq
              exact hc (funext fun x => Fin.elim0 (Fin.cast (by norm_num) x))
            · have hlt := (Polynomial.natDegree_lt_iff_degree_lt hpc).mpr hdeg
              omega
        funext i
        have hcf := congrArg (fun p : Polynomial (GaloisField 2 k) => p.coeff i.1) hp0
        rw [coeff_polyOfCoeffs] at hcf
        split_ifs at hcf with hi
        · rw [Polynomial.coeff_zero] at hcf
          exact e.injective (by simpa [c₀, e] using hcf)
        · exact absurd i.2 hi
      · rfl
    · intro ha; exact absurd (Finset.mem_univ _) ha
  rw [h0] at hcoeff
  simp at hcoeff

/-- Unconditional non-vacuity witness for the bounded-depth and unbounded-depth NW lower bound
hypotheses on a concrete non-degenerate object (`n = 4, d = 4` over `ℚ`):
`IsSetMultilinearFormula Φ`, `Φ.prodDepth ≤ 1`, `Φ.evalComm = nwPolyTwoPow ℚ 2 4 ...`, and
`Φ.evalComm ≠ 0`. -/
theorem nonvacuity_nw_formula :
    ∃ (Φ : AlgFormula ℚ (Fin (2 ^ 2) × Fin 4)),
      IsSetMultilinearFormula Φ ∧
      Φ.prodDepth ≤ 1 ∧
      Φ.evalComm = nwPolyTwoPow ℚ 2 4 (by omega) (by norm_num) ∧
      Φ.evalComm ≠ 0 := by
  refine ⟨nwFormula ℚ 2 4 (by omega) (by norm_num),
    nwFormula_isSetMultilinearFormula ℚ 2 4 (by omega) (by norm_num),
    nwFormula_prodDepth_le_one ℚ 2 4 (by omega) (by norm_num),
    nwFormula_evalComm ℚ 2 4 (by omega) (by norm_num), ?_⟩
  rw [nwFormula_evalComm]
  exact nwPolyTwoPow_ne_zero ℚ 2 4 (by omega) (by norm_num)

/-- Unconditional non-vacuity witness for `hardPoly` on a concrete non-power-of-two dimension
`n = 6` (`N = 36` variables) over `ℚ`. -/
theorem nonvacuity_hardPoly :
    IsSetMultilinear Finset.univ (hardPoly ℚ 6) ∧ hardPoly ℚ 6 ≠ 0 := by
  refine ⟨isSetMultilinear_hardPoly (by omega), ?_⟩
  intro h0
  let v : Fin 6 × Fin 6 →
      MvPolynomial (Fin (2 ^ Nat.log 2 6) × Fin (2 ^ Nat.log 2 6)) ℚ :=
    fun p =>
      if h1 : p.1.1 < 2 ^ Nat.log 2 6 then
        if h2 : p.2.1 < 2 ^ Nat.log 2 6 then
          MvPolynomial.X (⟨p.1.1, h1⟩, ⟨p.2.1, h2⟩)
        else if p.1.1 = 0 then 1 else 0
      else 0
  have hev := congrArg (MvPolynomial.eval₂ MvPolynomial.C v) h0
  change MvPolynomial.eval₂ MvPolynomial.C v (hardPoly ℚ 6) = MvPolynomial.eval₂ MvPolynomial.C v 0
    at hev
  rw [eval₂_restrict_hardPoly (by omega), MvPolynomial.eval₂_zero] at hev
  exact nwPolyTwoPow_ne_zero ℚ (Nat.log 2 6) (2 ^ Nat.log 2 6)
    (Nat.log_pos (by decide) (by omega)) le_rfl hev

end NonVacuity

end Papers.lipics_ccc_2022_38
